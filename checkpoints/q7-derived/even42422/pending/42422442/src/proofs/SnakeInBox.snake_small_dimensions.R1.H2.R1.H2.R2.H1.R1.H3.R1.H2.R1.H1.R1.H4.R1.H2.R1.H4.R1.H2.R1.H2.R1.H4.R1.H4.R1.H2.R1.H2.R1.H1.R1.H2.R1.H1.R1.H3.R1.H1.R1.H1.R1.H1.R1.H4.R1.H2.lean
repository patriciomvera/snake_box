import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s24253 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 6715398548333900709904) (lf 155653) (lf 155653)) (node (lf 1062944631225090188) (lf 1269792) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8117540287063797563540) (lf 108861718052886) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 1693418338057388088)) (node (node (lf 1006739467) (lf 12214517814) (lf 1006739467) (lf 1006739467)) (node (lf 31339772698647) (lf 16845930564) (lf 31339772698647) (lf 31339772698647)) (node (lf 6510338127) (lf 8560118002699601379364) (lf 6510338127) (lf 6510338127)) (lf 3506487)) (node (node (lf 10134659219) (lf 7527082324569524437036) (lf 10134659219) (lf 10134659219)) (node (lf 16980091061) (lf 9002758780282980319240) (lf 16980091061) (lf 16980091061)) (node (lf 16577798375) (lf 1107994367903711280) (lf 16577798375) (lf 16577798375)) (lf 3375485)) (node (node (lf 1368227) (lf 1135017065582346312) (lf 1368227) (lf 1368227)) (node (lf 57730333745221) (lf 8707836057283482812428) (lf 57730333745221) (lf 57730333745221)) (node (lf 62129856913457) (lf 8560262136579375169606) (lf 62129856913457) (lf 62129856913457)) (lf 819749701120606252))) (node (node (node (lf 1335443) (lf 8855446040869469945872) (lf 1335443) (lf 1335443)) (node (lf 96218744414351) (lf 1130531060825522212) (lf 96218744414351) (lf 96218744414351)) (node (lf 53332287348809) (lf 828753594659684384) (lf 53332287348809) (lf 53332287348809)) (lf 9445872513899808129212)) (node (node (lf 918813498284261508) (lf 138552156323916) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 7010591510958326464662) (lf 15570526312) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1585320401457315872) (lf 17181212708) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3293511)) (node (node (lf 954862087049461892) (lf 819750795464851502) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 17248526521) (lf 9076689871766028861448) (lf 17248526521) (lf 17248526521)) (node (lf 1080992019110461640) (lf 1071984262045827120) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 878300893047848976)) (node (node (lf 127005875364007) (lf 85221278351368) (lf 127005875364007) (lf 127005875364007)) (node (lf 1044945627757707400) (lf 828740400520232974) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1990771) (lf 130857722298476) (lf 1990771) (lf 1990771)) (lf 98966985883700))) (node (node (node (lf 11074117765) (lf 100067101294636) (lf 11074117765) (lf 11074117765)) (node (lf 7583703087) (lf 1130531060959739942) (lf 7583703087) (lf 7583703087)) (node (lf 680011) (lf 1107994367903711264) (lf 680011) (lf 680011)) (lf 3482023)) (node (node (lf 96216999387271) (lf 9297933719155262193694) (lf 96216999387271) (lf 96216999387271)) (node (lf 499763) (lf 140753864188020) (lf 499763) (lf 499763)) (node (lf 1990887) (lf 1107976775717486630) (lf 1990887) (lf 1990887)) (lf 3490135)) (node (node (lf 12416376981) (lf 819754093999734836) (lf 12416376981) (lf 12416376981)) (node (lf 97926681115943860034904130) (lf 76969035431948) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 132507057873069) (lf 134152767569976) (lf 132507057873069) (lf 132507057873069)) (lf 12215148598)) (node (node (lf 3825606693) (lf 10403020812) (lf 3825606693) (lf 3825606693)) (node (lf 130305886822541) (lf 127552879132686) (lf 130305886822541) (lf 130305886822541)) (node (lf 139104664461525) (lf 9076897081329353392216) (lf 139104664461525) (lf 139104664461525)) (lf 109964249710664))) (node (node (node (lf 13355786375) (lf 123156980039726) (lf 13355786375) (lf 13355786375)) (node (lf 64325255864357) (lf 130852286480432) (lf 64325255864357) (lf 64325255864357)) (node (lf 9224371956932425629850) (lf 91270471270436) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3490079)) (node (node (lf 26940249612303) (lf 819741999371829278) (lf 26940249612303) (lf 26940249612303)) (node (lf 2056383) (lf 9127067656) (lf 2056383) (lf 2056383)) (node (lf 15906709733) (lf 12348489776) (lf 15906709733) (lf 15906709733)) (lf 3211631)) (node (node (lf 1269907) (lf 900819986804178998) (lf 1269907) (lf 1269907)) (node (lf 47834057990151) (lf 7305793435686459179020) (lf 47834057990151) (lf 47834057990151)) (node (lf 9298240007367613317292) (lf 127556503011396) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 16107044899)) (node (node (lf 11745452171) (lf 10403086356) (lf 11745452171) (lf 11745452171)) (node (lf 14295916691) (lf 891794094777827348) (lf 14295916691) (lf 14295916691)) (lf 16577872054) (lf 98965710602256)))) (node (node (node (node (lf 1106053) (lf 7527082309176361648144) (lf 1106053) (lf 1106053)) (node (lf 1433647) (lf 138004279394336) (lf 1433647) (lf 1433647)) (node (lf 9003002018649834291348) (lf 135249997512726) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 2056427)) (node (node (lf 13624270987) (lf 112163608428616) (lf 13624270987) (lf 13624270987)) (node (lf 93696104730989123407855654) (lf 1130537660042870852) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 778327) (lf 1153022670682914852) (lf 778327) (lf 778327)) (lf 3440955)) (node (node (lf 14161436819) (lf 819749695953223724) (lf 14161436819) (lf 14161436819)) (node (lf 4228309023) (lf 972852292208689160) (lf 4228309023) (lf 4228309023)) (node (lf 16040911047) (lf 15838576688) (lf 16040911047) (lf 16040911047)) (lf 3473789)) (node (node (lf 3557138469) (lf 8855446073854818779212) (lf 3557138469) (lf 3557138469)) (node (lf 12101532535098123534344) (lf 82472901722126) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 1657386792662171696) (lf 1153056757825585222) (lf 1657386792662171696) (lf 1657386792662171696)) (lf 107213927071788))) (node (node (node (lf 1409359877) (lf 98966650126366) (lf 1409359877) (lf 1409359877)) (node (lf 131403384938639) (lf 1130538757407031332) (lf 131403384938639) (lf 131403384938639)) (node (lf 6510288981) (lf 118753161773088) (lf 6510288981) (lf 6510288981)) (lf 210014640521278)) (node (node (lf 918828891648401540) (lf 16107044942) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 9076653869361651826838) (lf 15973179502) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 123709958095064) (lf 9076843009546522525732) (lf 123709958095064) (lf 123709958095064)) (lf 3490125)) (node (node (lf 10256777031044682629126) (lf 9298059828740921819182) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 17181425848) (lf 129751499767816) (lf 17181425848) (lf 17181425848)) (node (lf 131957033582792) (lf 1071986461069115440) (lf 131957033582792) (lf 131957033582792)) (lf 1135014318145765392)) (node (node (lf 1035927981061849222) (lf 1130511267736879112) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 5302231115) (lf 140747018207246) (lf 5302231115) (lf 5302231115)) (node (lf 16577880275) (lf 134156391448686) (lf 16577880275) (lf 16577880275)) (lf 1008905283517022260))) (node (node (node (lf 13221798021) (lf 116559775957036) (lf 13221798021) (lf 13221798021)) (node (lf 62125695672337) (lf 1130537658029604902) (lf 62125695672337) (lf 62125695672337)) (node (lf 1810635) (lf 15838576672) (lf 1810635) (lf 1810635)) (lf 3326217)) (node (node (lf 6420178585566483398790) (lf 8264925058224903012382) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 516139) (lf 6051162634893771505672) (lf 516139) (lf 516139)) (node (lf 1925315) (lf 9076626837863919976486) (lf 1925315) (lf 1925315)) (lf 3318163)) (node (node (lf 14564139159) (lf 9298059832039456702516) (lf 14564139159) (lf 14564139159)) (node (lf 117111747322053) (lf 738667307924226060) (lf 117111747322053) (lf 117111747322053)) (node (lf 132507057823917) (lf 9002983986652628320312) (lf 132507057823917) (lf 132507057823917)) (lf 13690830883)) (node (node (lf 7046897701) (lf 698140415144149006) (lf 7046897701) (lf 7046897701)) (node (lf 1062962225558880396) (lf 8781623034677966864398) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1135041812513980596) (lf 1153056760107286632) (lf 1135041812513980596) (lf 1135041812513980596)) (lf 1135019269370642508))) (node (node (node (lf 11208417415) (lf 109963242962996) (lf 11208417415) (lf 11208417415)) (node (lf 93091568025198314593337380) (lf 891813891691561016) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 8389402717) (lf 9076545771971115532324) (lf 8389402717) (lf 8389402717)) (lf 3260711)) (node (node (lf 26940249612297) (lf 918821190637289502) (lf 26940249612297) (lf 26940249612297)) (node (lf 1400987) (lf 90169080578056) (lf 1400987) (lf 1400987)) (node (lf 16443613413) (lf 1071957873766367280) (lf 16443613413) (lf 16443613413)) (lf 3408241)) (node (node (lf 86441664369572614550798358) (lf 918834385313693750) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 126457260597442) (lf 108861046964236) (lf 126457260597442) (lf 126457260597442)) (node (lf 62129856700463) (lf 135253084520516) (lf 62129856700463) (lf 62129856700463)) (lf 16912769148)) (node (node (lf 26941055131685) (lf 747682760361295894) (lf 26941055131685) (lf 26941055131685)) (node (lf 64327403610181) (lf 101165002326036) (lf 64327403610181) (lf 64327403610181)) (lf 7986913369) (lf 9664315408)))) (node (node (node (node (lf 1597573) (lf 819734302253563920) (lf 1597573) (lf 1597573)) (node (lf 61026049810471) (lf 135250333057056) (lf 61026049810471) (lf 61026049810471)) (node (lf 65426780905495) (lf 1153056754604359702) (lf 65426780905495) (lf 65426780905495)) (lf 1711436585662906428)) (node (node (lf 95117487743115) (lf 123158724870216) (lf 95117487743115) (lf 95117487743115)) (node (lf 101717107957927) (lf 13288824902) (lf 101717107957927) (lf 101717107957927)) (node (lf 778271) (lf 108862657576996) (lf 778271) (lf 778271)) (lf 3178821)) (node (node (lf 1243039678052057092) (lf 1080958476085739564) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 516127) (lf 1098953083654111240) (lf 516127) (lf 516127)) (node (lf 15503777959) (lf 2097200) (lf 15503777959) (lf 15503777959)) (lf 3408255)) (node (node (lf 1026919682631049378) (lf 1080987063388209230) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 119310502125705) (lf 9529720846) (lf 119310502125705) (lf 119310502125705)) (node (lf 141303419363565) (lf 134154915053656) (lf 141303419363565) (lf 141303419363565)) (lf 1135001675037114412))) (node (node (node (lf 2483200005) (lf 10603839518) (lf 2483200005) (lf 2483200005)) (node (lf 1071952929991475342) (lf 137999849750566) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 14564368585) (lf 12348489760) (lf 14564368585) (lf 14564368585)) (lf 17249050865)) (node (node (lf 43433863553039) (lf 131955623329876) (lf 43433863553039) (lf 43433863553039)) (node (lf 3825655861) (lf 16510050422) (lf 3825655861) (lf 3825655861)) (node (lf 843811) (lf 9076897052742051069988) (lf 843811) (lf 843811)) (lf 3490127)) (node (node (lf 12282159251) (lf 1080959575597367342) (lf 12282159251) (lf 12282159251)) (node (lf 614467) (lf 17180983304) (lf 614467) (lf 614467)) (node (lf 16040943819) (lf 140753998102576) (lf 16040943819) (lf 16040943819)) (lf 11544059948)) (node (node (lf 2617548809) (lf 16845438984) (lf 2617548809) (lf 2617548809)) (node (lf 1679437) (lf 8781478919489890746382) (lf 1679437) (lf 1679437)) (node (lf 2007157) (lf 17181884534) (lf 2007157) (lf 2007157)) (lf 100066497511478))) (node (node (node (lf 2617319431) (lf 138550008840236) (lf 2617319431) (lf 2617319431)) (node (lf 12282405043) (lf 140754334040102) (lf 12282405043) (lf 12282405043)) (node (lf 1827019) (lf 1098997064119549984) (lf 1827019) (lf 1827019)) (lf 3195157)) (node (node (lf 783713206245908614) (lf 7379508364282998194206) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 1564861) (lf 6051171642093026263048) (lf 1564861) (lf 1564861)) (node (lf 8929278100447367282850) (lf 135251071254566) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3473761)) (node (node (lf 14564139145) (lf 8855355988668131672116) (lf 14564139145) (lf 14564139145)) (node (lf 117111747289221) (lf 828739301008605196) (lf 117111747289221) (lf 117111747289221)) (node (lf 139104127590605) (lf 9076843020541638803512) (lf 139104127590605) (lf 139104127590605)) (lf 1597518)) (node (node (lf 7046832137) (lf 828747553117241358) (lf 7046832137) (lf 7046832137)) (node (lf 61028197556295) (lf 9076842997451894620174) (lf 61028197556295) (lf 61028197556295)) (lf 2023543) (lf 1008922877850550356))) (node (node (node (lf 4899086345) (lf 12080300084) (lf 4899086345) (lf 4899086345)) (node (lf 134702322458773) (lf 1044936279022436408) (lf 134702322458773) (lf 134702322458773)) (node (lf 15101305045) (lf 1044925280483147812) (lf 15101305045) (lf 15101305045)) (lf 3457327)) (node (node (lf 79724123619464) (lf 1134993975838097438) (lf 79724123619464) (lf 79724123619464)) (node (lf 1548349) (lf 9002749773083725561864) (lf 1548349) (lf 1548349)) (node (lf 16443547813) (lf 891820483057057840) (lf 16443547813) (lf 16443547813)) (lf 3252619)) (node (node (lf 999886538786652302) (lf 1008906378532274230) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 126457193447558) (lf 118756651761676) (lf 126457193447558) (lf 126457193447558)) (node (lf 131957436268774) (lf 1153049061109858372) (lf 131957436268774) (lf 131957436268774)) (lf 810737553727979550)) (node (node (lf 59926672416781) (lf 1107970730551590934) (lf 59926672416781) (lf 59926672416781)) (node (lf 102762974726248130400632900) (lf 972859988789952534) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 7986683961) (lf 131951059927056)))) (node (node (node (node (lf 1597575) (lf 954842291477528592) (lf 1597575) (lf 1597575)) (node (lf 91277957880799342247591950) (lf 137999715532836) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 1777753) (lf 1062939679260966944) (lf 1777753) (lf 1777753)) (lf 141304224653533)) (node (node (lf 112709673787525) (lf 116561923440716) (lf 112709673787525) (lf 112709673787525)) (node (lf 135802102669479) (lf 1130531063107223622) (lf 135802102669479) (lf 135802102669479)) (node (lf 53332555800609) (lf 129753378816036) (lf 53332555800609) (lf 53332555800609)) (lf 3162439)) (node (node (lf 117110136283283) (lf 8855446056262632734764) (lf 117110136283283) (lf 117110136283283)) (node (lf 12819292335) (lf 8707691939896383438856) (lf 12819292335) (lf 12819292335)) (node (lf 925801) (lf 1098997064119550000) (lf 925801) (lf 925801)) (lf 3539327)) (node (node (lf 1368103) (lf 698134917183275016) (lf 1368103) (lf 1368103)) (node (lf 128106595131529) (lf 90169483231246) (lf 128106595131529) (lf 128106595131529)) (node (lf 132507124990184) (lf 130857453863016) (lf 132507124990184) (lf 132507124990184)) (lf 1008901984982138926))) (node (node (node (lf 10000343173) (lf 131951999451166) (lf 10000343173) (lf 10000343173)) (node (lf 3288719405) (lf 11141341222) (lf 3288719405) (lf 3288719405)) (node (lf 761939) (lf 13288128544) (lf 761939) (lf 761939)) (lf 3187075)) (node (node (lf 81605370723237347941498886) (lf 16912449622) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 12416639157) (lf 1044953871208480856) (lf 12416639157) (lf 12416639157)) (node (lf 1990885) (lf 11140464678) (lf 1990885) (lf 1990885)) (lf 3359063)) (node (node (lf 100615985488019) (lf 1008901980485763118) (lf 100615985488019) (lf 100615985488019)) (node (lf 1663171) (lf 9076870015751124008968) (lf 1663171) (lf 1663171)) (node (lf 68727060930605) (lf 118759604551736) (lf 68727060930605) (lf 68727060930605)) (lf 13087653934)) (node (node (lf 7046832167) (lf 698136016963354636) (lf 7046832167) (lf 7046832167)) (node (lf 130305886871749) (lf 108861181181966) (lf 130305886871749) (lf 130305886871749)) (node (lf 7852433461) (lf 9076843038133824847960) (lf 7852433461) (lf 7852433461)) (lf 1080963977066709046))) (node (node (node (lf 4765048839) (lf 112161863598126) (lf 4765048839) (lf 4765048839)) (node (lf 8929043885775664726162) (lf 2056240) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 2056403) (lf 140753461166112) (lf 2056403) (lf 2056403)) (lf 3359007)) (node (node (lf 18143082831885) (lf 8264952079822667284510) (lf 18143082831885) (lf 18143082831885)) (node (lf 2056381) (lf 78074452492296) (lf 2056381) (lf 2056381)) (node (lf 7315693605) (lf 1153052357631524902) (lf 7315693605) (lf 7315693605)) (lf 3162467)) (node (node (lf 118759605059720) (lf 8855446060660679245876) (lf 118759605059720) (lf 118759605059720)) (node (lf 8412670170696942895236) (lf 101164465455116) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 9298240007368016167084) (lf 9076897063737167347768) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 704579)) (node (node (lf 3154485291) (lf 972862741193359374) (lf 3154485291) (lf 3154485291)) (node (lf 12322920488879339945998) (lf 9076897040647423164430) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 7986667575) (lf 1135039060579942512))) (node (node (node (lf 9731907717) (lf 109963377180726) (lf 9731907717) (lf 9731907717)) (node (lf 9002839869819446395028) (lf 140754334187576) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16980353237) (lf 1107975676205858852) (lf 16980353237) (lf 16980353237)) (lf 3391797)) (node (node (lf 9731948680) (lf 9298239963929923944478) (lf 9731948680) (lf 9731948680)) (node (lf 1548469) (lf 6789149491433807593480) (lf 1548469) (lf 1548469)) (node (lf 7449927751) (lf 140750642249776) (lf 7449927751) (lf 7449927751)) (lf 3506553)) (node (node (lf 158331889238032) (lf 1008916274136858696) (lf 158331889238032) (lf 158331889238032)) (node (lf 40136939708425) (lf 134149814779916) (lf 40136939708425) (lf 40136939708425)) (node (lf 131407344877742) (lf 130855172161606) (lf 131407344877742) (lf 131407344877742)) (lf 1080971123556745246)) (node (node (lf 130303739076749) (lf 16844718112) (lf 130303739076749) (lf 130303739076749)) (node (lf 134704738771141) (lf 891795194289455126) (lf 134704738771141) (lf 134704738771141)) (lf 7047159865) (lf 7527046280379342618640))))) (node (node (node (node (node (lf 155659) (lf 783705505234534416) (lf 155659) (lf 155659)) (node (lf 1062952877763674252) (lf 2056224) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 9003002018649834406036) (lf 8560181045397803286550) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 1693417238545760312)) (node (node (lf 9597722763) (lf 123157516910646) (lf 9597722763) (lf 9597722763)) (node (lf 30239992635415) (lf 972885282054144068) (lf 30239992635415) (lf 30239992635415)) (node (lf 794719) (lf 8707691955289546227748) (lf 794719) (lf 794719)) (lf 3522871)) (node (node (lf 12013707411) (lf 810742496698466348) (lf 12013707411) (lf 12013707411)) (node (lf 16980091053) (lf 1153012773199069192) (lf 16980091053) (lf 16980091053)) (node (lf 15638257863) (lf 140750776483888) (lf 15638257863) (lf 15638257863)) (lf 3391869)) (node (node (lf 1400995) (lf 8855446071655795523656) (lf 1400995) (lf 1400995)) (node (lf 48933166948361) (lf 9002983962463372509196) (lf 48933166948361) (lf 48933166948361)) (node (lf 62129722695729) (lf 9076843028238220197958) (lf 62129722695729) (lf 62129722695729)) (lf 900827139401121836))) (node (node (node (lf 1597587) (lf 9298239956233342550032) (lf 1597587) (lf 1597587)) (node (lf 131403384971431) (lf 1062939682415673380) (lf 131403384971431) (lf 131403384971431)) (node (lf 6510288983) (lf 1107976775717404704) (lf 6510288983) (lf 6510288983)) (lf 9335178535360133824700)) (node (node (lf 7527046280383705464964) (lf 14227767374) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 9076653869361651925158) (lf 16846225512) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1585320401323098144) (lf 8560262117887677497380) (lf 1585320401323098144) (lf 1585320401323098144)) (lf 3342663)) (node (node (lf 1237015) (lf 8264961095818015064110) (lf 1237015) (lf 1237015)) (node (lf 12752224440) (lf 1153030365385375752) (lf 12752224440) (lf 12752224440)) (node (lf 131957033582820) (lf 1099005860212703280) (lf 131957033582820) (lf 131957033582820)) (lf 878301992559493136)) (node (node (lf 819750800901554310) (lf 137997836484616) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 8560262138234951729288) (lf 9529851918) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7986913395) (lf 134156257230956) (lf 7986913395) (lf 7986913395)) (lf 954870335466537012))) (node (node (node (lf 13221601413) (lf 109962706092076) (lf 13221601413) (lf 13221601413)) (node (lf 62125695688721) (lf 1062940781927301158) (lf 62125695688721) (lf 62125695688721)) (node (lf 12765570287955020955674) (lf 140750776483872) (lf 12765570287955020955674) (lf 12765570287955020955674)) (lf 3547567)) (node (node (lf 96217938927759) (lf 6715398556030482104350) (lf 96217938927759) (lf 96217938927759)) (node (lf 499755) (lf 140754334679156) (lf 499755) (lf 499755)) (node (lf 1892547) (lf 140748628820006) (lf 1892547) (lf 1892547)) (lf 3359067)) (node (node (lf 14563860629) (lf 8264961099116549947444) (lf 14563860629) (lf 14563860629)) (node (lf 97926681079912863791333380) (lf 9395503116) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 139104127639757) (lf 135252279214136) (lf 139104127639757) (lf 139104127639757)) (lf 13087719478)) (node (node (lf 3288637449) (lf 16845471756) (lf 3288637449) (lf 3288637449)) (node (lf 130306960629901) (lf 130851414065166) (lf 130306960629901) (lf 130306960629901)) (node (lf 139104664330421) (lf 9076870068527682142312) (lf 139104664330421) (lf 139104664330421)) (lf 1080973874818842696))) (node (node (node (lf 10134610055) (lf 131953073193006) (lf 10134610055) (lf 10134610055)) (node (lf 64325255864341) (lf 138005084799024) (lf 64325255864341) (lf 64325255864341)) (node (lf 1810525) (lf 7969741127546529169444) (lf 1810525) (lf 1810525)) (lf 3522847)) (node (node (lf 18143082815497) (lf 8264961087021922041886) (lf 18143082815497) (lf 18143082815497)) (node (lf 1466539) (lf 6125057697579801018376) (lf 1466539) (lf 1466539)) (node (lf 16443580645) (lf 972878680487821360) (lf 16443580645) (lf 16443580645)) (lf 3285391)) (node (node (lf 1269899) (lf 8265042165009354391606) (lf 1269899) (lf 1269899)) (node (lf 98530627489893313900199942) (lf 107761535320076) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1957999) (lf 129755526299716) (lf 1957999) (lf 1957999)) (lf 16107462768)) (node (node (lf 15772016811) (lf 16845537300) (lf 15772016811) (lf 15772016811)) (node (lf 16309182611) (lf 972858889278455828) (lf 16309182611) (lf 16309182611)) (lf 135805928259766) (lf 100065222246416)))) (node (node (node (node (lf 1138821) (lf 810727102998806544) (lf 1138821) (lf 1138821)) (node (lf 26941189316623) (lf 130852286480416) (lf 26941189316623) (lf 26941189316623)) (node (lf 65426915254343) (lf 8560262110191096102934) (lf 65426915254343) (lf 65426915254343)) (lf 2072701)) (node (node (lf 7453250302387237781643) (lf 13422411848) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 93696104730989123407855638) (lf 1130538759554515012) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6376054815) (lf 107763145932836) (lf 6376054815) (lf 6376054815)) (lf 3522875)) (node (node (lf 7748434236364146507923) (lf 8264961094718503436332) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 516151) (lf 1044909887320358920) (lf 516151) (lf 516151)) (node (lf 16040911015) (lf 15972810800) (lf 16040911015) (lf 16040911015)) (lf 3506557)) (node (node (lf 88255274414894044026257412) (lf 9298167931624653324364) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 128106595147973) (lf 7969669057857863204878) (lf 128106595147973) (lf 128106595147973)) (node (lf 1657386792662138928) (lf 127557845188696) (lf 1657386792662138928) (lf 1657386792662138928)) (lf 94568939438124))) (node (node (node (lf 4630585349) (lf 100066161770526) (lf 4630585349) (lf 4630585349)) (node (lf 131404458745999) (lf 140748495478820) (lf 131404458745999) (lf 131404458745999)) (node (lf 6510288969) (lf 129749620228128) (lf 6510288969) (lf 6510288969)) (lf 210014103650366)) (node (node (lf 1171471) (lf 16912449614) (lf 1171471) (lf 1171471)) (node (lf 9076653868811560468630) (lf 16846274670) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 140752589668572) (lf 1153049058962374692) (lf 140752589668572) (lf 140752589668572)) (lf 3359055)) (node (node (lf 10256777044238822162438) (lf 954858784151945262) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 17181409464) (lf 130851011411976) (lf 17181409464) (lf 17181409464)) (node (lf 131957033566408) (lf 1108016358136594480) (lf 131957033566408) (lf 131957033566408)) (lf 10940039198)) (node (node (lf 8486322024707295297670) (lf 891797947497889800) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15772262603) (lf 101164599672846) (lf 15772262603) (lf 15772262603)) (node (lf 16577880243) (lf 135255903092846) (lf 16577880243) (lf 16577880243)) (lf 1080962877555081268))) (node (node (node (lf 7231862348606289805445) (lf 11543429164) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 7583703057) (lf 1107976778201088038) (lf 7583703057) (lf 7583703057)) (node (lf 2056413) (lf 15972810784) (lf 2056413) (lf 2056413)) (lf 3244303)) (node (node (lf 711647915559436422) (lf 8855220868584682405918) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 516123) (lf 6124949611188743929864) (lf 516123) (lf 516123)) (node (lf 1925283) (lf 118758396592166) (lf 1925283) (lf 1925283)) (lf 3375457)) (node (node (lf 12416360585) (lf 7822338320538517733428) (lf 12416360585) (lf 12416360585)) (node (lf 112713432342661) (lf 90169349013516) (lf 112713432342661) (lf 112713432342661)) (node (lf 139104396091597) (lf 9076770962947600744504) (lf 139104396091597) (lf 139104396091597)) (lf 13690830915)) (node (node (lf 7046733833) (lf 85221680873486) (lf 7046733833) (lf 7046733833)) (node (lf 1062970472097464460) (lf 9002983963562884136974) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1135041812513849524) (lf 9076897093423981297774) (lf 1135041812513849524) (lf 1135041812513849524)) (lf 131954482479182))) (node (node (node (lf 13355901063) (lf 112162266251316) (lf 13355901063) (lf 13355901063)) (node (lf 101716973625493) (lf 12349300792) (lf 101716973625493) (lf 101716973625493)) (node (lf 6241820749) (lf 1153012775078117412) (lf 6241820749) (lf 6241820749)) (lf 3457321)) (node (node (lf 10035244966473436872716) (lf 86867190595614) (lf 10035244966473436872716) (lf 10035244966473436872716)) (node (lf 2056363) (lf 7969732104954111623176) (lf 2056363) (lf 2056363)) (node (lf 15906676933) (lf 1098979471933243440) (lf 15906676933) (lf 15906676933)) (lf 3457393)) (node (node (lf 86441664369572614550798350) (lf 8265060179407863906358) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 109964519030918) (lf 7969885229540465754124) (lf 109964519030918) (lf 109964519030918)) (node (lf 7449731119) (lf 17181474884) (lf 7449731119) (lf 7449731119)) (lf 16912449603)) (node (node (lf 59926403964965) (lf 891797948437413910) (lf 59926403964965) (lf 59926403964965)) (node (lf 48933972254741) (lf 134150351650836) (lf 48933972254741) (lf 48933972254741)) (lf 7986913337) (lf 116557896908816)))) (node (node (node (node (lf 1138823) (lf 8265060158517142978576) (lf 1138823) (lf 1138823)) (node (lf 61026049777679) (lf 747687708499165220) (lf 61026049777679) (lf 61026049777679)) (node (lf 103367511432038939215151174) (lf 90163174998048) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 1711436585126035516)) (node (node (lf 112709673787531) (lf 131954818023496) (lf 112709673787531) (lf 112709673787531)) (node (lf 101717107957911) (lf 16845946950) (lf 101717107957911) (lf 101717107957911)) (node (lf 15101321375) (lf 8560181053094384680996) (lf 15101321375) (lf 15101321375)) (lf 3195205)) (node (node (lf 10182981059645083369476) (lf 1135001672419491884) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1564855) (lf 140746615554056) (lf 1564855) (lf 1564855)) (node (lf 9076870068535266164902) (lf 1044953867785797680) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3441023)) (node (node (lf 1026915284114751620) (lf 9298167936022699835476) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 128106595147913) (lf 1107963581577822222) (lf 128106595147913) (lf 128106595147913)) (node (lf 141303419363561) (lf 135254426697816) (lf 141303419363561) (lf 141303419363561)) (lf 1135014320024813612))) (node (node (node (lf 4630683653) (lf 116558836432926) (lf 4630683653) (lf 4630683653)) (node (lf 1071961176664260750) (lf 828753601303609382) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 15101272265) (lf 1062950674377408544) (lf 15101272265) (lf 15101272265)) (lf 17249050849)) (node (node (lf 43432789794827) (lf 138552693194836) (lf 43432789794827) (lf 43432789794827)) (node (lf 466999) (lf 16846340214) (lf 466999) (lf 466999)) (node (lf 106994141370981130044981282) (lf 1153055656032239652) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3375445)) (node (node (lf 10671546503) (lf 1135002771931119662) (lf 10671546503) (lf 10671546503)) (node (lf 680003) (lf 8560262102494514708488) (lf 680003) (lf 680003)) (node (lf 1941613) (lf 107764488110136) (lf 1941613) (lf 1941613)) (lf 11543273516)) (node (node (lf 7046750245) (lf 1044920334828765192) (lf 7046750245) (lf 7046750245)) (node (lf 59928551661581) (lf 9002839848374808018958) (lf 59928551661581) (lf 59928551661581)) (node (lf 8389566579) (lf 8707908156658962727000) (lf 8389566579) (lf 8389566579)) (lf 100066497577014))) (node (node (node (lf 4764803079) (lf 98967723868206) (lf 4764803079) (lf 4764803079)) (node (lf 12148170899) (lf 101165472088112) (lf 12148170899) (lf 12148170899)) (node (lf 2056415) (lf 140751984590880) (lf 2056415) (lf 2056415)) (lf 3277077)) (node (node (lf 783713206178758790) (lf 7527082316872943042590) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1548467) (lf 6124958618387998687240) (lf 1548467) (lf 1548467)) (node (lf 1876069) (lf 8560262118987189125158) (lf 1876069) (lf 1876069)) (lf 3490145)) (node (node (lf 101165137297544) (lf 9298077846437966217268) (lf 101165137297544) (lf 101165137297544)) (node (lf 8412670172896167502018) (lf 9395634188) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 139104127590573) (lf 9003074058645175894072) (lf 139104127590573) (lf 139104127590573)) (lf 14228414548)) (node (node (lf 7046897673) (lf 891797947900542990) (lf 7046897673) (lf 7046897673)) (node (lf 61028197523471) (lf 9003083042754686468110) (lf 61028197523471) (lf 61028197523471)) (lf 7986896983) (lf 1135023667417153620))) (node (node (node (lf 9740205138888510980100) (lf 123157382692916) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 6936804533563976614036) (lf 1071957876786708536) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 15101305037) (lf 1062939679261065252) (lf 15101305037) (lf 15101305037)) (lf 3211569)) (node (node (lf 79724123619464) (lf 954849988193189918) (lf 79724123619464) (lf 79724123619464)) (node (lf 4094074925) (lf 9076536749378697986056) (lf 4094074925) (lf 4094074925)) (node (lf 15369543845) (lf 13153894448) (lf 15369543845) (lf 15369543845)) (lf 3375481)) (node (node (lf 999903581552459926) (lf 1080963973643943990) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1646665) (lf 127552744914956) (lf 1646665) (lf 1646665)) (node (lf 1080995317913796782) (lf 118760544075846) (lf 1080995317913796782) (lf 1080995317913796782)) (lf 819744752982736926)) (node (node (lf 59926403915789) (lf 90170355646496) (lf 59926403915789) (lf 59926403915789)) (node (lf 102762974726248130400632852) (lf 1098960780235374614) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 7852597337) (lf 138548129792016)))) (node (node (node (node (lf 1204363) (lf 1080943082922950672) (lf 1204363) (lf 1204363)) (node (lf 91277957943850287122169870) (lf 828752501791981604) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 53332287348821) (lf 1098968476816801824) (lf 53332287348821) (lf 53332287348821)) (lf 9445872513900345131228)) (node (node (lf 112711552868493) (lf 13690912844) (lf 112711552868493) (lf 112711552868493)) (node (lf 135802102669463) (lf 1071965573368102982) (lf 135802102669463) (lf 135802102669463)) (node (lf 1585320401457348696) (lf 130852890460196) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3211591)) (node (node (lf 12147925125) (lf 9298167914032467279916) (lf 12147925125) (lf 12147925125)) (node (lf 12819292319) (lf 107761266884616) (lf 12819292319) (lf 12819292319)) (node (lf 7584161865) (lf 1108004263508508720) (lf 7584161865) (lf 7584161865)) (lf 116561319460899)) (node (node (lf 3691372583) (lf 85221278220296) (lf 3691372583) (lf 3691372583)) (node (lf 128107668906121) (lf 747675606690611214) (lf 128107668906121) (lf 128107668906121)) (node (lf 140753663541484) (lf 134155988795496) (lf 140753663541484) (lf 140753663541484)) (lf 1080971124630487086))) (node (node (node (lf 11074084997) (lf 138549069316126) (lf 11074084997) (lf 11074084997)) (node (lf 26941189365777) (lf 16845684774) (lf 26941189365777) (lf 26941189365777)) (node (lf 761931) (lf 972886377069330464) (lf 761931) (lf 761931)) (lf 3195139)) (node (node (lf 87420906365067) (lf 131956428636256) (lf 87420906365067) (lf 87420906365067)) (node (lf 1515703) (lf 140751985139800) (lf 1515703) (lf 1515703)) (node (lf 1876163) (lf 1044926379994775590) (lf 1876163) (lf 1876163)) (lf 3408215)) (node (node (lf 100615985488007) (lf 1080959575597432878) (lf 100615985488007) (lf 100615985488007)) (node (lf 1728707) (lf 9076897037348888281096) (lf 1728707) (lf 1728707)) (node (lf 62129722466349) (lf 127555697705016) (lf 62129722466349) (lf 62129722466349)) (lf 12080021539)) (node (node (lf 3825524745) (lf 85221546655756) (lf 3825524745) (lf 3825524745)) (node (lf 112713566560397) (lf 7969885230639977381902) (lf 112713566560397) (lf 112713566560397)) (node (lf 68727329169461) (lf 8781713147352444665944) (lf 68727329169461) (lf 68727329169461)) (lf 1135007172595253302))) (node (node (node (lf 9597689991) (lf 11677581358) (lf 9597689991) (lf 9597689991)) (node (lf 1482805) (lf 127553751547952) (lf 1482805) (lf 1482805)) (node (lf 1728667) (lf 140753863868448) (lf 1728667) (lf 1728667)) (lf 3408159)) (node (node (lf 26939175854093) (lf 9297969747952281223198) (lf 26939175854093) (lf 26939175854093)) (node (lf 1564851) (lf 7969633025762309292040) (lf 1564851) (lf 1564851)) (node (lf 7852564549) (lf 9076897053841562697766) (lf 7852564549) (lf 7852564549)) (lf 3195235)) (node (node (lf 118759605043336) (lf 9298167918430513791028) (lf 118759605043336) (lf 118759605043336)) (node (lf 8412670172895966150788) (lf 7969822179145682452492) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 8855504637150434525356) (lf 108864805060676) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 1597526)) (node (node (lf 11745468587) (lf 1071941932995690510) (lf 11745468587) (lf 11745468587)) (node (lf 12322920488879339913230) (lf 1153056754067488782) (lf 12322920488879339913230) (lf 12322920488879339913230)) (lf 7986667575) (lf 86871082516496))) (node (node (node (lf 13490004101) (lf 112162400469046) (lf 13490004101) (lf 13490004101)) (node (lf 9002857884217955877012) (lf 891820488761327684) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16980353229) (lf 140748494602276) (lf 16980353229) (lf 16980353229)) (lf 3424565)) (node (node (lf 9731932296) (lf 783720898934194220) (lf 9731932296) (lf 9731932296)) (node (lf 1548461) (lf 91268592222216) (lf 1548461) (lf 1548461)) (node (lf 7986798663) (lf 13288128560) (lf 7986798663) (lf 7986798663)) (lf 3539321)) (node (node (lf 303139) (lf 1080973869248528456) (lf 303139) (lf 303139)) (node (lf 57730333745223) (lf 135249326424076) (lf 57730333745223) (lf 57730333745223)) (node (lf 1974385) (lf 134153707094086) (lf 1974385) (lf 1974385)) (lf 1134996726899245086)) (node (node (lf 130304812884109) (lf 107762541953056) (lf 130304812884109) (lf 130304812884109)) (node (lf 119311307415701) (lf 972859988790083606) (lf 119311307415701) (lf 119311307415701)) (lf 1693418338862825560) (lf 8264916043329066860560))))) (node (node (node (node (node (lf 286739) (lf 8855220860888101011472) (lf 286739) (lf 286739)) (node (lf 8707709974640019669132) (lf 118757658394656) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 9002984002601856041108) (lf 118757322850326) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 2072827)) (node (node (lf 11476770955) (lf 131953610063926) (lf 11476770955) (lf 11476770955)) (node (lf 65424633159703) (lf 1044942876092203076) (lf 65424633159703) (lf 65424633159703)) (node (lf 6510338079) (lf 9002839860469435924516) (lf 6510338079) (lf 6510338079)) (lf 3359035)) (node (node (lf 12013723795) (lf 8855247897879028072492) (lf 12013723795) (lf 12013723795)) (node (lf 1564735) (lf 828737101985349640) (lf 1564735) (lf 1564735)) (node (lf 15638257831) (lf 14496235568) (lf 15638257831) (lf 15638257831)) (lf 3416479)) (node (node (lf 1466531) (lf 9298167929425630068808) (lf 1466531) (lf 1466531)) (node (lf 57729259970569) (lf 9003056020057410568204) (lf 57729259970569) (lf 57729259970569)) (node (lf 1657386792662171752) (lf 1153049061244076102) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 918841537910636588))) (node (node (node (lf 7158066364012550996100) (lf 94568603549726) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 131403384971407) (lf 1130534359360454692) (lf 131403384971407) (lf 131403384971407)) (node (lf 5973401673) (lf 101158828245024) (lf 5973401673) (lf 5973401673)) (lf 210014640652382)) (node (node (lf 918828891648401546) (lf 704590) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 9076653869361651925142) (lf 15838961772) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 141302345490649) (lf 1153040262869221412) (lf 141302345490649) (lf 141302345490649)) (lf 3490121)) (node (node (lf 47832447049751) (lf 900815588220796974) (lf 47832447049751) (lf 47832447049751)) (node (lf 140750240579768) (lf 118756383326216) (lf 140750240579768) (lf 140750240579768)) (node (lf 1080992019110461640) (lf 1108013059601662000) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 954870333050617872)) (node (node (lf 1035927981531652258) (lf 828747552714588168) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1044953874296258696) (lf 972855590743572494) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 16577896691) (lf 135255768875116) (lf 16577896691) (lf 16577896691)) (lf 98966985949236))) (node (node (node (lf 11074183301) (lf 112161729380396) (lf 11074183301) (lf 11074183301)) (node (lf 3288702993) (lf 1130533259983028262) (lf 3288702993) (lf 3288702993)) (node (lf 1827037) (lf 14496235552) (lf 1827037) (lf 1827037)) (lf 3178761)) (node (node (lf 96217938911371) (lf 783713201815928862) (lf 96217938911371) (lf 96217938911371)) (node (lf 499739) (lf 140754334695542) (lf 499739) (lf 499739)) (node (lf 1892515) (lf 8560118003799113007142) (lf 1892515) (lf 1892515)) (lf 3391835)) (node (node (lf 12416376969) (lf 7822320306140008218676) (lf 12416376969) (lf 12416376969)) (node (lf 97926681115941660810297348) (lf 1062926485121400844) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 139104127639725) (lf 8560262128882793775160) (lf 139104127639725) (lf 139104127639725)) (lf 13422362691)) (node (node (lf 7046832165) (lf 1062934733606715404) (lf 7046832165) (lf 7046832165)) (node (lf 1062970472097464516) (lf 135249460641806) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 134705544077493) (lf 1153052362060709992) (lf 134705544077493) (lf 134705544077493)) (lf 112163272900684))) (node (node (node (lf 11208351879) (lf 138550143057966) (lf 11208351879) (lf 11208351879)) (node (lf 64324987297813) (lf 17181138992) (lf 64324987297813) (lf 64324987297813)) (node (lf 6510321749) (lf 8560036937906308562980) (lf 6510321749) (lf 6510321749)) (lf 3178785)) (node (node (lf 26939175837705) (lf 8855256897381701435422) (lf 26939175837705) (lf 26939175837705)) (node (lf 1466523) (lf 738665108900970504) (lf 1466523) (lf 1466523)) (node (lf 15638241477) (lf 1044936275599491120) (lf 15638241477) (lf 15638241477)) (lf 3309935)) (node (node (lf 1302559) (lf 8855337975369133785142) (lf 1302559) (lf 1302559)) (node (lf 98531217785703672605851654) (lf 7969876222341210996748) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7584211023) (lf 130855037943876) (lf 7584211023) (lf 7584211023)) (lf 16107044931)) (node (node (lf 8633859947400709554314) (lf 140747891441684) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1089987672217763986) (lf 1107966880112836628) (lf 1089987672217763986) (lf 1089987672217763986)) (lf 16577773750) (lf 109960827043856)))) (node (node (node (node (lf 1204357) (lf 7822230214356251344912) (lf 1204357) (lf 1204357)) (node (lf 61026184060967) (lf 134150821412896) (lf 61026184060967) (lf 61026184060967)) (node (lf 48934106488855) (lf 9076843001849941131286) (lf 48934106488855) (lf 48934106488855)) (lf 1711436585663037532)) (node (node (lf 1155085) (lf 116561655005256) (lf 1155085) (lf 1155085)) (node (lf 93696104703966975552176150) (lf 140750642962500) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 778319) (lf 8560172045895129923620) (lf 778319) (lf 778319)) (lf 3350935)) (node (node (lf 1220629) (lf 8265060173910305767468) (lf 1220629) (lf 1220629)) (node (lf 4228243487) (lf 1062924286098276360) (lf 4228243487) (lf 4228243487)) (node (lf 16577781959) (lf 16375513136) (lf 16577781959) (lf 16577781959)) (lf 3359103)) (node (node (lf 99517413499013) (lf 123151745466446) (lf 99517413499013) (lf 99517413499013)) (node (lf 110514274869385) (lf 9076473702282449567758) (lf 110514274869385) (lf 110514274869385)) (node (lf 1657386792527921200) (lf 129756868477016) (lf 1657386792527921200) (lf 1657386792527921200)) (lf 1008900885470511148))) (node (node (node (lf 1409392645) (lf 109961766567966) (lf 1409392645) (lf 1409392645)) (node (lf 855780147877691534) (lf 140754334023716) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 123709622493385) (lf 130849266073632) (lf 123709622493385) (lf 123709622493385)) (lf 1720439936224313406)) (node (node (lf 25840603766799) (lf 14227783764) (lf 25840603766799) (lf 25840603766799)) (node (lf 1515577) (lf 16375832692) (lf 1515577) (lf 1515577)) (node (lf 140752589668568) (lf 1153051257985663012) (lf 140752589668568) (lf 140752589668568)) (lf 3408207)) (node (node (lf 10256777044239291965446) (lf 95663283617838) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 565315) (lf 134149546344456) (lf 565315) (lf 565315)) (node (lf 7449976939) (lf 140753461166128) (lf 7449976939) (lf 7449976939)) (lf 10603749406)) (node (node (lf 3288653861) (lf 1130512367248523272) (lf 3288653861) (lf 3288653861)) (node (lf 13758980235) (lf 7969822180245194080270) (lf 13758980235) (lf 13758980235)) (node (lf 16309182643) (lf 135256305746036) (lf 16309182643) (lf 16309182643)) (lf 1135006073083625524))) (node (node (node (lf 1105927) (lf 123156845821996) (lf 1105927) (lf 1105927)) (node (lf 11216124826914795126800) (lf 1130538757541249062) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1810587) (lf 16509747232) (lf 1810587) (lf 1810587)) (lf 3457297)) (node (node (lf 783705509597364358) (lf 9297942726354516951070) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 417835) (lf 76974940848136) (lf 417835) (lf 417835)) (node (lf 1990851) (lf 127554489745446) (lf 1990851) (lf 1990851)) (lf 3408225)) (node (node (lf 14563844233) (lf 918833285802065972) (lf 14563844233) (lf 14563844233)) (node (lf 125908377215173) (lf 1153011673955860492) (lf 125908377215173) (lf 125908377215173)) (node (lf 139104396091565) (lf 8707908139066776682552) (lf 139104396091565) (lf 139104396091565)) (lf 13691805772)) (node (node (lf 3825606665) (lf 747682759824424974) (lf 3825606665) (lf 3825606665)) (node (lf 8707854107422429315212) (lf 9076770939857856561166) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1103514964915290292) (lf 1153056760509939822) (lf 1103514964915290292) (lf 1103514964915290292)) (lf 138551552344142))) (node (node (node (lf 13356032135) (lf 12080234548) (lf 13356032135) (lf 13356032135)) (node (lf 134702591025317) (lf 16845832248) (lf 134702591025317) (lf 134702591025317)) (node (lf 8389369941) (lf 828752495148138532) (lf 8389369941) (lf 8389369941)) (lf 3391789)) (node (node (lf 10035244966473436856328) (lf 1008893184392675358) (lf 10035244966473436856328) (lf 10035244966473436856328)) (node (lf 2056347) (lf 8560027915313891016712) (lf 2056347) (lf 2056347)) (node (lf 15906676901) (lf 1107986671322202160) (lf 15906676901) (lf 15906676901)) (lf 3482023)) (node (node (lf 86441664369572064459407374) (lf 100061330128950) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1035937878814244998) (lf 8560181039900245147660) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 110620845065368920025317422) (lf 9076770969544670511172) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 16913031292)) (node (node (lf 26941055082509) (lf 972862741730230294) (lf 26941055082509) (lf 26941055082509)) (node (lf 64327403610133) (lf 135249863294996) (lf 64327403610133) (lf 64327403610133)) (lf 7986815065) (lf 9664380944)))) (node (node (node (node (lf 1204359) (lf 8855355968876922372112) (lf 1204359) (lf 1204359)) (node (lf 91276186993368266130636814) (lf 1130494776941264932) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 103367511432038939215151126) (lf 828752495148040224) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 141304224719085)) (node (node (lf 112711552835723) (lf 138551887888456) (lf 112711552835723) (lf 112711552835723)) (node (lf 105015777091751) (lf 972886381565771846) (lf 105015777091751) (lf 105015777091751)) (node (lf 15034212510) (lf 118758262374436) (lf 15034212510) (lf 15034212510)) (lf 3260741)) (node (node (lf 12147925139) (lf 1008900880974135340) (lf 12147925139) (lf 12147925139)) (node (lf 1564847) (lf 101164197019656) (lf 1564847) (lf 1564847)) (node (lf 1908841) (lf 1062968266563715120) (lf 1908841) (lf 1908841)) (lf 3473791)) (node (node (lf 1026919682161262724) (lf 9298239993616737894484) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 128107668906181) (lf 6125057700878335901710) (lf 128107668906181) (lf 128107668906181)) (node (lf 141303419347177) (lf 17181638744) (lf 141303419347177) (lf 141303419347177)) (lf 810743601377476654))) (node (node (node (lf 4630814725) (lf 10603905054) (lf 4630814725) (lf 4630814725)) (node (lf 1071961176664227982) (lf 882796796832153638) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 123159866671304) (lf 1098979471933243424) (lf 123159866671304) (lf 123159866671304)) (lf 17248952545)) (node (node (lf 43433863667727) (lf 15033172054) (lf 43433863667727) (lf 43433863667727)) (node (lf 466997) (lf 2097307) (lf 466997) (lf 466997)) (node (lf 1892581) (lf 828753594659766310) (lf 1892581) (lf 1892581)) (lf 3391829)) (node (node (lf 12282224791) (lf 8265096203806836424750) (lf 12282224791) (lf 12282224791)) (node (lf 1614019) (lf 9003056017858387312648) (lf 1614019) (lf 1614019)) (node (lf 68726792478765) (lf 8781532985775163473976) (lf 68726792478765) (lf 68726792478765)) (lf 13087637548)) (node (node (lf 3825606695) (lf 1130531058946473992) (lf 3825606695) (lf 3825606695)) (node (lf 12249124504285601153092) (lf 9076626824669780443150) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 8389566549) (lf 8781695132953935151192) (lf 8389566549) (lf 8389566549)) (lf 107214598225974))) (node (node (node (lf 4764852231) (lf 100067235512366) (lf 4764852231) (lf 4764852231)) (node (lf 12282388627) (lf 108862053597232) (lf 12282388627) (lf 12282388627)) (node (lf 1826971) (lf 1099008059235991584) (lf 1826971) (lf 1826971)) (lf 3162391)) (node (node (lf 1187857) (lf 7822230222052832739358) (lf 1187857) (lf 1187857)) (node (lf 1548459) (lf 639585917098639368) (lf 1548459) (lf 1548459)) (node (lf 7852630117) (lf 1153049059096592422) (lf 7852630117) (lf 7852630117)) (lf 3514795)) (node (node (lf 118757323341960) (lf 1008905279020580916) (lf 118757323341960) (lf 118757323341960)) (node (lf 7822338331541218279556) (lf 972854491231944716) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 139104127393965) (lf 9003083065844430651448) (lf 139104127393965) (lf 139104127393965)) (lf 14227767363)) (node (node (lf 10920940896786848186376) (lf 10403037198) (lf 10920940896786848186376) (lf 10920940896786848186376)) (node (lf 12322920488879339946054) (lf 9076870019049658892302) (lf 12322920488879339946054) (lf 12322920488879339946054)) (lf 974935) (lf 131948912230467))) (node (node (node (lf 9731907719) (lf 131953475846196) (lf 9731907719) (lf 9731907719)) (node (lf 9002857885867424759972) (lf 1130537659237564472) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16980386013) (lf 1071946878650023972) (lf 16980386013) (lf 16980386013)) (lf 3309873)) (node (node (lf 79724123619464) (lf 9298113863140357341214) (lf 79724123619464) (lf 79724123619464)) (node (lf 8389107765) (lf 1153011673687425032) (lf 8389107765) (lf 8389107765)) (node (lf 7047274567) (lf 972885277557686320) (lf 7047274567) (lf 7047274567)) (lf 3424633)) (node (node (lf 999903581552459918) (lf 8855446061760190873654) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 48933166964805) (lf 129751768203276) (lf 48933166964805) (lf 48933166964805)) (node (lf 131957436268718) (lf 127556637229126) (lf 131957436268718) (lf 131957436268718)) (lf 878301993499017246)) (node (node (lf 90673421238059478307651620) (lf 91269867290656) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 119311307530437) (lf 1107967979624333334) (lf 119311307530437) (lf 119311307530437)) (lf 7852597305) (lf 6715326490739862650896)))) (node (node (node (node (lf 1335435) (lf 1134986279256702992) (lf 1335435) (lf 1335435)) (node (lf 91277957943850287122137102) (lf 11007123492) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 48934106603593) (lf 140748494503968) (lf 48934106603593) (lf 48934106603593)) (lf 9445872513900345131196)) (node (node (lf 112711552835717) (lf 123158993305676) (lf 112711552835717) (lf 112711552835717)) (node (lf 135801968418983) (lf 1107994370387132486) (lf 135801968418983) (lf 135801968418983)) (node (lf 12986944728738600517664) (lf 134151425392676) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3227975)) (node (node (lf 14295408773) (lf 8264952088618760306734) (lf 14295408773) (lf 14295408773)) (node (lf 12819226783) (lf 1153029265873731592) (lf 12819226783) (lf 12819226783)) (node (lf 860233) (lf 140751984590896) (lf 860233) (lf 860233)) (lf 10939924496)) (node (node (lf 88859811120685952352403462) (lf 738675560167014408) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1044953874296258756) (lf 91268994875406) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 140753663541480) (lf 135255500439656) (lf 140753663541480) (lf 140753663541480)) (lf 1135002774548742190))) (node (node (node (lf 13221568645) (lf 95669054717996) (lf 13221568645) (lf 13221568645)) (node (lf 62125695688749) (lf 972868789379727398) (lf 62125695688749) (lf 62125695688749)) (node (lf 761883) (lf 1044943972181000224) (lf 761883) (lf 761883)) (lf 3416479)) (node (node (lf 96216999387275) (lf 138553498501216) (lf 96216999387275) (lf 96216999387275)) (node (lf 1515701) (lf 140754334449752) (lf 1515701) (lf 1515701)) (node (lf 1876131) (lf 1071947978161651750) (lf 1876131) (lf 1876131)) (lf 3424599)) (node (node (lf 819742003734659206) (lf 8855446057362144362542) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1613893) (lf 78074720927756) (lf 1613893) (lf 1613893)) (node (lf 68726792233005) (lf 129754720993336) (lf 68726792233005) (lf 68726792233005)) (lf 12080930868)) (node (node (lf 7046897703) (lf 738675560435449868) (lf 7046897703) (lf 7046897703)) (node (lf 130306960629957) (lf 9076689875064563744782) (lf 130306960629957) (lf 130306960629957)) (node (lf 112434676543674628493180980) (lf 9003074076237361938520) (lf 112434676543674628493180980) (lf 112434676543674628493180980)) (lf 918844288233209928))) (node (node (node (lf 10134560903) (lf 116559910174766) (lf 10134560903) (lf 10134560903)) (node (lf 64324987412517) (lf 138004279394352) (lf 64324987412517) (lf 64324987412517)) (node (lf 2056395) (lf 747687701318516772) (lf 2056395) (lf 2056395)) (lf 3440927)) (node (node (lf 18143082831881) (lf 7527091324072197799966) (lf 18143082831881) (lf 18143082831881)) (node (lf 1564843) (lf 9076437670186895654920) (lf 1564843) (lf 1564843)) (node (lf 7852564517) (lf 1153056755678101542) (lf 7852564517) (lf 7852564517)) (lf 3178861)) (node (node (lf 253979) (lf 9298239976024551850036) (lf 253979) (lf 253979)) (node (lf 1630279) (lf 8560117989505461846028) (lf 1630279) (lf 1630279)) (node (lf 9298240007368015970476) (lf 1153030369411907652) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 15033172035)) (node (node (lf 11611234443) (lf 1130534357884059662) (lf 11611234443) (lf 11611234443)) (node (lf 5839167571) (lf 140747420729364) (lf 5839167571) (lf 5839167571)) (lf 16577872102) (lf 94567664025616))) (node (node (node (lf 13490069641) (lf 12214452278) (lf 13490069641) (lf 13490069641)) (node (lf 9002857885867424645268) (lf 1130512371275055172) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1826911) (lf 101166076067876) (lf 1826911) (lf 1826911)) (lf 3359031)) (node (node (lf 1204243) (lf 8264925065921484406828) (lf 1204243) (lf 1204243)) (node (lf 2072765) (lf 7969741112153366380552) (lf 2072765) (lf 2072765)) (node (lf 6912794663) (lf 972886377069330480) (lf 6912794663) (lf 6912794663)) (lf 3187075)) (node (node (lf 319523) (lf 1135017065582280776) (lf 319523) (lf 319523)) (node (lf 48933166964745) (lf 17181016076) (lf 48933166964745) (lf 48933166964745)) (node (lf 62129856946281) (lf 135253218738246) (lf 62129856946281) (lf 62129856946281)) (lf 783720904101576748)) (node (node (lf 846771849111306380) (lf 108862053597216) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 134705007206549) (lf 1107967979624464406) (lf 134705007206549) (lf 134705007206549)) (lf 1693418338862825528) (lf 8855211853688846254096))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 9297942718657935556624) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1062952877763625100) (lf 127553751547936) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 9003002017000365523092) (lf 127553416003606) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 2056435)) (node (node (lf 11476787339) (lf 138550679928886) (lf 11476787339) (lf 11476787339)) (node (lf 93694038668630720082395158) (lf 1130531062973005892) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 6376054863) (lf 9076626836764408348708) (lf 6376054863) (lf 6376054863)) (lf 3391803)) (node (node (lf 14161207443) (lf 9297969755648862617644) (lf 14161207443) (lf 14161207443)) (node (lf 4228309039) (lf 9127198728) (lf 4228309039) (lf 4228309039)) (node (lf 16577847527) (lf 15570108464) (lf 16577847527) (lf 16577847527)) (lf 3441021)) (node (node (lf 1351717) (lf 1008918473160114252) (lf 1351717) (lf 1351717)) (node (lf 57730333745161) (lf 7305586271203111387150) (lf 57730333745161) (lf 57730333745161)) (node (lf 13577312605488510992432) (lf 9076897071433748742214) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 94568939372588))) (node (node (node (lf 1089541) (lf 95668115193886) (lf 1089541) (lf 1089541)) (node (lf 131404458746023) (lf 1130537657895387172) (lf 131404458746023) (lf 131404458746023)) (node (lf 53332287332425) (lf 393248) (lf 53332287332425) (lf 53332287332425)) (lf 210014640652350)) (node (node (lf 918828891447050372) (lf 15033172046) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 9076626847213796245654) (lf 16846258284) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 141302345474265) (lf 8707908128071660404772) (lf 141302345474265) (lf 141302345474265)) (lf 3391821)) (node (node (lf 10256632915856606773254) (lf 8265042160611307880494) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 17181425852) (lf 127552476479496) (lf 17181425852) (lf 17181425852)) (node (lf 128108541542600) (lf 140753058463792) (lf 128108541542600) (lf 128108541542600)) (lf 1080943082922860560)) (node (node (lf 1035923583015338118) (lf 882790748243132424) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1044953874296242312) (lf 1071934784022118414) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 16443662515) (lf 17181802604) (lf 16443662515) (lf 16443662515)) (lf 107214464008244))) (node (node (node (lf 13221666949) (lf 11543363628) (lf 13221666949) (lf 13221666949)) (node (lf 7583703085) (lf 1071947981182058534) (lf 7583703085) (lf 7583703085)) (node (lf 1810643) (lf 15570108448) (lf 1810643) (lf 1810643)) (lf 3211529)) (node (node (lf 96217938911367) (lf 7822203200455068467230) (lf 96217938911367) (lf 96217938911367)) (node (lf 516147) (lf 5239505895649074839560) (lf 516147) (lf 516147)) (node (lf 1990891) (lf 9002839861568947552294) (lf 1990891) (lf 1990891)) (lf 3490139)) (node (node (lf 14563860617) (lf 8265042163909842763828) (lf 14563860617) (lf 14563860617)) (node (lf 97926681115943859833552900) (lf 140746883858444) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 132507057823949) (lf 8707836081472738623544) (lf 132507057823949) (lf 132507057823949)) (lf 13423370312)) (node (node (lf 3825508361) (lf 140746883817484) (lf 3825508361) (lf 3825508361)) (node (lf 990904631520952460) (lf 8560262105793049591822) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1135041812513980628) (lf 9076897090125446414440) (lf 1135041812513980628) (lf 1135041812513980628)) (lf 1080976073842098252))) (node (node (node (lf 13355835527) (lf 100067638165556) (lf 13355835527) (lf 13355835527)) (node (lf 93089501971846011145191444) (lf 1130511270958104632) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 6510321741) (lf 9002758795676143108132) (lf 6510321741) (lf 6510321741)) (lf 3195173)) (node (node (lf 26940249612301) (lf 9297978755151535980574) (lf 26940249612301) (lf 26940249612301)) (node (lf 2056371) (lf 6789140484234552836104) (lf 2056371) (lf 2056371)) (node (lf 15638241445) (lf 1062950674377408560) (lf 15638241445) (lf 15638241445)) (lf 3375473)) (node (node (lf 18144022421519) (lf 9298059833138968330294) (lf 18144022421519) (lf 18144022421519)) (node (lf 98531217821732469624815622) (lf 8560172032700990390284) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7584210991) (lf 134153572876356) (lf 7584210991) (lf 7584210991)) (lf 16107724912)) (node (node (lf 1417261) (lf 140754333892628) (lf 1417261) (lf 1417261)) (node (lf 1744981) (lf 140747420860436) (lf 1744981) (lf 1744981)) (lf 7986913385) (lf 112159850332176)))) (node (node (node (node (lf 1335429) (lf 9297969740255699828752) (lf 1335429) (lf 1335429)) (node (lf 61026184060943) (lf 138005084799008) (lf 61026184060943) (lf 61026184060943)) (node (lf 65426915254295) (lf 9076897045045469675542) (lf 65426915254295) (lf 65426915254295)) (lf 1711436585663037500)) (node (node (lf 42334217707533) (lf 13422477384) (lf 42334217707533) (lf 42334217707533)) (node (lf 93696104730989123407757334) (lf 140754334285892) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 6375989279) (lf 1153029267752779812) (lf 6375989279) (lf 6375989279)) (lf 3547567)) (node (node (lf 46732801122323) (lf 94563771990060) (lf 46732801122323) (lf 46732801122323)) (node (lf 516143) (lf 1071931485487235080) (lf 516143) (lf 516143)) (node (lf 16577781927) (lf 16509747248) (lf 16577781927) (lf 16577781927)) (lf 3383707)) (node (node (lf 810742502000967812) (lf 131948912230478) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 128107668906183) (lf 78068547059726) (lf 128107668906183) (lf 128107668906183)) (node (lf 132507192107241) (lf 130856380121176) (lf 132507192107241) (lf 132507192107241)) (lf 1080971124496269356))) (node (node (node (lf 4630618117) (lf 112160789856286) (lf 4630618117) (lf 4630618117)) (node (lf 1071961176664260774) (lf 91269867372582) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 15101272277) (lf 17180262432) (lf 15101272277) (lf 15101272277)) (lf 141304224686305)) (node (node (lf 43432789811215) (lf 123159530176596) (lf 43432789811215) (lf 43432789811215)) (node (lf 3825655861) (lf 16846323828) (lf 3825655861) (lf 3825655861)) (node (lf 140752589652184) (lf 9076870031144286797860) (lf 140752589652184) (lf 140752589652184)) (lf 3457359)) (node (node (lf 10671546515) (lf 1008901980485697582) (lf 10671546515) (lf 10671546515)) (node (lf 581699) (lf 135249057988616) (lf 581699) (lf 581699)) (node (lf 16040960235) (lf 1108019656671526960) (lf 16040960235) (lf 16040960235)) (lf 13087522846)) (node (node (lf 3825524773) (lf 10402988040) (lf 3825524773) (lf 3825524773)) (node (lf 1053954476615417994) (lf 8560117990604973473806) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 9224480056519836713138) (lf 17181868148) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 1135014320561684532))) (node (node (node (lf 1543577607) (lf 131952938975276) (lf 1543577607) (lf 1543577607)) (node (lf 3691421747) (lf 140748629696550) (lf 3691421747) (lf 3691421747)) (node (lf 1827027) (lf 2097184) (lf 1827027) (lf 1827027)) (lf 3522833)) (node (node (lf 783713206245908618) (lf 6715425577628246376478) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 11584834534455200006170) (lf 9002641686692668473352) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 1990819) (lf 130853024677926) (lf 1990819) (lf 1990819)) (lf 3440993)) (node (node (lf 14564139157) (lf 8265060178308352278580) (lf 14564139157) (lf 14564139157)) (node (lf 117111478853765) (lf 91268860657676) (lf 117111478853765) (lf 117111478853765)) (node (lf 132507057627309) (lf 9003056044246666379320) (lf 132507057627309) (lf 132507057627309)) (lf 639043)) (node (node (lf 7046897713) (lf 85221681004558) (lf 7046897713) (lf 7046897713)) (node (lf 1062970472097415308) (lf 9003056021156922195982) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 1135041811574325428) (lf 1153056760912593012) (lf 1135041811574325428) (lf 1135041811574325428)) (lf 116561319477332))) (node (node (node (lf 7305658333200028598407) (lf 116560312827956) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 134702591025301) (lf 1130522266074546232) (lf 134702591025301) (lf 134702591025301)) (node (lf 8389369933) (lf 11006246948) (lf 8389369933) (lf 8389369933)) (lf 3457325)) (node (node (lf 79724190736521) (lf 1080950779504345118) (lf 79724190736521) (lf 79724190736521)) (node (lf 9224227824150015983770) (lf 8707601867903835865096) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 16443547845) (lf 140749836845104) (lf 16443547845) (lf 16443547845)) (lf 3277173)) (node (node (lf 855771350710796430) (lf 1008906378532208694) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1035937878814244998) (lf 9076689873965052117004) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 132507192058031) (lf 9076843027138708570180) (lf 132507192058031) (lf 132507192058031)) (lf 878297595452440606)) (node (node (lf 59926672416805) (lf 1071941933532561430) (lf 59926672416805) (lf 59926672416805)) (node (lf 64327135043605) (lf 891795194289324054) (lf 64327135043605) (lf 64327135043605)) (lf 7986815033) (lf 123154966773776)))) (node (node (node (node (lf 1335431) (lf 9298077826646756917264) (lf 1335431) (lf 1335431)) (node (lf 91277957943850287122169894) (lf 90170355744804) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 103367511432038389123694614) (lf 11006148640) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 141304224719069)) (node (node (lf 95117487743109) (lf 13690847308) (lf 95117487743109) (lf 95117487743109)) (node (lf 101717107859607) (lf 1044943975603830854) (lf 101717107859607) (lf 101717107859607)) (node (lf 1843297) (lf 127554355527716) (lf 1843297) (lf 1843297)) (lf 3293509)) (node (node (lf 14295408787) (lf 1080958476085805100) (lf 14295408787) (lf 14295408787)) (node (lf 1564831) (lf 8560117987306438590472) (lf 1564831) (lf 1564831)) (node (lf 7584161865) (lf 1071975465952673840) (lf 7584161865) (lf 7584161865)) (lf 3506559)) (node (node (lf 8412526040113556504708) (lf 9298240000213807661152) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 119310502109321) (lf 738668407435853838) (lf 119310502109321) (lf 119310502109321)) (node (lf 1153054011731837160) (lf 129757942218856) (lf 1153054011731837160) (lf 1153054011731837160)) (lf 819750800632234030))) (node (node (node (lf 9463472261) (lf 123155906297886) (lf 9463472261) (lf 9463472261)) (node (lf 8781505959233624260750) (lf 891803996086911014) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 778333) (lf 13153894432) (lf 778333) (lf 778333)) (lf 141304157569248)) (node (node (lf 81604190059559036492267526) (lf 16107044950) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 12416639157) (lf 2097403) (lf 12416639157) (lf 12416639157)) (node (lf 1925349) (lf 882796790993518630) (lf 1925349) (lf 1925349)) (lf 3424597)) (node (node (lf 12282159239) (lf 8855392014166615818286) (lf 12282159239) (lf 12282159239)) (node (lf 1630403) (lf 1153049057083326472) (lf 1630403) (lf 1630403)) (node (lf 68727060930637) (lf 108863999754296) (lf 68727060930637) (lf 68727060930637)) (lf 11678277678)) (node (node (lf 3288653833) (lf 140747891343368) (lf 3288653833) (lf 3288653833)) (node (lf 12249124504285601153036) (lf 107761669537806) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 8389566517) (lf 9003056061838852423768) (lf 8389566517) (lf 8389566517)) (lf 1008906383028650038))) (node (node (node (lf 4764917767) (lf 109962840309806) (lf 4764917767) (lf 4764917767)) (node (lf 16308920467) (lf 1269808) (lf 16308920467) (lf 16308920467)) (node (lf 1728715) (lf 1108016358136594464) (lf 1728715) (lf 1728715)) (lf 3277079)) (node (node (lf 9346855575561) (lf 810734800117071902) (lf 9346855575561) (lf 9346855575561)) (node (lf 1548443) (lf 7305550239107557474312) (lf 1548443) (lf 1548443)) (node (lf 7315693637) (lf 9076870032243798425638) (lf 7315693637) (lf 7315693637)) (lf 3539297)) (node (node (lf 118759605059732) (lf 8265096207105371308084) (lf 118759605059732) (lf 118759605059732)) (node (lf 8412634141899923931268) (lf 1107962482066325516) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9298240007368016167116) (lf 9076870042139403075640) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 14228676692)) (node (node (lf 1400875) (lf 16845488142) (lf 1400875) (lf 1400875)) (node (lf 12322848423038629232654) (lf 1153052356020912142) (lf 12322848423038629232654) (lf 12322848423038629232654)) (lf 974903) (lf 138551552344150))) (node (node (node (lf 13490004103) (lf 138550545711156) (lf 13490004103) (lf 13490004103)) (node (lf 9002857885867424759956) (lf 1107986671322202139) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14832804045) (lf 1098968476816900132) (lf 14832804045) (lf 14832804045)) (lf 3375413)) (node (node (lf 9731948684) (lf 8855446048566051340318) (lf 9731948684) (lf 9731948684)) (node (lf 8389107757) (lf 747672308155727880) (lf 8389107757) (lf 8389107757)) (node (lf 7986864231) (lf 1044942872669356080) (lf 7986864231) (lf 7986864231)) (lf 3449251)) (node (node (lf 53328528793617) (lf 8265060189303468556360) (lf 53328528793617) (lf 53328528793617)) (node (lf 57729259987013) (lf 130851279847436) (lf 57729259987013) (lf 57729259987013)) (node (lf 131957436235950) (lf 129755660517446) (lf 131957436235950) (lf 131957436235950)) (lf 1008895937332641822)) (node (node (lf 130303739125901) (lf 10402267168) (lf 130303739125901) (lf 130303739125901)) (node (lf 134704470319301) (lf 90170020102166) (lf 134704470319301) (lf 134704470319301)) (lf 7852466233) (lf 9297870661063897497616)))) (node (node (node (node (lf 1597579) (lf 9298113855443775946768) (lf 1597579) (lf 1597579)) (node (lf 91277957943849737030778894) (lf 1044925283906158628) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 5973401685) (lf 91262686642208) (lf 5973401685) (lf 5973401685)) (lf 9445872513900345000124)) (node (node (lf 774698310208405636) (lf 131955086458956) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 135801968320663) (lf 16846094424) (lf 135801968320663) (lf 135801968320663)) (node (lf 1585320401457348640) (lf 135250937036836) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 3260743)) (node (node (lf 14295670933) (lf 819750794927980590) (lf 14295670933) (lf 14295670933)) (node (lf 17248542905) (lf 108860778528776) (lf 17248542905) (lf 17248542905)) (node (lf 132506789404873) (lf 1062977062656868400) (lf 132506789404873) (lf 132506789404873)) (lf 13087408144)) (node (node (lf 100617059360903) (lf 747682759421771784) (lf 100617059360903) (lf 100617059360903)) (node (lf 972888033719779464) (lf 1153012773601722382) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 140753663525096) (lf 17181769832) (lf 140753663525096) (lf 140753663525096)) (lf 819754099167117364))) (node (node (node (lf 10000375941) (lf 98967589650476) (lf 10000375941) (lf 10000375941)) (node (lf 3288719377) (lf 1044926383417786406) (lf 3288719377) (lf 3288719377)) (node (lf 778267) (lf 1098987168514752544) (lf 778267) (lf 778267)) (lf 3449251)) (node (node (lf 87420906365063) (lf 138554572243056) (lf 87420906365063) (lf 87420906365063)) (node (lf 516157) (lf 1108016360619688046) (lf 516157) (lf 516157)) (node (lf 1925351) (lf 1098969576328527910) (lf 1925351) (lf 1925351)) (lf 3473751)) (node (node (lf 10134659209) (lf 7527091336166825705524) (lf 10134659209) (lf 10134659209)) (node (lf 46734412161093) (lf 82472767504396) (lf 46734412161093) (lf 46734412161093)) (node (lf 110016382146554406048989228) (lf 130854232637496) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 13087703092)) (node (node (lf 7046750217) (lf 85221546786828) (lf 7046750217) (lf 7046750217)) (node (lf 121509793800333) (lf 118756785979406) (lf 121509793800333) (lf 121509793800333)) (node (lf 139104664576213) (lf 9076870059731589120088) (lf 139104664576213) (lf 139104664576213)) (lf 954873085252239432))) (node (node (node (lf 11208302727) (lf 11677646894) (lf 11208302727) (lf 11208302727)) (node (lf 31339638464533) (lf 130849266073627) (lf 31339638464533) (lf 31339638464533)) (node (lf 1663131) (lf 6789149506826970382372) (lf 1663131) (lf 1663131)) (lf 3473695)) (node (node (lf 26939175854089) (lf 7822239229252087496734) (lf 26939175854089) (lf 26939175854089)) (node (lf 1564827) (lf 8559955857719852957704) (lf 1564827) (lf 1564827)) (node (lf 6778560549) (lf 882806686598234160) (lf 6778560549) (lf 6778560549)) (lf 3309933)) (node (node (lf 1302683) (lf 900819986267308086) (lf 1302683) (lf 1302683)) (node (lf 47834058006599) (lf 9002839847275296391180) (lf 47834058006599) (lf 47834058006599)) (node (lf 9298226494919463764140) (lf 118760409858116) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 15033983072)) (node (node (lf 15772000427) (lf 1107970730014720014) (lf 15772000427) (lf 15772000427)) (node (lf 16309199059) (lf 90169885884436) (lf 16309199059) (lf 16309199059)) (lf 135805928259766) (lf 95667175669776))) (node (node (node (lf 900799099506311300) (lf 116560447045686) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1499191) (lf 13154607172) (lf 1499191) (lf 1499191)) (node (lf 6510338135) (lf 7969822192339821985828) (lf 6510338135) (lf 6510338135)) (lf 3424567)) (node (node (lf 1543675923) (lf 8855220876281263800364) (lf 1543675923) (lf 1543675923)) (node (lf 12685058221) (lf 8560036922513145774088) (lf 12685058221) (lf 12685058221)) (node (lf 16040927463) (lf 1044943972181000240) (lf 16040927463) (lf 16040927463)) (lf 3219847)) (node (node (lf 1351843) (lf 9298113886230101524552) (lf 1351843) (lf 1351843)) (node (lf 57729259986953) (lf 8560262104693537964044) (lf 57729259986953) (lf 57729259986953)) (node (lf 62129856946225) (lf 17181491270) (lf 62129856946225) (lf 62129856946225)) (lf 810742501865848876)) (node (node (lf 1062952877763674276) (lf 138001997414432) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 9003002018649834406084) (lf 140747555078166) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 1693418338862694456) (lf 9297933711458680799248))))))
set_option maxRecDepth 524288 in
private def p24253 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x6042828e6d03522fdc13f8299193e0dbc20880018d321a7c37e86e30c8a195c039800102553be60e68c6e9de313847784ef78be2327a77ac29903513bce2c78e549dc70cd47714ef19dde148a76aced50aad3bbe2ca8ca09ddb083463745e5865a00ac1a28ed307d6179464e826f17bd3bae0f182ee8bcb00ac1a28ed307ce327427185e48c2f140c1b843fd87fa185c2e34ee98a060cdc1c7836c9dcf059c60b4ee58b4a1772771c0471dc53b7e25985931dbd00a614f85e0804f009c015802917be322c1fd833509ca3b8e1ca83589dc3326c2c98ca09dbf14b464d4edd82a2052c64a8bdf081a03fc7644edb88a20f1276cc4c70ae53b5e60b80e918dd3b5626385c69da70cb426d83e906893b467498b989d9f01b43314ecd86de2f740954ecb89de0fe47484577866a15da764c32f06ce04a45eecbdd0d3d0dbe27d841106cd0aa6286806106dd0a9e15382db05513af601b80ef1d793b1e27185269d8b1bc43254e37866e0da25eec6e30cad09f6033836c84f309f41698278979f01b471b45cf98b630741328bdc8b9705fc020818e8ac311c421684a88abb173c25c85ca896f158425b855c8cdf1bb43374baf89e6065a5c2c083013d2e0e2d285c896bf0c641504b5d970a2eba5adcb8316b62d7c5ae4bc7896e15ca5d7cbad175e17cc5d94b85970a17e42fa8bca970b2f1c2fb8bce97072e145c185f516fd2e162fc85f717092d7e2f98b5e9d873b0c6cd8d8b0bee34ea761cec31b2217d469c4ec38bf217cc6a04ead9d5a2cf40738ba29d83020c0664ebf8106032275ec083014517962d285cc8bc3178426085e49d773424685857d1a0d3ae62aa86369d6f0c5472544af866a11c4239835a895b12bc22284ac8e3318d42ba468b8e320b3c347868a9d6b0a2c759c7130cff1bdc33f4eb1862a15ca757c49309513ab607080d916a53aae04180a09d53058c0504e938106032a739ce931a0d39c67388e729d4f060c0ee80249d4b179c5564ea389fe15c2750c3150645356600b84d086cb0cbc1b24d4b9ab217d42f98d4a9ab335642fc8dc09d3f0cbc02c83668ddf1b8c3774e9d84a20bba6a2c5eb0bd2351240fc1810a1613421f2c10707c92036285805f034d1c36386880f0b6a2032386c5b70b72207a359c70d0e1e1aca74dc0150036032a74ccaaf1d2f179c5594e9583b608b235bc6f70d6d3a4e68685e71a1d3a4619a8397007a0d622d4c4d10c0e16a4230470389fe148a31ec7030c7a1b3424e46f58e0e17fc31fc63f0de93a3e234860c9d1b0cb41a14e8b8dfa1a62744c0e301d22d4a743c2f50c1d28465088a050bda281a742c1db010e03225c8cb4301b62e42054c5c30c3d0296052800b015137d618d8df49d0711dc1a483c69d03057418680b502d539fe2e085bf09a139f62ea86249cf70bdc29e861282e7057c0b9465d882a1af432e462188f61882195c17f007613c4136819486530cac16883289cf3011c1aa4e4780d6391a73bc49f0c5639d66ed86ca9ce7344c67285f11a4939c67388ce30bde346a738c5f90bda33b2737c4e506a539b60c08297035139ae28281a89cd3138c29145e38a1a169414d85e29ccf11dc1e54e659cca34e469d85ed1a8539967328d8b0be23672732c5f90bde364a5e8ce6517a22f342fc8bb49ccb39945e385ef175939962f885ed175d398e19a817f009200924eec1db03f9276e4ee89db08c13986279804906ad397e36486968ccf1bfc3334e5d8b4a178a72dc10305dd022e0b1808a9cb3023c4274e57866e0daa729c33706d939462848511045d198e19b8e528c87198c24f86430dad196672886589be3158c119465f8c82197a357cdf10d5d395629785709ca714441b641ab830206aa728c70f0d95393e08b811d0049393626385c89c97076c1194e4988ee1002723c50d06e30cdc1b84e459c6a127a721c3370a220dc2720c2fd064d1aae38786aa8ca71a5437186529c7f16942e34e3d88e60f1a71dc5951a0d38e630286209c6f14440d446b98e1e1ae2320c6410d5d19b6382866c9c6b378c3664e338d721c3c38046c18daa1b0235ec63f0d791a0636086d50d0138c623d83cc9c5f0bec7034e2d82be058c0654e2b8b6e0bd43084e298a3206246384e278a5e1562712ce110b11388e0ed822e9c431404290452b896a177a294c529096a14aa70fc5191c29387626084c70ae1386e25a84b70ae138662468de89c2f141c2ef46e98e0614e431e86e90b1938562b28e0d1c27162c708c70d0e1e1b9a375c6410dd5383e6ed87009c1b12342b286249c170bec1914dd5857a3752704c183030a0bba703c1db0405381630283030aaa188a701c5190b1505d606381748cf31c1433c4e0186720cec2304dff87ba10526fec06b06d937ee12881db05fe0bba6fcc24f051537de08f815a9beb057c09a81729bbf138c290457789de0d622bac575097e15da068c0af1bbd033e067801301a137ce2b385d70c4d1b662b2848d0bae189231cc6390db212ca6f8c6ed0e2937be315821b1bdb1c54338c6ed0ce137ae248862a9bd315943154de7820200926f2c15f02e9378e38287029bc31c3c32c4ddf891e05742b283110c5605ac6eec7170cc31b543304ddb8e1e1c326ecc2d30545375e21d83d89bab0be41914dd385fe07fa6e8cb7516a615fc5bb44a38902127a1d5c3ab0789128625184370941) (q (ReplayFast.packedGroup 6 0x9a14dc05f02510a460a6811284df17bc64f850f04dd06a60d480ff85220bba013c00119222f7c1f680270bda327c2f0800106f613d4197827f05362fdc20680ff17ba0d9a013c113004e0fb2259c5070bb912c60dc8c6e881317e464a43fd890639da1f6cc7d0002073c63743bf83020a6428781a48253060409443698e0a1ad20cec32f033904b60968c9486cb01b472143639db217721a2c32d068909be14f826e8227044c637426f800217d4137426384c60002137ce5d193904b6096800084c717b464f419d881a0d9a096c5f918f904ae03383708253143c77a411395d2074400040ff81fe04aa039c06b1dd1014e19b8dfc805715b425986e10dfe1b6a001c477080500060008c970006140c19b837306d1009e0a88c94800732440008c97000600ac64a837d06ea009c5748c8b18c23bc40be805909fa13fc28081450296326c64f8bf717be102c07f82850256195c37186691dda0672015c151005501360f884d7076614fa015cc6f192e2ba40158505036e3182015cae9192e00041b9837904de322a003c4e5000d000e00183fc804f000464b837d06ea2ba477e8c8a8007325c2828c7d00020dcc0018c970a0a00041b98f02800f0fec77140058e1e1a141674003993e3b1c33a4001800a00040308ae900da3bea000c005192200ac000805f18c2016c02e804d17322fdc27e8ee71db9000664b8005000231840298ae8800300ac026801700d201945cc8bf70a0a2ba464880070d320efc5fb8ae91732001c64a8505182e03e4000827f034a0824770800280032fdc5cc8c1702ce28740008c9f053206943fa831d02dd001e013814f182e2f7c06e80ff00e6001c2088c9f05321782015c02b00be0ff2059c26307de044a016c4f907a60d92003c6450dfa1954324868d0d46191c37f863b065e0d9c0948363096202cc003402b98fa3be45744005992e00ac574836d192e00ac5748005025a03540a2815107da01fc1cc802c87db00ac5748c97000a04b40a28151007a00b60168c8a825b13ec1cd812d18fa325434b8ef6825b31f427d839b1dee305c63e8bf7192232542828181034e08241f680d5025a10221f6c27f05020fb227dc0d5182e01fc01b84099696039c637400580562ba464b800506db0cdc281839306d910160c08bce87db31841b7c1811cd50d0e20284470811044617d81fc800b325c0158ae906863244002839b0732322c0a2802d992a00ac5748c9117ee044427e840d065e015c1b3869b0dfe19440a58bdf01fe00cc0164111992232545fb840d00ae325c0158ae9065e31840c085050352052c13f829917be327c07f8ecc816f138c2c98702805b0fac088400380aa0cbc206816706ce3b2434e80030de2192c05b40058fca00140a28bf6800b001463084fd00b20dbc5a5832f02a2052c03c8c9517be103407f802d06ce1a6c37f865102220f9c1f683eb193a322c2718359866a0d621b7c0ef182e2e640b38edc800b14a419781810a0a39b40d485271d8e2fdc13f829909a6138464e8057193e32642d184fb08220dbc34d869f0dfe1b8c36d86570256001476f8ca0868731f41a184d30d420e6c1cc8c951916135c3728c98817302e4762869c8dcb17c46508c9f0b2a1b22350c5270a0a0ff21a1cc7d06862fdc77f86a11ded1b2628085228d430e6c64a86978302141437281a88ceb17ac64e434386860ff66308ed118f90d0e64880570d422d2c63e832f0302141477e81a9034e322c13f8343073632542068eef17be01f464a83190a0a322c5a582b50bee17c464e8c9f1942138c2d283fd0a46165464c83cf0766375440443439dfa322c01785050302069c104832f0a52149c2bd84e119320ecc1a186970d9219d463781f104991a8663e86a11def3184768c1b518dd1a8663e81810a0a06a4783839b192a1a845fb86e5853e3bda350cc911e0e0e6c64a85050302069c10481a904fe31f403e812d881a015c19785f7193a328427185230af616542c98c99193613e429683670d421a7c36486e30dca195c2b6812d07a605947684f078a0a06040d381a9063200dc63e8a1d00fe149c07784e3182e2e6464e8f0717ee0a7c2f58c9e9e0f048c0b3816f1baa0ad44684eff828e3bfc64a8c9f0bee14047638c9c9e0b0b541164f038a4e12e42ee4f0186260a8416983229dff051c2f88c949dc313e47704efd8a0a3bc61cc826e9ddf00cc1f580ff068a04ac3488ed78dfa1952015ced700550eee19a8043077514fe296853e8d33148c349c52909ca0e7a2f2c4c3098a0092149c29305dd0efe06e8c1687770f041ab4051877e0eec230402b992e00ac77d84d3030214140d485230a4e09fc0288c9f1df231f47368bf70bca322c26b8eef193117961ca838b192a000464840518a0a3bfa015c02b192d000627d8000805700ac77885051df5013e0c081a880573bec34c8efd0056327c7698c8b192a140c64c818103523bdc13f8c7d1cda2fdc207804e80573b4c645802b192a3c046308051037631f42f286930dfe191c0394f018a063bfe0c08eff03513b4e281838b04df1394293404f809e0cb401580730c8e191437f86fd0d2619547698343068a04ac64e83b307ce0fac07e8b4b17be00fc13781209dff0a6477c8c7c9dfb3ba434ccc911df231f434c8efb98c2014e0db8c6e8003014c197840d00020d9a34cc053065e) (ReplayFast.packedGroup 6 0x18a42b285d712bd3c8e319863505020aec15e8893055a1c4c31f889510f221a42eb85b71e390a2e389867f0622175c127828b024a2602790c07501a50a0631a8893096212441888281124a18aa140cf190ace0a0278cc4b110ad0a06319828111291c6628c8241056633921ecc3a907b1183634c83ca85030a0438a86710e22378c18882fb0c1a0c8c16d82dd0626080c43c85331e4203dc16180ab0336087a306c7150ce21c446f1831105f63c643f280ad0486086c0eb832304060b6c2998f2085031c446f184b105f60c8c16d83130c1a222404d87170cc21c54338849106221f9443c80ad048605b410e82810e3233a2790c6130c1e11b42d885b71e413c661618f190fc9183623785371c5618342d885b51e4322344348f1f823e09da143c4910622159c120819b0c561c4c38a867f0ce20a1c0b3821c9e3b14642fe4f1b80ca009278cc243015a086a78bc5671c4924962b385651249131e25c84c6928b16d42db89449e2b153471c4f138e163c46335849a9e1f175c7688e6e9d1f39bc2da87111bc63a3a786c54f1e17026c1014f09912a3c1e2368e2a9e0702d44454979816a25e2712ce250c55197e32f83d89dff124c6fa4ec98bb6093c7644efb85fa3b12730c31d1cc13be621184a09def0c443148ddd02d53bd62868e368d5f1abc1ea4ef3891a3bbe1d48ee29ddb15ac3154ee98e223b9e6f18e2a9dbb3b744544ee38c561abc1ec4ee188da16d43084edf8bae373276ec56b10c53b6670786109da317fc766c63f0e25195e32b87168c8b191438b4ec98d1618b2762c315064d3a0618a82329cf339e433b4e7d8bb618a273ccddb1cdd39de2468e6f861639b62eb86289cd7113c1ff4e6181861a1a72ec0c30465390e29e88be8d831b0438b4e058cae1c2a6fec4f1032137ee1c8846083bf07f40ef85569bcf011c34744c7898e155a6a2c045031d3286188816d0c52327e09185d1054932762738190993706440c784b50012069a64cc06b1cad325e18982bb06493256273803b032532460318de68207040c12c43e380ca0f8a645c08301f50fb603383ec98fb139c29146b187de1ac20cec065033931be0208192975f13cc5d7468185161a0420a4b99808a2e62630c0090329305e2d3825897ef00fc0904bdf80860d525eec4f300920d6a5e7c3131ba92ebe02483589733139c135c26b03292d2e12882a495d3140c13e4a1d89ca0e54293438f8a060e3c293491f8a0a149a475c4f10329203617f8e06844700ec02f82229013139c0c947f588e21004387c44f0951088e28284e7009e069c0ca822303251c1627981948dff0bec19186fd85ba080a341c4f3032516ae01d818e86db01841b643cf807a0e6403f43c9879211241e743e38452142c0d5419d84521a0a05cc3e30b56042a02bc0570339015615d8322805b0154016820f01711bde28781a683c7078c26846f182160092376c167082223aa372c4bf0aad1b8e18b83268dc3386c38146db89fe3bca36ac4e10a451b4e275835a8d8f0c5419246c58a120dc2361c47108011ad623983c48d63136c1a246a9807a1a9e27282628d4b114425546a38a02149a350c31702dd1a7e20384348d3b24b4092891e8d0b1a146408c5f037231b234dc473078e1a6622884a88d2f1384290468f89d6098a346c6890a5112ce70e84b28d1318d4194468789263792342c68518e206d46324685837a073c62e46838a16069a1b1c50706c501362bf804c8cfb179c6a240a98c0a02a233dc4891cf905ae0ae816a831705ec0c54341865a0d021a3c32d068d05b60ae816c82d305740b44175863a05d233ac68f0d05193e347864e8c8b1b54322466b8daa1b4a334c6d50d61195e36a86a88cab1b5435246518dda19aa326c6ed0c99192e37b867a8c771c1431d46238e0a188a324c7050d4d110e38784428c8f1c3c33e44438d86110a322c6c7088518ee3628442859f1a2416746238d0e0b3a310c4c70ab1187e2848e36805b0154016427d866e09f230ec17f175d0f9619d83e48c37181431045e3891e3a022d7c3351cf112c618a8e0a88130cd4737410b82c2042a1d7c6070b5d07960c181e4834f06040d341a5830206921c8c339075d065e0bf8196832b05fc0ca419182fe06420c9c17f0325068e0c081a286ab0cd41aa435b866a0d6a1b5c6050c3d0d5e302861c86a7181430d4259830a09620c7c17f031d05c60af817082df057c0b7426f8c0a188a131c33506ad04b619a8352822714340294059866a3982013c47b1c0900060008c91004e0164630812d022605141378c7c840f04bc0124001822604b402e8337000232541c8836a800304b400085f90bda17cc63e8c9f0bc63272096c1130962017c5fb812d00ae32442888e530002098c63e811317ee04b402b8c9107221022096c2630259080610082d5040d0a46086815684c70a440898263192a12c402f8bf700ae18ec64842918226098c1488c948c7714441c88e5284c7044c258829b04c512c663084b1000115b603083708a7f0e441ddc0611cad04b61dd812c89f7006c04f43bb82260a46013800107760a4227ac06107db142472943bb8722018433142a9866e0aa21b3c52f0aad09be1378000844f13ac1dd4223863237ea0d4c05f030220342858223044e06a2013c1130002009c64a85f90bda31f464f829b052312c463040278522))) (q (ReplayFast.packedGroup 6 0x121473d4a238a0a069a4e2ca231eda2712511c1ed03e2288a7becf7d041e082c5234f7d88be1154226845b139a08344ed49bd937a295a521c1ad000126f652182d705d2080c0b081631efa07bc0f889bd032605fc25d80249efb0b5c17482031ef93dde7bb89c09efb05840b187310e6a00927bdcf7b035a070c4cf4f7b942606dc4ce4f719ee207140dc8a129ee3287c0d68a3e948705840b189c5148600940bf8a2303da0b5c17482030e61290e16b82e904063dc45218f7b035a288a7bdc4bb03253dc60b081630302009425d8f71138a3de40c98a229ef307b439a4f719ee2113422f8335079a07bc3c289c1066a3dde1d98a7e9ee312ec7b881f10e693dc60c989bc9edb07bc4de40a988f20c040544f6b84da06427b4c4eb09d20ffa7b2c33506720f127aec467076d3d262418f4f1cea127236bc1d901621b5a793c4c1096a173230bc3a70c2e0e7a781c31b026a05ba36bc23b061e15ac6f7413b863604ec0b7464f8c9e1b5a73dc16b1b8b196424e497d9ac22c9c1bc8d74846b0c447b44231846a0b74118494588ce3c4c73d4709811a03ca340c167082919be2a583c48c97122c7a442c18baa3d5a145c5b705ee14e430787070e12192c3378f64850320b4140828b05821a0417e82f9112618d44be82bb128a12b24c2cceb1bfa31b2340c681057a25f6140882d051637141604681850220b414582c1112618d402a8689095a0ab4340496388ea3dc2340c8690d0221e233bc315045d0b064be867705f22254448848505821c046ed83111e4d19de4be884300aa26141948327055a0af418283150cee258c4938947092225fa33bc67710d1261602a8985056621e24c2c055130a0c5418f887900aa175c42b8239033633b465a8e798a1e06924c2c05506463754156886905e619dc4c289630b6e124412781891cf209a233bc8791e060bcc184824f0cee062413446779eba19da7aac4691c553c0e2db889492fb210c44982fd00aa057431883291d8a0c9c15e830510d2215c43c82f3092225f271cc3e301f13716344889292fb07643454979807201fa4bbc2fd0c66325a4b3c2fd1c71257e17e8633064d252624883110bb63daa145c82d05020a2c421492985f20af4192492580ca068a145c97905163b144928ec50af615d42bd85290a323712145c97912ee257c31987150dd60a2c29c858d8a32091c2c6428b851624a411e897c851701544b38f731d422524156828a92bf3c0c15d84911bd239bc4af4f2f8226198c1514f0392f23a844928b5e9bd73d543834b5f862237aa4bec491062207642b3862b0e2a19c410d80b512f925e64bc82f916be21a24bcc3210af63c0a4bbc57b12ee210c4bc83211e0714a428c82471a4d25e617e857b0c6e0ca24bbc8431eda14cc29c853b12f20ab415d8879061225dc2428889112a146423d826f0b623cb24bbc30912ee261423d851904de16c479749799d423c0c493830d047a076424885670c561c54338897904353c0e2428ea110ae0c3411e81d90ace18ac38a86711e06086a7b6cf6d057621e418488910a32091c2c686e71ebb376c7ae4f6d9d42215c1868f6d11213dd627681929edb12147b64f73862a37527b8c6331c713dbe23786129c53091c714468b8bae093c34586289edb08f478b4f6b824a18b47b4cddd02d937c60558df09ecf13b40c84f65848e06240fa82cd04d12d7e2bd82470a320ad45af4f6388ca10a424d4f61832213c4276826e9ebf0af41944f5d890639b27adcddb1c313d662378e7a876f0ea41db4f5787ba107c20a4f558d6e0fca5afc52919c9067e0cf8b5e9ea715042684f5180f203ea792c4891e490a06140882c80ab0c4c02a4f4f890639ba7a6c5d70bfd1ace1ee841f0baa0fcc35986289e97122c6ed8f4986223c9278ac3031e290a4609182909e8f11cc2544f41812e3d027a2cddb1bd3123c1888de89e87159c3154f418122009279fc45107951a0612786809e7b13ac1ac4f3b892239ba340c309083210bc447888d091604942ec83dd0d013ce604d80fa876b0ea41da4f379c22161279ac19905113c5623a8f149e67142c0d24f3180ca08ca797c4911e5b175c3148ecd0bf93cae1f0810a9e5306c465d4f158c5e3c52793c88f1e4b17543144f238e0238aa78cc1fd09da06524c0c7070c211c6628c824b0b190a0617d8981050212c4191831310f2215c2bd85290e31260615d8879057a0aec156898105013ace17d8ec4930315ec2948491062221a412785190bae25fc31488570e26076c18a867f051206641178e1d1c2e3672140c49106220bec1408c97064e0ca418a82ad057a260443c42879d660a22140cf2305020a1c15d82bd10f23c6444a4f238c62224a143c895050e0bec191831310f23c662488e6f0e22378c44882c188d238ac434428785f60c8c1898879112a0bec19182db09220c4473785d70e221c4c6f1867f0c7e0a1c78c889108d2223408f82770b62184416082b31b9f066c14442878b6a224421482b30bfd0a06248831105f60a0464b8287112621e43448327055a0af418a898190d2215c4bfc24f0bae066c144867f0e2639ba4a2c42f029217842ae897f128a373c4b0c5d50bae25824bfc967129226044bf85d7024a16e4607428785f60a0464b832910f20ab415e8ec510d2215c127828685031244188863505020aec4498f230c56) (q (ReplayFast.packedGroup 6 0xad414549a79392269a509c4911ded27d624889f493df0c2c4f74a1189e23daa358c0330d61282e2738194940b0c5c34349fd9a96179c2f785ed1a9105d60af81748d070124341496385fa258a354c3990d511876024861c93f7119c24f49f5862218a24f8c301023e170c13b49ef891239f232ec65d02d127b63188e4093d7124c31a84aa93d312744f0ce750c51277e20d8dfe93b704d418d82a093b3379414049d3845e08cc0418f1a877b153c10143b988162e2a163c5550c350a3e1dc83bd08c10a3614782c70519274656981ad15a1273e5cb8b9b03622b521d7c16102c60eba4e6c4e91da927261bf838514f52716031813c9377018c06949b793f628141ba89fc9367026c2ab49af95220ddc53f49a58a9e02824d0c20d0e6d0efe00c8d58875f05fc020802485cb002471642859c8a184a07ace350c2501be552806d80da278403740d981b2296c0e58a1681b307440e18a1e80df0a144d7406d8db60a144d7806f00da29840e68a7280db0a141df8697135e01bc01683af00da0b9403280f507a60362172ca55039a29a207ac9d1039a273a06cc3bf0d2e00b414289af00de0ebc03280d901ea1fa2037c06f050a26bc36d81291f1901be0378285077e1a5c4d7802d00d201ac03186db14ae26841728a55036e28da4d0c9cf036e2732172c02d00c60b7c03482e9045a03641e982e51efa397a172c0f1100501be1df8697005a0a1417482df02be0b94281850509fe01bc1178a32875f0ebc4dd8a2e875f06dc0dd8a5285cb0efc34b802d00122024270819500320a144d782df05ca0ebc15289a10a46165452749a185d20b7c03281a50db608ca1d7c17f09c20b9422d826d075e3d4c291469780821a5a1dfc2850dda14141df899f136d0efe14286ed077e1414515899f89c23e221dfc50509c2070c4e2412985d20b7c1df8f3102511bb67bd8a2f142e06c44d046a38dda1a8c4cf46ed934a1bb44d9499d813e00247494999933a26644d9499f94e2072c50d46a383a61a8a4cec99d147e06c450f499d837e072c5094999933e06cc4ce48c5952e0de454246ed8392074c4ce46a39366071c50f469789da07e40c9428585be0a14331c2d706450a160af81510dda0a140c08129155a1a8c34b866301020a04508469780f6179434b46a38a0a1a5e15d804e850b0a141b686ed050a0cdc51c8f6c850b1bb414282ab9c5a03bc01642858dda2314142807d00f6179427081631d5200b2142c4e1028a054417482df05ca057c35182ab139201e42f28f770d2e163c1168999050a27d451b8a3d1d4a28d24e4cf8300fd23163768151139205840b188c5073927264e581510dda05840b1815f05020204462ce631ed91bb60a2815102be01dc02d805f00c21bb44e5828102a2051403b805b00be018437680090296113422d80811eda3cf419584028ddb0ba416f82e502be138436d86a3046e0aac4cc828513ea292c4e68a37148e0f4c3764285918a274c54e8a9b152a084c142840f1241231622a845f089a116c0af88c5157e282c4ed82850822059c47048c582be1a744ec89df081a0a14490856b12d91a7610983d30d3a23124ccc2e905be08dc4f689c913d227ac4f789f10816084c4cc4f9187de24aa7c5c0091f0700dc01649bd82c2058c4de4ea98a463aa42a7809e9edb3dc452d8f83145d3a961ba828095730ba416b81630142029402081fe956b00fc04f4a3982c2058c51c4ab1886638da554c49102d52a0e06a80ce94d700240694a6580ca034a527ca65036e293a52bca61036e291a519c0fb019d27867b68a56939727dc50381b913e926fe4d789bf145e074451f49bf836e06fc52d49bb839a28ca4dcc9a7136526661e9892c81b326ec0168999137e038c06c89a100b6273a4ccc0e901ce03844cc805b137126ee01689f71376036c07289cb00b6266a4eac5810f8502064ea808106ee0e0454a49d594f62a141bd8a828103020454b49bd897612f4012408186ea2ae2016c9bd005a2ad404089e114ae27540e78a6b02520cac7528ab093ab270452b402d9f1602044f0818114ae05840b18aa1005a0cdc012803b13830714000402d9f162a84554808113c206045568a7f1382295c0b1815f15220ddc01689d50196280403e82809f1f01f42934f8b93c214144de84e105ae0b7c1938f898b2a148a556c16102c60cd401e8024947305fc01d802493c328e40408a5702c2113422d8163037206b40da8aa1000229ac0bf8e6300762e64195802514fe27845568511880e0fbc3ab408194ae0ba416f816302be14444d78a911f123e3c5548081045e28e4069820d01ea27541e9880281033e2c55085051f1e0ba416f81a7010208ca7c7c9bd1f162ad636d8aa08a233e2c55089bd0a22165455a45119f1e144436a89bc9f1f26bc7c6ca57036e28e27a2c5050a45393672685589357128c7a286ca934f26ac1bb89a69f17295c0e889ae9f1303944e0408181f638b2016c08101b60f4c0164f878a1615c27c2c52f103d3e0e0d98a169f030cd419b83a29eff0a642ef4f779de217960b081630bc9397e1098a2e938b148c2ca8a64937b295c55282d705d2080c4de8e5f138a26ba72fce5f13813db60e88aa09cbf070c0f882d705d2080c0b081630002398c226845f079a3db236fc6df1cbe3a324e2c45f089a00f401d83cd138a3db67bb88449cf7) (ReplayFast.packedGroup 6 0x2a567be8a94a02f11fc2094ad39bb637840ed831915a5405600a80090241404e245812502d9085e11c82169f3b3e7438a421783b2085a808c241048e23f24bfc2af12fd403e3418f670b960f22804c189048e31ea5e3c70309fe2f1a7fac24f1455264e0c48c8492b713c42e4495792ae264c4ad49578b6e255a791cff51e4613424e2d00913893a267448acd01ce2c1a806c0371d5516ce00585b2a01705140b95009803600540644f23877e007c064498b891a02c44c54a3983360acc51c8dce947b068c51e806902a500160028f229ddf12342b28eeea00f3b3430050058b6e286a10ccded04313e9e2488fa6a0070aec1945001824a31727ffc2af061e25fa7fec1bf198508de11b82589ff706cc593416b861e05aa10ec3190439255e2da8956983b062460e4ff9983a39266fe8f6706ad2a160c48c128c1f14e4307443f8426330a002c2f51bb6001421f8e6e8b5314342d44a7188a22a12515c1d905e6188a4cbc46f1c55183e2db860e931715ac1ec491b9bc628aa12ec66d0c4609740fa43679c360d9a48cc9191316246c29d89969233246429b8a709233392448c42c786060b1a7fbc30305dd3fd600e8017019117fe2ec841f0bfd3fce00d801501993fc61a8804a9fdb14cc7f649938b72264a2d3c5a70b913fbe18185551f76009a7f6cfbb06ad09a6127826884af181c12b82ee9fd7131426585709fd3006c00680a09fcf37846ed8ad29fcb18dc7594fe38aea2e9a771c43b086e3b8a002c24f00093f862b2892e9fbf00dc0504fdd84aa0a927edc3171fb30bec19340058bae00127ebc54b06a53ece6ed8f2483af175c0eb42379c3a08da79ac2d51f65075e18582b1049e057424889f514261a2c38980ab03ae19fc79a822c9fab14cc2d8826e9fa7140c2684fd185a60a9227dc03f09f62fda7e7c31713d90f86055822c87bf0f841ef82589c9b04d47804c5d8616176c75a89ee89d313a472649db9e0604d462e89da9f9b07f47e5c4ed1f893f260ed8e071f8f07fc0208a0a9f8b00ec0ca421d9bc2376c5c582e315a5086610e82c904313f0e2718523098217227e0c67904d12b4e1888ad294670c245194fbf896a1722382c0490e093ef627185c89f77080c0ff8fb9808223aa7dbc01d001e02827dac31513d93e1e2978f8694e70c04539826e9f6708cc11780651d253ec600f8011013d3ebe248831102d13eb67a2822e9f570c042e1847904dd3ea62eb8e1484e73e6c01d82729f4f16d450d4fa58b8e3e8e26085229f430be475042119baa0c541084e498a7a26221b7c05f06dd1bee1a48e488ceb19d437d4f9f830606041174f9d8dd6161a7cdc2731efa064a775c6091dd53e6623b834907fd3e5e25f85589f2b3e34034822c9f27175c4414f8d846608b47c4c50b009d16ce00480cc81af2c1c5d180d716a516962d986388a57169429585c69f071b042094c6f9efa31bc1394b8b89220c446f08ddb17153df613984f104ed29ce13a84ed14e537fe2eb8c2d815a284a247c311091d191e23d854b04dd08464308c2d1bfd00161838ddb0c8e08440024f7b8a0a06aa10dc56704353ca623b83c4882b17641ee841f024a1052776c3171ba931c60e48cba98bb3bb41524ae395f22b8c0e48afe8cbb122c32e4ae595ca31c47948b0a95cb2b940df81cb18b93dde2468ee29edf016c02f822c833f04dc0cf4df3860e37ca7b6cb13198606c463d4ae595ca06cc57b4f6b86b62f7402181fc9eb7130c26485709ea70c5c1924ea98a023aa42ef4c31839a07440db8cc4985b0af4616831311060acc6184f43966e071457a4f3f86163d6a798c377163d2aa61888aa89e5b2c0c58981b9166d3bde12882a0985b0af477b49a5934a07f25c7cc1f171e084c6164f1b9d8205ba75fc5d919d93a167428ebf04053bde17f83229ddb143c03281a69723122c18889ef024a2e4276ac30f1e493aa625c85229cbf0c3472f4e2d806e07f2554c1db045a388c05585631c5a2aa2752ca570a0a08ba747c05f0ded39f6119822d0a16398e02f804e9a2b345c689857d1a29397e2b3816b1c5b37745af4e0584a604041394dff909a1b5c4534df1891a229a108c2110c4d356608f82789a97153c100461b8a96186a6a4c54f03fd327e2468eec98b7010c2004b9b80b6018c0aa4b97829205ca5c8cddd02d12e2e4fa8c9f02d12b562238457079929860c28a6095a72d7c6f88aa895a3111479f416b892205aa103c133040d2afe02d807e953b02b44304a9b825e3caa54bc35f07ad0b360ad815700ba01fa0eac0710a3a0752108c2cd04220a2253dc0c714f50ede7ac8e05076d08561668214952b171c13b4a3788ee28da548c34907910ede237853d076d2a161d68a4a94ff0b8c16a82e903c529ee062802494e709d413b8045032529c629c890c94d311bc44e4a6184a60092517c477069228bc1ff4a57845e295411941e39c12078c1774a5580ca013a529cb91184d293e19a8337073905ae056816a949705cc6f280630199291e021835a947f171c62d456d874e15b41ce4a3d80be068a51cc2cd042d28de1a483c483cb021c0f2448f815e123c0b54a35869210c41a143b7811e0eda519c125091605a2517c457078928ae29b8f6e943f076c0ff4a1b86163cb250bc4831d1d277e1878f42939311fc4ef49af935e2a82155c06505551b5e24686d68517)))) (q (q (ReplayFast.packedGroup 6 0x2a263048ea294fb00ec0778eaa94cf18243028a670aad00be0178e8c94cf165455b43d187a2110a4bdc6070a1e3dfa135c04504d516962d2869089e715ac2b3897a80bf0dcc02f84f300b2299c4d6c9b106f22a02279c4f300be17b44118505136228ec0db8a588bdb117422583c70d2e0f121dec45d08960ef434183c6877b0bac16c83bc89e72a8c279805f0bd926a653e89ad06ee26a22f6c9b106fe2a4a02fc05f0e0a00ec50584f315322a8a02fca590bda017c51d81b5057a29b2533c4f3152517b601d84f30bda0cd425d84c3032a0dcc16c82e715162a648258ec7154517b616c82e714ce40b42f6870494cf0dcc01d807f14ce006c27982d905ce05fc545814d02a22a247a08c6f031d2a2601d837309e61174175807f14ce2a2c0a8814705c2022c05e8a891dee296453681b51475299e01d82e708b205fc0128a67205b0dcc01d807f09e60bac16c8a8b0d0601647868529153e2a4c1bd8aa295172a0454f837515252a2617582d9031e0654276820294cf051c0a6810a8bdb3b2c82544f3a0764134533882309e617bc2f385ed12b62aba279c453066e05fc225860908ba0bb427985a91565299e3038a67205a2a2a533c5ef0bce299c4ad8a88a09b40ec1c28373077626c2825c14d02a209da81dcaa31f7305fc2738fb8a05f181c816c50d0bb93f4e2f38da492b7181c302826d12b52b162ea8ac4846b124411a4fb98c12181c19b8fd29e3f17d45574a7589e6181c3028f1e8bdb18142f385ed14ea0fe480d4f85a0762eba746c3b31d193c7e1fc85c694fb0dfc1c28a7c9d3f175449047b58baa1ed273fc2d905c20c8a54cca9306ee2a02537cab30bde29b22f6c5ef0bda29ba543c4b50bb9208e304860702fe0cd427984d0902f2a645438379136916f617e85bc902b205c411853d1029205e29d8539102d13762b383fc850b0bdc29c82848317124c18b8172806300c426e818a9acb09b47dc4d41835e330a659c4fd1d3d1b7e1d9802f0dbe0132652c0011a822fa61328be8991f323c65983e91949312e16882d302263b3c1504aa1890a127c73a89f493c307340e38c728ddf120c4f0469580be069a323c09b0401186e17e83568b7b18cc1b545a184a20ae478f450785f601521f0c6eb0da10d4e17e86310c350d063f483530fe211948178469205a119c2318f8507c20d042d084ff0a0e1fb42ea85191b3916861a987f10aca16846c784991895168623284310fd50d063f5834906e61fc43f4856505fa154438e871f0c8e150c2aa86150ae213446d48d650b42136c1a086950dde16f412d8e7e87c31fa41a987f1205e159423287eb08c640b417e85510c0a1c7438f87e50856145c2948d8b154236642ba8e1d062a412c26881e30a6214bc1f083f91975412e1a987f10aca145c6cc85091aea0d7c3f64f85a05a40bc16384650fd602a473fc7e10fba403c8244d958a0638da1a9d02f1cfe18c481784650fd640b42a58f850fba3eac3f0846306a636541fc8cbb07920eb404f8041209306240004f8588461fb273fd02f205a18c41634ab58baa1fb2323ccbb07920eac22b83ad1cfe101c0138ab487c340bc81682d308c609bc2a184650fd6154438f871d09a2009c3ee86470fe2158c7c284ff0fd20f8418587e304a21f840c88e2887c310ec17182db07c23dda2a8c5510b8209ba6f5c47f084612722ddcf070b7637aa823c31102d927a618789e898c306940d184b518c139360c78191001212d4027448b8576393220ac48b0829294e7568a52a0270c248094df1890637c254dc117153529a62348a68993f0c3c64f4f9f89c63d12797c2e900de14cc16b82029943124465049d39f3e274a359c4890d653b261858ec88d170c2c345428588d20a123e0c06b1e5d095e0b082568f7f0bdc3084427884e1f0420d87bea08b004c00480a6884f108421387cea08702141775041960e06c465c503f8eae16d43b6503d89de0d6a81dc3f904ed3df60568f7c959b2cbc06e8bc481b7035c06f80db159940e60098009013d291e1e08a46a06f072c0d88ccca03b40745df49e193c2127a81ac1ad03862bea814c17f205140ce21883a4a063021c177502f88d21fca129c46911290466006825302323e6a816c4670fcd40ae0e1800095f30e146af4af795f22bda814c18303fd409e5d783c8a04b10ac44450238856215a77bc9250dee2d2a2d7c1ef03da2dd213cc059025a16bc27782789d0b138c27382749b8b13941ac4cd388ce119444c4c318bae2202479c423085223ca58bcef71d0927a624189e8960b3a245828c2695f330c458b81b9039e2be258bcc3115fe06d458b4cbb88f60f12632cecd0c05318e04c8024968701645a14c5f88d2119c4504b43880209c41ff4b3388d211944594b0b814e03ea57ecd731b160dfc5924ae789d604b2523c4eb148d05a62428dc502d12b8e3ed81bf811e20ba0decafd037a06fc0d981cb15c506f657e81d3037a2b8a0dfcae7037e317a57ecafd161606bc0e38ae2961733140d88b1695fb320463281bb15d92bae5858aeb0366072c57e4aeb95d606fc6314b0b99462ccc0d88cd2960b2d0c0728ae095ef2c1465a8cbb03a62bda582d023161606f45825023837e06ec6724ef780c6019477b5021835e304a80fc06101f1407606f8b24a037130425a85c6a03314743014f7d861a39ea6e7c3071b9d) (q (ReplayFast.packedGroup 6 0x2c8e26184c90af20c5433784c3099215e407b8011003e029c00c81db1f1a2c7615d84b082d705dc0b54a8985b6375253ccc7b195606e463547d98992130c2bc466f9eb619bc3ec84830ac60ce419a876d08d20ff424f82bf0d9a378c30886130a663ca481f47c9963a1f2459147d986720cd43ec8f291eb612ec008854f0b22163c6888d9f032627023ecc76d08d23d6c2418337066a1f64299854f0b22163c39a89a905ee1d1c309839d0e16106478847d98eae12ec19c84cd066a0f141e484450fb2026c58582fb062e0c8c3ad85c7207e2e5c20d8d908fb311143ab876d0ac613242618fb10af215b43978b5f1ee61c44544873e8adb030c2b645e794f20a02173c2e70bcd1f261bb8b368f8f132425d855908e6369c3c9c7c70fb21e4c29d87c8829f053c20349a780de2fd44fb48c5934e23125fac583140d1ed62eb87b497e3001c0ff49a9866e0cd46b58d7f06ee367a0d4ca03035212c2462c8c51371205e4d4881697df001c17582d903fd2e9626484bb06720cd47d883c7079211ec2ac4a9f96162a7c1fe83110e5d2c2e38f81770e5d109e5758f81084d2c261288f9a95e311943ab4ac5866e0cd4562897d06ee2b6e1bf8b1a958b0cdc19a8d5b101235d2561c07d01f12b0624d8abd9dce1b3255dc011003e01f47ec8b0a953f119c3a64357860615341ab466f88f619ba54cc4bb099a17242e684790c6215344b34a1f8a9a287a547c637064d02a631880a8951b0be413b4a7980fa0e824f3c2b3033633224c9c2b51325279669781c316751f4663b8c67036e2bc23d3c2db05d91e8e19c83350aaa026c718451185b60c8a1f7c07d02b50c9619a833b08f21002173c5b505cd09de12882b704ed09ee13d8e01064a0cd4546833b07fe2aec1f48756864b09ec70082d705be0fbc0a7832487df0cd4546833b0a222792173c5b70f4509ee17382d9000e1f4413a827b000e28b419a8a8f0676279c20383ee84f7001c516814f14f209843d3427584f6053c13a47a7898613342ee8ac50f4d1f4619a8a8f06760ffc55e83e9157a283c2de87d095170ce419d8ac115861182544cde31e0d29f61898fd894eb39d424d466f86720cd43374a0f941e29be31a84ac8faf107c6e046b1866e0cd435843bd877a1f5c536c5d51899278e23a860506720cec4f14a0f941e299e25d84c30a45278e0af89e2941f293c50747c794ce1f1c29e878e94cf14dc29c8784947f13c45f84a23849e400214ac29519f9283e38d8746941b0b741914a03862a3a524ffc50703551c6e50183730e36256c4ff4a038e360e041ba8373098612ec19b85271ae927fe19b83351ab60dec6b049e3892611823d7c1f30f5d26de1e987ca8fa706d4665471b866e35cc1b984c30976149c19a871a8f5f0ecc3c2471b9abe0ddc6c545e78fa616e43d743ef87de09943d1456d863a37921dec60b077a179c4f1871b097613342b685c3085a171c81f8a0e8adb26dc2b6871a93c70ef4256874709761334216903f147d26de31a8c4e930711cc7b2471b877a1d1a2f3c74708aa12ec2668561207e171c50643bd866e0cd42f38983077a1c6c4db4983866e27fc1bb898314110ef64f1833906760ef425284a708c10ef619b89830779278e2f3833718860dd438d8c5293070dcc4adc4c30976149a411c4c309761482404c3851e611f3e6ed8c9e8e37280450185c3189d15b626184bb066a148c2b646b180fa0e7a2f6c2411c05179e19a8c368ba7130c26685dc8b87129c2528e008b7b108c3e743bf877e03321a3c3ef068d0a5668d841117f503fe14a80fe8b5312d425f855a81bb407406e45a581d2038456d40dd974a2c2406e8c288b43170c2d044f985ee14e4234861288b311641de44f189e22fbc2078c4089e310342058bf489af016404d868288b311640b38bc1177e0dec5dc4459980e30041bd8c04877b3114623837b18710d1623884a885db0ca419182fd0c6d05f617681c502f90bb60be81c919c105f669d81c11a0d025628c851d1305017e1208f16806b00d41a2402f88ea16f2003c007153e00bc4118705012a29b41368aaf0be617a402f40958be217e402fcab30a022a8a003c007012a2a8a003c05f005e1c1416c82e7072a001c7c2409580be29b478f8a75005d017e01788230e0a09b402f850f1d3200bc411805f0a0a2a8a02fc02f10461a0c02f82eb05b2114c1708a5914760bb455184ff072a08bc02c8529077a3c3404a8151036e05f457042ed85da00bc559870504da179c55742ed805e208c2808a59147606e4551429b871a0eea0beca4b050100be0178a931f722a8c0be802f15263ee455183370c1211741768453089605fc27885a912b629ba0becaaf0bce40bc559402f805e2a8c0be8aaf14b207440e781b9136229b451d829b1d2d05f652c81d1039e26c41958a6c805f17b42738a6709ce2a042f6805f0c120bac30382e1089611640bf8aa715122aac27c852d0b4a13442808505156628ec01789c314b208bc10681b7036a26c45368a7d06562e644eb8aaf13c6101c1e98f90805f05f426b832f005e1a4474586390ba632ca2d2c01110122a9c5448aab0a5a13e454084d70bda0cbc02f82eb05b2112c30284590406288c5368b991aca278c2038aaf07de1ac43e9871b0b49288e52c801905d60b840e681b5136228ec53e823314452a265448593156d) (ReplayFast.packedGroup 6 0x8c3af80a305f601542de87430e5e3d3c38b866120261d6a2dec5bd0e71170e695820b19ad16f6397859b816a1d422cbc483093d15f653a8f4e8abf028c115854d0c62166a2adc5650cf5149615b8b4a839b14946398c83039a2bba292c5251632070c673452593c2070458644d98d0a0f4e1e981c1038a06b466243d38cde06bc63843b39cea3d8a19cc4290b790cde15d8135054d09d623481939c56108c78940cd86821ce43b38e5f0e5d028e25d83370022133419a80cd01460ce403e839f07421064218851507660d4c2e3819307a60be4544827487a7008c3af8af107a60154178876d05ce1844383863f0c060ad439f43d3898613342ee8019009e1ed425d84cd0b8e0b9c4f287d08767028c19a8337067201f453383a0867303345d280230ebe08ac19a80cd1f62120c1e4853306720f1c231844501463a0c1a984c3003e0ecc58583171bea292c0b983d314ae3a2416a814506450f4e3948725142e1c8a1d9c75708520ecc24e40a38e8e028c1e9882315890f4e051871b098612ec00881930a4a15f20bec17d0001028e11580a312b616621e1c31301eb3f4402a40a38a6601bc3a3871b0832008c3af80cd06a6028c1e983c31c0211f43b684691e2603d21e9c7470e361064011875f019a0d4c19c8335078e118c241849b07671b346f1876d01eb184c17b8734819b03d426184bb0a4e132425d83b3019a156a1d9c3b301ea08ac19b83351aee36846b18d9706ee03344ea8d0887670f4c07a822b0a6613642af83b3158a1c6c25d8011032615f659b80008abf18c42cb44d987a603343c943d381ea256a1d9c7830f7a14ec3e140f58976004407a8193000103d61d980f504560f4c26c8d990abe1e3c2b287888abf07bc68344d987a603d411584d91a1607bc2c1878e89b30f4c19b833507660e8407a857d0f1e07cc0f78b5319f63af44db8ba287a70ecc26484bb01ea156c6cb81c51a110ece07a8a6685bf07cc0f68d0881eb0b7c0668011003e029c07a86b085bf0b7c31880110976064c0008011003e029c5be8f791a210b7e008801f014e0dcc16f80cd0736325400084d9099212ec2af83b307a5136626184bb099a0cd415d82bd0296177c2e4834305ce1ed46d643d384560cd469e8b5919c234fc69984d90dbd0ece26484bb0abe0cd41d981c116a61ebc67943b38382342216fc71f0022007c0538b0481eb0e6c07d40cd8456132425d859d0b3218c42af40a38146033407a871b05b20b842258339066a0f143a38a4f0b2a0c9a066c44b0c0a132425d85591eca033213dc30f0ad602c47bb40f58832112c30280230ebe08ac19b8339066a028c1e2853315562a4c13d89d707a61f343c4848308d20bdc07a849a84f70cdc54980070002181426484bb08960cd419c80a3078a15641e382df01de26b413d42df866a001c0008605099212ec2258339078a156416c84c3099a007c1df8ec50b2a29640e28aa284f70cd419c844b078e0f1416c82e1066e0cd4193859504f6179c50481c513f109ee22982e1066e0cd46f280ef04f5028e30284c90976157c16f8aa70022007c0518007066a000454087af13850b7e26486050976157c55382df07661e14290c007000207bc52c43b3800e08ac19b833500022aac5408a9314b20f4c1d989d7138603bc0e189b085bf1f343e2853d0f11033626486050976157c3c98aa68047132425d8a0f004618d431984a7094a03342ac89830f262a945538e00819b033417d8a0f00461294253863505be14cc0378e011cfe283c2e181510a41170e2198a0e8a43130c25d8337066a148440b874685bf2a7c4c18ab905563802066c2fb141e008c25284a70c6618d426484bb153e026c2ab82ab0b86057c16f80cd06450aae1758bf0819b008c18f86350c66132425d8a0f094e129454f809b0aae08ac19b8335019a2fbc7118eb70b863d1415589af04f70e843a340cd941e006400f80d304f5008e5078019003e03340118eb31fb6034c194827b82a203e2011c02308ea12ec11584730992157c2cd87c6819b008c239801f0022028423a84bb04561324066855f0b362c8a066c4c30032133400f82fb1d660c9c066831314a6177c39185d71b61008e4d487b5004609ec4f18019027a130c26685dd1df62bfa4d4c97704f709ec26184cd0bba0ef43da8db0877b0aec344427b941e130c25d84cd085e10cc2ee85c70a4209ec24983bd13520a02591c4c3099a177426484bb0ab2260c3c98da520061ed257fc019098606ac00f80d304560cdc6e68d8918222f6c34e8cdc9577000481a90409517383c7ac427b84f62a2a3ecc1c3035a071457f422b8fb23d6c115875f0c6a283c21784bb099a171c81f8dae953f00640168e0105b20bac00381fc8cdf32d40d98ce4845708ac3ec866f0e3d1f667ad8fb50fb119be115866f0ac62a7c7ad84c3099a2aec2ee84bb0fb20c543378dd50b92164c1158011003e02845298e730452122c3da8b7b01ce313255dc7d9062a08ac33784bb0022133419a801f065224a405085c9160a052c0a8834305ce36ba0d4c2fb035108ae26184c90af22c8c11480c304563dcc55d82810e36130c25d8011032a149c0008ac5166f05440be4abb897600446138bf5166d08ae26184c91eb615e4591822b0cde0cdc19a807d0742164c55d4bf5898612ec0d681c50a4e333259bc1950001))) (q (q (ReplayFast.packedGroup 6 0x7b6072800f003a005c0c1818505fa0bbc01680a70de21cc40c0817f0dda05fc037872105fa0c8c226853304de12f426785cd002e00b422f845502be13140778cbb06923b2c4ec8e53028a116400081890ee1039625e84cf01ca07b437b8731078a0be419085c90296131425e86b10a4e3bc41cd845b0b9e1cf2358c5330b3e1ac43b1445b898a12f42938ef107360d0a1e2c6f703da039429984bd001e060c00b84cf030a0074177845b089a117c01686f1014e0f1415e814b0b92054403e800306b11c864f981ef13ed1bde398832305f20604267817f09b23ef437b471f856a31b237bc73d031205fc15a86f7190907b60bf8181157503960378e0901ca07b236fc7d10dbe32fc0d88b108e371f6457243bf818608b20f6c4cf097a0be42e48731077e1bdc0c0817f03121f42072c0e5098a12f438e8f8f03d9173e0bf87530312323a0f6c06f1c1203940f68321077e1cc40c48559830205fc53c43bf85f21cf20f6c71d030205fc26c84c5097a3e3a072c06f1c120efc072800f003a035404f8b0481cb039417c818102fe156426c80d5001e007404f84cb03d9156617c84bd099e05fc190814b0b9209142e7877e83db0ca419684cf02fe2d146198c1903da3ef43bf826118a903960728321185d0efe38d8d09001e007406a809f14a6132c25e85590996131425e84cf003a0efc0c08cb902fe00040c1822f0b1e06cc683471b801e007406a809f099612f4073871b0ab21c7c2c78b73030206e45a7471f8302039c5a78183045e26845bb471b81ce2dd237bc5b70ed11bc60078017003a027c016406d8306061417d902900da0bba36fc1c3035a2c0236ec2fb001e060c0bf801d134a40a2359c18919591836239860c8d631da429c873083e71dfc2db879081cb039435841ed83e230640f68c2a83e307cc0f88c128d6306040bf8c15184206b461240e5830205fc8108c1e81b7140c09540d781ae036c56c80e516791a1e3438d470bd2354a343c5eb0be236f2342c8150ff21ff429b87fe8cdf1014066463da0660d6a27fc4c90b3613fc1ce42ab800e0bac15581fd0b2213ca31cc01300120282304c31712bd179e09282b10bb20c246fc45d3863a1a1a2e3c31d018605ba2e1c48f0cb2128a0a7c41b029d16f623f855e89bf120c232863d1e0d05d6249817487d701ec03b80248023020c01f8010806b137c1f580348b77019c72b459b8a5e1424264455f88ca127209bc131026e0ce229ec043148e0d6c277826e80230044648452d80222982103c011040d14960088a7a83c700440f14521802229fa279c01113a513760088e4e89a700447a044d180223a9a266c011103d132600884d0804b004401244c38022051c01e86f0897711b42dd444b807a0d5221fc6f7054a068a1d7c3af087e240429b8904887f14f429c8950875f254c483853b12b901360268e7e865b1384170c5950ab108ce00381c503722852026c04d14b106960e281ad148105ee2908aa6809b05ec0268aa282f7001c4e0404d80222adc003860905d6181c16c83af030214142688529133e3b1c272859303fe069452c8a810022112c22e83c50c0e18240c084d109a625ec5538aaf1566168c5558007000205ec196852d09ee18e436e804d1386070c75e89b0834b0ebc2828ab70a520bac2c982e10466069416c805487a30f442b5856512750f464968567131d0ebe52c8a3b000e290a19cc0110126318a19ac011075e00b2192cc9f1bba178a173c411187508ae0618f02829f1754051c48907ba119424d86cb1bb61ae4314862508260b2c1e840238b6a11b4359401f863a397200cc5d51b61004617380230ebe120c0a780a30ece1ce4008822b0032007c069856704822e9a051c73901460bec02a84c9029e008c3af822b098612ec18b8fdb0ba60c8c3da86370a460cd4365849b08320ce438d832502963e042798daa866b053c39c8ddb087d004619a87390b361ce405580a3029e0bec02a80110ef2159c3ba822b098613342ef85d70b85004605182fb00220c5c3508323028a03e2264c0110146008c3af846908ce1d343d1876c887f277c21f401180221c7a21fcc9f0f950cee1898524866f120c4ef4011814608ac00883350199004600884c30032069c19d85d1066e1ed219dc4c30032069c011875f0456132425d84cd16163c8c19d43ff861e1372008c011066b028c11584c3066a0c540ed8b1d14ad0cd605184c3003227fa008c5d3002106ae5d4843f1a59033618a8e228023053c011875f0456132426184bb099a004418a83171e462c2c0668c2318ae2e4c1098aa10edd00460a780a30456130c25d80111baa388c0ca8523035608fc125879a8357330463c81b31a49053e05184c30976006400884cd0abe053c17383350bbe06ac1ff83171baa1ed454c81950b8e16f439c823f1982066c3a145bd8e5216dc39044279982084c69543ff829e130c26482e7099a12ec7918019066a06ac011875f04562c2c38f833b8e7208fc5c743358a0e028a173c0a305f608ac2618019062a388c02a804e829f028c17d822b098601540a7831503b6295a0a7c0230ebe130c26680a305f601542ef855f097600640088335067606ac2de8317064637543da81951532109c22285c705ce053c1ff45c799b632c40d68d2e884f130c25d833502e6402c5cb81410d620d0c29384268b7b) (ReplayFast.packedGroup 6 0x1b743aa86fb146e3a0c08f809b09d111be248815d06660cc43a587650e9e11bc32246dd8e963e643aa46bb815603e2322c3110c8a3862348c3ad02fd1966197833107aa0f5c05785650e4d16be08681548b37166c29244ff8c7613fa2cdc6bd0e26192a27fc6bb09fd162e2c580b1015a23ba2c5c931015e232a2acc5591ae20de46c24559870a0dfc6ae44c58cb23be213dc4c5087609ea2abc46f0b2d149e19883330c75149621c843709ff175420944fd8b1638445af44dd88ea09ba16fc5af05bd134e0d781c11971132e2348ee91e9d132609a8f0302a602ec05f817e898b0c3c2b583fc898706dc0e18c6883772ce46ab81bb19ad00467098e18801f003c00843eb801e0faa09bc00f026d12f6007859a8673003c27f42d9801e130a103c00f067107b60078206830b003c2924181801e2ab20bfc00f09b9044600784d280db003c2644025801e0092024c0490ab1005e1d482ea801f06040bf81ed09b2003c26584bd098a01b400b81112052026c0c285950aad01b616882d900d913160f68017030205fc26c84c5097a1b7429141ed801e131400b82fb03da003c18f806c88af28dc22b86fa836711ec7eb405783862c0a01ac1b715e900764e881b703862e52007c01703ce06040bf800f003a3db40a58be7030205fc7b6801d0366330c63d84c5097a149c778837307360e4c67c8d1d1a0600d427e86911d16015c0a28bfe8e3b11a4215848115811bde1878dee8deb113c20343458bb231320c1c42f068904460c1817f0222005a378c46909451ac62eb8c4c8d0711a47898f068c1f37840b545df9db2192a022c683008a0d0a2e7c47b04dd168603583708af318544e6457388d216dc37a8e2a8abf0aec2f0455984da23aa1e4c70507910b7e16f8b52868f00cc1a3455185f61b1a180c3010b41148623d85508063099401844e78922411a155c2dd0555088e003822288bf139c7e24459860e28e2213c4891d910cb6179860e85d7121c54b42ab85d61482121cef91e961b2a0d5c3030aaa3c2a007c731001e06160d58426801f0614398824305f6003a010c2b10ae5003e00780210e6e3b1418a82ab08b1090e0c28731048615642bc8736848706040c182d1065a1cda0c2c1850e6106ae181845e834b026c6a5418585f640a4299806f048606ac2ca8181030606140bf81a50abe0bba0d5c17f03060bec81481fd0486153c7db832706261d040c0817f033606cc635858f038606ac0778b0284870bec2138559048506ae0d58bd704163362121c71d0dba090c3b145cd8c0a3fda2bcc4cb098a060406686dd0ae115ce1278c5c8ab3132c25e818302fe07f44d99028899f10cc25641b3830215642678cc30366349a267c1ad038a3352213c4c5097a06040bf84270a46133c2afc31f09b1133e302806d80da005a213c2fd064e3bec18984cf098a177c2658573084e3b7c3a0445f8a9a40a222dc303143d116618a806c884f1cdc2b38762878b3e745af41eda052267c0f6432d9fd608ba170c42f08e23aba15bce351bd509761a284711cd5084e214855e83d3378c7aa417b8426083c65c40e5890618aa00bc017057a133c0728313098a177c0bd81e90bae0acc67641e981ca133c18984c50bbe05ec0c0817f0bae0acc66481ad190d05ee07283130e8100760c0817f18f63504677401781ca0c5418984bd099e05fc0bd80170c16172400e87810f3e1e5c11c818918ed007625e84cf002e182c2e480e5062613142ef817b062a05fc00e877d0f2a06242eb8cb0803b12f4267860b0b9206040cd85d719b5005e07283170e56039400b83150e6d005e0f480e5062a0c4c18b830504ba133c26285df0996005c00e857901a60adc3d887b30ad602d42ea8bd4856f05741278a2b0f0e08cc3c5425d8f3e1e843d282338ad602d44a4421b831208e463d41e98922039418983050e2207a43cf85d70c5a15ac3d041e981ca0c4c0f480e50626086c388849101ca0c14736421b897a133c3dd802f0c6617340f9c42f095907a6388849102ba07a47a7874083d31e3411987b68357158c0d5820f041a2e7a0bdc5b101ca0c54189830503e600bc0bd877f0f021df43c6848312fd05ee2d881f301ca0b440bd81e904dd05ee0f984cf01ca0c4c26285df0a6616c4168817b06d607a623c873d0b721d4a0bdc31706260c542d8802f02f60c1426584c50c620c7c758848303d21ee43cf87730f2e08f44ef82f302ba076412e871083d3120c0bf85d71e9e1c54338821b056229dc0f4421b83021e543d581d9047a109c10d41e98bae0bcc158868b19da07a4643417b8eee1edc3cc817b0f5108ce0ec82f30d1507ce07281f3062e0c4c18a82330b6e1cf2119c7ad0ef61eec3ce817b85e6057424881d90d150396072823302f6039430282d9064e132c19681ec846705fc11984bd099e039430285c903e6289c5318181035a2922119c0e505b20c8c11982b701ca133c26285df097a148c0c0817f14b20b8452881ad14590b8630284cb097a06040c1817f0b260b8411783c5144a2854514820d0bae1e5a1e2c181035a293452285d703de1e02119c0e503db06040bf81a514ba28640d98a30834b06040bf8233034a2882072c0e505fa07b415e832283db0394007801d002e060c0c282fd05de00b40538353089a01bc299826f08be131425e84cf0b9a07b46ef83491975)) (q (ReplayFast.packedGroup 6 0xbec75b8a030e46387470d8eeb09991c8e18a81db1f1a3adc00a87228ea72c1c57d81b9164d13b610184ed03f91d461c3838116351d3e21488a28e9b10ac214888c8e9710ac44a47479f7609ba3a2c0d111450e8e1a783a28e8700f4347474182fe100a39fc5b90fc1011e01e804702a91cf602c84e5037914c605680af12550226298808907211ce612c84c1009d1cde505870507450fce2da83f28c9f25f44048adb1ab503b6250864f01d915662ac87c88e6b3b3c1f68e228e67159c35fc2410d7d1cc602a87e28e5f175c22c472d8566373a395c4cb0fc50f8623484810ad2126c1f08e028e5316e438ccf4f0bae0ac476846c7861a16be05a86ae8433066c10c45418bae3ad47a742678b5e099a10cc56b0432327a02bc05718d5116e120856704320cda1ebc5fd02d60bf41eb854d06ae29f42a08e070d8e359422d45418a821fb441a885f186230b22a0c5fd1fb50f5e2fe8eb3092e17f40b582c707ae15022fec16b0c6622d40b582fd0fda015431888b709060bf44408c311e9e1c4c38a87170c7e1bac3358f63115a11e42fe469185fa015232dc4911ffd188612289148c1f2e2c365442d869210b41cf45fd8566110a22bca91146e115c81c86908887146438c8fd50bf90f5e233889a82d722e40b587ed0cb6110c0b587ed0c1e0c541eb86208e47387412c47218bae25ca221c7ed02d6110c32dc245109513de27b88b6888722d43078f7305f6110a310c24b116d183e0b587ed047e217a2cbc177106915f611f864289ab120c2be416b82d622e2251c4b90c41123e02e813c8877076c17d8e2f03fa13b4135870506850b0e2198f4682d705ac3f682c3091e20d421d88b70c6a1a2415d855f186234c221dc311114a02bc21d8de8891f281477f80ab114a22042478527116e39dc185843b8c761c4421d8de31ee61c82161c16b0fda128c26a885f106a02b424880cf114a0ccc2b587110dee378c1618ee1115a10bc537885f114a15ac7f144d58a4e3bfc42f88b71102159c6188df30e261c5433f867108b1128e3f682938526217a247c89b091e135445b42938526226a0b5c8b509460c540b587ed08d205dc41a84831baa21c439084cb0e162204335813505760154781849b1ec60b4c06380c5083222b454d80250aaf04740ab44a382d622d43f6817710be196c41a831705f63754221c05510e2132c440416b82d622d423483151baa165c39186cc84f72af4251416b8aae110c13d88b502d60aec15e87ed0abe313430786428e4f132c490416b8fda05ac42f865b90961b5c452416b90be153c0b5460f88d2196c71584cb0e02183c470465b91ae37fc4a0416b85f611a43f68835061a02b40b58a131cf6196c61885f11bc60c4c5d08b170e4109ee3f6827b12721c9c15d83fc8e4f0c5c4c686d71c16245213dc27b0fd91ab62eb890884f7217c13d88a48c0f217c0cd88808a83150445b45578aae22d43f686071135084e17b82128c87175c74f455794d222d43f68557014a168c5a04557862e0bec02a8dd50bc231342ab85d712d1155e39186cd0aad181e2ab86cb1bc2217c0b588348b47226c047884a8aa31214321816a888718dc2214541916a0ffc42f453582160092199cc9f11490a4e19988a481ff0c5417d81db052612c2036c53300de138417d855103b63adc06685410a0a2954036860701fd123e31a83171fb2123a27bc2491095135650280ab114a159424683a907b218ec35682bf1235123e45283b7109511be24088a4888715d41e88c5887fb11bc4b843338666262a162c4430c2100ae16282f7062211a424f83fd0d961b346f08ddb1bc6123c4fa87bf0c26168c27b84d50a6a00aa392c315151d1c8e6f187219c5621c237dc23f048a23ea36ec925034601a435046bf8a3213f2358c31d0ba605cc09781848d5f15ac779465f9dc2383c7a745e389060ea42f180b50ad6197a293c47313d51496234852484273b8471a82128a4b39147ac4045831e37f4022446f8bc21ac220bc34b0c2d0b2e277812c858b0b1416584230eb10cce3208715193d0cc6240894485970b2c3ac432f817e02ec01242eb863a06140b7413b817e04ea165c2c5065e0b2c29286bd0e260baa15bc469056e38aa175c46708d21d2c3b583530eca1754706874e858b0b143ae428d83360a32165c333059611ba162c2eb058a1d143ac872d0622149a175c6af140a062c05581230eb2105c35f86410eb20b143a2833105d61d3a357c4890eb113fe28b85fa86670ccc1978331091213fa32ac6550df119660bf802506a210022bbc0430aed191671b8e57096a00241314527884a11ba1a2c27f0bc20d12237c333065e175479284891f050b1623782c50e5a18243b544438b62184c2998a2e858b11bc162846d0e5a124c2b08754858b1d3c1998331091a0b1422185270e021ab432c864505ee1abc18b87650e660f5e31a8fd8858b123416286590e021aac3578a0501560f5a357c46f0e591966237872d0926158477087548c8b123419783310aca0f5220bc333065e175420b463b8aca3dda237c433095a11bc3178491065e0cc43a787651bd2159435743d7865e0cc41eb446f886629bc3b5843308de3d1c23e863b0eca1b7438a86410cb21d3a31dc76b08de10cc7a3847d08a2113c0ae83330662191431d87110dba192c3ea46dd9bd21d3a322c3b108da) (ReplayFast.packedGroup 6 0x25d222cc7150ce21c4c33f84588507238c399892283ef06c418180550506025c0fb86bf03b60c540ff81950fa312d470d8a568d7f07dc0d8809701220c0c02a86bf062e07b4350817301de2494222826f11d61f4445d46bf8d7e246c485886109220c2c7ff88fc923725ac471892312de1f3618887cc91fb253c3e6895483ef06c4048830300aa181429981f703f201bc47e87b3062a173426680c10222042424a854491fb025c048891503da37c435080ef124a23f43e8c5e11f2615d447787d109862ce248ac6bf120e238c485c8ed11b223242468ffe920f23bc5af85191e6d205603481588fab09043ea474788f21d1a141c1b106060154797828310290f8647783e0902b06c418180551be2205447ec93d12ea3ffc4ac48159f261f4412088608d7f23dc49e89750cb625621f0c3e111de1afa397c7150dd617b2311c07d01f50f864718df304821cba1abc63106370ca41f083568507076c18a87590b9a00342e182591c3a033210fc31103b215ac05a86230506087a0d8c31b03621e2e3188f5e842b1c5433887130cfe0c2411c82148dcf09cc0a945cf9bda1e4a213c2f303b2109a2c3d045014e05fc62d425584aa045c795431b83623f3c31882fd1d8a015418d88728ad3330c73c8d308637220c41b865b10c104e618d813b027205ba0d8c8bb109a091c2b482fd00aa3bec7b981b10aca25544b781890bae161c2e78c9d1d5231e22e7c9550a32091c7148d1f1bfa14ec2e789868b0f06241238f671c5231e4280899e8363091c2b482fd00aa3dcc2c386e70a523274370807d102e31d46948b0f0a7606c44a78cbd1f3e173a373c519048e348470d8e1d0322385c7148d250bae250a2c3c519048e14cc3c585871286255479f86e69013172c2d580f08f173d9c40b86db1c5115a617e8569057a2f3c19182db11fa1e2c49190110a320acc2eb8ce519da3a14364478b8ad22f3c11e88148ad31e2c15d88fd0f160aec2b489232022175c3e8c57511de1f422b4c78b057608f42b48809128515a63c582bb05fa15d447788171bfa3d9c2e785688f170bf402a878b11fb23f4120890a8f171e2c48e89070312404448a478b847a159c48d878a9203146415a890092370ad40c489158a322402485c8fd1012242a484c07d0862056a483c91d0562248a401c5a90da904e609c820701ed1e2e40189428ad308f452f88831be61c4438a878b0dd6253c2b48954902f091c40b4905886228ba480cce5193a31b2477c5671fc1232e30e8f670799208e21883490c2d207e2ea8ed11da9109e2b58426903705fc0aa47b383b61eca40bc18918e9205643088831013159c401c72f1be50ff6441834507f91ece115831d0f651ffe03a8024822b045408d8024800b0ac400247fd891217547ab8e331dc11fe62db82f50bbd1f562b3872e8fa703ec822808301a50fce1ee83f2802f02ac00b472d89221cb23e8c5e11a5513fe32585d5084a1c4c31f84fe8f9b159c1d487cc8e5b15ac05a86f6851b14541d042838506139a10ac2b303360a34396816704291f3605a8f768e5f1c5433887130cfe1cba3e5c47108051f0e3e18e368f932b9c204859e8e8f0c0c3a3420597ba08122a9c3030aa6138c13747c79ac2362c1c18b2684fb394c13e901e8f8716ec3e147479f561d1a3e2c0011656072c6cc47c38a123b3c11847bf874e140c1cf4459848211620d4c1a91d6d15ce2ec85728f7b15942ea86248cbb0c242ec865c8f77078401244bf897e295a3cec1e10f391ee62ea8b568b1b163436847b7862e076c3d947b58a3a328a3d9c0c31f2a171a3d8ca750f5f27bc76a88548f5b178453640ff8b8e15b422980c3063a057c5018e4b01fe01a42b7804e8f5717544f4479583c21e523d4c2471509197e17b865e8f4b16a44cf47a3848e062463947a189d613bc30d479f9bd21fa23cec3191d391e6e3f1808f10811e6605e80c100491636375858c8f2f0cc4418479581ee03e401b80a68f270c1c0cd82168a9b37a432b8f5c86af18c417e83570a9a080c6b281fe8f2308e4698478f89021dfa312c48314ea18923c6c53b1c851e2e1878ff487c30b744f6420b84820f820bdc20b02f62e8c1068b9c8f13341c3c3cccd036a34ea3c2cb470fbe023c41e46af8aca216a30cc48113f5082e6858ccf04162f0a2e1c0090c3115460bb85508b7b05dc2e14541861e1aba059c30b0a8101b62ca806c806700cc059401d803a273a297c41b0b79136e2408284868f136c1a343398a5e0ce2051c41b0145017e187805e8f07119c42c478188ce20ba2c4c8651eb220f22b4c5690a7616223bfc30f0ad629d43154589847a16223bec81b0ace200a3bdc4b909821dbe0ed876f14ad1dae037876b1e5d1de63ef83250fd11dde4fe8db68eeb072c63d43ff88ce0ffa0e8c1d1036e33523b9c1d1038632aa3b8c4050a0a0e821ecc48107b109861308be88edf06542c881fe8c33003439c45458c3215146fd476d8a9e3ae23b5c53315711da62dc88f48ecf111476d410b85c6042c26847659a0a1f4c69c4763874a0e7c27287028ebf2eac67080df16291d7601e803908011d5605687548eb73f1c101475983b60bec78c8e2e8dcb12d4372466f87da19ba03fc1db1ede01fc01d8e2c8eaf3aec3ab8d970b0236823abc57f0b0636623aac0af12651c8e0b08e5a83bf077c10044cd862a))))) (q (q (q (ReplayFast.packedGroup 6 0x3cc490869108de29d417f41279ffe21f2087c0f30bda20f4179885d10be0f7420d885b08de17b40b284c510ca3c1c25d8701021e132c3fe85d50d72049c1b08412898b217c1a988630baa1aba237c47f08dd12660c4883c8153096c7b985ed01520be415e8dd500aa0b6c28840a984b6087c2f683010152131424c8465087210dc599895d10921e2c0ec8ed512a61754389823d0ace1af434086f681e70d1c2e380c3026604bc10380f28f4f030c1a380f88de727bc45c4675823e2422020c07d01f203ec06080bd0f3a029c0208aba8237046c03d815a8cbf05cc3dd8974898b0be412d82bd0cea1312307c9ef10fd1316307860b057a0be42628dd500aa0b6c288865e8dcf0acc75f46759d4217b2307ceed0c1d19762ea84d5014621f2307c4c50c1e1e2c41d460f8cba183a2e7c4970c6e23e464b85670b9e239a32ecbcf098a20e412d8f730602131441585670b9d183e77684c51049177e2da85de8b1b2a2c73744fd811625cc06082071ea20092262c2f902ca096c15e8f730602087c6ea805505b6131428884fd10fd144608f86e70e663e6a27ec2331145131612d8301043e106c24281250efe21f2231c849042a21fa092c1250ce90f862118485127109462b284fc82d314ec2c6849a8153096c7b985ed015205a44b487aa82d3096c7b9821f084602a40b48469179e13120b4c25b057a0be41288f7306020c3408f81690246144437340a984a2125c05482bd0f4d094612d8f730bda087c23f825107c223d4479898b09390f8612d8f73043e108c231825b04a22ccc7b98301061a087c23f8497093a05a43668123024a0da41f0810d179e221c1f9887e88c70944599894f04b63dcc1808251043e11fc7be897084a3096c7b9821f0bda094418088a51065094612d8f7306020c3410f82bd12421e2c32e82510626183c231895314e616c42ea8b8b0a321bcc2fd460f84b6087c180830d0cba0c4c1288921057a11fc307465d92421b0421c84650cba21fa4c5c6cb1bb63b5418043e1857a0f823d5c25b1ee6087c3d58300898b221c26288b893130c44360884a930f26ac3f449838b7a22a24bfc429109125f62348850851f0fd4147479d880a013c28283a4833f09440cf811502c61e72329c12b07410d1e2e38133025e08ac061831d00f21602019c3470ca600ca00cc5e1003115c6536816a89b7136c41d44e38f7e0e9c29184e309c228ba045c1e1017a0eb4049808a89b7136c41843ab875615c24bdce51025525d60b78173170a2b423ddcad100861d9a3bac31d1f2a05ba3b9c7750ee63d0a3bacd270eea2c4a0e8cf2d03a23ff469345818f763e32155c365055608c2284cd150a1215fc2c08db28a1336ec2c18db4855708b470e8e1b0a120aaa4b5c4690a32108c23f85d90566180478886f88677406c772833a898b131451948a588ca1eaa10fc8530bda0be422d821f0f1637540b582dd1e1a20d444d86c71149087e3c58bcf106a212c45c888105ee087c45246078b2e1fb222dc8530bda20d45e788b70c0e25ac22d42159e9e175c10a465f904a20ec419865f105525ce07c80f700ea081a4b8c7f30fd6084c3ee45cf861e173c07246e98dd213e23ffc0790ffd003e007815892df0c9444b496b816a229210fc15d193e1c4438a87170ce2198410f481d816a02b440e492d8136188c496496988d220ea4aec4651065256e3358f6292b301e401248f588d2119447a495388ca22c2429c30110a525462de885a9247094437343018bda0c0449182bd05f211a449e882700aa215479d87130c7e0acc4a8885d023e242481184d492a310a42da8f4c929f108c0b543018bda21943c58300927b209c0bb87de8603209c49e8485129e215418089411272217a4a7c2bd092e253c3d3c7a713e1253e4a084d492472f3c491494188ca217249ec42310bd1976092865c927329d4325460f8c1e12722f6c5ed1dda214a357c6af0c4924d62608fbe8bdb3bb449a886d0ad6327c38a86eb0bda21d249acfcf1dda21b443888770ad6108c2ea84690c4916b62d68258926713642d58af6842f085c4254931847a24c2210c421093519a633586691bae126a10bc607042d1eae21187aa9263120c2b3853b1c4924b604d854f204e0692495c855123a217a491c5e10c863132198c4230661248621184291159247621184d492373b54211846714e91c862ea872085ff1ebc199428381360bfc2a78282922b0ccc545889a921700dc5c246c19bd63ecc36546758bb627bc36089c88793026c2a783c90349179e2f386750bfd196623b8658920f04dc12a82068a6b01e40a5853491fb172c46548f782623f72477c62716491d461d090330da51cce006800902791cbe25a81908d7f281c4cd81cb13e5189e3a887c68b5f2c9c57e837b163d11660058a6a87d3159c39742a1887e0a82102c5330e8d07de5738204836306c41ab81f687c3055c0a9807d08690a0e1008203031a0b740ee81ed02e605bc22780bf022a042a0fbc1f70362155404d8201004e1bfc19580fa83ef06c4181805503ee3f6c759832706520b7415e8fed122907de0d8830300aa07dc7b982bd1baa0b6c16e8305062e27c42ba83e11ba62f7414185af0bae23bc31387130c7e175c159851908b23c7469a860107d224d21f0c53307c216be47b8991127a16bc4c443e187c2241c46442838506) (q (ReplayFast.packedGroup 6 0x2dc444286cb08623c0c3558017112504ae0958845108e108c2ea84670bfd04ae124812b011e2d4a095c249112e175470f401981ca002a001c0e500160c5c001849702f2210444285d510fa092470f400b86821fc43f484230f79000e001827f092e18dc00c400381ca09fc051815f01521814001831705fa04ac53883270c2a399c81c8f1b025e002c60b904303d9002e18b800b06a204ec525412b8152039413f800305fa0c5c05185c10b7e18142f0815f02561a840b980c7018a113c2288185001a027c73386150dc5061660b865905de078c2188225044216ec2948512825702a4072812b049e0c5c24b812305da0ab462e413b825e04cc17e844f0cb205247a986150ecd04ae3f0883f10da21d412485191f51000e30280e504fe1eb42f080a308ee057c054813b0bda000c18b82fd0d42176c53881850a4209bc7f98b85032e150c0f282ef04b2130409581c703d230246c9840d1af907a623b83fb078d071e5f6800104ca36b2001c13b0bda181413f85e102be0c5c17e8521030a065c0f685db0006113c1ef90311bc9000e001813f02822cbc00081c71a85000e0018149000209846d6418588ee002c08e83510dea292a09dc477063a04ec0b9816f089e031c062817f146a000c203841906a22e1455f8e890682135209dc31d0c0a09fc0af8497026604bc17e813b030a07b40f082ef0e7208da09dc31d023a0d441a1814905d9043e175811702ad039608781f103d20394440822b03e9043e0f482070bda028c087813b0f5d085e09d887a840f08ac0f881e901ca210443e833110f507c60f481f1099617b20fac84b122a217a0f8c1f103d20394054856d0b8e11f409181f50166240a0fac0b30b1a25320f8c1e90f4e11bc2f641e983d2039405187a702762154443884110f60c3c4988fcf110904ee781813b026a0aec05d825512b213220f4c0e503d20c2c05481f11096226c45c885f12623f3c45b41f18b8e21c409180b283d327bc3888de304fe11fc07287a70bda053c0f481f50b1107a605185ed04fe1784054847905fa3f3c2ba8f61040e07c20a7cfff10b102ce158824f0165039605180a903d217b410b80e505921c9c265814f12d90b2605180a9042e03940f485ed0592043c76a42c985ea11fc23482ff0e221c5c6f1866b0c26184429985b1120a108442b421788ee37d4781813b026a114405d890704aa23f4012817f00f23fc2072c0e51172028c05481e901ca21942f6847f03eb3ffc44340e583ea3f3c05480a303d20b2418783d101ca1c543388216859302a405181e90aea17b42f082fd0a42064410388850baa21042b38189195d081e23f8ffe83eb3f3c05480a303d217b42ba81f505fa0f4449d88fb0a42064440b41f5814602a40f485750bda178417e8521032207c642d88630baa12642b28cae83d311dc2b685c7068e022c0f48451026604bc0f68143040e0d44465804a83d315b42e3808b089e04cc0978658829f327c087c1e90e2103ce3be856b0aca2012075c5b90975028e051810f0fd6212445683b70906043c3f580f301523be4451831710de212417986cb0d9a1b446ed866d0c9a27bc43f81351bea3c0c07a844508a202ac2e886291c1a09140c482c9116203ac0fa814f011a07c446588988147028c2f68465021e03cc2418921066612743668de31e0e1a442d18850866703cc051848308ca248424e86cb1bb60bfe17f87af10bd028e232810f12421994079831d01521eb409a833308ca120c18e8921093a1b346f18f07026a1b3c31f80f50ba2028c4558fb5115216e415a8f1c81eb0aec07a433390da0aec2b9410f821e03cc199810f087a217478180ab1146150444c83610d222cca21ec10f01e608ac199c87f068a22b2087c7a708ca03cc0878333087e1892199c48310be226c1998e7513f5043e3d385ed08ca03cc1b0885f0836137c262886481e703cc21e810f1092334c44c87eb0ab622c40a783b790ba1b5c451414f9f6a228c1db88b2821f10f40798cd3021e2484332410f8a2210f40798cd308fe106c0a786250d22043c4a285a38fe6219436b88aa8a2303cc21e80a50a221fb42fe85a316f9144621e80a90c1e1bdc7da85108c1f03cc66989210cb9053e0a7889688df108c237443d887a03cc66988ad1146108c241877f09362174365822b1bb6183a21ec7a7087a10fe09a82bb02760c5c02a848b05a610fa312c48308361ec221ec0f319a61e9c2148483084f135443e877f10a9043e423877f107903ce054810f08ca2ccc42480f306820d4c4a98249115a175470f88a281e71194437846511462ccc21e80f30d2222b44a0842710fd17fe2b28624821f043c456855b11620d4c4598423090602a4560886e8ab722b421188ad0906126c3658ddb0ab6228a087c10f0152125c49085ff06a61ae46fa8f03057604d422284510dee16cc7f98b850242055c0a98435072e0f1a37bc135057605ac18b89211d420b4c15285d108fe028c436868311551ae61a9865d02d51a0639587f28bff043c2ff86658bfa05ac17e8c9709aa22022ffc5110cb915ce05185d101e9144618b849702f112ee15885fe88df0ac42b9417985760bb2087c0d502ca05e43328ed7021e0d8607985ed06c2248425d846f10fe132c45944bb81e60c5c15d805505a6276a237c2ff0e22378c78388b9110e16e4158881e86c3) (ReplayFast.packedGroup 6 0x11e47b0904886bb1a1c6d243518b9616ac07d428d8312091c38f416980060a340b4817911f2125c31b900309962392146c28d02d202a424b863706a232742d58c9b03a10a3614682d505a205a405484970c6e400c1a881911c9a386c1174351a01205e2146c16902f2000c24b87250516173c4664169800620e409d847905fa05e400180a91ec20a3417e8351086208743c081690576062415a8c7e82d3120c0b443518a5238a210ec07d08620872146c41908560a0403e821d000638a43708803102e1e8c2b2853b11d1087629083490f7e148c1d3416989aa05a446e413b82762124146821d027602a441f88511e0e1c046ed83111e4a212a146c35105fa0a343188c971f6a0874242813b107a3ffc420435182760c1a146c13b060e0a3410e8485027625fc3418850851b04ec183884f05fa04ec4bf85b90e32210415d8ea1051a20f2183c0a9107d0b3e707833684f7376c6f48846844305dc3ee421d800604ec41241bf856a406209dc1bf000602a4419813b02ee08741108b3310de22cc13d88a284430d4c669863105fa05dc18886ef0bae325c43f421d800606fc419813b02ee08743a28952843b16f4451413b827606fc3f542138aca20620dfc1bf027605ac20d847f0152000c109821d0d0611fc05482ed07b908760b5841b08ca0ccc43b883b0a5e3df410e86ca842711fc23280030152084c3f987f90fb5084e1768213101d06fe1a8813b037e0884214817706a6029431884651efa3ed43c28858844304ec1a8842906b906fe09d835107de0d4c0528631000608840df89c7168e0bcc31882fd0b2e3ed464b88271056076412780eb060e18fc16743ef88ca000c05482ed01ca1f842148f7d1f6a214a1a8c3ef08ca000c1a8898310710d46054800302760d4421485b909060fc21a8c2ed08ca20a42428351093d0fbe09d87f1027608841f780a90e7e10a424283f1856a1464301895b0df10fbe05487e0844304ec00187da843b219411082bb04390f76054821310ed0ede054883b10521c7441843698e3a1fa21a3c82d1f6a0d1a1b0c3530c621e84096435d81521f8431882fd0e7e1c643f182bb1c92062415a8c8886a31b2c6ed831101450d3e3808f08868f154442b434390ee1f8439d802b10510cf63cd887a866720ec0bb87f2866320e40bb87f085db0bb441443059a8a16ac0ad42ed82ee1f8209dc13b083202a4176807d158603ec16482bb046e172c55d42ed8e9a04ea007c00f02b50b2603e800f07dd09fe03e87d3158509d64d5888a84cb0a0460e42558aca21b211bc0650f3908ae44a89f5056a1474803422191661ca444342158e32086c46141e390a6078c43382151e91078e46785d7033608e42b4413b83c604ec1108485128a12142338939117108860f1813b00061e5c41d41e38276000c17e81e31f6a18c44f6805506520c141568467015208ac11b8221115a1ca444042218d820884231885c844316e4110881f10a908de24182550b7208dc1324255918e3ffc46f42378b72207c413422b8bc2214c11588cf11ae17643c841e38276119c0f18485046e05a445b4237890a119c49c41e38276000c41a8003107211fc2338168827702a4001813b03c62ccc11b883311661fe445642378152000c09d81e304aa20d444d88b91eaa1c046f08ddb0996220415d831300aa0b4c4fa82371941095605480030276078c13f847f1666000c0c9883a83c72ccc43b882910de21c417b85de8277000c05482fd02760d4c02a81e3105e21ec44c82211135078e49f88d3129604944a6413b8276095417e827505763a8416488b1115a0ad428c81e30c950b262dc827f116e217c146c2b50a32319419b427f890a0ecc325427584ea21fc45682b1144509d62dc82750e32220213ac5b908ca12141ee8221110a192c2ea84ff0e221c4c43c83690d7a18fc03e83f1082617ec19e835d051904ee12a80030275099638c88e08277257417e8835106616e409d882b05763a844138259856a207a09dc0eb0df219ac09d883084ab02a4437887110ea11942ea85ff10d908de05585d111ee25ca115c86f10e2049443342258ea21662110c5b90562179a015c48502ee0a142a8802a83ab091415a81d4840f0b4479a41f5862218ea0f8c51b0dd104c6098825483d3209c2a0883083cb01f441141e38baa401a0e3c96f10b1065e215877e830b10ac43441798006039209dc481093503960548828814721b470c887480970d3c1a18dfd0095006623b8461075a1962001c0e5062e000c2fe8e4102d5000e00c80a3000611fc0548845107e119c18b89ed0326214200cc0e50146029400180a9062e006409d89ed02f2023c1228b5282f3317c23f8193114104ee23f85ed10d63ed4211894510ed00661a080190c620bf42118c97025713543f140a38146000c054883f08fe0d4c428897d0325028e051800308fe0394054812b04ea0d4c21185d50276178444384d502f2094c2188d9282770d4c18b8477026a37d415d8255089e168c07a82eb02763c020bcc5d5084627bc26a871308721af480b835f115504ae1a9831708ee17b443b84690846135443381351bea122c12a82eb089e03d40d0811d06a204aa09dc11d06a2143c095cee5080d00661a0847f0fc2064c3f940178862115a001c01900060394052847f014604ac454889f08ce396421184d50936))) (q (ReplayFast.packedGroup 6 0x13540c2842900fa21bc3a38533031e21b20c6c0030a0e04cc41c888500561ecc2418fff10c504ce001804504b6023400c850709060124099882b1ffe209a099c4670006120c283892b024e150405586a101ee04cc0978110829f120c49084268093053c43d40198c0a026c013847b0aaa0b1c32381ab1e5e188c2ba86ff063e077419588eb009214a4078800d00122b541e680d308a22e5c00c89210a110236022825b0a0e076c25887b703560ab44158781105e120c7a7851914361c4426a85b10c921064479843b0e8e02342998f5d10610116283802b105220ac7b980450faa0cda0bcceef10b505a615c819e82772f7c0fb412b88da0fca084c489058103b620c862681cb0f2480740db831a170a036c58f00d902a612d821e809704242d6404584b60c02020c6050a8900462b2801080571ecc2f640038056000c0228041104a121406d804b10a2039405440418056000c0228041104a036c4c440a9893e1b346f18e2b060d0106022813b000602a403e8431158603ec16482bb008209fa054c04b00060a0401580a9107e211c38e885081cb0884412404b8056011402580db88ce2112025c0e50096036c0768631189d03b6242802b093e1b2c6ed89171bd2243a072c04b0486036e015804b108e00ac0228845075202a441f82fd0d8e20f47da8055109e21040fa80d182ce02ca025c00300562092022c02b015220fc0258851008a3d54385866b0de2211a022c13b0056012c4288003104a02a441f8221008a210c38e8846809700ac423802b01b61f740258353109e000c068882481b7012c015813b06a6213c0018825008a210c21584a104f61b2a025c02b02760d4c42782fd000620941108045108610ac423802b0006209424280a9107e37a42b287170cd2059c02a80b31081011606d8ac28057039400180a9009601140768469090a04ac0b485250e9200aa0b4c4850a4a1f9a095c4690c160bb43fc816a81db04ec076804505ee10c423482c50e02376c025860b01ca192c0b54045809603940018169008a0ccc0954045808a012c07280a902f206fc7da81c708ce15444a841bf8c620bf43f0877905e60c540eb8c970fc505e60bb8fb50fce1fa436387de82d3012c02280e500060d4c19983530257090c0b5404b827603b421880a90095036e03e843106920e7c06d83a6814701f42188168808b0394095804508d2028c3f887610055028e27c87011bb61e7c242817705090116095860b092e18dc09d80ed08620394054807d008a05a425b80a310ea227c3c686b2814714e427c8cad0e02376c1888189014505a61a484e2825704ec07684310152125c09588bf0c6e21dc0229008825704ac072800302d20cc412188b682d304ac09d80ed0862039400180a902d205e4068886d008a1ea20bcc341130d05a60bb800b0c0d04ae17e813b01da04ac076807d027610c407280a902d221d444f88a905e61b1c4318ea100aa0ab44428189049e3d3c0598711024619e4133416981ca0c44076807d015205e429d8931031e21b442d8ec506a205a20c7c3111dde1534055870882f3225c02a887b0a32091c7d441699c521e943d1412b85fa0872076c003015203b4095828103b221a2095c0ed08d2182c0bc80e5090a000c054812b093e1b346f18e2b068504ae0bb836905d903b60b48179000603b43f2889506a62224233834681db02a400180e502f205a409580ed10ee1fcc3a584a103121b4432881d481db05a40bc80a906a6063c0df818510d601c4122808f01d906fe09d847905fa18c41b585b1085612840df86ce831f02a40c787e0825705dc199834105fa18c464b842b0255078e16f8000831f06240c7417982d2000c0548179050221a40c4818f112a076615b888e831f0bf43188ff882f310ac0bc818f03b211a4072848515810766072874b0456175445c418f82d202a428e817910ee06140728485128a21ac0c782ad0576219c79d85d7200d063e054900f027603940be818f10a6076411c872d10d9063e1948593062a3a8427e82d502623a920bcc1690276000c05482fd0c620d4c23c8fb500aa39241b585b102f210ac10d871910a905e60c2886b08ce078a0b4c16901ca000c0bc82811126094c13a417982d202a424b81790c3a063c64e81910b56002425a8e530c6e15620bcc0a902d205e4294821482f321d443b8869048e07c20b4c0e5027602a417e84791ec205e40b4421583120ad471488930a3a320445b85d50abe32a20bcc52902f20624714889308561ed20bcc529083238a444988a9116e0f841af859a82d321d44348517048e094443640e5815204ec1db8431008a08540728179000620ec3ed84cb10560ad41228189057631b2072c2150276000c0b4835315c6029431880e508f20bf40548f6104c90ede001882d085602a40018829076e25a441d85b71c561c1c0dfc63f037d0ede10a8169000602a417e863106a639240528ae304cb06245a64215815204ec10a8431009701f456180fb0592012c15d823715750856001882d00060edc0b4813b000602a417e863106a611e47da805506520dac50885b1042a10ac13f826511a108563c0821503c505a6001883907ba05a400184da87bb000c1ee88388097063c2e58d4500950f760b4813b000602a417e84791ec21ea44144169827605e4001816906620a2c19982fd0152) (q (ReplayFast.packedGroup 6 0x268a0e1c9b5038629720f4c08301de3f7a024c4870c5a1c4c38a86bd0c82012420941dd81aa0cf20ecc2d10df9075e001888283ab000c45e41c7800622ea0dfc00310c100160018861110622f400288728373019c36241b389e20b9c62641ab80fa14a20d2c00310e5044608880fa833f1aec77741998a9606cc3b3857715a1065e0cb88d50b6a236a0cbc5b70ed1064e0c9877713fa353c2f88dc6832716c433e89fd1b7217dc6a840ed91de03b457c87c6831f16543ad418d831a33942fb8d12831b17d42f98ce2830b17242a48fba82ef124c3584125862202bc77740b381d22cea015c003153900660018f9280172b346264003801611a43058003003205ac0158f73163a02cc48e88668057002c09280190c1605ac01585ec824b0064001860b031a04947b98b1d05da1a040bb84cb1055049600182fb0032182c0b58469031a061400c818d127a000c17d860b02d611a43ed81250fd601543fc85d50fc6178417682bd023e28f44f3412580321f6c00182fb0c1605ac0928730830b05dc02a891d105502ce00c860b005605aa005c18d0906002c06a818f0666000c17d8317030a0c8c2fe80551baa108c2ea82ad0abe221c43b830b049e1bcc38c80b31ffe1c4c2dc812310ca19fc31f88b30d42076c144860112f606e428e8295086222520c7c197092e064c0018fe5117e063c4324193801603540c680030326066458e81db1d663dcc2f085fd1fde1dd42ea8d0f01ce03a45bd900d165d066600180d50bda066416380270bfa16c40d2819f10c506962ea819f0a32216c1258e14833f108c12c41998906066443188b71236227a0ccc293084617540c787830d5d064e06a8003031a05dc1988835031e24f458e81db1ee620ac7f787811239002e0c9800b032f18c418d8002832700643f9400b8032002a0c7c3e9066d043e2ab810e8017002c3f6418d831a000c00c83d6831b000c17d80550f5902b63fb80ad119904ce3aa8132805711a401540ad816202b447841859fb6000a0bcc7e9016a1f7a0a7c5d5186104ce40e8806824f2f145c48411177102a65e28bbf08162ee2046cf271d8d017e72b8c9900ce05ba024c44107a9011604d8622805711fc0c9401980060064022802b1ee6017a015c04900060064022807d01f6026c44b848110b2327c3888de3005620bc28381bf1ffe21ea015c07d01f6026c0158f551f9e2282024c0491ee6000c00c804500bf2b0c03e80fb012e076c04d82fb0a0e3b1402f856f0b2616440ff87050ca5017e18a81db019a295c202851f044901260228ac3015601240f4846700be214c2a083e1015221b202fc003008a2b0c024807d01f60244069806714ca120c233809704b6017c24d84190e6e2aea02fc6cb1bb6000c28382fe8093011403e800301f6024456180bf012e07b402487b308ce141c0a740498862206a022c0190006011402f8049011a222c416828111120c4430c84670d961bbc5698960811b000c00c804500be012404690250a0e3ed443d8c5f09a902360018019008a017c0248467000602342838132811b00647da8467000610ac26a85071ee6221c38e88668093012442c9025112e20bc187878f0ad602d477140498092120c0018467011a119c0018507024e04ce43e842b09a9049e2338196811b408c28384d510a9017e0018019008a120c01587b300be215c44588890a823ffc0558f0310f1017e00187b3003201140468cd30e9a017c42c878f112d023600187b30056120c02f88591ffe085a02fc42b00061ecc015848308ce017c283877f024d017e283892a808b153c0d280e5125a026c0228e67050603dc07d83ad1e41012642b888b105a0a042f18888808b153c0d280e50136203200cc0030a0e01144428019117e125c31b832909960af443a4045808a006400185070092017c42a8887059e3d5202fc0490996023402480190006125c31b8fdb00bd023602480450032132c432405f907612147ff4049808a006424b8853011a0124242863706520af443b853700bd03467e68202811b012402288530032000c28384970c6e06fc194809b057a188c43b886d030a082a024c045000600ac00c8507107620a4415896b0151011624b800305f61c9400cc0030a0e034400c8885068a22da00cc0d10006141c04680190266012423383ff0c862a8200cc003011a0064068804510a60c941ff8896811b0344001850703b612c418a808d031e06ac156848506223f9c55486cb033227ec43d85d71e9e093c14340d18006141c0c6848501a222140bc8863033e3ffc43a419f9baa0af405482db024a27c445841798a0e22147a787150c821c4c33f85d70612076c2588f7303560ab443a889f049e02cc1448167033203342b183d9115103460e38003033e06342428507009203443e6812681a30c4442a80d102f101260018019090a141c02441c7833e214c0018019031a141c0df87cd10da116c23383e0837f214c435889710f608cc05440198136009c2aa8647003209b437f419f831a063c00181db035605942838497038e334c0df819e838f076c0d583151d663dcc28387470a6601bc2e684cd009602f424a8040837f121418881bf10fa21fc1d98e18837f0c4405984d502ce3bbc3a7419f912e21ec2b286d909aa146438a84290dd622641028584831f000c0ed81ab1ee6141c433886b08ce) (ReplayFast.packedGroup 6 0x22fa09cc9351dc904de4c9804881ff16dc2dc899481cb15ec014831512be007c07f8299096603340728501044a1d5a072c57b01c903fe18a802906460b54258857b12be007c259822f034203962ee84b90946148c3ab40b7979e0c54014895f10ee2f3c0148e61105202dc43a8519057612c40248539048e09541e240b7877a00a202bc4330c4601f400780f880532f3c0d28bcf016e00a41e480e5209207ca014c21b0592265c00f85d1062a015c16a80290e02376c07f40298b8e00a41df40578e02376c05b801f0ba20c54191805701ff27d411c40b781fe02dc16440ff8592030e5e78293009102ae23a800280af030c05580ff02721e5201ac1d1193a015c7b681ad006902de3058fe481570c6406186a1052e0efa00fc2bb179e0c6405b83291d4212c416982d505fa0a9400f8e81024602ac02481c5026e08e427386610e2e192c12141378c6a07241458829026e21b20e4c83909ce198438b864b116d07160ea88770c6a22fc0e28565026e230412382b519d107164898189048e240209bc2351bd102de19483191d420b4c15182a5045202dc045813711ee1ffc07840b7979e0c6475082d3054608a417d880905fa0b5c05b863503921b840e241c99d420b4c17e82fb06320a8c11480b70c6a2f3c40483af02520a3402441c5838a072463981cf194d07260e481c11a3d02de5e783191d420b4c151822905f6202417e82e104ca0b5c0e682a505be02dc294839b06b90b7e404826505be0732170cea105f60c6416982a30452164c17042df85be07166738d4d038a320a170cbcf101205f216fc0010382051c73842d78b2212da047c215011e086a167c08f0091015e02b8cc2841b331c6aa820d19d50b2600181d4858f148c3df85288583000481b8ffb15f5094e2d78afd070e0df46ba41ef88061b4c26e419f888e1c3a0b6cf3d0c190496205840d18190426769806b0c2d03ae22486a4817f112434c40bb83de0122051c637125102562bd80a3000618dc80183290abe025400c85291b91028e05185190ace398405d857b0aea14a46cc40bb940a02ec05f818b025e07b43ff84330c2e02be02180fa814739842bd85751dfe216c2b285e10c8636aa024c0a30092209410f80af10923bfc420884b01d63b344f740af843e01241708824814701244128eed107d012602488490146210479d87130d7a105442540a380922124163821f0c6621442368bcf0581012642582c7043e0b7c1888f250e2e198438a8641043e10bc238849101461f7430581f3109e211c2b28049015e0494421816d07b621142068f4704a60d246c7844f09463da419c40a3814607cc42740a3843e0b1c05182bf05e21244319885105ea20fc7b982bd107a277c38986bd1096067c4248023021210540868123124621020cfc84b01460b1c10f863310a20bd441f82bd057e19d416b40a3859e028c422807d0622067c42340a38af60b2442182e501462122172c2c70622212c79287111bc6087c77082df8c662142164c31105910b5e4218049108d003e077800e858f07cc4278311043e211c26782c710850b3e18888430593211c163c84b0093175402441f3843e0b1c31a81f2858f087c31a8849059e209416483151f6a24a41638850859f087c31a884b03160c5c30481231252214441f82f50ff90b2641e830d043e18d442484cf10860b24428896306a625dc29988451082211c248846b067e175c2b583b50cae18b2164c21f058e0af434442c7909211b4160c83f0ff2212a15bce63102a013a149c1c705160692144c21f050f06240d242599f3a19ea129ca3708a21582112c4b51f2d060672a83aa82bf211429c88a08253213c3c6889e81b31a144b18253044a14ec12c40818dda0a1c0048334805b0a4c15d828905d2057c18a80d9045e295c03284050bca141419a802d1f16010c04082810d7d036606c829305760af4144815f07c60fb45008281025214a404a808114b61c147b8412982be0a24149831505ae0c9c15d83e307da280414082bd0b2602040c082c081b30a4c15d828905ae0b1429482b701b20f8c4e540d985ae0adc1498289058a14a44d382bb05d20c54117812901b231342eb8964856f057c14482b705010206040815111890366149828905ae0b1429482bb02c2058c06c42b785260a2416b82c50a520aec0b08163056e03660328405004a00b419a8f8b008603644dc42b785260a2416b82c50a520aec15e82b702a22664160866f00ce1cbc72942c58c6a3b12160c9990e0a231215bc455089a12a20c0c05b03010a4e18a866285130b5c18a832302c2058c1f582bb05121e64060802d066a010c3768771009d0a2615e816102c60fac172802500ca0a1e3768a0b137d02ce00c85e104ce15740598d2e850b0bec6a4428389ca13ac2cf427fa0363b1a13dc1450a69069e03a81a683630e6401e83588007000c0d8427580061882136c00307f90256001809484cf000c4ab426580062462108c0030421096e00188c884b3000c41042538006204a128c0031285090e00188b48473000c41b42338006238a115c00311b1089600187fa8443000c486421f8006213210ec0031121086e001889c842f000c457421580061fba105c003114d0816001892e8407000c47641f7800625520fac003128d07c60018926809315941af84250091070e0e181c50396)))) (q (q (ReplayFast.packedGroup 6 0x14a4076409d86be008200bc7a70af602c4305816b042a005c06d8021063a00141368dd5160a3ab42f0801900f603140f681730cbe11142288547078e3a0c1c68e9104ce15746c88d87081a303a00bc0170a9e149c3d39039063a027401b890b013e006c2c0409d8bc200643d3806d0429005e04e81770bc200641a980170f4e085418e800500da051432f4017803217843d380db00423e8400280170aba099c6d6409d81b600843d3831d00120d2c01b809d0c2e1d9c32f814908620b0c10a83531f4202cc13640db81b615ec3d381050a4e0854058860b000a09b40b585e10032082c1af8d0101d2039c590890b16dd042e0a7806d80da3132082c3730f85036e1b987c30f4e281410a835304da05ac00c85e104160d7c5de80e11a0103461d28253004103061418358811701ac36240898742193c01040118616092c28c8011041502062d98abe80ff1f84167886a80570b3c44c4021843a008444a897701160874010860911290086015882d00423bb44344021843a00ac416818b0246223c77f802110f100ae4478165050200ac5c8887880570594140888f0c160874188864b0baa1c4438b8ddb1bc6198415d8faf189a048c015888d085e05640ab82a9023e21a409c85b718a200c62068c3e8057223c2ea8c4d0052182c1f38023069e3b8471f810d10d20bc413b40058a0e0014136400785f63f2436d84e1026d001617d8055006200ac002800700fe01dc03d8081062e0bec191900b028a052c22786a11d82042c068408180f60c5c0028007030e0bec0ed84b10eea03143ac900b1fbe1db40ff87050ecd01fe002821500fe12c42af801900d901fe0eb802b0dba0c5c0df8005042a0bec11f819b0646157c03f4031805600c4283831700be001c0fa8187000a17f40fb835f04a2176c2f08d7c80630bec02a802b030e00140eb8215055e00c4104823f03361b742f0807f80323302018c3170bfa0bec018807f0bfa17842ec806d965e03a46874031840a07c421285d900e214741af86010caa0e22015c2fb00aa001410a802b000e061c17d81d70a3215ec11c81a5056a18dc00c89f509221c4c38a8a1b0c7e1bac2dc844308f2085a015c239000a001c0d282b5030e0bec0e3863100aa07540eb801913ea12442db82f50e223ffc33c81bf00da09a2003c0051ee608542838eed037e08fc0df81d70056086410540058a0e001415e8f73000e01d40d185e10032075c4f381be800f000c0c38637000a0af47b98eed000e00b457b4007800a375416e82fb0a0e15ec0588eed1ee60af40c385950b2607640ff80f9005a02444dd8153023e09c40eb82b3037e08342da8216800b141c00182fb000e3a84018857b079202c453480048063000c31b8186805b03ec07c809114c9001e00181870c6e061c18f850705f60f240e181db031e00b400381fd03fe025c2a4876f1ca200c4026863d074100c60c3831f0386076c17d802d000e07f404b850703fe000c3bd81850b2213cc0c7820901aa079c391857b006238ec58381cb000100c612686730cce27048158adf166a00c4576402d83b6141c0444007800e070c0c3831f0a0e020471c800703b60bec7408a57005a12d417780db032902060e181db0f66141c2bd80b1079229a40c3831f055a0bec50180cd010203042b182ef0222041439181550832071424883110c561c446f18e2b03490716101822b046612342db8f0e8387141c2bd80b1079229a40018004830f0bec76281bf05f6325c0eb8329057a3f6c0d2865b0471047631a84ce81ff03fc43a40b183aa04740e380b106ae01243c5808f01aa029431882fd1c9209141448b488163071c1a981d4805700ac12d80b10405023e06a808e80db076c18a82fb030e07fc4ee828500da3fa431c876b1f1a07a40e182ef0e721c6a08ec11d03a9023e167808f044106a61088214823b000c10a404b809212dc0f1404580960c5400f81db006a18d43e882fb007e3dcc219862300fa011404b80f91ed61e640ca8237073e095c0ff84bd045d012e0ed801f062a3dcc0258089838a39f2025c035009a3dcc18a801f03b618d43e884b105f600fc73080f9005a0304177804b011204740aa810502790476391826b17ee07f2044c0bd03b6129425380fb08c2026c04484bf072100fe2178035007e076c31a831501ca00d431a811d06e600fc2948f73009a060c12984550352071603c80ef0eb1047601f81db006a18d418a801f085e1f44072811d00fa40cc3b181379e8a033208ec315006a18d401f81db12be0bec7b9801f0fa2178421784711cc201341408529189a1c844d382ef099a0f7c2d380bd01821d02072c97b055500fe18a803f05aa0c8c0f082e308e200d431a8e61003e10bc0cf80e500ea09ea072c1e101f203ec060858703ca1f0c29482530117178414080e4807f00fc23880350c6a0c544af801f1ee610bc0cf8403080224d427785c91c3a295a01fc03f023a022c18a8f6f02fd047601f80f90182022c0bf40f19b4a36ac2bf8d0e807f0c5401f811d01823dbc078411d862a007c08b811d0f323e3201fc315003e00fc82280a7017a3e3201ac329062a12b40a880f912523acc1a8801f006a29542828772806b0c54494803481cb053c62640b78b6e16e4459402989722a1a00fc31500520aec34484b101ca02dc4af801f179e0d4409c81370b6e) (q (ReplayFast.packedGroup 6 0x39c07080e90bc20194093805d0b4a2b5c2058adc80cb051406a816b031e17f44af8329062a01dc37d8ac70aaa18e202dc10b01ce03a40a28031000e035402d806500c6019c0ac80cd159603445cc81ad15910336033806500b600245c282fb019e03341628e1b0e0603420bbc1770be217a45d9417797b217dc5da417582ea2dfc5b681c316cd05d60ba8b65038a2daa0bac1cb03ca2d820b9d01b0325042e0a285e114da042a0b7ce1b06b100c60188433028900c60188145800a04d6122821e81eb17542fe403181ea042c53681350d1203d408585e100aa0bec6258030826b03d4085855f14d9042e06a85fd02d60ca42af895f12ee313418a857c81eb039c07080f502a21a2429480d502a20ca42fe8633028e10bc085813517820eec5dc8127038a00a47488bb6826b00dc55f410b9d5a2d645b98b3f00b6042c5b481c508222d8c5bd80291d21042e729901b0bea2de207ac0e101d2001c07a863501aa2c1456c8a8301063acc4ce40f581d214a40958b26818f03840748ad8810335a46be81c9165d017e62381ed186d006630f8088800f031c02f8019000e0354502811d0101039607281cb038635ba072cdb9038a35b2063c0191dfe178408540c5849608fc12288fe80bf001c11f824b10c500660028007009208ec0df40078032001c0e3824903e1001e18e84930032375402f814503b612c400380e5018d017e18e8dd502ee00342e980c509263bfc00c80d500be10cc16183eb01ea04c60528b04821f1f443708fac81eb076c17d800701ca1f441d083a31ed5017e06a831d12be05ac249801900be14a401884b1018f01dc5cb80d0806314a41258245122204ac04e8c3c8033035400c80310d123ed42af857080630064018826c817301dc0aa4031826a02e400c80d5035200147da82bb01ea122c13a810f02720d9413380308173006406a81a9017204d40638431026200147da80f504ce15740148c350322070460d4131857602e2063c0b901aa3c0c06280c71bea11142278135003206a421a817f02620bac15d8153007a101c7da813901e902e6136801981aa039c0ba8019000a084200cc17501ce02e406a8017003217845bd8005014902e6101817501ce03a406a831d02e61114227816f018a031c0028dd51f6a0aec07a848b00522e0c14e81a10bba02e40a9817f09f6099c56740b9829a02e416c83eb0d3d080e0ba80e7063a03540028fb502d608440b7820d0576122c0ac836501de080a108c135041b005c00c85e1014a2dea0bac0e701d23bfc0bb85e1029e2dec01b8b2e828b124c18e8173028a05d41088f4682eb05d424981450586395c239831d02e605dc2948eaf028e3a240218088828b051410684f6828b03540528493063a05cc58281450d1108460a48688841b03540528493063a05cc1068147160908360bb80d5014a039c7448b7100f607820f9cb07039a33ea0b1c00906b1044602b811082970eec2dd80f8824b17540b540ed85ee012204bc7cf041501de0a8814503e6052c15e820500fa058c08e80970fe2157c092821700ee084428a818501da12b418f8321033e15841ce87cb08a60d342d38f2b05de0fac04380851d59049603e811d057a05440928633099d04960b580ff0aba364420f88b0812f07cc102851900ee025c03e82bd028a062c15d8151055a157c0a784ad0c6617f42ae820d0b721f5a04bc1f3040a047415e88750a3207cc04b8633057a05140c582bb055a01dc437882910ee3e9c4334097812e07ca03bc20500ee01f40f9814502a2052c2af8217042204941e787f4842f0e343fa420d90fe20cc459849120090816095815103e6157c1dd82050a52051415d8125042e083445b42178a520eec09282118bfa12b2106cd9d1a0e09041238643008a1ab2104c5190fe108160f9815114dd058e0b1816107d500c6628803117e5080e5b48b71081a2cfa0ffc1e10256362a0fec1c51acd07e66518c93038632320b6c16d0d3507de67b8cff0386344a0faccf5039633c20f9c2bd000a16ac00082bd050e07c6002804880430e0c01041ef8a3600820f6c385004107961c0802080e301c401041e1884a00820ecc41d004107461bf8020839b0df401041cb86f600820e4c379004107161bb802083870dd401041b3870e0082095c51d00410496092812a8047107c01140d98a6603620b2c39502c903be077890a8363141463e41a389ca06c207ac31901e9066e004841682670eec6ca80da815b04cc056418f8bfa259c0b54187852a10342058bfc824b049460584111b7106160d98a3e82cb10bc204413797f20a542078d008257300c6c0840f1b05008e011812b0b6a11b415f86b71301044602c82791ab20fdc2e282630eba37da082c5990eae1fc2059c08907da1672055c5e10325009e00180270c6600b404bc1510959024616380da804f0244055802701b6154c0018f15012e140c2914097804e02440018f15073e02ca048c0f9004e000c78a84330b7601be29480888083006c00a80d2805b000c3198328804f03ec0558105004e0c0c29e80970082000c07c819f03de00b408b8798805b041418180410156000c13781f91d5e00b455d404181560c0c137853300de0dac0138003094a03ec048853d07ea0102082c0ab060604141fc8f390a7a03ea082c00301db18cc25640db81da0e9c01040b38042) (ReplayFast.packedGroup 6 0x164088820b02e214a40f383670dca131c2ee8151020a1a5409582a7180e35d46668bc10d3a366203cc05901ba04440878089029a03740888059021e022408a807902a23dd40be411581ba04440878089004e131c06e81b900b2080c0a882fb008a382c0d382db152a3f2c26c411183823bd42fe86450776365403ec5d503410166088852900b201f2088c0590b2a01f6099807c8197052c03e405980b213ac11387430222032c0f3832103be12da065c595019504466f3874302b5032e06580d0821f02bc34740f795ca130c3ec8af281bb1654294407d80fa088a065c645026502f66fb901a816b162c3f84093809208f43ef406184c2018203ec07d1ac2070c6ba407d8446072c0f28d5a80eb05e43ed406582ee043c5d6402d816a01943af85f101b9004e2ca86e5133d003e03a807d1cae01dc01680bd0ac605b400781bf0b32089c34b82230196073c07b400f80ee05b40be80bd0ac601dc016800f0462004c03c81950b5612d47258319056d004e03e8077005a003c03a81731cae05b400980bd0ac6111422780930446032c07b820f039e1a5c2cc87570ece2d0c7d083d103b224da049c07700f201d4088809b012614b408a82f904e505b603b807d043103de69981c31a6d02f603e8077043201d403e8e5702da01dc016800f00ea03940fc8574805b075c0f580f7005a02f403a807d1cae15d40d5816d037f07fc1e8416d9b32363c0e58d78815715e405540e583d6075a01fc1e3009100b60eb81eb02e601d40f680f701a601f403c802d007e05b2016c07502e603940f680f701a601dc7d0802c834b16ac294817c805b01f403b8219005a011425b85ab000206943ab40e582e601d40f680f701a601f472b807700f20864016803f1ee6007c2f0872101fe15740b6800501ca361a0b9c07d037e08cc0e981c9030601dc13e850d02e508ce1b681be838306e413e41bf837e08ac03b807d0306074c2268d39000a34140e082239abe35cc0e28d8a8383070400082230ec906fe115807700fa06fc0e581c30306001410c8d6083f33a8400f8f89018d073e0e081cf03f1000e1de8002845f1b0c00141118222000a0b2c165000508b635a800282db05b40014045808a000a01fc03f0005015e02b8002806b00d400140eb81d6000a0cfc19f000502fe05f80028307060c001422b9e8e000a114c60d0005088612e80028317062c001402f805e000a10fc95f00050876502800284372ac400142198d1a000a10bc68900050856257800284233abc001420d9c7a000a105c4a50005080e217800283ef11c400141f58866000a0f8c62f000507b6249800283d718d400141e78c66000a0ebc4ad00050756255800283a712a400141c988ea000a0e3c473000506fe0018f4700ee01f40c181bf03ca1a346ba41bf800a356a05cc0b902ad06e62d480270dc906be2bd8528835b0a3c79e41a981f603e406880db00ce0f043628756834b06741e941a19ad22cbc0f68d9c832307445974189815e022206ccab501b1061e5f18be508162f820c2c42d000505fe1898dd900a9030e2cf859d01f203ec0dc80c301a2291c218822682bf322c561415d89a633820a2ccdf035e32da070cdc5015f00f4057405b830a049c070805a820b3adc7c38a0281af035c08241379a4634642fc8cea8167035457480b2826b1c340cb85b50a6102d640880b5100104a60ed87350459036606c84b71b49049e0c38136823b358c6cb81c51aed043e5e685eb179503360668c3681ab03546b540218042357c58d81cd1ab500860878021039235ca087cb1f03862c92085cd631aee072459440cd95c2072461c40c38b3a06e404440b183c22baa051c56504b1025e6bd8b2d0392359a047c1ed1651017e09480490a76057a00bc05f15c10046281827c800b2f7c22580fa8007000c0df820b0ad61234002809703ae39bc38a8671000606fc3c980488007000c00880170e02376c04b81d71cee082a008c003000a03b2001c09703ae02c40ea80030022085200bc1f10c160c5400b81c7065a028c0d24017818608e43d38215011e025c00b40c3862a025c0eb815d1baa069412782b10b6e38ac74384371e761a2c38881eb1f81025e34881d5012e00140614097819a025c0248bcf0215025e066801f037e2f3c0d283c914d238ac04b8700819b00141898dd5034a16dc02483131baa069410a813503120aec066410b834a079c1a8904881d3078428c8d1281bf30e461b81c5188d035659881c91afd03360008c9d0b5637f44c28b1103a6348a065c1f703ea07140f28cfc818f0b44782408f81aa08540a28005014a023c5a94065965e037c687405b80b601942078411177501961dc8b8680c3097c5f5405b977a2f342068b8c80272efc5e081cb1771001e02d801300622e6c00380d51d363a4c5828077027a055a009c00701aa004c02d8e9300c225e4582406181aa001c0a2801300b6047403080cf01960c54043810e80c3035400380310026016c7498b0500ee033c2588fa1060a05f202dc10b01c203a456c805b02160384018807717562efc2fc8bc080b7042c070805b00ee0dbc5d581b51739016e063810a8027042c07080e9028a00c400a800900b6018409082bd0d120ca431980130a522f442958b5c8027005400983eb15b1018608580e101d201940308ad880cb00c40a284710216))) (q (q (ReplayFast.packedGroup 6 0x2c0ad8159020204f403580d080c7002c15d815901a2391c1b2817e80af1c8402b405d8016036a025c935032500b625c8fa28017000c02e806300160c4c15d869111ee00b40ad8055179e05fc17d81b10a520194052804a80cb06140cd81208017018c0eb80030a5201940058dd51e8a02443828aba80170c5418f800b02b10196001805d0d25018e28080030052148a02ec50300ba16840ac405d80660424019838b000601f403c82210a060af405c901506e1015e07880ff0dbd00660988018803b007436f81350159014e7d08004805f1f8c3ed8075129100160018041179e000c2ba8005000e342a002c02f00060af40168eed019e0ca40f38bcf0aea0014029852b00ea2ec45e985f71791014e6ea82db057a0ca40f380030aea0be40028dbf1aae17e42fb8dc31b963a147d240518bc2345c67485f11a55010676e85650ace216a017c02f057a000c2ba8d3f0be2363a017c0030baa0f42002c00504060af408d8df705f2047c05c81f7042200bc5848119091d00be00282bd0406047c0eb80b90962141c2f0800a800b00bc08f8203008201dc0024041823e080c15e815a8067000c294402f8406047c0cf822e805b015c010400b83ea015c017800b00c627147bd81ed1dda0c5c115832305f6029400c8b05000e16ac0ae80008033079c0f580d8801700bc02b85fd03ea0874016815b020204f4035806903d607d42ba839f09ca056c10e805703ce01e4291800b06921b94054817b0031002e2ba810d00ca02b405a85d50046002c10981ba805f015c0fa81eb0aea00bc55a80f31b5500be0038e70805b015c2fe81f5017e0174247801b019204fc51e810701fa1ccc0f381eb07320e4c5e3822f005a0ec4106822d013e07ec34b86d51c0a000480d802f000e34340c38ce100660512017cab500a500b6050817b020900662ba80b501e2175c01688c2802f1fcc16788a0802307d4007815f08b2034c020812117350016010815b007a0b32001c0e50022001400b80b70005005e00b801103ea07ac04a80190b39005e00b8011000a07d410181651b2a07ac10b82bd011a00bc02880a51d121c3404b40178022005c002806d03e2030a036c06d000a07d4101808915ce0b2c30d80c28113004400281f50406071c0448002812b004400281f504060d8400187c880db00440fa80cc800b0014008c151042d001603681f504060014059801103d60352036c20303ea03e407d809901360252001c16b0baa020400180c100d902060fa80f501c1000e05e81f50406000c10b85e1057a020405d870d175e287428286de8187049462680c18006178200bc1f501ea365400b40bd83ea080c05b855d203638dc7728217057209fc0a780ba816f07d410181c703e202260cc81d480fb079c0eb406180c2329203ccfc31cd20af405e405381e61c346e5405185f60ca419382dd1ebe1d6c03b84e103ae07d40b2838f01a9013e05b886f0b6a21da004c04300a200240a48203011232640a38baf0bfa06f414f804e80a332640a380788013010c04481470012014407580f50bfa1784027c5d50175002604481470406071c1aa812d001212d40a4804f0e790146044804d0292051c1018baf0d4606f4034804f098212d41f2835908c207b439940438112051c10180fb00860d6425c83e517be014c07c804d00c626f4028820b0086030403e405380a612d40614089828e0222070cd951dea0682044cc990111030e0578358816703e404480c307da01642cc409d840607d400280f90a5202240338e530372143401387210341026e0f580c0812b07ac059402783ea009c04d875701f20fb404481f501361d5c2bd80af02dd009e04a802703ea026c08e84f50ead026e2bd81f50a51009e013809583461d5c0fa803d06b215ec70d402783ea009c2ae81af0eae026c2c18d9b188e05440a38095180e065c0b38787033a2f0204dc75709ea026a013c0270af607d40a881a4811f039c047810b021e10240e38dc500862b44070809d03a90386594808f1aee07346c6409d81ce023c085810f0812071c6e28043079611745948aa501c235dc5ba8c4901c61fa404e818e821f043c59481cd04063632087c08f1aed038610580e101f602bc1fa80510d4d039e0478b291b2e07446bb408f9b2a039c0478d9681cf039c6ca8d9681cf2ca46b181b31b1a039c1fc8da31dea3f4a073ce5701ce38da07ac2030436395c073c4b502c503761cb844a819707d40ab40bb9b3a06446be409b81ce341a03ec52900f335fc59881d11b3d0086007814b01a201e4592802109ca341448f81b7199501e607d8021015e052c06886a70136089c0f98079000201f40e680bb165101f605d8d7680f3008426b80fa8043032c0078011004101ce767812880b301e464c807300f201640a380f50d1e01ba039c0f500f20164101814715ce03742fe810f04062b9c0a38073022601f206ec0f500f206e406e8053031103d62ca807900b2080c0a38ae70112044c0d085bb01f203d203cc1eb00f1041652987de81cf33ec0e28cf281bf366c0fe8d7a80f3044402c80790a5202241018ae680f304140f48743022201e429480df022a35d45b98d0701ce1fa404e85fc822b04cc0e28cfb022a2da2099cb6319e604560738208820b016403c8111040617f45738105021f02242708e210baa0202082c1e7096e) (ReplayFast.packedGroup 5 0x154003804100a100160058077001e07b400880cf14a640e400985e10626015416982a1001601dc00880050026178414f80150a0224ca00ac00b00ee0ca40098011000a079c09c80030bba00b4062818d026d004e00580770652003c0f68011019e294c01b809f003600140f38013091e05fc34a85050095004e00580770652003c0f68011019e294c01b809f003640e400285fd03ce055c02d812105360dc449a822080230c54000800b00ee0c8c2588fa1065207b40e3800f03ce000c00980ef040e031c259850b1c3638740c085c90021004e18a8001001601dc19182d509623e84194845103ce000c106822909d6389c27484a3044a19dc2ee80119dfa064a000c00b001e01dc19481e70006004400081ed14a6033c7d084b1096e004c22f803e8027399409c8ec28023002c0078077065217f47f480a503d20bec10e80550bc2001c247812706da39c2000c0110016003c03b83290bfa000c000807b007600e429480590402055c00982cf113e092c07440138016003c03b83290bfa00640ba831300aa0b4c3e040018016003c03b83290bfa079c001800100b21bfc00981e100be2e02009c00b001e01dc19485fd03ce005c07681830056008c14887fc8003060c00580770002004c00e85e1000e005200ec00b00ee0ca40f38003179e15745ad86c91e8a05fa00cc5e1000e1ee2009c00b001e01dc19485fd03ce000c00c82fb0dfe015400980aa8033005c01580ed00461ff4086812301950006005800f00ee0ca42fe80290002001c00a80190dce077200cc2fb141a13b200acb5716aa17c45a84001801601dc194802903ce003c001831300aa2f3c47b82fb0aba04842d584b71c360004030887500fe3742008c00b00ee00f435481d30306085481e80290325002e00a822b004a006400a805d0016060c010815f0c4603e40578011008a029a005c00b003a018c02e80190e0a011a012c00b003a018c02e80190e0a062c10e812f004a011e023800715c9011e2f08ab501ed0096057832e803b002c1b280d080330af40294015801603440318065080a017415e87050bc2002c00181d700fa0c8402b8155008e007400a806701f217f409080b106920d3400c863903bd007602e8057008e055403281d706420c7c03e8063080a0af422a84530016000c1b88e570d8a130425a893502060bbc00e802509a2057c0438085044a035a00ec07d00ba019415e870500c617840f6800b0006045c00e405780fa018c032840500ba0af438285e103da1114227800b00060504399806b1932022c09e8371096a24d4201801d86b6007431181a90782015a00ece9b04620072032c1ed00c6)) (q (ReplayFast.packedGroup 4 0x1c0048ab500e21d4a004c00103ea000c2948205010202ea003c005000207d40018007057a0aec102809d0a5203e479c900f124a0b02003c007000207d400185290086002478085e100161c840f787888017350c66881b51a1d00260a98005147a3a3c1e14007800a00040fa8003029a050c07d80f90316020c2948a6515ed001618a821f000a001c00081f504060024005833b0ab9002e002800103ea0134003820300160be40b48a8c801704ac0278d9a800f00040fa8032800b000410180051ee61572002c5e1000a05ac7b980070baa36b2003c00103ea000c29480010406001438680310bc239ca002c005000207d41018003003e00d47b984fd009a082c2ae8161001a1f0c0038027035a14a402780de800f15742f0872101fe36b2002c315000207d41018003000a0bec25881db027601cc102806e800b000c00081f5040612dc02f808f0a7e0374294811c8003002c007807700060ca40f385fd00021fc40038055179e0bec0028048800f002c007800100ee0ca400380030bfa03cc017800b00ee17840078001156a000c00380f30aea34ac3f8831706460bec04940078016003c0008077096201247d083290bfa079c001800f0fe200162d582472092202c40785390a32028a000c001038e074c0058077000600442ba800505f6) (ReplayFast.packedGroup 2 0x207d400185290012002c0038005000615d40208d990bde34fa004c009000e001400081f50406000c1b18529005238fc0208d991a7e17d46d4400b800a000c2ba80411b5500260f38329000f000400181f50a52081415d82bd000a157c0038c611e6601043e240078002000c0fa8529040a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24253 : (runProg 6 (evenMask 217) (s24253,get4 s24253 0) p24253).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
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
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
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
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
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
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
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
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4137 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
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
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6097 := (m.poolC false [5, 63] [12] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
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
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6477 := (m.poolC false [23, 54] [12] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6525 := (m.poolC false [27, 58] [12] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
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
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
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
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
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
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h14 h20 h40 h60 h63 h64 h76 h78 h80 h84 h88 h96 h103 h104 h107 h124 h127
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u29 := Z1466
  have u93 := Z1467
  have u32 := (R u96 Z1606 96)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have good : Claims4 f s24253 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4814,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1144 u88 88),(R (R (R Z6318 u40 40) u80 80) u104 104),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2184,(R (R Z7362 u40 40) u104 104),Z2184,Z2184⟩,(R (R u60 Z3077 60) u64 64)⟩,⟨⟨(R u1 Z195 1),(R (R (R Z5132 u14 14) u78 78) u107 107),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1368,(R (R Z6540 u40 40) u104 104),Z1368,Z1368⟩,⟨(R u45 Z2384 45),Z7516,(R u45 Z2384 45),(R u45 Z2384 45)⟩,Z3578⟩,⟨⟨(R u65 Z434 65),Z5434,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1533 93),Z6815,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2603 113),(R Z7658 u88 88),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3873⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5777 u107 107),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1832,Z7017,Z1832,Z1832⟩,⟨Z2847,Z7776,Z2847,Z2847⟩,Z4322⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4894,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1186,Z6380,Z1186,Z1186⟩,⟨Z2247,(R Z7412 u80 80),Z2247,Z2247⟩,Z3208⟩,⟨⟨(R Z295 u78 78),(R (R Z5163 u14 14) u78 78),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1407,(R (R Z6606 u40 40) u104 104),Z1407,Z1407⟩,⟨(R (R Z2460 u40 40) u64 64),(R (R (R Z7545 u40 40) u64 64) u104 104),(R (R Z2460 u40 40) u64 64),(R (R Z2460 u40 40) u64 64)⟩,Z3649⟩,⟨⟨(R Z510 u78 78),(R Z5526 u107 107),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u96 Z1645 96),Z6854,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R Z2675 u124 124),(R Z7674 u88 88),(R Z2675 u124 124),(R Z2675 u124 124)⟩,Z4000⟩,⟨⟨Z980,(R Z5982 u88 88),Z980,Z980⟩,⟨(R Z1867 u104 104),(R Z7107 u88 88),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2893,(R (R Z7808 u40 40) u104 104),Z2893,Z2893⟩,(R Z4438 u103 103)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5090 u14 14) u78 78),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u20 Z1208 20),Z6428,(R u20 Z1208 20),(R u20 Z1208 20)⟩,⟨(R u45 Z2306 45),(R Z7459 u80 80),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3335⟩,⟨⟨Z332,Z5220,Z332,Z332⟩,⟨(R u29 Z1469 29),(R Z6706 u64 64),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u113 Z2512 113),(R Z7576 u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3722⟩,⟨⟨(R u76 Z594 76),(R Z5592 u107 107),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1733,(R (R Z6934 u80 80) u88 88),Z1733,Z1733⟩,⟨Z2764,(R (R Z7709 u40 40) u104 104),Z2764,Z2764⟩,(R (R Z4142 u14 14) u78 78)⟩,⟨⟨(R u20 Z1000 20),(R (R Z6070 u40 40) u104 104),(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z1969,(R (R Z7146 u40 40) u104 104),Z1969,Z1969⟩,⟨Z2989,Z7830,Z2989,Z2989⟩,(R Z4568 u107 107)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5110 u14 14) u78 78),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1322,(R Z6478 u88 88),Z1322,Z1322⟩,⟨(R u109 Z2328 109),(R (R Z7493 u40 40) u104 104),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3465⟩,⟨⟨Z361,(R Z5252 u107 107),Z361,Z361⟩,⟨(R u93 Z1492 93),(R (R (R Z6785 u40 40) u80 80) u104 104),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2549 113),(R (R (R Z7635 u40 40) u88 88) u104 104),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3820⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z5666 u107 107),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1783,Z6992,Z1783,Z1783⟩,⟨Z2786,(R (R Z7742 u40 40) u104 104),Z2786,Z2786⟩,(R (R Z4173 u14 14) u78 78)⟩,⟨⟨(R u93 Z1082 93),(R (R Z6202 u40 40) u104 104),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u109 Z2116 109),(R Z7229 u88 88),(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R (R (R Z3048 u107 107) u124 124) u127 127),(R (R Z4755 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4829,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1148,(R Z6328 u80 80),Z1148,Z1148⟩,⟨Z2188,(R (R Z7375 u40 40) u104 104),Z2188,Z2188⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R u65 Z233 65),(R (R Z5148 u14 14) u78 78),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1382,Z6560,Z1382,Z1382⟩,⟨(R u63 (R u45 Z2394 45) 63),(R Z7521 u64 64),(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,Z3593⟩,⟨⟨(R u65 Z452 65),(R Z5448 u107 107),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u29 Z1565 29),(R Z6822 u88 88),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2613 113),(R (R (R Z7662 u40 40) u88 88) u104 104),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3877⟩,⟨⟨(R u20 Z894 20),Z5807,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R Z1843 u40 40),(R (R Z7060 u40 40) u104 104),(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨(R (R Z2864 u40 40) u64 64),(R Z7796 u64 64),(R (R Z2864 u40 40) u64 64),(R (R Z2864 u40 40) u64 64)⟩,(R Z4340 u103 103)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5060 u14 14) u78 78),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1193,Z6396,Z1193,Z1193⟩,⟨(R u60 Z2254 60),(R (R Z7427 u80 80) u88 88),(R u60 Z2254 60),(R u60 Z2254 60)⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨(R Z299 u78 78),(R (R (R Z5168 u14 14) u78 78) u103 103),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1411,(R (R Z6614 u40 40) u104 104),Z1411,Z1411⟩,⟨(R (R Z2483 u80 80) u104 104),Z7555,(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,Z3677⟩,⟨⟨(R Z534 u12 12),Z5549,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u96 (R (R Z1657 u80 80) u88 88) 96),(R (R Z6858 u40 40) u104 104),(R u96 (R (R Z1657 u80 80) u88 88) 96),(R u96 (R (R Z1657 u80 80) u88 88) 96)⟩,⟨(R (R Z2679 u84 84) u124 124),(R Z7678 u88 88),(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩,Z4044⟩,⟨⟨(R Z986 u84 84),Z5992,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u45 Z1873 45),(R (R Z7117 u64 64) u88 88),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2933 113),(R (R Z7812 u40 40) u104 104),(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z4450⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5095 u14 14) u78 78),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1217,Z6440,Z1217,Z1217⟩,⟨(R u109 Z2315 109),(R (R (R Z7463 u40 40) u80 80) u104 104),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3359⟩,⟨⟨Z347,Z5230,Z347,Z347⟩,⟨(R u29 Z1474 29),Z6717,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u113 Z2516 113),Z7586,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3756⟩,⟨⟨(R u76 Z601 76),Z5615,(R u76 Z601 76),(R u76 Z601 76)⟩,⟨Z1749,(R Z6947 u88 88),Z1749,Z1749⟩,⟨Z2773,Z7715,Z2773,Z2773⟩,(R (R Z4153 u14 14) u78 78)⟩,⟨⟨(R u20 Z1004 20),Z6106,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨(R Z1973 u104 104),Z7154,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R Z2994 u124 124),(R Z7842 u64 64),(R Z2994 u124 124),(R Z2994 u124 124)⟩,Z4616⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5117 u14 14) u78 78),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1329,Z6498,Z1329,Z1329⟩,⟨(R u45 Z2332 45),Z7499,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3503⟩,⟨⟨Z370,(R Z5277 u103 103),Z370,Z370⟩,⟨(R u93 Z1496 93),(R (R Z6798 u40 40) u104 104),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2553 113),(R Z7639 u88 88),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3827⟩,⟨⟨Z747,(R Z5674 u107 107),Z747,Z747⟩,⟨(R (R Z1812 u103 103) u107 107),(R (R Z7001 u40 40) u104 104),(R (R Z1812 u103 103) u107 107),(R (R Z1812 u103 103) u107 107)⟩,⟨Z2797,(R (R Z7746 u40 40) u104 104),Z2797,Z2797⟩,(R (R Z4182 u14 14) u78 78)⟩,⟨⟨Z1096,Z6242,Z1096,Z1096⟩,⟨Z2150,(R (R Z7240 u40 40) u104 104),Z2150,Z2150⟩,(R u60 Z3055 60),(R (R (R Z4760 u14 14) u78 78) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4841 u103 103),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1161,(R Z6342 u80 80),Z1161,Z1161⟩,⟨Z2209,(R Z7397 u64 64),Z2209,Z2209⟩,(R (R Z3181 u61 61) u64 64)⟩,⟨⟨Z276,(R (R Z5152 u14 14) u78 78),Z276,Z276⟩,⟨Z1388,(R (R Z6570 u40 40) u104 104),Z1388,Z1388⟩,⟨(R u63 (R u45 Z2398 45) 63),(R (R Z7531 u40 40) u104 104),(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,Z3632⟩,⟨⟨(R (R Z481 u12 12) u14 14),(R Z5484 u103 103),(R (R Z481 u12 12) u14 14),(R (R Z481 u12 12) u14 14)⟩,⟨(R u63 (R u29 Z1569 29) 63),(R Z6826 u88 88),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u113 Z2617 113),(R (R (R (R Z7666 u40 40) u64 64) u88 88) u104 104),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3882⟩,⟨⟨(R Z931 u84 84),(R Z5828 u103 103),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1853,(R (R (R Z7074 u40 40) u80 80) u104 104),Z1853,Z1853⟩,⟨Z2868,(R (R Z7800 u40 40) u104 104),Z2868,Z2868⟩,Z4362⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z5065 u14 14) u78 78) u103 103),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1197 u88 88),(R Z6404 u88 88),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u76 Z2283 76),(R (R (R Z7436 u40 40) u80 80) u104 104),(R u76 Z2283 76),(R u76 Z2283 76)⟩,(R u96 Z3305 96)⟩,⟨⟨Z310,(R (R Z5174 u14 14) u78 78),Z310,Z310⟩,⟨(R u60 Z1417 60),(R (R Z6622 u40 40) u104 104),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u49 Z2498 49),Z7564,(R u49 Z2498 49),(R u49 Z2498 49)⟩,Z3686⟩,⟨⟨(R u76 Z541 76),(R Z5562 u103 103),(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z6862 u40 40) u64 64) u104 104),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2719 113),(R (R Z7687 u64 64) u88 88),(R u113 Z2719 113),(R u113 Z2719 113)⟩,(R (R Z4130 u14 14) u78 78)⟩,⟨⟨(R u20 Z992 20),(R (R Z6000 u40 40) u104 104),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1924,Z7124,Z1924,Z1924⟩,⟨Z2946,(R (R (R Z7817 u40 40) u64 64) u104 104),Z2946,Z2946⟩,(R Z4482 u103 103)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5100 u14 14) u78 78),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u93 Z1281 93),(R Z6448 u64 64),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2319 109),(R Z7471 u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3413⟩,⟨⟨(R Z351 u103 103),Z5237,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨(R u93 Z1484 93),Z6734,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2521 113),(R (R Z7610 u40 40) u104 104),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3761⟩,⟨⟨(R u76 Z611 76),Z5621,(R u76 Z611 76),(R u76 Z611 76)⟩,⟨Z1756,(R Z6971 u88 88),Z1756,Z1756⟩,⟨Z2777,Z7721,Z2777,Z2777⟩,(R (R (R Z4160 u14 14) u78 78) u103 103)⟩,⟨⟨(R u20 Z1008 20),Z6126,(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨Z1989,Z7161,Z1989,Z1989⟩,Z2999,Z4656⟩⟩,⟨⟨⟨(R u20 Z160 20),(R (R (R Z5121 u14 14) u78 78) u107 107),(R u20 Z160 20),(R u20 Z160 20)⟩,⟨Z1353,Z6510,Z1353,Z1353⟩,⟨(R u109 Z2356 109),(R Z7506 u88 88),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3540⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R Z5290 u103 103),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1500,Z6803,Z1500,Z1500⟩,⟨(R u113 Z2557 113),(R Z7643 u88 88),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3854⟩,⟨⟨(R Z772 u80 80),(R Z5693 u107 107),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R (R Z1817 u103 103) u107 107),(R (R Z7009 u40 40) u104 104),(R (R Z1817 u103 103) u107 107),(R (R Z1817 u103 103) u107 107)⟩,⟨(R (R Z2834 u103 103) u127 127),(R Z7758 u64 64),(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩,Z4202⟩,⟨⟨Z1111,Z6286,Z1111,Z1111⟩,⟨Z2157,(R Z7300 u80 80),Z2157,Z2157⟩,(R u60 Z3062 60),(R (R Z4764 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4876 u103 103),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1171,(R Z6356 u88 88),Z1171,Z1171⟩,⟨Z2242,(R Z7406 u80 80),Z2242,Z2242⟩,Z3198⟩,⟨⟨Z286,(R (R Z5158 u14 14) u78 78),Z286,Z286⟩,⟨Z1395,Z6580,Z1395,Z1395⟩,⟨Z2448,(R (R Z7541 u40 40) u104 104),Z2448,Z2448⟩,Z3642⟩,⟨⟨Z495,Z5499,Z495,Z495⟩,⟨(R u93 Z1590 93),Z6834,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u60 (R u20 Z2646 20) 60),(R Z7670 u88 88),(R u60 (R u20 Z2646 20) 60),(R u60 (R u20 Z2646 20) 60)⟩,Z3886⟩,⟨⟨Z936,Z5954,Z936,Z936⟩,⟨Z1860,(R (R Z7087 u40 40) u104 104),Z1860,Z1860⟩,⟨(R (R Z2889 u88 88) u104 104),(R (R Z7804 u40 40) u104 104),(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩,Z4402⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5069 u14 14) u78 78),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u20 Z1202 20),(R (R Z6418 u40 40) u104 104),(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨(R u45 Z2298 45),(R (R (R Z7453 u40 40) u80 80) u104 104),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3318⟩,⟨⟨Z323,(R (R (R Z5181 u14 14) u78 78) u107 107),Z323,Z323⟩,⟨(R u76 Z1442 76),Z6630,(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R u113 Z2508 113),(R (R (R Z7570 u40 40) u88 88) u104 104),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3716⟩,⟨⟨Z550,(R Z5572 u107 107),Z550,Z550⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6879,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2749,(R (R Z7705 u40 40) u104 104),Z2749,Z2749⟩,(R (R Z4136 u14 14) u78 78)⟩,⟨⟨(R u20 Z996 20),Z6030,(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1956,(R (R Z7137 u40 40) u104 104),Z1956,Z1956⟩,⟨(R u60 Z2962 60),Z7821,(R u60 Z2962 60),(R u60 Z2962 60)⟩,Z4498⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5106 u14 14) u78 78),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1304,(R (R (R Z6464 u40 40) u88 88) u104 104),Z1304,Z1304⟩,⟨(R u109 Z2323 109),(R (R Z7485 u64 64) u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3460⟩,⟨⟨Z355,Z5242,Z355,Z355⟩,⟨(R u93 Z1488 93),(R (R Z6740 u40 40) u104 104),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u49 Z2529 49),(R Z7629 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3765⟩,⟨⟨(R (R u76 Z616 76) u80 80),Z5643,(R (R u76 Z616 76) u80 80),(R (R u76 Z616 76) u80 80)⟩,⟨Z1762,(R (R Z6984 u40 40) u104 104),Z1762,Z1762⟩,⟨Z2782,Z7730,Z2782,Z2782⟩,(R (R (R Z4167 u14 14) u78 78) u107 107)⟩,⟨⟨(R u29 Z1044 29),Z6142,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z2001 u40 40),Z7170,(R Z2001 u40 40),(R Z2001 u40 40)⟩,(R u60 Z3009 60),Z4716⟩⟩,⟨⟨⟨(R u76 Z178 76),(R (R Z5128 u14 14) u78 78),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1357,(R Z6532 u64 64),Z1357,Z1357⟩,⟨(R u109 Z2361 109),(R Z7510 u88 88),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3564⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),Z5308,(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨(R u96 (R u93 Z1527 93) 96),Z6807,(R u96 (R u93 Z1527 93) 96),(R u96 (R u93 Z1527 93) 96)⟩,⟨(R u49 Z2587 49),(R (R Z7651 u64 64) u88 88),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3863⟩,⟨⟨(R (R (R Z798 u12 12) u14 14) u32 32),(R Z5763 u103 103),(R (R (R Z798 u12 12) u14 14) u32 32),(R (R (R Z798 u12 12) u14 14) u32 32)⟩,⟨Z1822,(R (R Z7013 u40 40) u104 104),Z1822,Z1822⟩,⟨(R (R Z2839 u103 103) u127 127),(R (R Z7772 u40 40) u104 104),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩,Z4240⟩,⟨⟨Z1140,(R (R Z6304 u80 80) u88 88),Z1140,Z1140⟩,⟨Z2176,(R Z7334 u88 88),Z2176,Z2176⟩,(R u60 Z3072 60),Z4804⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4818 u103 103),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z1145 u88 88),(R (R (R Z6320 u40 40) u80 80) u104 104),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2185,Z7364,Z2185,Z2185⟩,(R (R u60 Z3078 60) u64 64)⟩,⟨⟨(R u65 Z221 65),(R (R Z5133 u14 14) u78 78),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1374,Z6542,Z1374,Z1374⟩,⟨(R u63 (R u45 Z2385 45) 63),Z7517,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,Z3579⟩,⟨⟨(R u65 Z440 65),(R Z5437 u107 107),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1535 93),(R Z6817 u64 64),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2604 113),(R (R Z7659 u64 64) u88 88),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3874⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5779,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1833,Z7019,Z1833,Z1833⟩,⟨Z2853,Z7785,Z2853,Z2853⟩,Z4332⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4899,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1187,Z6382,Z1187,Z1187⟩,⟨(R u60 Z2248 60),(R Z7421 u80 80),(R u60 Z2248 60),(R u60 Z2248 60)⟩,Z3209⟩,⟨⟨Z296,(R (R (R Z5165 u14 14) u78 78) u103 103),Z296,Z296⟩,⟨Z1408,(R (R Z6608 u40 40) u104 104),Z1408,Z1408⟩,⟨(R (R Z2461 u40 40) u64 64),Z7546,(R (R Z2461 u40 40) u64 64),(R (R Z2461 u40 40) u64 64)⟩,Z3651⟩,⟨⟨Z512,Z5527,Z512,Z512⟩,⟨(R u96 (R (R Z1653 u80 80) u88 88) 96),(R Z6855 u64 64),(R u96 (R (R Z1653 u80 80) u88 88) 96),(R u96 (R (R Z1653 u80 80) u88 88) 96)⟩,⟨(R (R Z2676 u84 84) u124 124),(R Z7675 u88 88),(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩,Z4004⟩,⟨⟨(R Z983 u84 84),(R Z5984 u88 88),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1868,(R (R (R Z7110 u40 40) u88 88) u104 104),Z1868,Z1868⟩,⟨(R u49 Z2895 49),(R (R Z7809 u40 40) u104 104),(R u49 Z2895 49),(R u49 Z2895 49)⟩,Z4444⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5092 u14 14) u78 78),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1211,Z6430,Z1211,Z1211⟩,⟨(R (R u45 Z2312 45) u61 61),(R (R Z7460 u64 64) u80 80),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,Z3339⟩,⟨⟨Z334,Z5223,Z334,Z334⟩,⟨(R u29 Z1470 29),(R Z6708 u64 64),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u113 Z2513 113),(R (R Z7577 u64 64) u88 88),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3733⟩,⟨⟨(R u76 Z595 76),Z5593,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1735,(R (R (R Z6938 u40 40) u80 80) u104 104),Z1735,Z1735⟩,⟨Z2768,(R (R Z7710 u40 40) u104 104),Z2768,Z2768⟩,(R (R Z4144 u14 14) u78 78)⟩,⟨⟨(R u20 Z1001 20),(R (R Z6072 u40 40) u104 104),(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨Z1970,(R (R Z7148 u40 40) u104 104),Z1970,Z1970⟩,⟨Z2991,Z7838,Z2991,Z2991⟩,Z4576⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z5111 u14 14) u78 78),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1323,(R Z6484 u88 88),Z1323,Z1323⟩,⟨Z2329,Z7494,Z2329,Z2329⟩,Z3467⟩,⟨⟨Z364,Z5253,Z364,Z364⟩,⟨(R u93 Z1493 93),Z6793,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2550 113),(R Z7636 u88 88),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3823⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5667,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1787,(R (R Z6993 u40 40) u104 104),Z1787,Z1787⟩,⟨Z2787,(R (R Z7743 u40 40) u104 104),Z2787,Z2787⟩,(R (R Z4174 u14 14) u78 78)⟩,⟨⟨(R u93 Z1083 93),(R (R Z6204 u40 40) u104 104),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u109 Z2128 109),(R Z7231 u88 88),(R u109 Z2128 109),(R u109 Z2128 109)⟩,(R (R Z3049 u107 107) u124 124),(R (R Z4756 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4830 u103 103),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1154,(R Z6334 u80 80),Z1154,Z1154⟩,⟨Z2197,Z7377,Z2197,Z2197⟩,Z3158⟩,⟨⟨Z244,(R (R (R Z5149 u14 14) u78 78) u103 103),Z244,Z244⟩,⟨Z1383,Z6564,Z1383,Z1383⟩,⟨(R u45 Z2395 45),(R (R Z7523 u40 40) u104 104),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3596⟩,⟨⟨Z455,Z5449,Z455,Z455⟩,⟨(R u63 (R u29 Z1566 29) 63),(R Z6823 u88 88),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u113 Z2614 113),(R (R (R Z7663 u40 40) u88 88) u104 104),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3878⟩,⟨⟨Z908,Z5809,Z908,Z908⟩,⟨Z1847,Z7061,Z1847,Z1847⟩,⟨(R (R Z2865 u40 40) u64 64),(R (R Z7797 u40 40) u104 104),(R (R Z2865 u40 40) u64 64),(R (R Z2865 u40 40) u64 64)⟩,(R Z4346 u107 107)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5061 u14 14) u78 78),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1194,(R Z6398 u64 64),Z1194,Z1194⟩,⟨(R u60 Z2259 60),(R (R Z7429 u80 80) u88 88),(R u60 Z2259 60),(R u60 Z2259 60)⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨Z300,(R (R (R Z5170 u14 14) u78 78) u103 103),Z300,Z300⟩,⟨Z1412,(R (R Z6616 u40 40) u104 104),Z1412,Z1412⟩,⟨(R (R Z2485 u80 80) u104 104),(R Z7556 u64 64),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,Z3680⟩,⟨⟨(R Z536 u12 12),(R Z5559 u103 103),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u96 (R (R Z1658 u80 80) u88 88) 96),(R (R Z6859 u40 40) u104 104),(R u96 (R (R Z1658 u80 80) u88 88) 96),(R u96 (R (R Z1658 u80 80) u88 88) 96)⟩,⟨(R (R Z2680 u84 84) u124 124),(R Z7683 u88 88),(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩,(R (R Z4122 u14 14) u78 78)⟩,⟨⟨Z988,Z5994,Z988,Z988⟩,⟨(R u109 Z1905 109),(R (R Z7120 u40 40) u104 104),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2934 113),(R (R Z7813 u40 40) u104 104),(R u113 Z2934 113),(R u113 Z2934 113)⟩,Z4454⟩⟩,⟨⟨⟨Z87,(R (R (R Z5096 u14 14) u78 78) u107 107),Z87,Z87⟩,⟨(R u20 Z1220 20),Z6442,(R u20 Z1220 20),(R u20 Z1220 20)⟩,⟨(R u109 Z2316 109),(R (R (R Z7464 u40 40) u80 80) u104 104),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3385⟩,⟨⟨(R Z348 u103 103),Z5231,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨(R u29 Z1475 29),Z6718,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u113 Z2517 113),(R (R Z7605 u40 40) u104 104),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3758⟩,⟨⟨(R u76 Z605 76),Z5618,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨Z1751,(R (R Z6951 u40 40) u104 104),Z1751,Z1751⟩,⟨Z2774,Z7716,Z2774,Z2774⟩,(R (R Z4155 u14 14) u78 78)⟩,⟨⟨(R u20 Z1005 20),(R Z6110 u80 80),(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨(R Z1974 u104 104),Z7155,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R Z2995 u124 124),Z7849,(R Z2995 u124 124),(R Z2995 u124 124)⟩,(R Z4636 u103 103)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z5118 u14 14) u78 78),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1347,(R (R Z6502 u40 40) u104 104),Z1347,Z1347⟩,⟨(R u45 Z2334 45),(R Z7500 u64 64),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3512⟩,⟨⟨(R Z377 u40 40),(R (R Z5286 u103 103) u107 107),(R Z377 u40 40),(R Z377 u40 40)⟩,⟨(R u93 Z1497 93),Z6799,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2554 113),(R Z7640 u88 88),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3829⟩,⟨⟨Z748,Z5675,Z748,Z748⟩,⟨(R (R Z1813 u103 103) u107 107),Z7002,(R (R Z1813 u103 103) u107 107),(R (R Z1813 u103 103) u107 107)⟩,⟨(R u63 Z2807 63),(R (R (R Z7747 u40 40) u64 64) u104 104),(R u63 Z2807 63),(R u63 Z2807 63)⟩,(R (R Z4183 u14 14) u78 78)⟩,⟨⟨Z1102,Z6258,Z1102,Z1102⟩,⟨Z2151,(R (R Z7269 u40 40) u104 104),Z2151,Z2151⟩,(R u60 Z3056 60),(R (R Z4761 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4871,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1167,Z6350,Z1167,Z1167⟩,⟨Z2210,(R (R Z7399 u80 80) u88 88),Z2210,Z2210⟩,(R (R Z3182 u61 61) u64 64)⟩,⟨⟨Z277,(R (R Z5153 u14 14) u78 78),Z277,Z277⟩,⟨Z1389,(R (R Z6572 u40 40) u104 104),Z1389,Z1389⟩,⟨(R u109 Z2412 109),Z7533,(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3633⟩,⟨⟨(R Z483 u12 12),(R Z5486 u103 103),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u96 (R u93 Z1580 93) 96),(R (R Z6828 u64 64) u88 88),(R u96 (R u93 Z1580 93) 96),(R u96 (R u93 Z1580 93) 96)⟩,⟨Z2626,(R Z7667 u88 88),Z2626,Z2626⟩,Z3883⟩,⟨⟨(R Z932 u84 84),Z5845,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1854,(R Z7080 u80 80),Z1854,Z1854⟩,⟨Z2871,(R (R Z7801 u40 40) u104 104),Z2871,Z2871⟩,Z4364⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5066 u14 14) u78 78),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1198 u88 88),Z6406,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u76 Z2286 76),(R Z7439 u80 80),(R u76 Z2286 76),(R u76 Z2286 76)⟩,(R u96 Z3306 96)⟩,⟨⟨Z315,(R (R Z5176 u14 14) u78 78),Z315,Z315⟩,⟨(R u60 (R u20 Z1422 20) 60),(R (R Z6624 u40 40) u104 104),(R u60 (R u20 Z1422 20) 60),(R u60 (R u20 Z1422 20) 60)⟩,⟨(R u49 Z2505 49),(R Z7565 u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3707⟩,⟨⟨(R u76 Z543 76),(R Z5564 u103 103),(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6863,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2734,(R (R Z7689 u40 40) u104 104),Z2734,Z2734⟩,(R (R Z4131 u14 14) u78 78)⟩,⟨⟨(R u20 Z993 20),Z6006,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1943,Z7125,Z1943,Z1943⟩,⟨(R u60 Z2947 60),Z7818,(R u60 Z2947 60),(R u60 Z2947 60)⟩,(R Z4490 u107 107)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5102 u14 14) u78 78),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u93 Z1286 93),(R Z6450 u88 88),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2320 109),(R (R Z7473 u64 64) u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3417⟩,⟨⟨(R Z352 u103 103),Z5238,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u93 Z1485 93),Z6735,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2522,Z7612,Z2522,Z2522⟩,Z3762⟩,⟨⟨(R (R u76 Z612 76) u80 80),Z5623,(R (R u76 Z612 76) u80 80),(R (R u76 Z612 76) u80 80)⟩,⟨Z1759,(R (R (R Z6974 u40 40) u88 88) u104 104),Z1759,Z1759⟩,⟨Z2778,Z7724,Z2778,Z2778⟩,(R (R Z4162 u14 14) u78 78)⟩,⟨⟨(R u20 Z1009 20),Z6134,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1996,Z7167,Z1996,Z1996⟩,(R u60 Z3002 60),Z4668⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z5122 u14 14) u78 78),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1354,Z6518,Z1354,Z1354⟩,⟨(R u109 Z2357 109),(R Z7507 u88 88),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3546⟩,⟨⟨(R (R Z401 u80 80) u104 104),(R Z5292 u107 107),(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨(R u29 Z1505 29),Z6804,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2558 113),(R (R (R Z7644 u40 40) u88 88) u104 104),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3858⟩,⟨⟨(R Z773 u80 80),(R Z5694 u107 107),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1818,(R (R Z7010 u40 40) u104 104),Z1818,Z1818⟩,⟨(R Z2835 u127 127),(R (R Z7769 u40 40) u104 104),(R Z2835 u127 127),(R Z2835 u127 127)⟩,Z4206⟩,⟨⟨Z1114,(R Z6294 u80 80),Z1114,Z1114⟩,⟨Z2159,(R Z7304 u80 80),Z2159,Z2159⟩,(R u60 Z3066 60),(R (R Z4766 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4879 u103 103),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1172,Z6358,Z1172,Z1172⟩,⟨Z2243,(R Z7408 u80 80),Z2243,Z2243⟩,Z3205⟩,⟨⟨Z289,(R (R (R Z5159 u14 14) u78 78) u107 107),Z289,Z289⟩,⟨Z1396,Z6586,Z1396,Z1396⟩,⟨(R (R Z2456 u40 40) u64 64),(R (R Z7542 u40 40) u104 104),(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩,Z3644⟩,⟨⟨(R u76 Z499 76),Z5501,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u93 Z1591 93),(R (R Z6840 u40 40) u104 104),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u20 Z2647 20),(R Z7671 u88 88),(R u20 Z2647 20),(R u20 Z2647 20)⟩,Z3946⟩,⟨⟨(R u20 Z941 20),(R Z5970 u80 80),(R u20 Z941 20),(R u20 Z941 20)⟩,⟨Z1864,(R Z7095 u88 88),Z1864,Z1864⟩,⟨(R (R Z2890 u88 88) u104 104),(R (R Z7805 u40 40) u104 104),(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩,Z4408⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5071 u14 14) u78 78),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1204,(R (R Z6420 u40 40) u104 104),Z1204,Z1204⟩,⟨(R u45 Z2299 45),(R Z7454 u80 80),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3319⟩,⟨⟨Z328,(R (R Z5183 u14 14) u78 78),Z328,Z328⟩,⟨(R u96 (R u76 Z1445 76) 96),(R Z6650 u64 64),(R u96 (R u76 Z1445 76) 96),(R u96 (R u76 Z1445 76) 96)⟩,⟨(R u113 Z2509 113),(R Z7572 u88 88),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3718⟩,⟨⟨Z555,(R Z5573 u107 107),Z555,Z555⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6881,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2750,(R (R Z7706 u40 40) u104 104),Z2750,Z2750⟩,(R (R Z4137 u14 14) u78 78)⟩,⟨⟨(R u20 Z997 20),(R Z6042 u80 80),(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1957,Z7138,Z1957,Z1957⟩,⟨Z2965,Z7823,Z2965,Z2965⟩,Z4506⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R Z5107 u14 14) u78 78) u103 103),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1307,(R Z6470 u88 88),Z1307,Z1307⟩,⟨(R u109 Z2324 109),(R (R Z7487 u64 64) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3462⟩,⟨⟨Z356,Z5245,Z356,Z356⟩,⟨(R u93 Z1489 93),Z6741,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2530 49),Z7630,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3767⟩,⟨⟨(R (R u76 Z617 76) u80 80),Z5645,(R (R u76 Z617 76) u80 80),(R (R u76 Z617 76) u80 80)⟩,⟨Z1763,Z6985,Z1763,Z1763⟩,⟨Z2783,(R (R Z7733 u40 40) u104 104),Z2783,Z2783⟩,(R (R (R Z4168 u14 14) u78 78) u107 107)⟩,⟨⟨(R u93 Z1070 93),Z6154,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z2002 u40 40),(R Z7172 u64 64),(R Z2002 u40 40),(R Z2002 u40 40)⟩,(R u63 Z3018 63),(R (R Z4751 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u76 Z182 76),(R (R Z5129 u14 14) u78 78),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1358,Z6534,Z1358,Z1358⟩,⟨(R u109 Z2363 109),(R (R Z7511 u64 64) u88 88),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3566⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),(R Z5425 u107 107),(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨(R u96 (R u93 Z1528 93) 96),(R (R Z6810 u40 40) u104 104),(R u96 (R u93 Z1528 93) 96),(R u96 (R u93 Z1528 93) 96)⟩,⟨(R u49 Z2589 49),(R (R (R Z7652 u40 40) u88 88) u104 104),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3864⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5764 u103 103),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1826,(R (R Z7014 u40 40) u104 104),Z1826,Z1826⟩,⟨Z2840,(R (R Z7773 u40 40) u104 104),Z2840,Z2840⟩,Z4246⟩,⟨⟨Z1141,(R Z6310 u80 80),Z1141,Z1141⟩,⟨Z2177,(R Z7336 u88 88),Z2177,Z2177⟩,(R (R u60 Z3073 60) u64 64),Z4808⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4822,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1146,(R Z6322 u80 80),Z1146,Z1146⟩,⟨Z2186,(R (R Z7370 u40 40) u104 104),Z2186,Z2186⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R u65 Z226 65),(R (R Z5134 u14 14) u78 78),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1380,Z6546,Z1380,Z1380⟩,⟨(R u45 Z2386 45),Z7519,(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3589⟩,⟨⟨(R u65 Z446 65),Z5439,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1553,(R Z6818 u88 88),Z1553,Z1553⟩,⟨(R u113 Z2605 113),(R (R (R Z7660 u40 40) u88 88) u104 104),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3875⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5781,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1834,Z7024,Z1834,Z1834⟩,⟨(R (R Z2861 u40 40) u64 64),(R Z7786 u64 64),(R (R Z2861 u40 40) u64 64),(R (R Z2861 u40 40) u64 64)⟩,Z4336⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5058 u14 14) u78 78),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1190,Z6388,Z1190,Z1190⟩,⟨(R u60 Z2250 60),(R (R Z7423 u80 80) u88 88),(R u60 Z2250 60),(R u60 Z2250 60)⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨(R Z297 u78 78),(R (R (R (R Z5166 u14 14) u78 78) u103 103) u107 107),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1409,(R (R Z6610 u40 40) u104 104),Z1409,Z1409⟩,⟨Z2467,(R Z7551 u64 64),Z2467,Z2467⟩,Z3658⟩,⟨⟨Z531,(R Z5543 u103 103),Z531,Z531⟩,⟨(R u96 (R Z1655 u80 80) 96),(R (R Z6856 u40 40) u104 104),(R u96 (R Z1655 u80 80) 96),(R u96 (R Z1655 u80 80) 96)⟩,⟨(R Z2677 u84 84),(R Z7676 u88 88),(R Z2677 u84 84),(R Z2677 u84 84)⟩,Z4024⟩,⟨⟨(R Z984 u84 84),Z5986,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R Z1869 u104 104),(R Z7111 u88 88),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u113 Z2921 113),(R (R Z7810 u40 40) u104 104),(R u113 Z2921 113),(R u113 Z2921 113)⟩,(R Z4446 u107 107)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5093 u14 14) u78 78),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u20 Z1213 20),Z6432,(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨(R u109 Z2313 109),(R (R (R Z7461 u40 40) u80 80) u104 104),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3351⟩,⟨⟨Z340,(R Z5227 u103 103),Z340,Z340⟩,⟨(R u29 Z1471 29),(R Z6712 u64 64),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u113 Z2514 113),Z7582,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3735⟩,⟨⟨(R u76 Z599 76),Z5610,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1736,(R Z6941 u80 80),Z1736,Z1736⟩,⟨Z2769,Z7712,Z2769,Z2769⟩,(R (R Z4151 u14 14) u78 78)⟩,⟨⟨(R u20 Z1002 20),Z6082,(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨(R Z1971 u104 104),(R (R Z7150 u40 40) u104 104),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2992,(R Z7839 u64 64),Z2992,Z2992⟩,(R Z4592 u103 103)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5113 u14 14) u78 78),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1327,(R (R Z6490 u64 64) u88 88),Z1327,Z1327⟩,⟨(R u45 Z2330 45),Z7495,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3469⟩,⟨⟨Z365,Z5254,Z365,Z365⟩,⟨(R u93 Z1494 93),(R Z6794 u88 88),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2551 113),(R Z7637 u88 88),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3824⟩,⟨⟨Z724,Z5668,Z724,Z724⟩,⟨Z1788,Z6994,Z1788,Z1788⟩,⟨(R u63 Z2795 63),(R (R Z7744 u40 40) u104 104),(R u63 Z2795 63),(R u63 Z2795 63)⟩,(R (R Z4175 u14 14) u78 78)⟩,⟨⟨Z1091,(R Z6230 u64 64),Z1091,Z1091⟩,⟨(R Z2133 u107 107),(R Z7236 u88 88),(R Z2133 u107 107),(R Z2133 u107 107)⟩,(R (R (R Z3050 u107 107) u124 124) u127 127),(R (R Z4758 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4831,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1155,(R Z6338 u80 80),Z1155,Z1155⟩,⟨Z2198,Z7386,Z2198,Z2198⟩,(R (R Z3179 u61 61) u64 64)⟩,⟨⟨Z247,(R (R Z5150 u14 14) u78 78),Z247,Z247⟩,⟨Z1384,(R Z6566 u64 64),Z1384,Z1384⟩,⟨(R u63 (R u45 Z2396 45) 63),Z7525,(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩,Z3613⟩,⟨⟨Z459,Z5476,Z459,Z459⟩,⟨(R u29 Z1567 29),(R Z6824 u88 88),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2615 113),(R (R (R Z7664 u40 40) u88 88) u104 104),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3880⟩,⟨⟨Z926,(R (R Z5823 u103 103) u107 107),Z926,Z926⟩,⟨Z1848,Z7066,Z1848,Z1848⟩,⟨(R (R Z2866 u40 40) u64 64),(R (R Z7798 u40 40) u104 104),(R (R Z2866 u40 40) u64 64),(R (R Z2866 u40 40) u64 64)⟩,Z4350⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5063 u14 14) u78 78),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1195 u88 88),(R Z6400 u64 64),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2279,(R (R Z7430 u80 80) u88 88),Z2279,Z2279⟩,(R u63 (R Z3237 u61 61) 63)⟩,⟨⟨Z308,(R (R (R Z5172 u14 14) u78 78) u107 107),Z308,Z308⟩,⟨Z1413,(R (R Z6618 u40 40) u104 104),Z1413,Z1413⟩,⟨(R (R Z2486 u80 80) u104 104),(R Z7560 u64 64),(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,Z3682⟩,⟨⟨(R Z537 u12 12),(R (R Z5560 u103 103) u107 107),(R Z537 u12 12),(R Z537 u12 12)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z6860 u40 40) u104 104),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2682 49),(R (R Z7684 u64 64) u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩,(R (R Z4123 u14 14) u78 78)⟩,⟨⟨(R u20 Z990 20),Z5996,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R u109 Z1906 109),Z7121,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2939 113),(R (R Z7815 u40 40) u104 104),(R u113 Z2939 113),(R u113 Z2939 113)⟩,Z4462⟩⟩,⟨⟨⟨Z88,(R (R Z5097 u14 14) u78 78),Z88,Z88⟩,⟨(R Z1225 u32 32),Z6444,(R Z1225 u32 32),(R Z1225 u32 32)⟩,⟨(R u109 Z2317 109),(R (R (R Z7466 u40 40) u80 80) u104 104),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3395⟩,⟨⟨(R Z349 u103 103),Z5233,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨(R u29 Z1477 29),(R (R Z6723 u40 40) u104 104),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u113 Z2518 113),(R (R Z7606 u40 40) u104 104),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3759⟩,⟨⟨(R u76 Z606 76),(R Z5619 u107 107),(R u76 Z606 76),(R u76 Z606 76)⟩,⟨Z1752,(R Z6958 u64 64),Z1752,Z1752⟩,⟨Z2775,Z7718,Z2775,Z2775⟩,(R (R Z4156 u14 14) u78 78)⟩,⟨⟨(R u20 Z1006 20),Z6118,(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨Z1975,Z7156,Z1975,Z1975⟩,⟨(R Z2996 u124 124),(R Z7851 u64 64),(R Z2996 u124 124),(R Z2996 u124 124)⟩,(R Z4644 u103 103)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z5119 u14 14) u78 78) u103 103),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1348,(R (R Z6504 u40 40) u104 104),Z1348,Z1348⟩,⟨(R u45 Z2335 45),(R Z7501 u88 88),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3528⟩,⟨⟨(R Z379 u40 40),(R Z5287 u103 103),(R Z379 u40 40),(R Z379 u40 40)⟩,⟨(R u93 Z1498 93),Z6800,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2555 113),(R Z7641 u88 88),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3830⟩,⟨⟨Z750,(R (R Z5681 u103 103) u107 107),Z750,Z750⟩,⟨(R Z1814 u103 103),Z7003,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2810,Z7752,Z2810,Z2810⟩,(R (R Z4184 u14 14) u78 78)⟩,⟨⟨Z1107,Z6266,Z1107,Z1107⟩,⟨Z2152,(R (R Z7270 u40 40) u104 104),Z2152,Z2152⟩,(R u60 Z3060 60),(R (R (R Z4762 u14 14) u78 78) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4872,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1169,Z6352,Z1169,Z1169⟩,⟨Z2212,(R Z7400 u80 80),Z2212,Z2212⟩,Z3195⟩,⟨⟨Z283,(R (R Z5155 u14 14) u78 78),Z283,Z283⟩,⟨Z1391,Z6574,Z1391,Z1391⟩,⟨(R (R (R Z2433 u103 103) u107 107) u127 127),(R (R Z7539 u40 40) u104 104),(R (R (R Z2433 u103 103) u107 107) u127 127),(R (R (R Z2433 u103 103) u107 107) u127 127)⟩,Z3637⟩,⟨⟨(R u76 Z488 76),(R Z5494 u107 107),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u96 (R u93 Z1581 93) 96),(R (R Z6831 u40 40) u104 104),(R u96 (R u93 Z1581 93) 96),(R u96 (R u93 Z1581 93) 96)⟩,⟨Z2628,(R Z7668 u88 88),Z2628,Z2628⟩,Z3884⟩,⟨⟨(R Z933 u84 84),Z5848,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1858,Z7082,Z1858,Z1858⟩,⟨Z2877,(R (R (R Z7802 u40 40) u64 64) u104 104),Z2877,Z2877⟩,Z4370⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z5067 u14 14) u78 78) u107 107),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1199 u88 88),Z6410,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R (R Z2289 u107 107) u124 124),(R Z7441 u80 80),(R (R Z2289 u107 107) u124 124),(R (R Z2289 u107 107) u124 124)⟩,(R u96 Z3310 96)⟩,⟨⟨Z320,(R (R (R Z5178 u14 14) u78 78) u107 107),Z320,Z320⟩,⟨(R u60 (R u20 Z1428 20) 60),(R (R (R Z6626 u40 40) u64 64) u104 104),(R u60 (R u20 Z1428 20) 60),(R u60 (R u20 Z1428 20) 60)⟩,⟨(R u113 Z2506 113),(R Z7567 u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3708⟩,⟨⟨(R u76 Z544 76),Z5567,(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6871,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2743,Z7693,Z2743,Z2743⟩,(R (R Z4132 u14 14) u78 78)⟩,⟨⟨(R u20 Z994 20),Z6008,(R u20 Z994 20),(R u20 Z994 20)⟩,⟨(R Z1945 u40 40),Z7126,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u60 Z2958 60),Z7819,(R u60 Z2958 60),(R u60 Z2958 60)⟩,(R Z4492 u107 107)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z5103 u14 14) u78 78),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u93 Z1292 93),(R Z6458 u88 88),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2321 109),(R Z7480 u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3422⟩,⟨⟨Z353,Z5240,Z353,Z353⟩,⟨(R u93 Z1486 93),(R Z6736 u88 88),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u49 Z2527 49),(R Z7622 u64 64),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3763⟩,⟨⟨(R (R u76 Z613 76) u80 80),(R Z5627 u103 103),(R (R u76 Z613 76) u80 80),(R (R u76 Z613 76) u80 80)⟩,⟨Z1760,(R Z6975 u88 88),Z1760,Z1760⟩,⟨Z2780,Z7727,Z2780,Z2780⟩,(R (R Z4163 u14 14) u78 78)⟩,⟨⟨(R u20 Z1015 20),(R (R Z6138 u40 40) u104 104),(R u20 Z1015 20),(R u20 Z1015 20)⟩,⟨(R Z1998 u40 40),Z7168,(R Z1998 u40 40),(R Z1998 u40 40)⟩,(R u63 (R u60 Z3005 60) 63),(R Z4679 u107 107)⟩⟩,⟨⟨⟨(R u76 Z172 76),(R (R Z5123 u14 14) u78 78),(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1355,Z6524,Z1355,Z1355⟩,⟨(R u109 Z2358 109),(R Z7508 u88 88),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3550⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z5296,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R u29 Z1507 29),(R Z6805 u64 64),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2578 49),(R Z7645 u88 88),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3860⟩,⟨⟨(R Z774 u80 80),Z5698,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1820,(R (R Z7011 u40 40) u104 104),Z1820,Z1820⟩,⟨(R (R Z2837 u103 103) u127 127),(R (R Z7770 u40 40) u104 104),(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩,Z4208⟩,⟨⟨Z1117,(R Z6298 u80 80),Z1117,Z1117⟩,⟨Z2164,(R Z7305 u80 80),Z2164,Z2164⟩,(R u60 Z3067 60),Z4772⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4881 u103 103),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1173,(R (R Z6370 u40 40) u104 104),Z1173,Z1173⟩,⟨Z2244,(R (R Z7410 u64 64) u80 80),Z2244,Z2244⟩,Z3206⟩,⟨⟨Z292,(R (R Z5160 u14 14) u78 78),Z292,Z292⟩,⟨Z1401,Z6594,Z1401,Z1401⟩,⟨(R Z2458 u64 64),(R (R Z7543 u40 40) u104 104),(R Z2458 u64 64),(R Z2458 u64 64)⟩,Z3645⟩,⟨⟨(R u76 Z500 76),Z5516,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u93 Z1593 93),(R Z6847 u64 64),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u60 (R u20 Z2648 20) 60),(R (R Z7672 u64 64) u88 88),(R u60 (R u20 Z2648 20) 60),(R u60 (R u20 Z2648 20) 60)⟩,(R (R Z3978 u14 14) u78 78)⟩,⟨⟨Z962,Z5974,Z962,Z962⟩,⟨(R Z1865 u104 104),(R (R Z7099 u40 40) u104 104),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R (R Z2891 u88 88) u104 104),(R (R Z7806 u40 40) u104 104),(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩,Z4414⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5088 u14 14) u78 78),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1205,Z6422,Z1205,Z1205⟩,⟨(R u45 Z2301 45),(R Z7455 u80 80),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3331⟩,⟨⟨Z329,(R (R Z5185 u14 14) u78 78),Z329,Z329⟩,⟨(R u96 (R u76 Z1451 76) 96),(R Z6652 u64 64),(R u96 (R u76 Z1451 76) 96),(R u96 (R u76 Z1451 76) 96)⟩,⟨(R u113 Z2510 113),(R Z7574 u88 88),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3719⟩,⟨⟨(R Z564 u107 107),Z5577,(R Z564 u107 107),(R Z564 u107 107)⟩,⟨Z1712,(R (R Z6893 u40 40) u104 104),Z1712,Z1712⟩,⟨Z2754,(R (R Z7707 u40 40) u104 104),Z2754,Z2754⟩,(R (R Z4138 u14 14) u78 78)⟩,⟨⟨(R u20 Z998 20),Z6046,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1967,Z7143,Z1967,Z1967⟩,⟨Z2971,Z7824,Z2971,Z2971⟩,Z4556⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5108 u14 14) u78 78),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1316,(R Z6472 u88 88),Z1316,Z1316⟩,⟨(R u109 Z2325 109),(R Z7489 u88 88),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3463⟩,⟨⟨Z358,Z5249,Z358,Z358⟩,⟨(R u93 Z1490 93),Z6746,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2531 49),(R Z7632 u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3810⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5648,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1765,Z6986,Z1765,Z1765⟩,⟨Z2784,(R Z7740 u64 64),Z2784,Z2784⟩,(R (R Z4171 u14 14) u78 78)⟩,⟨⟨(R u93 Z1076 93),Z6156,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u45 Z2084 45),(R (R Z7201 u64 64) u80 80),(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R (R (R Z3046 u107 107) u124 124) u127 127),(R (R Z4753 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u76 Z185 76),(R (R (R Z5130 u14 14) u78 78) u103 103),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1359,Z6536,Z1359,Z1359⟩,⟨Z2382,(R (R Z7514 u40 40) u104 104),Z2382,Z2382⟩,Z3572⟩,⟨⟨Z406,Z5426,Z406,Z406⟩,⟨(R u96 (R u93 Z1530 93) 96),Z6811,(R u96 (R u93 Z1530 93) 96),(R u96 (R u93 Z1530 93) 96)⟩,⟨(R u49 Z2591 49),(R Z7653 u88 88),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3866⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5766 u103 103),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1827,(R (R (R Z7015 u40 40) u64 64) u104 104),Z1827,Z1827⟩,⟨Z2841,(R (R Z7774 u40 40) u104 104),Z2841,Z2841⟩,Z4314⟩,⟨⟨(R Z1142 u88 88),(R Z6314 u80 80),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2181,(R Z7341 u88 88),Z2181,Z2181⟩,(R (R u60 Z3074 60) u64 64),Z4809⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4824,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1147 u88 88),(R Z6326 u80 80),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2187,(R (R Z7371 u40 40) u104 104),Z2187,Z2187⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R u65 Z232 65),(R (R Z5136 u14 14) u78 78),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1381,Z6548,Z1381,Z1381⟩,⟨(R u45 Z2393 45),Z7520,(R u45 Z2393 45),(R u45 Z2393 45)⟩,Z3591⟩,⟨⟨(R u65 Z447 65),Z5441,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 Z1564 29),(R (R (R Z6821 u40 40) u88 88) u104 104),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2612 113),(R (R (R Z7661 u40 40) u88 88) u104 104),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3876⟩,⟨⟨Z883,(R Z5791 u103 103),Z883,Z883⟩,⟨Z1838,Z7059,Z1838,Z1838⟩,⟨(R Z2862 u64 64),Z7794,(R Z2862 u64 64),(R Z2862 u64 64)⟩,(R Z4338 u103 103)⟩⟩,⟨⟨⟨Z35,(R (R Z5059 u14 14) u78 78),Z35,Z35⟩,⟨Z1192,Z6392,Z1192,Z1192⟩,⟨Z2253,(R (R (R (R Z7426 u40 40) u80 80) u88 88) u104 104),Z2253,Z2253⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨(R Z298 u78 78),(R (R (R Z5167 u14 14) u78 78) u103 103),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1410,(R (R Z6612 u40 40) u104 104),Z1410,Z1410⟩,⟨Z2473,Z7552,Z2473,Z2473⟩,Z3672⟩,⟨⟨(R Z533 u12 12),Z5546,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u96 (R (R Z1656 u80 80) u88 88) 96),(R (R Z6857 u40 40) u104 104),(R u96 (R (R Z1656 u80 80) u88 88) 96),(R u96 (R (R Z1656 u80 80) u88 88) 96)⟩,⟨(R (R Z2678 u84 84) u124 124),(R (R Z7677 u64 64) u88 88),(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩,Z4035⟩,⟨⟨(R Z985 u84 84),Z5990,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R Z1870 u104 104),(R Z7114 u88 88),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u113 Z2928 113),(R (R (R Z7811 u40 40) u64 64) u104 104),(R u113 Z2928 113),(R u113 Z2928 113)⟩,(R Z4448 u107 107)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z5094 u14 14) u78 78) u103 103),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u20 Z1214 20),Z6434,(R u20 Z1214 20),(R u20 Z1214 20)⟩,⟨(R u109 Z2314 109),(R (R (R Z7462 u40 40) u80 80) u104 104),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3352⟩,⟨⟨Z343,Z5228,Z343,Z343⟩,⟨(R u29 Z1473 29),Z6713,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u113 Z2515 113),Z7585,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3739⟩,⟨⟨(R u76 Z600 76),Z5612,(R u76 Z600 76),(R u76 Z600 76)⟩,⟨Z1737,(R (R Z6945 u64 64) u80 80),Z1737,Z1737⟩,⟨Z2772,Z7713,Z2772,Z2772⟩,(R (R Z4152 u14 14) u78 78)⟩,⟨⟨(R u20 Z1003 20),(R Z6097 u64 64),(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨(R Z1972 u104 104),Z7152,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R Z2993 u124 124),Z7840,(R Z2993 u124 124),(R Z2993 u124 124)⟩,Z4608⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5115 u14 14) u78 78),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1328,Z6496,Z1328,Z1328⟩,⟨(R u45 Z2331 45),Z7498,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3489⟩,⟨⟨Z367,Z5256,Z367,Z367⟩,⟨(R u93 Z1495 93),Z6795,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2552 113),(R Z7638 u88 88),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3826⟩,⟨⟨Z729,Z5670,Z729,Z729⟩,⟨Z1789,Z6995,Z1789,Z1789⟩,⟨(R u63 Z2796 63),(R (R Z7745 u40 40) u104 104),(R u63 Z2796 63),(R u63 Z2796 63)⟩,(R (R Z4176 u14 14) u78 78)⟩,⟨⟨Z1095,(R Z6232 u64 64),Z1095,Z1095⟩,⟨Z2136,(R (R Z7237 u64 64) u88 88),Z2136,Z2136⟩,(R u60 Z3054 60),(R (R Z4759 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4836,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1158,(R Z6340 u80 80),Z1158,Z1158⟩,⟨Z2199,Z7395,Z2199,Z2199⟩,(R (R Z3180 u61 61) u64 64)⟩,⟨⟨Z263,(R (R (R Z5151 u14 14) u78 78) u107 107),Z263,Z263⟩,⟨Z1385,(R Z6568 u64 64),Z1385,Z1385⟩,⟨(R u45 Z2397 45),(R Z7530 u64 64),(R u45 Z2397 45),(R u45 Z2397 45)⟩,Z3620⟩,⟨⟨Z469,(R (R Z5482 u103 103) u107 107),Z469,Z469⟩,⟨(R u63 (R u29 Z1568 29) 63),(R Z6825 u88 88),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u113 Z2616 113),(R (R (R Z7665 u40 40) u88 88) u104 104),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3881⟩,⟨⟨(R Z930 u84 84),(R (R Z5824 u103 103) u107 107),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1852,(R (R Z7070 u80 80) u88 88),Z1852,Z1852⟩,⟨Z2867,(R (R Z7799 u40 40) u104 104),Z2867,Z2867⟩,Z4356⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5064 u14 14) u78 78),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1196 u88 88),(R Z6402 u88 88),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u76 Z2281 76),(R (R (R Z7433 u64 64) u80 80) u88 88),(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3304⟩,⟨⟨Z309,(R (R Z5173 u14 14) u78 78),Z309,Z309⟩,⟨(R u20 Z1415 20),(R (R Z6620 u40 40) u104 104),(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R (R Z2487 u80 80) u104 104),Z7562,(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,Z3684⟩,⟨⟨(R u76 Z539 76),(R Z5561 u103 103),(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6861 u40 40) u104 104),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2708 113),(R Z7685 u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩,(R (R Z4124 u14 14) u78 78)⟩,⟨⟨(R u20 Z991 20),(R (R Z5998 u40 40) u104 104),(R u20 Z991 20),(R u20 Z991 20)⟩,⟨(R Z1920 u103 103),Z7122,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2942,(R (R (R Z7816 u40 40) u64 64) u104 104),Z2942,Z2942⟩,Z4464⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z5098 u14 14) u78 78),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u29 Z1255 29),(R Z6446 u64 64),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2318 109),(R (R (R (R Z7467 u40 40) u64 64) u80 80) u104 104),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3399⟩,⟨⟨(R Z350 u103 103),Z5235,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨(R (R u29 Z1483 29) u61 61),Z6728,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u113 Z2519 113),(R (R Z7608 u40 40) u104 104),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3760⟩,⟨⟨(R u76 Z607 76),Z5620,(R u76 Z607 76),(R u76 Z607 76)⟩,⟨Z1753,(R (R Z6963 u40 40) u104 104),Z1753,Z1753⟩,⟨Z2776,Z7720,Z2776,Z2776⟩,(R (R (R Z4159 u14 14) u78 78) u103 103)⟩,⟨⟨(R u20 Z1007 20),(R Z6122 u88 88),(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨(R Z1976 u104 104),Z7160,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R Z2998 u124 124),(R Z7852 u64 64),(R Z2998 u124 124),(R Z2998 u124 124)⟩,(R Z4652 u107 107)⟩⟩,⟨⟨⟨Z139,(R (R Z5120 u14 14) u78 78),Z139,Z139⟩,⟨Z1349,Z6508,Z1349,Z1349⟩,⟨(R u45 Z2337 45),(R (R (R Z7504 u40 40) u88 88) u104 104),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3531⟩,⟨⟨Z380,(R Z5288 u103 103),Z380,Z380⟩,⟨(R u93 Z1499 93),Z6801,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2556 113),(R (R Z7642 u64 64) u88 88),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3847⟩,⟨⟨(R Z771 u80 80),(R Z5682 u103 103),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R Z1815 u107 107),Z7007,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2820,Z7757,Z2820,Z2820⟩,Z4200⟩,⟨⟨Z1108,Z6278,Z1108,Z1108⟩,⟨Z2156,(R Z7298 u80 80),Z2156,Z2156⟩,(R u60 Z3061 60),(R (R Z4763 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4874,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1170,(R Z6354 u88 88),Z1170,Z1170⟩,⟨Z2215,(R (R (R Z7403 u40 40) u80 80) u104 104),Z2215,Z2215⟩,Z3196⟩,⟨⟨Z285,(R (R (R Z5157 u14 14) u78 78) u103 103),Z285,Z285⟩,⟨Z1394,Z6578,Z1394,Z1394⟩,⟨Z2435,(R (R Z7540 u40 40) u104 104),Z2435,Z2435⟩,Z3639⟩,⟨⟨(R u76 Z489 76),(R Z5495 u107 107),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u96 (R u93 Z1582 93) 96),Z6833,(R u96 (R u93 Z1582 93) 96),(R u96 (R u93 Z1582 93) 96)⟩,⟨(R u60 Z2645 60),(R Z7669 u88 88),(R u60 Z2645 60),(R u60 Z2645 60)⟩,Z3885⟩,⟨⟨Z934,Z5864,Z934,Z934⟩,⟨Z1859,(R Z7083 u88 88),Z1859,Z1859⟩,⟨(R Z2887 u104 104),(R (R Z7803 u40 40) u104 104),(R Z2887 u104 104),(R Z2887 u104 104)⟩,Z4374⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5068 u14 14) u78 78),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1200,Z6414,Z1200,Z1200⟩,⟨(R u45 Z2297 45),(R (R (R Z7445 u40 40) u80 80) u104 104),(R u45 Z2297 45),(R u45 Z2297 45)⟩,(R (R Z3311 u124 124) u127 127)⟩,⟨⟨Z321,(R (R (R Z5179 u14 14) u78 78) u107 107),Z321,Z321⟩,⟨(R u96 Z1440 96),(R (R (R Z6628 u40 40) u64 64) u104 104),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u113 Z2507 113),(R Z7568 u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3710⟩,⟨⟨(R u76 Z546 76),Z5568,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6873 u64 64),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2748,(R (R Z7697 u40 40) u104 104),Z2748,Z2748⟩,(R (R Z4134 u14 14) u78 78)⟩,⟨⟨(R u20 Z995 20),(R Z6026 u64 64),(R u20 Z995 20),(R u20 Z995 20)⟩,⟨(R Z1948 u40 40),(R (R Z7129 u40 40) u104 104),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u60 Z2959 60),Z7820,(R u60 Z2959 60),(R u60 Z2959 60)⟩,Z4494⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z5105 u14 14) u78 78),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u93 Z1299 93),(R (R (R Z6462 u40 40) u88 88) u104 104),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 Z2322 109),(R Z7484 u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3427⟩,⟨⟨Z354,(R Z5241 u107 107),Z354,Z354⟩,⟨(R u93 Z1487 93),Z6739,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u49 Z2528 49),Z7628,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3764⟩,⟨⟨(R (R u76 Z614 76) u80 80),Z5633,(R (R u76 Z614 76) u80 80),(R (R u76 Z614 76) u80 80)⟩,⟨Z1761,(R Z6980 u88 88),Z1761,Z1761⟩,⟨Z2781,Z7728,Z2781,Z2781⟩,(R (R Z4164 u14 14) u78 78)⟩,⟨⟨Z1042,(R (R Z6140 u40 40) u104 104),Z1042,Z1042⟩,⟨(R Z1999 u40 40),(R Z7169 u64 64),(R Z1999 u40 40),(R Z1999 u40 40)⟩,(R u63 (R u60 Z3006 60) 63),(R Z4688 u107 107)⟩⟩,⟨⟨⟨(R u76 Z176 76),(R (R Z5125 u14 14) u78 78),(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1356,Z6525,Z1356,Z1356⟩,⟨(R u109 Z2360 109),(R Z7509 u88 88),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3563⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),Z5303,(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨(R u29 Z1509 29),(R Z6806 u88 88),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2586 49),(R Z7646 u88 88),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3861⟩,⟨⟨Z786,Z5756,Z786,Z786⟩,⟨Z1821,(R (R Z7012 u40 40) u104 104),Z1821,Z1821⟩,⟨(R (R Z2838 u103 103) u127 127),(R (R Z7771 u40 40) u104 104),(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩,Z4234⟩,⟨⟨Z1131,(R (R Z6302 u80 80) u88 88),Z1131,Z1131⟩,⟨Z2170,(R (R Z7312 u40 40) u104 104),Z2170,Z2170⟩,(R u60 Z3068 60),Z4782⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4887,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1174,Z6378,Z1174,Z1174⟩,⟨(R u60 Z2245 60),(R (R Z7411 u80 80) u88 88),(R u60 Z2245 60),(R u60 Z2245 60)⟩,Z3207⟩,⟨⟨(R Z294 u78 78),(R (R Z5161 u14 14) u78 78),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1406,(R (R Z6604 u40 40) u104 104),Z1406,Z1406⟩,⟨(R (R Z2459 u40 40) u64 64),(R (R Z7544 u40 40) u104 104),(R (R Z2459 u40 40) u64 64),(R (R Z2459 u40 40) u64 64)⟩,Z3647⟩,⟨⟨(R u76 Z501 76),(R Z5524 u103 103),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u96 Z1639 96),(R (R Z6848 u40 40) u104 104),(R u96 Z1639 96),(R u96 Z1639 96)⟩,⟨Z2660,(R Z7673 u88 88),Z2660,Z2660⟩,(R (R Z3980 u14 14) u78 78)⟩,⟨⟨Z979,Z5978,Z979,Z979⟩,⟨(R Z1866 u104 104),(R Z7106 u64 64),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R (R Z2892 u88 88) u104 104),(R (R (R Z7807 u40 40) u64 64) u104 104),(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩,Z4422⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5089 u14 14) u78 78),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u20 Z1207 20),Z6426,(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨(R u45 Z2305 45),(R Z7458 u80 80),(R u45 Z2305 45),(R u45 Z2305 45)⟩,Z3333⟩,⟨⟨Z331,(R (R Z5188 u14 14) u78 78),Z331,Z331⟩,⟨(R u29 Z1468 29),Z6694,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u113 Z2511 113),(R Z7575 u88 88),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3721⟩,⟨⟨(R u76 Z593 76),Z5589,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1723,(R (R Z6924 u40 40) u104 104),Z1723,Z1723⟩,⟨Z2757,(R (R Z7708 u40 40) u104 104),Z2757,Z2757⟩,(R (R Z4140 u14 14) u78 78)⟩,⟨⟨(R u20 Z999 20),(R Z6054 u88 88),(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1968,(R (R Z7145 u40 40) u104 104),Z1968,Z1968⟩,⟨Z2978,Z7828,Z2978,Z2978⟩,Z4564⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R Z5109 u14 14) u78 78) u107 107),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1321,(R Z6477 u88 88),Z1321,Z1321⟩,⟨(R u109 Z2326 109),Z7490,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3464⟩,⟨⟨Z359,Z5251,Z359,Z359⟩,⟨(R u93 Z1491 93),Z6758,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u49 Z2532 49),(R Z7633 u88 88),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3816⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z5664 u103 103),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1770,Z6989,Z1770,Z1770⟩,⟨Z2785,(R (R Z7741 u40 40) u104 104),Z2785,Z2785⟩,(R (R Z4172 u14 14) u78 78)⟩,⟨⟨(R u93 Z1077 93),Z6162,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u109 Z2115 109),(R (R Z7207 u40 40) u104 104),(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R (R Z3047 u124 124) u127 127),(R (R Z4754 u14 14) u78 78)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z5131 u14 14) u78 78),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1360,(R (R Z6538 u40 40) u104 104),Z1360,Z1360⟩,⟨(R u45 Z2383 45),Z7515,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3575⟩,⟨⟨(R u1 Z408 1),Z5427,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1531 93),Z6812,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2602 113),(R Z7654 u88 88),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3868⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5772,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1828,Z7016,Z1828,Z1828⟩,⟨Z2844,(R (R (R Z7775 u40 40) u64 64) u104 104),Z2844,Z2844⟩,Z4318⟩,⟨⟨(R Z1143 u88 88),(R Z6316 u80 80),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2183,(R (R Z7342 u64 64) u88 88),Z2183,Z2183⟩,(R (R u60 Z3075 60) u64 64),Z4811⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24253 ok24253)
