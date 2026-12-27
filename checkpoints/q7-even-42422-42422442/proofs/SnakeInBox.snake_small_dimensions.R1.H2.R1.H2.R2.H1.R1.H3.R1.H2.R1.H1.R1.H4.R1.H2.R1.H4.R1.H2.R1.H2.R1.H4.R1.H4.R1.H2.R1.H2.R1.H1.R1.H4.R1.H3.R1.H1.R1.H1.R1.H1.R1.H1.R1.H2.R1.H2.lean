import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s18420 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 7527046286976412385308) (lf 57349) (lf 57349)) (node (lf 95119098552453) (lf 882780298319101960) (lf 95119098552453) (lf 95119098552453)) (lf 1062970472097464516) (lf 2056435)) (node (node (lf 9740205143287027277828) (lf 1376328) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 11142328850567661928462) (lf 12348489776) (lf 11142328850567661928462) (lf 11142328850567661928462)) (lf 14564384921) (lf 3506479)) (node (node (lf 10035244958226898321416) (lf 14227767368) (lf 10035244958226898321416) (lf 10035244958226898321416)) (lf 35737953542169) (lf 8929278100447367282850) (lf 3416479)) (node (node (lf 13745439023113) (lf 16845930564) (lf 13745439023113) (lf 13745439023113)) (lf 12953575607) (lf 8523735147) (lf 17046986878))) (node (node (node (lf 1335443) (lf 7896161312436369653788) (lf 1335443) (lf 1335443)) (node (lf 100616656707719) (lf 101164465455116) (lf 100616656707719) (lf 100616656707719)) (lf 794641) (lf 3350935)) (node (node (lf 11476787339) (lf 7896161321232462676012) (lf 11476787339) (lf 11476787339)) (node (lf 8929043885775664726162) (lf 13154385988) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 2056395) (lf 3408193)) (node (node (lf 46731190542357) (lf 137998641618964) (lf 46731190542357) (lf 46731190542357)) (lf 101716973658265) (lf 16443547845) (lf 819738699561877528)) (node (node (lf 972861642219094152) (lf 1130537658029604902) (lf 972861642219094152) (lf 972861642219094152)) (lf 12953551032) (lf 16577880243) (lf 7822194185559232315408))) (node (node (node (lf 10000375941) (lf 100066161770526) (lf 10000375941) (lf 10000375941)) (node (lf 828755251310133384) (lf 101165002326036) (lf 828755251310133384) (lf 828755251310133384)) (lf 1531287650685304852) (lf 3408153)) (node (node (lf 112709673787525) (lf 7896161325630509187124) (lf 112709673787525) (lf 112709673787525)) (node (lf 6936804533563976614036) (lf 7231952430489609371686) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 6376054815) (lf 3539285)) (node (node (lf 117108525670533) (lf 1130537656284774412) (lf 117108525670533) (lf 117108525670533)) (lf 1564843) (lf 16040911015) (lf 10940039198)) (node (node (lf 1279055281468424204) (lf 1130534361507938372) (lf 1279055281468424204) (lf 1279055281468424204)) (lf 954875284410613892) (lf 69826975162455) (lf 123154966773776))) (node (node (node (lf 10134560903) (lf 98967321378868) (lf 10134560903) (lf 10134560903)) (node (lf 90673421238059478307651596) (lf 14496743446) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 12618104422856248672278) (lf 3195173)) (node (node (lf 87420906365067) (lf 139650191573046) (lf 87420906365067) (lf 87420906365067)) (node (lf 93696104730989123407855638) (lf 118760544403526) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 15101296856) (lf 3162467)) (node (node (lf 100615985504407) (lf 10067337238) (lf 100615985504407) (lf 100615985504407)) (lf 12953559197) (lf 16040943819) (lf 12885450816)) (node (node (lf 8191210140077751713934) (lf 81372987424776) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 57729259986953) (lf 16577798361) (lf 864774696171208728)))) (node (node (node (node (lf 1106053) (lf 7084360458003596869660) (lf 1106053) (lf 1106053)) (node (lf 125905424130181) (lf 7305739390291907379208) (lf 125905424130181) (lf 125905424130181)) (lf 8707854107422429315212) (lf 115457138711704186634616894)) (node (node (lf 84122371432581) (lf 7084360466799689891884) (lf 84122371432581) (lf 84122371432581)) (node (lf 4362477585) (lf 16509747248) (lf 4362477585) (lf 4362477585)) (lf 1008925627905638552) (lf 3408183)) (node (node (lf 79724123619464) (lf 17046683720) (lf 79724123619464) (lf 79724123619464)) (lf 106115288719541) (lf 7047258149) (lf 3441023)) (node (node (lf 10330428896601853558792) (lf 16846274670) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 17114325175) (lf 17114718439) (lf 83572547584016))) (node (node (node (lf 2483101701) (lf 139648446742556) (lf 2483101701) (lf 2483101701)) (node (lf 8486322021408760414342) (lf 82472901722126) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 5839167571) (lf 3178761)) (node (node (lf 24740957921293) (lf 123156845821996) (lf 24740957921293) (lf 24740957921293)) (node (lf 64325255864341) (lf 135253218738246) (lf 64325255864341) (lf 64325255864341)) (lf 15101304989) (lf 3522881)) (node (node (lf 86321931657363) (lf 1130511267736879112) (lf 86321931657363) (lf 86321931657363)) (lf 12953526425) (lf 7449944167) (lf 10939990040)) (node (node (lf 972878684850651272) (lf 138005084799024) (lf 972878684850651272) (lf 972878684850651272)) (lf 680003) (lf 1675403390463148084) (lf 7084360451406527102992))) (node (node (node (lf 13221666949) (lf 954849988058873886) (lf 13221666949) (lf 13221666949)) (node (lf 1044936279962468488) (lf 135249863294996) (lf 1044936279962468488) (lf 1044936279962468488)) (lf 134704738771093) (lf 3391773)) (node (node (lf 95118293049477) (lf 139650057355316) (lf 95118293049477) (lf 95118293049477)) (node (lf 9002857885867424645268) (lf 108860241657904) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 15101321431) (lf 3490135)) (node (node (lf 7822230220957885309074) (lf 1130504671069667342) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 2056363) (lf 9076870068535266164902) (lf 810742501865848876)) (node (node (lf 990895282651873420) (lf 1130531063107223622) (lf 990895282651873420) (lf 990895282651873420)) (lf 5839069255) (lf 16577880247) (lf 85772107743256))) (node (node (node (lf 11208351879) (lf 864791195288076342) (lf 11208351879) (lf 11208351879)) (node (lf 1062944631225090188) (lf 134150485868566) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 119311441649815) (lf 3326245)) (node (node (lf 79174434898054) (lf 112163071557696) (lf 79174434898054) (lf 79174434898054)) (lf 135801968418967) (lf 876647) (lf 3309929)) (node (node (lf 100615985488019) (lf 1130512368188047382) (lf 100615985488019) (lf 100615985488019)) (lf 864795044384964764) (lf 59930564993069) (lf 1597512)) (node (node (lf 1351843) (lf 7231799291609604079624) (lf 1351843) (lf 1351843)) (lf 7047028745) (lf 16443580601) (lf 112160387203096)))) (node (node (node (node (lf 1597573) (lf 7896026204447548293148) (lf 1597573) (lf 1597573)) (node (lf 125906229436549) (lf 882780302345797640) (lf 125906229436549) (lf 125906229436549)) (lf 581647) (lf 1148555360443678910)) (node (node (lf 684626317392527492) (lf 100067101294636) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 3691421747) (lf 130854232637496) (lf 3691421747) (lf 3691421747)) (lf 1810643) (lf 3211577)) (node (node (lf 1543675923) (lf 139651667968076) (lf 1543675923) (lf 1543675923)) (lf 106115288719529) (lf 7852564517) (lf 3211649)) (node (node (lf 101715094462613) (lf 16509788278) (lf 101715094462613) (lf 101715094462613)) (lf 11806208975238779568176) (lf 15973843176) (lf 86871082516496))) (node (node (node (lf 4630618117) (lf 11275583518) (lf 4630618117) (lf 4630618117)) (node (lf 128104447402149) (lf 108861181181966) (lf 128104447402149) (lf 128104447402149)) (lf 16309215443) (lf 3326217)) (node (node (lf 81000834017446539126980612) (lf 8265006135112823734324) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 93091568025198314593337364) (lf 1769600) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 1008927826794610844) (lf 3293509)) (node (node (lf 117108525670547) (lf 1130538755527983112) (lf 117108525670547) (lf 117108525670547)) (lf 516147) (lf 7986798663) (lf 963856087936163868)) (node (node (lf 221195) (lf 1130531062167699512) (lf 221195) (lf 221195)) (lf 1728707) (lf 16443662517) (lf 8265006115321614434320))) (node (node (node (lf 1006706695) (lf 116558836432926) (lf 1006706695) (lf 1006706695)) (node (lf 15772000427) (lf 7305793440084505690132) (lf 15772000427) (lf 15772000427)) (lf 9003002018649834406036) (lf 3522845)) (node (node (lf 6346382602072256233604) (lf 963870381587365942) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 65424767508531) (lf 9076680890955053170744) (lf 65424767508531) (lf 65424767508531)) (lf 14967038111) (lf 3440987)) (node (node (lf 30238650343447) (lf 1130531059349127182) (lf 30238650343447) (lf 30238650343447)) (lf 4362575925) (lf 197919140266056) (lf 963869282075697204)) (node (node (lf 10551960982613777399830) (lf 138004682965102) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 126457193447558) (lf 16577781975) (lf 864783497632940056))) (node (node (node (lf 13356032135) (lf 1144014372185554998) (lf 13356032135) (lf 13356032135)) (node (lf 3288653839) (lf 8560172038198548529174) (lf 3288653839) (lf 3288653839)) (lf 8191327264458147414166) (lf 3309863)) (node (node (lf 1187857) (lf 117660629778496) (lf 1187857) (lf 1187857)) (lf 9076653869361651925142) (lf 1925349) (lf 3285391)) (node (node (lf 118209782210711) (lf 1130538756467507222) (lf 118209782210711) (lf 118209782210711)) (lf 4362592287) (lf 15906726093) (lf 963886874261880899)) (node (node (lf 1351717) (lf 9127198728) (lf 1351717) (lf 1351717)) (lf 15772246155) (lf 135256306679992) (lf 139648178307096)))) (node (node (node (node (lf 1597575) (lf 10469572636) (lf 1597575) (lf 1597575)) (node (lf 8412526037914533249156) (lf 9076842994153359736840) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 794701) (lf 70927023611969)) (node (node (lf 756688309946753156) (lf 11543314476) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 12148170899) (lf 14497120324) (lf 12148170899) (lf 12148170899)) (lf 1827019) (lf 3506491)) (node (node (lf 14161207443) (lf 139652204838996) (lf 14161207443) (lf 14161207443)) (lf 12416639145) (lf 15638241445) (lf 963849490866397200)) (node (node (lf 119307280490633) (lf 1130512369261789222) (lf 119307280490633) (lf 119307280490633)) (lf 106115624304824) (lf 7986913395) (lf 864783497096069136))) (node (node (node (lf 9463472261) (lf 6715425577628246376478) (lf 9463472261) (lf 9463472261)) (node (lf 101716168319113) (lf 118756786307086) (lf 101716168319113) (lf 101716168319113)) (lf 64327135158341) (lf 3195157)) (node (node (lf 95118293049483) (lf 12080185396) (lf 95118293049483) (lf 95118293049483)) (node (lf 101716973625493) (lf 135255903092846) (lf 101716973625493) (lf 101716973625493)) (lf 8523620447) (lf 3342663)) (node (node (lf 99516071190661) (lf 1130504670935449612) (lf 99516071190661) (lf 99516071190661)) (lf 1548467) (lf 15638257863) (lf 819741998096760862)) (node (node (lf 1269899) (lf 1130512371275055172) (lf 1269899) (lf 1269899)) (lf 97926681115941660810297348) (lf 1103514964915290292) (lf 9664266256))) (node (node (node (lf 2617434119) (lf 139648580960286) (lf 2617434119) (lf 2617434119)) (node (lf 26941055082509) (lf 8560181044298291658772) (lf 26941055082509) (lf 26941055082509)) (lf 1761367) (lf 3473695)) (node (node (lf 2080514063) (lf 116560447045686) (lf 2080514063) (lf 2080514063)) (node (lf 30239992635415) (lf 891820486949388356) (lf 30239992635415) (lf 30239992635415)) (lf 123709958095064) (lf 3408225)) (node (node (lf 84023517546404981246148614) (lf 1130511268542185492) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 4094074909) (lf 1908965) (lf 963870381587324982)) (node (node (lf 855771350710796430) (lf 1130537662861443182) (lf 855771350710796430) (lf 855771350710796430)) (lf 57729259987013) (lf 140204310323415) (lf 7084360455804573614104))) (node (node (node (lf 79791760533807327459983364) (lf 12886278208) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 7449403407) (lf 135250937036836) (lf 7449403407) (lf 7449403407)) (lf 9076798001593970114710) (lf 3457325)) (node (node (lf 26939175837705) (lf 954875276826345544) (lf 26939175837705) (lf 26939175837705)) (lf 1515577) (lf 1990887) (lf 3252619)) (node (node (lf 7896026202252887867526) (lf 1007664) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 8523341879) (lf 15906676909) (lf 14362001475)) (node (node (lf 10773348927599370608674) (lf 127552476479496) (lf 10773348927599370608674) (lf 10773348927599370608674)) (lf 5167947789) (lf 134155989614776) (lf 7895918118056491204636))))) (node (node (node (node (node (lf 90119) (lf 7822194192156302082076) (lf 90119) (lf 90119)) (node (lf 125905692598437) (lf 891787497708060680) (lf 125905692598437) (lf 125905692598437)) (lf 990904631520952460) (lf 2056427)) (node (node (lf 84122371432583) (lf 14362673238) (lf 84122371432583) (lf 84122371432583)) (node (lf 11142328850567259275278) (lf 13153894448) (lf 11142328850567259275278) (lf 11142328850567259275278)) (lf 15101272277) (lf 3244337)) (node (node (lf 79724190736521) (lf 1144030862041055304) (lf 79724190736521) (lf 79724190736521)) (lf 1405154423445291032) (lf 7315726437) (lf 3359103)) (node (node (lf 31337759301653) (lf 16845946950) (lf 31337759301653) (lf 31337759301653)) (lf 12953575583) (lf 8523735143) (lf 17046683715))) (node (node (node (lf 7158066364012550996100) (lf 9371900838335818137628) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 127005875314855) (lf 135249326424076) (lf 127005875314855) (lf 127005875314855)) (lf 6510190665) (lf 3449251)) (node (node (lf 13624270987) (lf 116559775957036) (lf 13624270987) (lf 13624270987)) (node (lf 1482805) (lf 14497136710) (lf 1482805) (lf 1482805)) (lf 9224371956932425629850) (lf 3440961)) (node (node (lf 46732801155093) (lf 2056219) (lf 46732801155093) (lf 46732801155093)) (lf 12416622761) (lf 16443547813) (lf 864780748853870616)) (node (node (lf 972878684850667668) (lf 138001057775664) (lf 972878684850667668) (lf 972878684850667668)) (lf 565315) (lf 9224480056519836713138) (lf 8264916043329066860560))) (node (node (node (lf 11074117765) (lf 864777994706092062) (lf 11074117765) (lf 11074117765)) (node (lf 1044936279962468516) (lf 107762072190996) (lf 1044936279962468516) (lf 1044936279962468516)) (lf 119311307530437) (lf 3424537)) (node (node (lf 95118293082253) (lf 116560312827956) (lf 95118293082253) (lf 95118293082253)) (node (lf 9002857885867424759972) (lf 891813885987192880) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 1040479) (lf 3359063)) (node (node (lf 117110136348821) (lf 1130538755796418572) (lf 117110136348821) (lf 117110136348821)) (lf 2056383) (lf 16577781959) (lf 10603749406)) (node (node (lf 846763051944411276) (lf 1130537660042870852) (lf 846763051944411276) (lf 846763051944411276)) (lf 1026932878448541828) (lf 69826975031351) (lf 139647641436176))) (node (node (node (lf 11208302727) (lf 963869287578779700) (lf 11208302727) (lf 11208302727)) (node (lf 130303739076749) (lf 127553416003606) (lf 130303739076749) (lf 130303739076749)) (lf 12618104422856248573974) (lf 3227941)) (node (node (lf 87420906365063) (lf 954868679756546112) (lf 87420906365063) (lf 87420906365063)) (node (lf 93696104703966975552176150) (lf 130856380268654) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 843877) (lf 3309923)) (node (node (lf 118208171548823) (lf 16845553686) (lf 118208171548823) (lf 118208171548823)) (lf 12685058221) (lf 16040943787) (lf 13087801408)) (node (node (lf 303139) (lf 7231790284410349322248) (lf 303139) (lf 303139)) (lf 7047028805) (lf 16577798329) (lf 7822284261949826400280)))) (node (node (node (node (lf 1138821) (lf 7527082315773431414812) (lf 1138821) (lf 1138821)) (node (lf 99517413499013) (lf 8560117987306438590472) (lf 99517413499013) (lf 99517413499013)) (lf 1062970472097415308) (lf 115457138711704186097745982)) (node (node (lf 92918464454789) (lf 98967589650476) (lf 92918464454789) (lf 92918464454789)) (node (lf 35737416605713) (lf 1048624) (lf 35737416605713) (lf 35737416605713)) (lf 1007711) (lf 3424567)) (node (node (lf 9731948684) (lf 116561923440716) (lf 9731948684) (lf 9731948684)) (lf 101717107974313) (lf 7315693637) (lf 3473791)) (node (node (lf 1261038683667218452) (lf 16846323828) (lf 1261038683667218452) (lf 1261038683667218452)) (lf 17114325151) (lf 139654017663206) (lf 6346382602065745772560))) (node (node (node (lf 4630585349) (lf 774711505488019486) (lf 4630585349) (lf 4630585349)) (node (lf 1035927981061849222) (lf 91268994875406) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 14430150867) (lf 3211529)) (node (node (lf 42333143965709) (lf 139649520484396) (lf 42333143965709) (lf 42333143965709)) (node (lf 64324987297813) (lf 13288603718) (lf 64324987297813) (lf 64324987297813)) (lf 14832804045) (lf 3547567)) (node (node (lf 99516071190675) (lf 138003205914632) (lf 99516071190675) (lf 99516071190675)) (lf 12416524441) (lf 7986815079) (lf 10201096216)) (node (node (lf 237595) (lf 1130511270958104632) (lf 237595) (lf 237595)) (lf 1614019) (lf 13724904574675183108148) (lf 98965710602256))) (node (node (node (lf 13221798021) (lf 963857187447832606) (lf 13221798021) (lf 13221798021)) (node (lf 1044936279962452104) (lf 882786895388868628) (lf 1044936279962452104) (lf 1044936279962452104)) (lf 134704470204565) (lf 3440925)) (node (node (lf 112710479093893) (lf 7822284278442500816950) (lf 112710479093893) (lf 112710479093893)) (node (lf 1499191) (lf 127551939608624) (lf 1499191) (lf 1499191)) (lf 17114603743) (lf 3539287)) (node (node (lf 7822230218758660702340) (lf 1130511268139532302) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 2056347) (lf 197919140266084) (lf 864785697394393132)) (node (node (lf 8117414155484147122316) (lf 1130534361642156102) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 98531217821732469624815622) (lf 17114783975) (lf 86871619387416))) (node (node (node (lf 13355835527) (lf 918834390816620598) (lf 13355835527) (lf 13355835527)) (node (lf 1062952877763674252) (lf 135249997512726) (lf 1062952877763674252) (lf 1062952877763674252)) (lf 135804116164759) (lf 3162407)) (node (node (lf 86871083442314) (lf 7896161332227578953792) (lf 86871083442314) (lf 86871083442314)) (lf 135801968320663) (lf 942187) (lf 3342697)) (node (node (lf 118208171532435) (lf 138003206029334) (lf 118208171532435) (lf 118208171532435)) (lf 1564735) (lf 13429720636300764741676) (lf 963882476215304259)) (node (node (lf 1368227) (lf 7305586267904576503816) (lf 1368227) (lf 1368227)) (lf 630859) (lf 16443449529) (lf 116558433779736)))) (node (node (node (node (lf 1138823) (lf 100066027552796) (lf 1138823) (lf 1138823)) (node (lf 6641602578041397330052) (lf 972886380290555912) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 909327) (lf 1148555360443547838)) (node (node (lf 756683911430455428) (lf 7822284272944942678060) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 3557187603) (lf 135252279214136) (lf 3557187603) (lf 3557187603)) (lf 1810635) (lf 3277113)) (node (node (lf 10134659219) (lf 117661971955796) (lf 10134659219) (lf 10134659219)) (lf 106115288719513) (lf 6778560549) (lf 734173610343907344)) (node (node (lf 119307280507029) (lf 16846340214) (lf 119307280507029) (lf 119307280507029)) (lf 96718788228421268288241712) (lf 1949932) (lf 774711504548495376))) (node (node (node (lf 2483200005) (lf 7822194193255813709854) (lf 2483200005) (lf 2483200005)) (node (lf 101716168335497) (lf 130851414065166) (lf 101716168335497) (lf 101716168335497)) (lf 14430134419) (lf 3244301)) (node (node (lf 86321394720907) (lf 105565196386356) (lf 86321394720907) (lf 86321394720907)) (node (lf 99517816152213) (lf 130857453863016) (lf 99517816152213) (lf 99517816152213)) (lf 1826911) (lf 3342661)) (node (node (lf 86321931657349) (lf 1130481581190922252) (lf 86321931657349) (lf 86321931657349)) (lf 417835) (lf 7986798631) (lf 10940022812)) (node (node (lf 1286299) (lf 1130534360702631992) (lf 1286299) (lf 1286299)) (lf 1613893) (lf 16443547861) (lf 105562780467216))) (node (node (node (lf 1543577607) (lf 117658348077086) (lf 1543577607) (lf 1543577607)) (node (lf 1053936882281627786) (lf 8560172037099036901396) (lf 1053936882281627786) (lf 1053936882281627786)) (lf 9002984002601856041108) (lf 3359007)) (node (node (lf 7527046280383705464964) (lf 12214403126) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 31339772698647) (lf 882806690624864312) (lf 31339772698647) (lf 31339772698647)) (lf 17114587295) (lf 3539291)) (node (node (lf 47830836387863) (lf 1130534357884059662) (lf 47830836387863) (lf 47830836387863)) (lf 4362575917) (lf 197919140249672) (lf 12080930868)) (node (node (lf 10551960982613777399822) (lf 1130534363923857512) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 1035945575395639430) (lf 16577781943) (lf 1008898685709058072))) (node (node (node (lf 1122313) (lf 105564391145536) (lf 1122313) (lf 1122313)) (node (lf 7449485351) (lf 972886381230080022) (lf 7449485351) (lf 7449485351)) (lf 9076798002144061571222) (lf 3326247)) (node (node (lf 1140973581) (lf 123158187999296) (lf 1140973581) (lf 1140973581)) (lf 9076626847213796245654) (lf 1990885) (lf 3482023)) (node (node (lf 6715326495144419672198) (lf 82471963025430) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 8523358271) (lf 15906726061) (lf 14228414548)) (node (node (lf 29140078338053) (lf 101164197019656) (lf 29140078338053) (lf 29140078338053)) (lf 1053954476615417994) (lf 135256306548920) (lf 756691609286066204)))) (node (node (node (node (lf 1204363) (lf 1144000075715379228) (lf 1204363) (lf 1204363)) (node (lf 8412526040113556504708) (lf 78074720927756) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 630801) (lf 211114890608736)) (node (node (lf 1006739467) (lf 1144008871808401452) (lf 1006739467) (lf 1006739467)) (node (lf 16308936883) (lf 127556503011396) (lf 16308936883) (lf 16308936883)) (lf 2056415) (lf 3522875)) (node (node (lf 7748434236364146507923) (lf 123159664394326) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12416639129) (lf 16443613413) (lf 10939924496)) (node (node (lf 119309428007061) (lf 138003206160422) (lf 119309428007061) (lf 119309428007061)) (lf 106115624304824) (lf 16577896691) (lf 92368640999440))) (node (node (node (lf 10000343173) (lf 98966650126366) (lf 10000343173) (lf 10000343173)) (node (lf 128105521160357) (lf 90169885884436) (lf 128105521160357) (lf 128105521160357)) (lf 64327135043605) (lf 3277077)) (node (node (lf 112710479093899) (lf 1144013269854912564) (lf 112710479093899) (lf 112710479093899)) (node (lf 134702591025317) (lf 135256305746036) (lf 134702591025317) (lf 134702591025317)) (lf 6510338079) (lf 3375445)) (node (node (lf 117108257235077) (lf 1130511268005314572) (lf 117108257235077) (lf 117108257235077)) (lf 1548459) (lf 15638257831) (lf 864780749256523806)) (node (node (lf 1286173) (lf 138003206406212) (lf 1286173) (lf 1286173)) (lf 125908377247941) (lf 2023543) (lf 112159850332176))) (node (node (node (lf 4764917767) (lf 864785697729937452) (lf 4764917767) (lf 4764917767)) (node (lf 59926672416805) (lf 101165136543766) (lf 59926672416805) (lf 59926672416805)) (lf 65426780905495) (lf 3490079)) (node (node (lf 2080514063) (lf 9371900852629469298742) (lf 2080514063) (lf 2080514063)) (node (lf 65424633258023) (lf 1044953873959944260) (lf 65424633258023) (lf 65424633258023)) (lf 123709958095064) (lf 3490145)) (node (node (lf 87421443301523) (lf 1130512368053829652) (lf 87421443301523) (lf 87421443301523)) (lf 4094009373) (lf 15638241449) (lf 12215148598)) (node (node (lf 999886538786652302) (lf 1130538762373087342) (lf 999886538786652302) (lf 999886538786652302)) (lf 40136939708425) (lf 140204310192311) (lf 98966247473176))) (node (node (node (lf 9740205138888510980100) (lf 112161460944968) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11142112670088564097038) (lf 11140464678) (lf 11142112670088564097038) (lf 11142112670088564097038)) (lf 14564384981) (lf 3506477)) (node (node (lf 1140957193) (lf 13690830920) (lf 1140957193) (lf 1140957193)) (lf 35737953558581) (lf 1990891) (lf 3449251)) (node (node (lf 7896026205551489900678) (lf 2056240) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 516127) (lf 15906480301) (lf 15033720928)) (node (node (lf 10773348923200854310916) (lf 130851011411976) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 130305886871749) (lf 2056315) (lf 86871887822876))))) (node (node (node (node (node (lf 155659) (lf 8264916049926136627228) (lf 155659) (lf 155659)) (node (lf 99517145063557) (lf 74775381016584) (lf 99517145063557) (lf 99517145063557)) (lf 1062962225558880396) (lf 2089087)) (node (node (lf 92918464454791) (lf 15033761888) (lf 92918464454791) (lf 92918464454791)) (node (lf 4362477613) (lf 13288128560) (lf 4362477613) (lf 4362477613)) (lf 14564368537) (lf 3391797)) (node (node (lf 79724123619464) (lf 14362001480) (lf 79724123619464) (lf 79724123619464)) (lf 1405158271937331224) (lf 7852597349) (lf 3383707)) (node (node (lf 31337759301641) (lf 2056408) (lf 31337759301641) (lf 31337759301641)) (lf 17114341567) (lf 1040495) (lf 5829855753602429288464))) (node (node (node (lf 872488965) (lf 117658213859356) (lf 872488965) (lf 872488965)) (node (lf 819747502366670982) (lf 828739305840508940) (lf 819747502366670982) (lf 819747502366670982)) (lf 5167980561) (lf 3514795)) (node (node (lf 7453250302387237781643) (lf 9371900847131911159852) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 31339638464533) (lf 127556637229126) (lf 31339638464533) (lf 31339638464533)) (lf 15101305045) (lf 3473729)) (node (node (lf 46732801187861) (lf 138005084799003) (lf 46732801187861) (lf 46732801187861)) (lf 12416622745) (lf 15369543845) (lf 954846689523949592)) (node (node (lf 7969822186296669536392) (lf 16846094384) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 581699) (lf 2007157) (lf 94567664025616))) (node (node (node (lf 13221601413) (lf 105563719991326) (lf 13221601413) (lf 13221601413)) (node (lf 1044928033423917192) (lf 108861583835156) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 134704738771141) (lf 3490073)) (node (node (lf 112710479126669) (lf 117659824472116) (lf 112710479126669) (lf 112710479126669)) (node (lf 9002857885867424759956) (lf 891820483057057840) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 778271) (lf 3408215)) (node (node (lf 6641530511650192507012) (lf 1130485979371716622) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 1466539) (lf 16577781927) (lf 1376419)) (node (node (lf 990878240020267148) (lf 1130538759554515012) (lf 990878240020267148) (lf 990878240020267148)) (lf 1026937276495052932) (lf 17114783987) (lf 7084252369413516525592))) (node (node (node (lf 13355786375) (lf 1008905283852566580) (lf 13355786375) (lf 13355786375)) (node (lf 846771849111306380) (lf 129752439291926) (lf 846771849111306380) (lf 846771849111306380)) (lf 103367511432038389123694614) (lf 3260709)) (node (node (lf 711647915559436422) (lf 12885491776) (lf 711647915559436422) (lf 711647915559436422)) (lf 93696104730989123407757334) (lf 876645) (lf 3178857)) (node (node (lf 100615582834823) (lf 1130504671606538262) (lf 100615582834823) (lf 100615582834823)) (lf 12685058205) (lf 9224444023324234301610) (lf 1335368)) (node (node (lf 319523) (lf 7305577260705321746440) (lf 319523) (lf 319523)) (lf 4899512329) (lf 16577667257) (lf 105563317338136)))) (node (node (node (node (lf 1204357) (lf 7896017197248293535772) (lf 1204357) (lf 1204357)) (node (lf 125906229502117) (lf 972885280778911752) (lf 125906229502117) (lf 125906229502117)) (lf 614471) (lf 115457101795695841518534718)) (node (node (lf 92919001325701) (lf 7822239236948668891180) (lf 92919001325701) (lf 92919001325701)) (node (lf 1369129474381414416) (lf 107764488110136) (lf 1369129474381414416) (lf 1369129474381414416)) (lf 12765696389844098957338) (lf 3506487)) (node (node (lf 9731948680) (lf 117661435084876) (lf 9731948680) (lf 9731948680)) (lf 101717107974297) (lf 7315693605) (lf 3506559)) (node (node (lf 1261038683667202056) (lf 16509747227) (lf 1261038683667202056) (lf 1261038683667202056)) (lf 1581121) (lf 16040960233) (lf 7084252365015470014480))) (node (node (node (lf 1409392645) (lf 819747501761806366) (lf 1409392645) (lf 1409392645)) (node (lf 101716168335525) (lf 9529851918) (lf 101716168335525) (lf 101716168335525)) (lf 16309199059) (lf 3260681)) (node (node (lf 42334217707533) (lf 100067638165556) (lf 42334217707533) (lf 42334217707533)) (node (lf 93089501971846011145191444) (lf 15571026024) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 14832803997) (lf 3178821)) (node (node (lf 117108257235091) (lf 1130531058946473992) (lf 117108257235091) (lf 117108257235091)) (lf 499763) (lf 7047274567) (lf 711654507528044572)) (node (node (lf 253979) (lf 1130512370469748792) (lf 253979) (lf 253979)) (lf 1630403) (lf 1675403389523623988) (lf 100065222246416))) (node (node (node (lf 7231862348606289805445) (lf 10603790366) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 368683) (lf 7231952420594004721684) (lf 368683) (lf 368683)) (lf 9003002018649834406084) (lf 3473693)) (node (node (lf 112711552835717) (lf 105565330604086) (lf 112711552835717) (lf 112711552835717)) (node (lf 31339772796967) (lf 7305793459875714990136) (lf 31339772796967) (lf 31339772796967)) (lf 15101321375) (lf 3359067)) (node (node (lf 7822230220957885309060) (lf 1130512367651176462) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 9224227824150015983770) (lf 1621353597059760200) (lf 11544059948)) (node (node (lf 1302559) (lf 1130537660177088582) (lf 1302559) (lf 1302559)) (lf 126458200121538) (lf 17114783959) (lf 810740302104395800))) (node (node (node (lf 11208417415) (lf 963870387090407478) (lf 11208417415) (lf 11208417415)) (node (lf 8707709974640019669132) (lf 10067378198) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 135804116066455) (lf 3211559)) (node (node (lf 86871083442310) (lf 116561118134336) (lf 86871083442310) (lf 86871083442310)) (lf 7010591510958326464662) (lf 106994141370981130044981282) (lf 3195245)) (node (node (lf 100615985488007) (lf 1130531059885998102) (lf 100615985488007) (lf 100615985488007)) (lf 4362592311) (lf 1639370194860736556) (lf 13691543628)) (node (node (lf 1400995) (lf 8559964864919107715080) (lf 1400995) (lf 1400995)) (lf 15772262603) (lf 15638143161) (lf 117657945423896)))) (node (node (node (node (lf 1204359) (lf 7822284264148849655836) (lf 1204359) (lf 1204359)) (node (lf 8412526040113757855906) (lf 891787501600555016) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 7449665551) (lf 1148555359906676926)) (node (node (lf 756688309476966532) (lf 8265006130714777223212) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 7717969971) (lf 12349079608) (lf 7717969971) (lf 7717969971)) (lf 2056413) (lf 3359035)) (node (node (lf 12013707411) (lf 9371909876321398472788) (lf 12013707411) (lf 12013707411)) (lf 12953526455) (lf 15906709733) (lf 774708755769425936)) (node (node (lf 119307280507017) (lf 1048699) (lf 119307280507017) (lf 119307280507017)) (lf 11806492703664705601592) (lf 1949928) (lf 810740301567524880))) (node (node (node (lf 4630683653) (lf 94568603549726) (lf 4630683653) (lf 4630683653)) (node (lf 128105521160359) (lf 135249460641806) (lf 128105521160359) (lf 128105521160359)) (lf 8929188018558074372242) (lf 3375377)) (node (node (lf 95117487743115) (lf 918833285130944564) (lf 95117487743115) (lf 95117487743115)) (node (lf 134702322573477) (lf 135255500439656) (lf 134702322573477) (lf 134702322573477)) (lf 6510338135) (lf 3162439)) (node (node (lf 99516339658901) (lf 1130484879725854732) (lf 99516339658901) (lf 99516339658901)) (lf 94905178124558540946620442) (lf 6912794663) (lf 10469531676)) (node (node (lf 1302683) (lf 1130537659237564472) (lf 1302683) (lf 1302683)) (lf 46734412161093) (lf 16443547829) (lf 9371810759746200797200))) (node (node (node (lf 2617319431) (lf 123155906297886) (lf 2617319431) (lf 2617319431)) (node (lf 1417261) (lf 9076680871163843870740) (lf 1417261) (lf 1417261)) (lf 9003002017000365523092) (lf 3408159)) (node (node (lf 1171471) (lf 112162400469046) (lf 1171471) (lf 1171471)) (node (lf 65424767508519) (lf 8560181064089500958776) (lf 65424767508519) (lf 65424767508519)) (lf 1843297) (lf 3318163)) (node (node (lf 47832447000599) (lf 1130538755930636302) (lf 47832447000599) (lf 47832447000599)) (lf 4362575901) (lf 1908967) (lf 864791194952532022)) (node (node (lf 105014031999119) (lf 1130534364192292972) (lf 105014031999119) (lf 105014031999119)) (lf 1035945575395639430) (lf 16577650871) (lf 11275534360))) (node (node (node (lf 40133852274697) (lf 918839888374759488) (lf 40133852274697) (lf 40133852274697)) (node (lf 7449485327) (lf 101166076067876) (lf 7449485327) (lf 7449485327)) (lf 9076770979996205891734) (lf 3375405)) (node (node (lf 26939175854089) (lf 9371954901322555981888) (lf 26939175854089) (lf 26939175854089)) (lf 9076653869361651826838) (lf 1876131) (lf 3195253)) (node (node (lf 7895918115861830975622) (lf 16845684774) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 516151) (lf 130307900154029) (lf 14227767363)) (node (node (lf 55528894341157) (lf 107761266884616) (lf 55528894341157) (lf 55528894341157)) (lf 1679437) (lf 1108019664322756792) (lf 6346391615862070296604)))) (node (node (node (node (lf 1335435) (lf 7822338307344378200092) (lf 1335435) (lf 1335435)) (node (lf 1368103) (lf 81373255860236) (lf 1368103) (lf 1368103)) (lf 794697) (lf 3187075)) (node (node (lf 9597722763) (lf 7822338316140471222316) (lf 9597722763) (lf 9597722763)) (node (lf 12282388627) (lf 130855037943876) (lf 12282388627) (lf 12282388627)) (lf 1728715) (lf 3350935)) (node (node (lf 1220629) (lf 139652339056726) (lf 1220629) (lf 1220629)) (lf 106115288703129) (lf 15906676933) (lf 702645109250031640)) (node (node (lf 119309428007049) (lf 1130531060959739942) (lf 119309428007049) (lf 119309428007049)) (lf 12953567420) (lf 16443662515) (lf 954855489643642896))) (node (node (node (lf 11074084997) (lf 819741998432305182) (lf 11074084997) (lf 11074084997)) (node (lf 128104447385737) (lf 91269397528596) (lf 128104447385737) (lf 128104447385737)) (lf 1531287650685304900) (lf 3277079)) (node (node (lf 86321394720901) (lf 7822338320538517733428) (lf 86321394720901) (lf 86321394720901)) (node (lf 103915996881045) (lf 16509829238) (lf 103915996881045) (lf 103915996881045)) (lf 778327) (lf 3391829)) (node (node (lf 117110136316053) (lf 1130512367516958732) (lf 117110136316053) (lf 117110136316053)) (lf 2056381) (lf 16577847527) (lf 954849988058832926)) (node (node (lf 10478020865789331144716) (lf 1130531062973005892) (lf 10478020865789331144716) (lf 10478020865789331144716)) (lf 117111747289221) (lf 69826975260759) (lf 9371900831738748370960))) (node (node (node (lf 4765048839) (lf 819754099502661684) (lf 4765048839) (lf 4765048839)) (node (lf 59926672416781) (lf 107762206408726) (lf 59926672416781) (lf 59926672416781)) (lf 12618104422856248672326) (lf 3522847)) (node (node (lf 139279) (lf 117659958689846) (lf 139279) (lf 139279)) (node (lf 65424633159703) (lf 9076843027138708570180) (lf 65424633159703) (lf 65424633159703)) (lf 15101313244) (lf 3514795)) (node (node (lf 100615582834835) (lf 1130534358286712852) (lf 100615582834835) (lf 100615582834835)) (lf 12953559221) (lf 1908905) (lf 1008911876090257472)) (node (node (lf 999903581552459926) (lf 76974940848136) (lf 999903581552459926) (lf 999903581552459926)) (lf 7047028807) (lf 9372058511608756486326) (lf 7084369463003828371480))) (node (node (node (lf 9740205143286557491204) (lf 116559507521608) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 11142328850567661961254) (lf 130853024677926) (lf 11142328850567661961254) (lf 11142328850567661961254)) (lf 119311441764505) (lf 3359023)) (node (node (lf 3288473613) (lf 1144026463994478664) (lf 3288473613) (lf 3288473613)) (lf 31339772813337) (lf 1925283) (lf 3187075)) (node (node (lf 7896026205551422750854) (lf 16845832248) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 1040447) (lf 1067481769849749676) (lf 15033172035)) (node (node (lf 10773348927598900822020) (lf 134149546344456) (lf 10773348927598900822020) (lf 10773348927598900822020)) (lf 130306960629957) (lf 1040507) (lf 9371657643955939688476))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 94568469331996) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 125906229469349) (lf 7231952413996934955016) (lf 125906229469349) (lf 125906229469349)) (lf 1062970472097464460) (lf 70927023726687)) (node (node (lf 92919001325703) (lf 17047027838) (lf 92919001325703) (lf 92919001325703)) (node (lf 3288702993) (lf 15972810800) (lf 3288702993) (lf 3288702993)) (lf 15101272217) (lf 3359031)) (node (node (lf 79724123619464) (lf 15033172040) (lf 79724123619464) (lf 79724123619464)) (lf 1405158271937314840) (lf 7047258181) (lf 3408255)) (node (node (lf 31337759285257) (lf 16846225512) (lf 31337759285257) (lf 31337759285257)) (lf 12819292319) (lf 17114718443) (lf 6641512492847125954576))) (node (node (node (lf 1409359877) (lf 123155772080156) (lf 1409359877) (lf 1409359877)) (node (lf 1035920284480454790) (lf 81373390077966) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 6510190609) (lf 3547567)) (node (node (lf 1155085) (lf 117659287601196) (lf 1155085) (lf 1155085)) (node (lf 64325255864357) (lf 130855172161606) (lf 64325255864357) (lf 64325255864357)) (lf 15101305037) (lf 3506497)) (node (node (lf 83418980840614172431630340) (lf 16845438984) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (lf 12953526441) (lf 1892455) (lf 963853888912908312)) (node (node (lf 972878684850667656) (lf 138004279394352) (lf 972878684850667656) (lf 972878684850667656)) (lf 614467) (lf 1675403390463279188) (lf 9371720687753653223440))) (node (node (node (lf 11074183301) (lf 918821190503039006) (lf 11074183301) (lf 11074183301)) (node (lf 8560118005452542083208) (lf 127553281785876) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 119311307415701) (lf 3375389)) (node (node (lf 112711552868493) (lf 123157382692916) (lf 112711552868493) (lf 112711552868493)) (node (lf 9002839869819446395028) (lf 118760543928368) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 8523603999) (lf 3424599)) (node (node (lf 7822122132367603810436) (lf 1130494775464869902) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 2056371) (lf 15503777959) (lf 1597608)) (node (node (lf 990895282651873428) (lf 138003206422598) (lf 990895282651873428) (lf 990895282651873428)) (lf 8412670172895966150788) (lf 16577880279) (lf 7895909108658213191704))) (node (node (node (lf 10134610055) (lf 12080971828) (lf 10134610055) (lf 10134610055)) (node (lf 1062952877763674276) (lf 130851950936086) (lf 1062952877763674276) (lf 1062952877763674276)) (lf 135804250415303) (lf 3309861)) (node (node (lf 711647915559436422) (lf 7896125303430559924288) (lf 711647915559436422) (lf 711647915559436422)) (lf 101717107859607) (lf 942181) (lf 3211625)) (node (node (lf 118209782161559) (lf 1130511268676403222) (lf 118209782161559) (lf 118209782161559)) (lf 12684992669) (lf 1941613) (lf 589891)) (node (node (lf 417827) (lf 8559955857719852957704) (lf 417827) (lf 417827)) (lf 57729259970569) (lf 16443580633) (lf 10201137176)))) (node (node (node (node (lf 1335429) (lf 98966515908636) (lf 1335429) (lf 1335429)) (node (lf 125905692565637) (lf 9076680864566774104072) (lf 125905692565637) (lf 125905692565637)) (lf 909383) (lf 1148555360443678942)) (node (node (lf 92919001391241) (lf 7896026213243641315372) (lf 92919001391241) (lf 92919001391241)) (node (lf 1466419) (lf 108863999754296) (lf 1466419) (lf 1466419)) (lf 1827037) (lf 3178809)) (node (node (lf 9731932296) (lf 123158993305676) (lf 9731932296) (lf 9731932296)) (lf 12416639157) (lf 7852564549) (lf 3539327)) (node (node (lf 84122774184073) (lf 16510050422) (lf 84122774184073) (lf 84122774184073)) (lf 70922862534705) (lf 15973843176) (lf 756691608480759824))) (node (node (node (lf 2483134469) (lf 92369580523550) (lf 2483134469) (lf 2483134469)) (node (lf 92919941079177) (lf 101164599672846) (lf 92919941079177) (lf 92919941079177)) (lf 14295916691) (lf 3293449)) (node (node (lf 42334217805837) (lf 7822284277342989189172) (lf 42334217805837) (lf 42334217805837)) (node (lf 93091568025198314593337380) (lf 16510550134) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 14832738461) (lf 3195205)) (node (node (lf 99516339626131) (lf 1130537656016338952) (lf 99516339626131) (lf 99516339626131)) (lf 499755) (lf 7047274535) (lf 954848888547205148)) (node (node (lf 221203) (lf 138003206307896) (lf 221203) (lf 221203)) (lf 1663171) (lf 16443662549) (lf 7822284257551779889168))) (node (node (node (lf 1105927) (lf 112160789856286) (lf 1105927) (lf 1105927)) (node (lf 11611234443) (lf 7305739396888977145876) (lf 11611234443) (lf 11611234443)) (lf 8117540287063797563540) (lf 3490077)) (node (node (lf 112711552966797) (lf 9371810780636921724982) (lf 112711552966797) (lf 112711552966797)) (node (lf 31339772796951) (lf 8560172056890246201400) (lf 31339772796951) (lf 31339772796951)) (lf 17114587351) (lf 3391835)) (node (node (lf 1237015) (lf 138003205963790) (lf 1237015) (lf 1237015)) (lf 1548349) (lf 1621353597059760200) (lf 954862087988478004)) (node (node (lf 10551816850382935736334) (lf 1130538759688732742) (lf 10551816850382935736334) (lf 10551816850382935736334)) (lf 117661100425350) (lf 17114783927) (lf 819747501359153176))) (node (node (node (lf 13355901063) (lf 12215189558) (lf 13355901063) (lf 13355901063)) (node (lf 1062952877763625100) (lf 7305739397988488773654) (lf 1062952877763625100) (lf 1062952877763625100)) (lf 9076798002144061571270) (lf 3260711)) (node (node (lf 86871016292486) (lf 9371900858127027437632) (lf 86871016292486) (lf 86871016292486)) (lf 9076653869361651925158) (lf 1892581) (lf 3244397)) (node (node (lf 118208171532423) (lf 1130534358420930582) (lf 118208171532423) (lf 118208171532423)) (lf 532543) (lf 1639370194458083372) (lf 13690830915)) (node (node (lf 1466531) (lf 90169080578056) (lf 1466531) (lf 1466531)) (lf 13758980235) (lf 135256306680024) (lf 123155503644696)))) (node (node (node (node (lf 1335431) (lf 105563585773596) (lf 1335431) (lf 1335431)) (node (lf 8412490009117514285188) (lf 1044953869933412360) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 630857) (lf 9408965512754617893054)) (node (node (lf 756688309946753158) (lf 105564659515436) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 12282405043) (lf 108864805060676) (lf 12282405043) (lf 12282405043)) (lf 1827027) (lf 3391803)) (node (node (lf 12013723795) (lf 123159530176596) (lf 12013723795) (lf 12013723795)) (lf 101717107875993) (lf 15638241477) (lf 864780748316999696)) (node (node (lf 101715094446217) (lf 1130511269750145062) (lf 101715094446217) (lf 101715094446217)) (lf 11806492703664705601584) (lf 1933544) (lf 819747500822282256))) (node (node (node (lf 4630814725) (lf 9371720695450234617886) (lf 4630814725) (lf 4630814725)) (node (lf 128104447402121) (lf 9530507278) (lf 128104447402121) (lf 128104447402121)) (lf 1744981) (lf 3457297)) (node (node (lf 112709673787531) (lf 954862082686779444) (lf 112709673787531) (lf 112709673787531)) (node (lf 134702322573461) (lf 135255768875116) (lf 134702322573461) (lf 134702322573461)) (lf 794719) (lf 3293511)) (node (node (lf 117108525703317) (lf 1130485979237498892) (lf 117108525703317) (lf 117108525703317)) (lf 1564861) (lf 16040927463) (lf 810734798842003486)) (node (node (lf 1269907) (lf 1130538758749208632) (lf 1269907) (lf 1269907)) (lf 97926681079912863791333380) (lf 16443416757) (lf 954842291477479440))) (node (node (node (lf 4764803079) (lf 9371954882630858309662) (lf 4764803079) (lf 4764803079)) (node (lf 26941055131685) (lf 882786899415564308) (lf 26941055131685) (lf 26941055131685)) (lf 9003002018649834291348) (lf 3440927)) (node (node (lf 1140973575) (lf 7896161326730020814902) (lf 1140973575) (lf 1140973575)) (node (lf 65424767508503) (lf 972886384317087812) (lf 65424767508503) (lf 65424767508503)) (lf 193522637217886) (lf 3375457)) (node (node (lf 47832447049751) (lf 1130494775867523092) (lf 47832447049751) (lf 47832447049751)) (lf 4094074925) (lf 15638257833) (lf 954863182198366262)) (node (node (lf 122606218043535) (lf 1130537662727225452) (lf 122606218043535) (lf 122606218043535)) (lf 4899528773) (lf 140204310421719) (lf 94568200896536))) (node (node (node (lf 9739988966106397196292) (lf 1008911880922333248) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 2886000655) (lf 130852890460196) (lf 2886000655) (lf 2886000655)) (lf 9076798002144061472918) (lf 3391789)) (node (node (lf 1140973577) (lf 139650862661696) (lf 1140973577) (lf 1140973577)) (lf 9076653868811560468630) (lf 1925351) (lf 3228021)) (node (node (lf 7896026205551489900690) (lf 393243) (lf 7896026205551489900690) (lf 7896026205551489900690)) (lf 4228309023) (lf 15906676941) (lf 14362632278)) (node (node (lf 10773132750418740527108) (lf 108860778528776) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 7315497029) (lf 135255501242552) (lf 6715326497336932417564)))) (node (node (node (node (lf 1597579) (lf 112160655638556) (lf 1597579) (lf 1597579)) (node (lf 10847144912192639614982) (lf 9395634188) (lf 10847144912192639614982) (lf 10847144912192639614982)) (lf 598033) (lf 3293443)) (node (node (lf 13624254603) (lf 112161729380396) (lf 13624254603) (lf 13624254603)) (node (lf 16308953267) (lf 135253084520516) (lf 16308953267) (lf 16308953267)) (lf 2056403) (lf 3375425)) (node (node (lf 29139004497941) (lf 139653010145376) (lf 29139004497941) (lf 29139004497941)) (lf 12953526453) (lf 15906676901) (lf 711652308504789016)) (node (node (lf 828746454143238280) (lf 1130534359494672422) (lf 828746454143238280) (lf 828746454143238280)) (lf 12953567416) (lf 16577880275) (lf 1008898685172187152))) (node (node (node (lf 13221568645) (lf 7527091324072197799966) (lf 13221568645) (lf 13221568645)) (node (lf 128105521160329) (lf 9932505108) (lf 128105521160329) (lf 128105521160329)) (lf 1531270608053633044) (lf 3375385)) (node (node (lf 95117487743109) (lf 112162266251316) (lf 95117487743109) (lf 95117487743109)) (node (lf 134702322458773) (lf 90168543805476) (lf 134702322458773) (lf 134702322458773)) (lf 8523604055) (lf 3424597)) (node (node (lf 99516339626117) (lf 1130534357749841932) (lf 99516339626117) (lf 99516339626117)) (lf 1564851) (lf 16040911047) (lf 963857187447791646)) (node (node (lf 1279055281468424212) (lf 1130533261996294212) (lf 1279055281468424212) (lf 1279055281468424212)) (lf 1026937276964839618) (lf 65428660084791) (lf 117657408552976))) (node (node (node (lf 9597689991) (lf 864790095776448564) (lf 9597689991) (lf 9597689991)) (node (lf 90671650296583557193433100) (lf 108861718052886) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (lf 12617996332616565440534) (lf 3178789)) (node (node (lf 253967) (lf 123157516910646) (lf 253967) (lf 253967)) (node (lf 93694038668630720082395158) (lf 1044953874094161990) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 15101313240) (lf 3539297)) (node (node (lf 87421443301511) (lf 1130538756333289492) (lf 87421443301511) (lf 87421443301511)) (lf 12953559213) (lf 16040960235) (lf 12886237248)) (node (node (lf 999903581552459918) (lf 78074452492296) (lf 999903581552459918) (lf 999903581552459918)) (lf 4899528713) (lf 16577896665) (lf 100065759117336))) (node (node (node (lf 9740205143287027277830) (lf 123156577386568) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 11142328850567661961230) (lf 135251071254566) (lf 11142328850567661961230) (lf 11142328850567661961230)) (lf 15101272279) (lf 3457327)) (node (node (lf 3288473609) (lf 963886874261880904) (lf 3288473609) (lf 3288473609)) (lf 35737953558553) (lf 1990819) (lf 3219847)) (node (node (lf 1253401) (lf 13153894427) (lf 1253401) (lf 1253401)) (lf 8523341855) (lf 1957999) (lf 15033983072)) (node (node (lf 99517413531813) (lf 135249057988616) (lf 99517413531813) (lf 99517413531813)) (lf 130305886822541) (lf 2089211) (lf 11275567132))))))
set_option maxRecDepth 524288 in
private def p18420 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2d02137c15b0045087e070802283cb14bc0f28b7b043d09a6134833b04dd2cd603284678a7e2cd217ac3ad08ce0bd2299c51d0a652f761f7840697b700fc1e946c782f2006c0744461891a1b1c2304b7b96f6153a5cfc4af173d10f621e86d90d7b1c0435e4bd996360e42597c06f165d2f5e0388b2e87730e8c1dc4bd583ca087a5c2c1e50a5e2e125c6c06d03d60bac5c64b2783d62c9a37dc48d0d8f1b1c37d86d0964f0b9c593409f813e128a5e9c0f900f52f462828b9c97932c845ce4b958c622e542a64b3b972a18c20cbc19717911bfe0378b3a82b301640ac43d1875a01941e84305871e0c12376c6ff0dd92f3e01f851716ee121404a4bcd803603ba5e5c199179300ec04a4bbb8a2e2eea5e3c4cb09b92eee2238bba8d2b1c1434a8334978b0e141ce4bc385a62ee222bc5d505e5114e229849108ad0f161d583c4978312b40e24b8585a6087a299c3ab0a6501fe0f2807e967714e459d4533808a0ffc1e142298b8a1402040c1eb045101fe2998b84800301fc0008080977f0e8c01583b8832306445a44bbb87562eea5dec6490ca92eee02483c49773079429a821e96ab14ec5aa462983ca0614169862900fd1bae1c5867389a60772335c6eb0ce518f616982a90cd618f2200c49908012ede281854e976b14f42ee84fb89f6162a5bac6b50dc911de1d68b7488eb11d424b84768ca701c43294bb3885611ca5d8c521088a2dda370c3ab0dc12ebe16e863c8dd71a74375854a8a6314c422d83ca975b2e7402b86e90de301f4317c6d50c5d0f4e0ca806101290bd62a1806507a50bce179833f05e919be01c810301a518f60f2863c82eb00240ba463d8a5e016410f43cd875a0f320acc1e50222060c169821f02b219bc378863c975708fc04b42c980d60f42163c2c906720b1a593c071164d2ea60b184d108e52e9e459888786a20d4c445417b910a1864443417782f600540bb4ba58b9e2d424f7c9e113fa0aac4f74ba383d2010c1094ba186e212ec5b24b9f803602ec58546798de619e25cec52d0a9d2e6e126827e9733149410d40d1813a0342115c38704552e5e08981748e1709fc2fe870a972b1a743754b93813a03a2069c09d01a52e4658e834d0b420a8258bc1b5162e128a5c7c1eb171b151411544e1864e026226fc4e1091e137a34dc70f066a1aac34d4b8b85c21c24345c6fb0d1507260d981c8885b10b42d146f58dfe1bd25c4c09d01cd2e1e0f6824f00452e1616a821e97070e9402e83ca970301240a34b7f83d615042804629843e03b43144b7d88862dda37cc07b0cc3198437f862a8d071be43414b7b81da1b925bcc0150036039a35fc6fb0d7d2dde1d58b75807e0f1237ec5010c02167c251439386de0e4a1dbc3a3076d1ad637e86b48007000c05841fb83c607ea5b9c06101212dc61d1850707c60eda347c6330cc519ae181866b0dfa1a3a5b7c16309a2078230ac4d307161852580c38716012d965b284d696db17fc26785db0c252dae0d6837702a207425b4c1ad06f6037c0e94b67870a17fc2e2861296cb0e5c5b1c6db0dba1a9a0eec1b503b92d862ff83850c290e86230814d8c46195a0a4c149001a05321cfc1e9007a148c15d8239043102661d08337073d025e04c8009012d2d7e02483c096bb15841f943d580de0f525adc5ff0b8a184c24b85a296b31c0c36b46438df6190a1eac3ad08da150c1ea4b578a2e0efa5aac1eb05ce08d4114404f80ae03e40278a8496a714240fd4b3b875a2cea027c0f900aa013c3298a7a96a30e243084b4f8a5215425a6c4ab080d2d2e024814a8d232cfc3484b49822605e230bc5ff0c2d1a4e3788692879f0eb41e74b47875607a40258022968b10ac2514b439686153a31cc6ff0c712d0e59f86e69683149402583c2967f1bfc33047cd85f61f321e7c469079d2cf629c8b34967711a41e946698226188602382bf029506e63108668814b06e40524b39875a0f3a59ac3ad07a1194e1d68b34828305043294b378bfe08ac2a085450c2d2cd62a383d0966707ac11541418e0a1b5a098c1410262008a09dc12d0276008a0e3c4ad038d2cc61d683d4965f0eb42a383d4964b06cc5924b2d83d6151c1154b2b86c20e72319c6f90c6518ee378863a8ddf1be43774b29894e100a357c6ff0d5d2c9e2a382288d871c1436146c98c921b6233bc7010ced188e31186c68d1b1b2436e868c964b12bc1b081c88d631ac436a866695d312bc57446118bfe1842591c54f16431abc37f86e6863b0c745774b1f8196072258ec1ed03de0d32583c36d160d2c6e35086498e02192258cc1ff06c6099258bc11903b92c5615886a10d0b1c043424b1388521182588c3ad0a7e01bc1e84b0f86aa2062586c13515cd2c2e0e481c506ca052a584c27f06660b82583c29105c12c1618b81a6960704f40d44b01836a05840ee46e18a420f12076c6fd0cd503ae075801301d91aa638783930c4f189c354461d8c3a1b84276470b8e16182a57fc27f0e171c2c33fc6f30cfd2bf603982488cfb1c1433e4afb8226008a0efc1b503bd2be6215845095ef1a7c57ac7050ca52bce386865b8dba196a381c7050e052bc619c82ee95df0d741cc4aed872e2bae38187050d3d2ba60d980cf06ce0722327c36f06aa06ac142839701521a9c0e086258c4a193a0e3c1b3026e071a573c1b3038d2b960d58355037d) (ReplayFast.packedGroup 6 0x89a673c0af038133962b885770a01338e26885d502e211ca670c68b0d45337e0b5816f0045337615f8cbe99a7093406e8cd299b70e1c268817103b933661c3816103b1335e268816303b53356268816303b9334e1438cd186fa16143854ccf870e05b40ec46c999961b2426b4ccd83a605060a084d699970d6c05481c099930f5c1f28a08998f1264203840300923242662c47f09bd330e214844099670d4c1428cb29983023c0874cbf8a46086a65ec3170442090265dc5cd099e10d265cc13716dd32c61b28cb09967093413045db8bb632ca65bc58504fd32d606281c4863b0e1418e4aff8b0a2bfc3064cb382ce0bc2658c13503851a06340827e87370c7c1cd42158a3e0852657c5cf08691a0632d8680995b0d8463b4cab894e2f1a592c0c51649136e2c2860c855f132c26d42578666095c1574ca98a4617d2653c08f065615741254ca589522f1a651c5790ae61402650c48309bd326e05f8c9a993f121c26f4c9d83fe0b0264dc0b5004532660ff8240992f0a5c1624c958932101a649c3ef080e100c648c51d0789323e11082ec991b031c0874c8b827a1142644c68b0cad182e381860a885f10bc08d46c18ca21b02643c4c503a10d7e1af8bc4990b07fc1614c83885611c2640c0c3038531fe043824a98fb0ca404c4c7b8af6031c1354c79899a2c0234dc5fd0b860a4434d4c7787020c541cd4c758a860f32231c68d08c531ce2c2860a98e3047c0df4c6f868a099a636c4cb094931ae0a18ae698d30c7c04c44c9899211fc26d469b8d361832633c3c908c531962548be298c7170c3044c6185221a52252c483094a136a62fc54307a12bbe06181c88c831924320430987020c245774c5d862a0262109c0470425316e25481c898b301bc59c4bff87022ffa610c51318412e5e0c78b968f0b037c3c242178a3200f410b430398520a9c1814c5780a203d403b4c078226064c0208c0695f7019c57d4c5581fe0002629c113168d314661080f90df12f360348c028c431124310417d80ce2f340be404f80fa013c0004c4f871e02644394c4d80d6119a5efc51900962f7a5f7c43b17dd312e01586e2989301a43824c478a5e153a622c3e909c530ce2928c328cc3144415580770cc207f2183c38f060d310e362845c988301141e04c3f8a12308261ecbf1000130ee5f8807a987314b41f080290a122e5261bc2530699158e2b18252986b00ac03e4bf18c5e2fc2593c22d164d30ce02583c4972b2e5403d463b8c7607f2225c049089530c61188c10985f01c459e4c29854e30a2616c513076d30ae29c82c8985314440fe42a187da0a82348c29705e10c0e34883028c7718ec0934c2780da3042612c0630129308e1ee854c96e706545b94b9380be040c5c94c21805e09640fd4c1f806a0a940fe4c1d807a08f41e94c1b806607f260cc05905a62f5260bc4691781305635f86cc982708f40318c1083731acc0dc81fc982314ec1134c0f8a4a0862606c35f07320d041354c0b8a4a085a5a1c50916851996373854a8c7718ec3324c0985f20bcc169886c980f11240a54c0586ca12bc573440b8a12153a202c4050926102a5b8c0ed01d22d7c00d8b7098071504599421f8226087c5cb4c01870e0bc2018c50700612ffe18983989697044c5a54bfd852e0b025fdc545044d2fe614f842c97ef0e0c1ce444d889a052a591c33b039100c65918030970b01645c24bf587162fce26981de97e31ba42714b71859605e2018c03116e12fbe28783b891a320f4425815111a120f60aa815310792fb611b809497d70cdc17b4be9807e2f9e28b83c297cb126426e4be386c22b9a5f0c29902352f7e24283c4978712bc0e24553889e154624e840289c7154c27185508897112c3704bc180ca2ce25dcc0650de51e7e20e879e975b134c0f04bab87de02925ccc53f16612dee372854a96e30fe45b84b538bf2166c2fb4b378a3a0f0a58fc0b300452c2e26681de960f12a40e247058a82089a380c50717391bce29c8b308dc70f845d646dd83662c2a36dc52f0aa11b560f58b368a630e9429846d380ba2f0a368c1e316a506fe0d581be839f06b40e741d3835a074a367c4af163d07e60f181f883ef078c0fb41fd83c607f20e0c1ab038106f60d581bc8d570bec58341d1835a07421e5c3a5079518362fe860c8c1317f4304460b8bfa182a32ec6ab0cb9194635586508d3b1b7436d46458dba1912318c69d0c61001e36a80068d6f1b5435b46378de618da34bc7010d2d187e380861e8d331c1434c46878e0a1a1a276c6e309d91236369848c8d9b1b4424646998d9a123234bc6cf09190cd634c83348c3f1a5c19a40078c3e001a5b7c1b317812da60ce8baa96bf01745dc42c9875a0b22115c1eb04552d760f48b98885b18042164b57836a2dba1d7c3af16b9184e2628b688c1f0eac5af43cf80de0f3a0dbc3ab16ad046e0db811a8b4718042d1425383da094a2b2c5ff0c1d10d62ff8612844f07ac11343f3875e0fca0e1c1b3038507160d981c4839706cc0e5421b83d2086a10cc1e9043108560f48214842f07a410b422583d608921e0c3ab07810f1e1d583c68543180c2b241ef83de0a821d8c3b10869084e0f4821283b706d40ed41e1836a07820ecc1b503b10f0e1d583c2877f0eac1df4b5580da2d525b6c38916d918562ff8614965b01c45964b418756)) (q (ReplayFast.packedGroup 6 0x189433e86c30d2a1a841fe880501aa0b3416782d116ae09f448d860708521054232467b815207c433d825e8c6b0dcc41388a9049a0a2c1928355035617f431a88051a8a3694323867d0d2a0b3413e858f8afe163a6a2c0a9035619ec12f81f105820a3c34a8d158c8e332a33dc67b0c4a332a31ac0a903561a7c35086950c9219dc1478da51b0a097a0ccc363064a209c1aa877f0ef60a041b98199052e08346ca88551abe19543248da5058207fc4424199904e0d5414083730332351442a8d5f0caa192468a890f0af618d46d645db814e176a0ccc325110a07fc6c5855d049606642fb4d4586c60c943bf877b110a07fc6c5855d0582092c63f85f7067e0d1414c808d0046065458c809d03b118d605388850bb707fc1344281864a18d414b891f0712176c2e7828906de246c17882ef02c2087442a80d91b06196433f8281183715fc5d2463598360dbc48f88df1b520d9409a88a91b6209341a98289123e0a8c0788d451ae618d433a869f10aa0e5c06c861b0e222cfc080826104be00a428681fc9b63029c05681cb1b5f12bc4874da9864a22140ff855d1b1231fc6c68589166535fe2b38d7e98370dbc48f88df104e36a460d864e85b30b646bdcd7b0cb1306e454824d104e02a41448355123e0a8c30d8711167e35143238675037a098412f850d18353516454824d0cfa0b6442a86150afe3512327c64f115136b61aa86550c9207026d4c885064a36a46c5855d1ac536a63bf877b1a2636a26d5c57b04d136a61448d809a2718542c38d128d4b1a9465942d995ea036416c848b03a5369e5de8d149b4b04740df4da397b234526cfc36f11be209c454885506aa09346cf4da182720b026cfc0d905b120161c88d2b06aa201269dc8a91a8a34ec6954d9d86aa34526a2cd45115131ce2618c729ae70e2c2698d728343017c03381a09b371a7c57a8d509b330dc46a84d9783e20b1a64ac48f192936560da838702c20bc469f8d938c0609441a6420d86c608342da82c285b306b457a867d05b21a526afc4c71abd09be0af826e9b2316d41634d8f82b610ba6c6c55d0b29360606e8d809b1715740ff8d8918fe2e3a6c4c55d03fe090a6c0c0f11b01361e1058139058d36160f882c09b0703641bd8d4a9b0303ac5164d7f996635f633c864c9af7196c33f869f07f935ce1368cb0803f18541c584d31ae6007a136c1df013a355a00fc5890b0e0d8c1c584d3036a077c6ab801f013a0d8c2bc820d04d901b603682269af3134c5804d778962128a6bac34d1ae7077c6b8c0a11aad35be097813f004535b62628b6a9ad72c6c1cb4bf399be077236ac6d500d22fca6b4caf50c2535161268d448d8f347c2e786c6962f077458b81789acf0a6c2d146458c8a1a9a6b2c29b0b622d6a6b1c5b50be11a06309837b0d010b6613d82d9039d35860348080943f03ec50f401f8bfe134c1c581df1aae2c7400f80a10a020a6c1a64d5f81b2074a6aec0eb01ba28b26adc20d04d1356667d8b6a9aaf07740ef806701d1355657b83908d8f134c1c58d1f03ba077c2e680670d8d354e00d8178844b018c1124d5181b613140e94d4f89a60e2c30b4189829e0622698c4ad1a61353612882a09a9713040e94d4981b205440e74d478cba34726a2c0dd04fd14c61b285309a87055c26081d088a704f42294d4185fe2a0269fc5c90ba6140269ec27f1a7719f434f4c01852e3002330c0330cc1342e2978bb684af0d5c12b4c238a5a308a679c231184d18a602a8628973f002c5cf4ce7896a2c4a65ec5111a15176e1c485da810f021c65e4cd38986334a642c02719e531c61ac8c70809f00940274c6b86c6321231ec1830c79318e1ad8ce6985b0de46314037806e30b25f7c03517dd2e5e0308b9695df0d9c5774531895a31aa02dc05b0a611b3e0d986ce9a730d840e342638a3e098a605c04b1815085e11e821696bb012c5ae4d378706335269acbd919cd34ce1ca8b1b19cd34c657381c9013a04c2631c4bf18c534be2e485d319c934b62658389086934ae1a9828b072134a630c84b909ad349e0628cb89a2315746884d258b9e0bc2691c4b509ad0e861d081d09a4313040a981d096b3135c5ac86089a3f134c1c584349a3b0fac2464c8b8b6e322a68dc161070e0bb2637c363064607fc6378c849a330d0419b857b04d5345e25781c89a2b02ac0e042298b9608a2689c38b09a6185421a858904513446061836703fe0c8c58c824b068a021404582c1025e2e1a5d6c1ff0495146e1c58bac87f70ccc1b683fb07210ff61b68285049a0e4419a83fb859a09ea131c04304c6086a198c3fb07fa128a172c51b19ed0b8e172833105c508ae11581dc9a1f00a428486e2979f018c11b8bce9a1b0184089818f02f1342e15581fc83cb0b4c0f241b98a2600dc5f782ab0371342601b851303f51bc660f81870de2199a60fc513183d341e07a807a9a0b141c1db4d03861e0c940bb463b8a220aac31d4d018bda0b1237cc6f903f533fe15c845099fb131c0e94cfb95ee0e52610c6a107211a9633c86a48d6300dc28986b118411c061ec87008d631ac41db4b43968630fa347c68f016133760238cdc9873015c61c4cf980ae0f2a67bc55f16fd00c61f1803099eb13dc2be4cf380a6060403b444f8bce113a678c547059133be25d8ccc99db0dc41ca4ceb89d2152a674c54700e2) (ReplayFast.packedGroup 6 0xe2c31a8cbb02f1045e174811683df0db4355400b80160ff2073c00b0012039a08bc1170b4207ba6bdc2910b5b0ddc2d64d758656069a6b9c0d519b1357e25781331abd1aa63548c2c97e713445f9458186f21602158c3510561357e06581c4996332c41c846fd8a861bf213ec60d0b7609f26a8c6551a9309341ab861e97ef0d845fb44fb89de147c13044f989f213ea6a1c00b0036052a69dcda71aa1346e17d8d548d570bec35542038406090a635c55b18d533f64bc869499c30cac669c55d0491039600e801701c9332e00d801501d101361de804c968b17345a24cb785fa0b82630c37518c116c61bf85b099670a7c1774b8b86f216042e181551715160625f8580995f0a246d14c898c921c32607c2fb11bd0236100808d04950a3e0f481eb048509f6199828f04f9300e10080cd04d12e260a4812114812d1623d8bb29613054c0c54aff86320bba510c2431442092257cc5390a012a1e19c82f082e305c4325431186220262510c03d197d09f6177821d04f922561bc85c3171630b242bccd902c2300c68d426786fe3542021c2670086201628c8218885b0a7c2d7842c8ebb17540b3845719d211d2355c6ab19c20e422d9c5b30bf11c361ac8125037d1b3e1b683948cf30ddc6a1467588562ea2327c15b03dd19360258c0e8b5b055c26082e1191207422d4c5b30a01139e2d684e70b51051e00481468c6f0b1402382c28c4b08146d0461d86fe33f22d8c39515ee15b22c1c36d072116062e1860c8adf05b40b480228ac712ac08044e589562d121fec00901d10e860508562803f139400f42d186a60e5a15bc65702e3190c0c54143870e05c209ac5b7095a050a054c389195d007e04c8805026a0adc00f81fd015203c41d086150afe0ff41b787ef05a234ea1fec1b306ca17fc1c5829716110e8604c801f03fa360215bc91f056e007c04c81fd06fa22a412680dd09862bfc2dd85f10aba221215bc91f06fa02a4298801f013207f41d088a91ae60d940d9877b0efe23cc3f7856f095e2e7c3678ae7056e04bc0118cd30b0a34ec17f817b07fa237a2b7c41b121d0ff61c3864e8743215400f809910ae02a445480d906ca0ff41d080a7015a36bc0e443fd9abe247a1d0c24d03fa195432c86770cfe09fc2bf85930ace32cc47942d989820e820a1c14302010a562618afe84f71c3430642618486092c0318b3284bf00ec0a341fd85120a1c44a40d19afa0982054c8270152007c4548d49100a0a2412680d10cfa2bd409a836f04be247c06e827f04f615fc10e861510aa0b640e7838903f9097e00f88a9049a034433e8cb683fb053c54341bd80ce05ca068c35b0c8e19d40de80d104bd079e126825e820311ec57c40d1823a365a054c827020202a43bd877f0b6a344a054c0991ae603c4080801f01ba079c05480d10efe1fbc47982ff11be16d42d88297174a173c1c4856e81a328845178b89001203420f3c01f1151040604c801f1152037448f80a906b606ac1518ccb06fa17f412682870c8e193432486250cfa1a5431b86790d4209fc13d81e70202098412f85830b020154286802903fa197c0768bd5052a0ff43ae861c9ae704d44794cb786fa037465b43f787ee00da6aec55d0b2d300e60182f090af0dec1be88569a9322a405488269a8b162430842a18b0e0a82320c641031935061aa8d15824206fa658caf71abd0ad61a282b504cd323e144887698ff04846614b0d86c6082c58645c78862171c2d88d66874310a41d04475890211d20d2c1a5057e17d2543c29705d929ee0ee806703bd09e653d8a2d04f22a1a635c5570a010a6614c817298071514034822696af0ec42514a8b85660d3218fc2970b9e0bba00fc01f11e60c7c5454b0d807209921ccc38307312c262698d749517007c402c09911e51b56125824300c62e3a33dc0631805193e0b68c8e8c7f1a1c31f46358b9e347a0b8c5d502e20bc2303c14f03b915be177858716fd15b62638b6a803f0a2400f42e382aa170c171416f82de076a00fc01f09cb0c8c442401f803e0d8c27282970ef61dfc106856d03fe31ac6c482230b62328c280825104cd15b6545860502f5139609a87ef1a82237a00fc91f01e2007c6ae446589a60e2c36a42d98fde21546a488de85330a6408982c085a30bfc46f42cd89a6185468f81dd03be15fc2dd814f01aa2c22140cbd9037906662b784e50ad904d6140837303320d9409a846511520d4c1458db1064a0b3414b82c103e20934168867504bd0b36140819908ca237c454828b06a60dcc2fe824d059a21540d68d5f01b20b62166c8a9049a237c1928365026a36c4145835301e232c4586848f059a246c303867504be07c4160833f04d9181e3818373097e170c26d446588ca0662166c481059911963bf877b08ca2212197c32f07211196192813506ca07fc2ae82c1049631fc1a28299011a008c05c8b18859b058c0d142a18ae20a820ccc827033222a4145832505020dcc12682cd052e3454168caf50cfa357c42a8d1b043a161413e42cd85020dcc413819911520a2c1aa81ab0bfa237c442855d05a20b3442a8d9f1abe03646bd42d19152093441380a905160c941aa83730bfa351431a8d7f1b490b36413864f11520934145832506aa0cdc33d82cd122e0b3e2db813d058d0b36454824d104e0a2c1aa81ab06e617f466586470c92))) (q (q (ReplayFast.packedGroup 6 0x2f5416589c1129624ec04e8549175e259c033896313722e0c074845901e2064403d802712b115264e086030bfe36dc4e243b9926a00944bd82b90dd218bc01580ff1b290ae66d88c4681fb141c30082bb0a4616e421b83b91642311a012c97b126a14bc226823b04e6009407f80fd05760ae44ec895d0a0a009c0bec54d1676365207ec05504e609c44a98525075614bc5ea860309420d2c24d849503d205f44ed86fd13962fc45e98001127e098c4ea8d0b0dca1ad45c1815512de019c07e417d80aa09cc13889531b6a16ec5d7854912de01ac07e893f17e22f4a07ec05504c602744ea8b471a16044c374895d0c5e009c03d4025926a138c49a844d0a5e01545ea82711b6a14f449e8bf112862ebc5e982cb0dca1ad45c184590646113411d80fd004a256c49940fd92b624da012c23b00fe126c1a1806702fa064401280f104da03f2012c07b004a256e1318596928701545e982cb12aa250c07f807b0002009c0bf895f0572098c55b8d0b0dca1ad45c1845902aa25c40338b48927b36d429e853f04e225344e78baf01fe25a45f8806700aa2f4c03d893d004e0274629895a92cb138c49a49638c0617fc6de4935889a08ec4c3463d9b6a14fc4e98273134d11b63018601075a2be2012c025004e24d2226c07f19a50f2e4e389bb13a214fc6da42f587ce30d20c7c507189501fe117823900fe063c22683cb18be0bd41ee89c685eb0bd42368c331762111c1ee89ad133218f44b4446d9b6611b41ec8967132e26ac5c280ed0dca177c4abcdb10a9511b66d9846c8797063c03f8957079511b64d6899912d226e42368b848c7b273431e895a92af113424d849f12ae11cc5e04957889a063c03f8239045e25f44c9896312ea0f8c2958b85130203b45d886e513161776282854a88db03b42838b7a889b11341e7844d07aa0eb411c822f047a180c30081e90bea148c280853f1336269413989d0889b01fc1e5818e840f0f7410343cb87ba260a16ac9c707b226ea103c3e31371063e11e898680ff08f40c7807f040e272203fc18f047a36e4076822f133a269c35a85ff00ba2d7c5c18273059601fc22c8bb513a5081e11e822f0472063c4d38db901da26c44ce820712da0b5413989d285ab0f5460b42078c0617fc60c82730a4e162c4e9418f9b721ad40768239045e180c1a185ff068e25ec0c782ed040e14bc16a83cb12d50b56138844d12ca2514236897105aa2d7c4b48273189a25ba236c5ff05ea25a45c1827308b22ed44b7444d8a5e180c2ff83cb98322ebc13989b31b6e26da0c7c22f09c61b9c35783cb0a4e14bc0c78db2879736e44bd80ed0c0217fc654820717aa0b2c03f83cb0a8611b42ee43cb8d6a03b41398bd5059618042ff83cb0bba14f44c443cb8c0617fc22c83cb1b7d01fe11c897d1b7203b403f8992840f08bc4ba418f868e0d0c117823907aa0bbc1d6803d0c06180424a849f03d236d428089970a46081c4d08bef12ae34340c7811308d21132654cca907aa36ea6dfcdb7139536ee117898300ba25d2654c22f047236ec6df8974982f08e460b83ad047a180c30081e90a7e32a42804dbf92fa0b544c94dbd8a7e162a6ddc22f04720d1c1a182ef11a536e611e86e509c6261a6dbc53d0b1536d6301860103d20eac29285009b6714b429789989b63141c28289c29b5f096c0fd4dad8a6e150412245518956154422a427b898e0df430985850cb609ea6d4c12102e234526d3c57b0b2536961c284349b4713341c181dc9b4305445b582fd056d01de015850b0771000e00180769b3f01a46184bd3804a2f4a6cbc02900f5365602a807a970714d45c14d6b9ad62b926c7c4a7055d136624b84d8828f00540a34bf387062fca5decc71177a34826c4c5390799361e0348c10863f0c3c18f4d35864636225cfc1b3173d2b7e1aa8ade87330d841cc4d33825a363a639c37d18e532f60198cbc96e3019c5b8469b86f21a6a604c14f1811087e033821e99eb0d6c69a460b8972182c26b4b598586112c1604adf86b6225a56bc48116610b3e19282ce942f0dc46904a138a8e1402506cad7141a284c50b460b8c161b5a050c0a106990ad61ad8d3284170d8c1058d87056a0b0256dc35503812b5e56b8adb07b62b7a509c3d914252b5e1f083e715ad216e61984048a8b15141e047b58a2e0f123d3caf705a11d2e3d382850f690ad61b182b48e2b12e45ac454586ca04fc02281c281fb03f442d422b8a8a2e34115424183d20902143c7150e2e0a1c3a5471585120a1438a4a1f8182008a50dc4ef19e921ce3cd828910e5185e19b8616848307ac12049df8a3a0efa4eec35506a6201a07dc0fb01e603dc4ee41e580ca00f404940fb943603ec4ef4141897605040e8405980b2079207ec0fd01fe277242dca1f13e11e4e3c9885a9b0b09d41388a7c90b7361442d479385121e4a68bc0c51a2d362e67d81d299df0dec6774d85850e1e6208dc491023520ae142882a999b12ec1b88ccc9aa70bfc3cb40138026354a3c9c2850f25360e2568aee84ef0dec0d682768b5316bc2d44b1b98c62c6c1684d81811e04326bfc485027606a26bec313013109de57a86870d2a073c13b82de981f0a446a442139746084c0e14b9184460922378c02b0de1147e28f821a96f3045c1a641bd96f206f2355c3a11721168660788c687fb032409981c285d3) (ReplayFast.packedGroup 6 0x1402011c01100450fde1f283f68dfb133c2e685648bbb03fc61e452b8a5617721cfc03d073d1bee223819316951be601f83c08ddb0bec36746db8022090463545b185fe16c2360c063046e2f2a358c0551b2d1a066a486a0827b08cc09e440b8a5a102a103c3df040d177e18085de85830d1419d82c08cd3004405b8a1e8c17004405e8b1e8bf7296c4f98181148105d600681748b37166c65945378e1a20ca1cec11d15c900666398af30c25004600c839d00210eb61b9834687570d441808394868f161430542f58dae0b9e3818c72803314dc3bf40118bf61d8c3b4834705ce0bd42f683ad003200441d5855d012a0d241f283d713ed199626585648c8303546c2827884cb030c1324611870a184231ec38703b918a637d8b12873b121c1ce4603811e3382300cd55142d17ee2708746872f0dbc1cb45df942e2bdc67645ab86aa36a22ccc15101b228a22a4cd150242190229bc41d0ed1148e5b183948a07192468a44eb871632ea271c1231b4113161b08bc489430e2418a85cf150e31da24fc37b177912562f1859688db05546d444538b6e1214229439b89a60e6a220c70d0d821102230c2850707093406f868086bb0d741c14451898a06b42148d47142d113625780c5039511261c58cd4882b12bc65a43cb852e0e2469243b987b627e21cdc38b1aad0e0e1c1839a87670c8c0ff82c6863f0e2418f439f847a08621cec3470ed10d2e1c78a8486932a341c78a82868f1d1c2ae83ab15320d1c1ec8aac868f0eb4551433d881e2ae217ac3ad07560bd454b83dd15350bd61eb83e315490b9e1d683ab15420f5c55542d5852e0d8c64e42d38c961afc21f42bf86ba0e7215dc4b709ad09763288d1c81a70f9c28380d2844b141412e854b0dce1bb437a856b09d616aa0cbc063032d079602981e4840f015c01486f883cb00a40c2807c833b0fe43584191882228d20c7c50d1b5d05f629a83df01fe18a20bdc52f01fe05f209ec19d012903f6173822481f305ec43c40d38dce1b9437486af0d6a18bc296802b177e013c67c83b7085212f403fc3eb08c1016e02b8027030e01f2012c05b004a220202dc05b01a600943268c3300fe2eec4c2407f867a12541a3849f0b6e3404228405b930e016c03f898307c2249a03fc05b004a00f407c88050c9a01fc10389c880ff009407c864d007a201403f805f00c626041ec89a712a209c44ce40f980fe017c02d80190c0618040f480fd040e03e44a689c90a32079428040f980fe016c07e82070032180c30081e901f214642aa850081fb009419e834718162d0461982bb012e04f407e89a5033a064207ec07f00c600946058db516820aec0c78c3300be018415f8097128a0f744a78987033a178423e853701f90afe208818f804a016c03f8c0b1b6a2d0415d809700be25340c789c903cb14dc0f242bb86920cf463d41e58826272a0c7c07f00c2016c4b480631332017c4a68083004a126c1a1834703ca26b40ce818e83cb078417c82d305da1e5c06d882c83232ec4162418f80b6125424f82d5135e30cc1cf8cfe81fb063c4a3894901fa25520c7c18f04ea267a0c7c4151366276c07ec45b181103e61eb89bc80ff009401e8095067a0d1c069807f01f21932069c05b13020f5c4c1407f804a00f404a805b092a127c03f864d191630ca03fc9bb07ae271a02dc0d31302016c07e802503ca0d2419e807e81f32ec407c407f981631ec5a0405b81a601fc1f489bd00fe07a4292805b0c7a267207ec0d300fe009449689290c9a30cc07e85050b6e24ba07ec1e901a624a4292849b075a125430184a106961bf4498807f125a30cc21b8db50a4e009432682a31256111449785990b561bd433240d387c6034a07ccbcb033a0b12069c98700ff07a428c846c809f014c0c282f4804b0094329804f1305016e3018601075a284a027c07f124e013c0128231130d013e012804f0c06180429283ab16fe103c4c4404f87c2015c012822d01fa013c4d189ab136a016c10281ff0e0200ac37386e90d5e18bc682807b07ea03c407c80f51272034c4a4404f81fa0f8429685fb009e00ac15d8925031e061c0c842bb8a0e00ac02d82bf0dc600ac1f0852d0bf6061c49081918e021b9c37286af0d6a0ae46828cf9085211041f584bd1829016e29186010b7210dc3808b210571013e07e89c3009e05fc0c38185137625644b384490cd1013e07e89c307c214b402b805b0d721adc31886e900fa013c5db8027127626fc4ac82bf04c5016e07e89c307c2015c02d89671376064449d84e30dd218bc03e802712b20afc603419187c22fc4027405b80b626ec2ef89c481fb2604012822d01fa0f84296805700560ae4682843917a21b9437486b50c5e33e417a897d004a08b4118818512460fac25e85a50bf61b343118b130b7617c207ec50507c22f22012c97500fe249c49a802501da1b9407e83e112c903f601280ed0dca19b43578935089a064407e83b307960fa45a740fd81fa180415d85230b7210dc4dd82b98a0e0f9c5df4191804a03b437286710c5e24d4297844d0bd606442a580550a0614144d489d707d22f4c2998940832311342f5802501da1b9449a80fd8a5e255a012c93507d224d4226802501fa064436d40fd805603f2012c935004a0ae41dc819180aa113449a802512f61ba43178bd30dca1ad413982710a5e)) (q (ReplayFast.packedGroup 6 0x2a4c0c383e90bb900060018ab5000218bc3748c448003000c55a803314f229241f480ff081e32140008aa914d6061c5938a928067020451a8003156a292401980050a1229fc0cc89ff040e2adc28e81f70dce2cfc61f86d1144609541ff893b00a62ae20fbc9ff156a08ec0fb8aa8847700146788a7e840f27fc0028a7f156a00cc0c78b3f0dce07dc6788aa883ef0f842054199800a29fc55a81f7167e1b9c6788199155107de61f86d1031e288c12a8ab707fe19ba0ccc509184505f63298aa8810309c453f865308222aa2001c003146a2a240408aa9185e09c453f408180060642034c4e703321bbc37b40038006019c02f806b00d229ac4ff8aa914fe2a24557817d0519000e524800314f22cf45548aaf1866111455d8a89010208f411d89ff15261ac415489310c5a1a4c1838abc8103000c53c8aaf1512012c5ef85ed157a0254549809913fe1ac41c787d0800729243418a7f151200cc28b8207155e2f3c4ff80ff010208d454986b1054a0c0c22283bf078a0fd40228a2304b207dc33186670c6618bc001430394922a4c15289ff03e22aec16386610f0e015c0cf86ff155102065e789ff0a7602042f385ed05962aec54986b10605081e55780f115122f3c4ff810f0a6630bc55b8aa90a1a096c1034981805e2a4a358c187155e2eec5244683800a2a2232fc47d126d08fe626823e800b0014554827304e22ae46268a348c7730ac5544535985628d2146c5ed152500be2f68aae800b00bc00283df13fd08fe1398ab8800b00bc002817b87ae2a7a058cb3f185201762f38aba800b05ec29a805d007e2fa428b83c507ea10dc35880f1155e2ec45dd8abb149200cc65e865f0cc603b4319868304e22f5451a810300be288c12c80b1000a18ec0bf8095047e2a4c17f828c8d6305ec28b803f078a10dc5578b7316d22ec45dd8a6b15262aec52480330222060c31d402f8d6200bc4ff46b1805205ec20780ff15721ac43158b3f130105ee55a8509130626144ff802902f52616017898387ba2ad20cecb9312f900be29a8411146a00bc55a8b43033900be2088a35005e06765c98a22805f103c55c819d04b22a7c5f483f5005e198c377858d03322ada017c02f1303063c2c68ab692fb09c451a497b946a01a44bac40f0a532cf455440538a5203fc1f4840f172a2aa40298a6b165e11a4557429f8b920a7c17845b38ab216ca49fc1db03b2123c49f4179801a00240bc476d807a30923aac6190fc91d363a68c708e7709a4326c64d08091c8e1aa8b648d3716245d245df890a2e9418d85cf0b0e16242d485f28a330d442ef44578636115a1e5c30f0795065e1198196873f14641cf45758aea3532166c37505990fee53d8b16865b0cb41fd4515897e1a6a105c139041507be1a881ee89f7145427d429586fa0a5238bc02f18a11a3e2428c8a8a8b14c42a246258642189221ac4cf0bae10d2339c29f0b4519061c28cba802319cc0088bf484db09b465c45238a46135a2ccc0c71b5505ce38b8723002e00841c4876d0eaa05cc07285990e7509961b38264878f0c8c1e341fb805e1a3c0fd42798c8209e45198273145525c61398ab9175e2aca4b7c3711a3619e2158c2fb05220ac24abc3551ad51d7618d875c8e9b192436c8d228c0f181c0c54749899a077221dc96708760c8c147443b88761d244ab874d0ea62a5418c875b06de0a44367869f050a09344bb8cfc92db12ec5b5496b850a0e423b6c1b50ed91d261a883530e911dde2f28d1e8ee718643c0476d8bfe0e2c58e4765864e0a3a3a7c70718e513fe08f8728888310a422043c7878e10ee2708744878f10ec38d84ff194200844b4800f028a1dcc1e3894f0eed13fe4b4800f0042137c241814b082a0f1e3b6875312d21ca427a800f078e1dcc0918a43076a1d9221dc4f5001e25a426f8483078a00840a584ff0b7203c400b80910eca10ec03a8728887707a44fa89e113de27f421d874e92d31d144b3c32b051d06a619581a884830cac04782408b5b170c2d649658b8625524adc09104891dde39487330ea613d427f84370b721c343238af50ebe1d0450b877708fe25942ea895b0be525963a08d6d0eb5252626081531291258e4b183df07ca29424b1c9e507ae278a22bc16708ad0a3e2ae828e92bf187c610495d899e2d124adc3190e89256600b801d01d1255e394875306021d7a4aac291196d254e67d81d092a3114c5a082ce929f1334499494d86de0a1458d45d99ad2191a0a0c15302810e4e1428392855f121c157401181c200422ebc5d90bae1402173c2e70d3d252e267856488a317f4228494986e20ade15b81d0928f0f2453941a9811e06a2157c4a9055d1106092844085b3054c16c49458baa059c23a43318a3a2cdc5be83309287027402080109283077c49fc337039124f62e78d2c9277157c2be493980a2341a49bc06b167103de51a80f713fd24d621484b508bd24ce25384dc82bb05740b2866892630f7c62a401180222bea497c01117e524b60088d7e925700446b745a9802216a22b7c0110add09be008826e925300446894927802234c2114c011045124960088d2e9247004467b42e580220b92490c0111a2120ce0088ca2900b004469f47978022337a09dc01102751dfe0088ce48263004409847698022326a10fc011043d1d8e0088b868e8f00445bf45018022) (ReplayFast.packedGroup 6 0x7a43a281eb0aba091451f8a3b147a291c284852f0a961b9c59f8c3f04e22874513810312b100d61e3828e80670d9468b403186a225ba017c1b306ce2c72015c02b0ef500b600b802105d100ae3b9875e805316a425681310201009e30c87c2800b16542af85968007092401e82428003009c55a8001153e00a41ec8aa90006141c3358027156a000454f802907ce27fc1ec8aa9000a29e45448b35155e00ac2348a6b12e229fc1178ce88057009c55a8001153e00a41f389ff07b22f0455440059512009c55a8001153e00a41f389ff07b22aa459a8ab9000a29fc2a38275059228d2014c02d15121ba4317802f1552000454f802913fe00ac49c8a35189a0b2455c854704e629fa017c02f00022a7c01489ff0056009c55a8507131a264429686e30e021b9c37286af0d6a0ae46828cf907d612f421486cd0c462c4c0aa88810632234a017ca93005227fc0008a9f004e2ad401686e90c5e013c5358991131a034c55483cf155d00b60008a9f004e2ad42838b9d0a9e2aa4001c027156a14bc0014029955e00a453f8063005e2f2c5248a89005a2aa40138ab500022a7c38086e70d5e2fbc55d85eb1526313c55e402f951200b4554802914fe08bc53c8027156a000454f87010dce1abc59f8037187e34241fa8a2304aa19bc0c8402d800600a65448027156a14bc0008a9f006206745114027804e00a444040278052009c5574029805e27fc016802914fd009e01789ff004e29e401e80331552019429c8ad7012900ce000817a805f26040168a7f00aa000454f802b131a26440138a79006600bc33686710d5e18bc35b807d155e05fc0c38185149229ac08986ff0c422aa455d8b830a1e12f41db8bbf07d610e4314403380022a7c0168a7f07b600cc554402f805a29fc02a8001153e00ac01786ad0d661ad4318807d00f62abc0bf818501e2014453586ff15522e0c22c8b70805f00bc554802d14fe00ce615897d151100be0138a79005a29fc02a8001153e00ac4c789930da62d7c53582cb00661ae4318802f00fa01ec5578a4902fe03c402381130c422aec2878bbf086e052c15982bd006a014651a80f5151100d60338053037900ce0168a7f0da62e0c0198ab70b1a2ae41398a88806712f40008a9f005626344c8850b00ee0edc214807e804f009c016c001153e00b411b8231046a27fc53c8a89152600ac01983db15522abc37f8c2b14d628d40c28c57016218aa019c0351492000454f802d046229e4289823713fe00ac11a8a93151207ac0288aa900ae1c5c51180330c562cfc0c78ab70b1a0cf2019c001153e00ac49c81e5006501460008a9f005a08dc4ff802b151208c453c80510c561abc59f818f156e163455c802d151208c453c823713fe09d4040405180022a7c016823713fe00ac54489390a6900d60008a9f005a08dc4ff802b046a2a4c544823114f2061c60f86670c5e315c51a863b005f0f6c02d402d951200d453c802f00ba27fc0008a9f005a292407a8a3518562aa41ed80570de206e402c8a92806b00bc02e89ff151203d46cf8a34805f024c02e89ff00022a7c0168a49006a2a240178a3500a21acc3188c5680a32a2402e89ff005e28d40288093005a29240008a9f155e179c55d8bef0cc20f6c53c8aa900e230c2017c09300ba27fc0008a9f005a292401a853b1ac230ac1658aa907b6015c03c862d0d26024c0178a93060a2af2049c05d13fe00b4524818703022a4c5aa8a6a80bb304c53c805d01262a2451a8a2301e6000454f83f90136144c12c81fa8127018c62489751571017601c8063014214a40318aaf027a02546098a79005a29240d1809300b9028603180a1032a2aba050c0390129024e0008a9f07ae06e2040c001153e0fdc55b858d12f62ae202cc5e9157500b60008a9f005a27fc02c80f707ca04343cd405998922ae4207817c805b1b045574029847a00b2000c00100522ad45dd8aae806729ac4a18a3480532abc000844b157600a42828049088e183c6198c9115120fd453c8ab704b60a9c0fc8663167e1bbc3738ceb0ad500b63418a78805300040148a791866111c5574029952600042258abb0a0a012401680330d0629fc1198a8913fe00a455784470c1e32441fa8ab7031e096c3318b3f0dde1b9c2b584e90a9900ce0168027046600cc4ff402d805a27fc3418a7f110200ce1f0817c805b00040cb80278d0629fa000c0011511000e3298a7e80032abc0168459004e2aa40408a350002017c0198a790a4a012c0018ab517622ddc23e8abb012a14141178a7f07ba308c5ba8b82805b009c5548003156a0f740018ab500022abc5d88abb0a0a009c554852d0a9a00cc53c852500022abc5bb8437010228d402f804b14921b9c372863900b2086404a809317b60a8c0bf810314d6288c088802d024d01660768003156a00045578bb1157614140198a7916820fd42928b77086e009c554852d0096020451a8a49131e264c11c822f152629fc1548059033a2d7c5358a23059606541128177156e075c198405381d207540504027800200cc53c8081146a2924557852507a2151c53f84770a4e017c025865f126e025422c8469047229ac0ac8a928003020451a89ff0002009c554823f14fd009e4ff800114fe01540018ab51492009c1f080ff187500060198a79010228d40018ab51492000455c8c49045a)))) (q (q (q (ReplayFast.packedGroup 6 0x58c268819c865f0334601873a865b1e3438687a886130c2419683d907710cb655283e713ed0c2654b8a9b07c227d2183c8bb10360494481430581be3332181c56101460fca176c9450ca6115a174c4210f650b863dd84230f71050e1878142827b11ec09e4025804a2a2a107c20f04d10b4e24980a483e70a74176414b8862168a076c3510dd902e605c81f281930d9c248843301da2b9c064814a85970c042914027804e1eca149c0150012052a08ac0590b12184200dc01b022a30da140c301023e0a020fac57f070506be0d78293026107ce0648020800f07cc0fa800683df053c0f742b98246062a08cc59f02320ec2159c24100b90a9e1b383fc82230ca41cc4007800e044213ac7bf083e24120dec1bd039e16ec32c8af50cca19fc34f857f04e906f61b882ff02a2073c32c865715ea19fc345869f0379044608884ec800f044400342a5849e01da020c36700810a3e08f812111810a362f28098847b08f42cb42878602218a13fc37512a9033e0678daa84eb0cbc13f427385120dbc1268d3d1a5509be17f8d5884b70ce442b40418952316c5738041013b0e1c07b809d161509662ae81270bed09062ac85790b2d08fe01b859684770a1400b423586e60d4c639828515d908c61b882850f4e184a117c0df01d628da116c4ab01020ef42a9421f8a86087a108c2111b2108a60ff8ca6844b023c084421f96620f54035851a840f17c42ac8673004507ee03c85f10ab210b40114111822210743b341f9890a0c9422982cf0b6e14942f985f900b225442ae85870aea302a0fbc1d703bd072e1b380c3039507ae03b81d8819716ec6d240bb8176032c0104011871600420e3c1c719720ce419b80bd016607aa0aec415018a12bc6af812902b9007600e8cd7026604a40eb409f89a210ac25681b303b6077c4a080510686027a08dc367190100760b18cd519ae007419f833701c62b9c08d8092825f10cc0b5812f17c107b62c486fc83d734cc0eb806703b107a60eb893e82bb072419b81d703b225040af815d00cd075e07181d683cb33640ea81d781c200820d0c137038e357c65c8339017634cc0338021066e12140d081d881ff07541c384ad03b2077c0b48499012603fc0be41d581c6333a0dec32d05c105f60178b6e82e70dfc365865d1a41057624c80fe82b3038c0de411182221df20a6c03f192104463b381e5178e1e0c0f284dd099a05cc2fe84dd099a12cc0a6815907460ea41d28c9f022205745f18361023a31dc21f86bb0d86075422e81ad0b861ce20aec72d0e3a06b40ae41118bfa05340ac81ab03ae04440be8381062a31dc2dd814f150d075e2fe83a307520e9c0d586cd02221afc2e1843f02421c820b9c14d198a1cfc20f84170e321dac592873102e6075a0f2c4a7082e1dba0ebcc9f0e4d07561d483a70bfa12fc34c415982b21dd4636878282bb054c0be411187520e940884159829a05740ac84cd17ee1294397415983ae05740ea83a9074a056439e872d0a620d8469c873718ee1c7c39c815506f22594346845e82b3327c0ae815919421cba0acc1d702ba07941bf81d506c2137c63b848302b21d5c31185c30e12136a0f2cca10e49075e6628ca10ee1075666284bf098e1cc45fb873e82bb057463e814c82bb05340d585fd198a32843b88725097e057439e8da3029e05f20aec4bf06fe0574690417386fe131c0d585fd07520e9c24681730ca20544638875906121d420a6c14d0ec107461f6802282fb0ea41d2817c837b03840178414837312a40628415198e24ca0d1c0450dc106765d484710ba20b220a6c14d09bd0666142836f032d04460888c4283231bac1fd8013075d05360a6848709061d0c0bd8190829b121c23f872b0ef213040ac814d142d065e1aa830117b231c20c8c7350eea0644395419582aa07ba0c8c3a30752063e09082d31a81050e14b814282fb0444362845e82f7133425484dc82e706b41d483a7091a19740e8415d8cae188c0acc3a9074a054c22f413d89a2320a09dc01f0f8104c61b985fd049a0d4c4af412783fe1b52088c3a707521a5a081c06b0de503fe0498b23014903de26680f580ee0772079c16119b2067c07080e3009d03a65a880e881db0d9c0e440e99a9e252c0bb4029845e1db2007c00f00510396007843481a7003c2ef4011801e0042058c00f12850286007815c8137003c2eb4093801e182a040c00f0cd101fe007892e80fb003c496407b801e24aa03cc00f0b5101de007856e80cf003c137405d801e24a202dc00f124d0166007822880af003c4924055801e20ca029c00f100901460078796809f003c09d4037801e1dfa017c00f026100b600787688057003c10f4023801e1402010c00f004500760e181c5066e123c0ee40178b0a0e0a007c1ed004207a40078265005e00743a287650482005c01686ea802f1354015843b0ebd003e3a281eb001e005c0f489670aba256a01ac37d0e1500be3a280350ef500764b48745004200dc02781ed03d200bc13284fd09ea005c00e859701de042c062857c809f15743a2402f8eca00bc14380e5145a013c06f8712809f03643a0402f8eca17fc1b3802f0e8205cc02782890e35013e07280df145900de3a28765051e0f1c1958323063200ac3af87810eb61d043a9872906a216c2010c7330e8a25a40078021051e0c8c0a2875309fe) (ReplayFast.packedGroup 6 0x1bf42c380230ab20f4441841a58422214c10881a50a52047409a8845096e135c36c864915ca1fea110c54b07050696108884504b60e0c1b781a5096e135c36b86df0e06189c2a58220834b171c0f680371aba152c41584b70349096e0198382844331cc11041a596ca1c8c21d4167864a12042ea81670eba023c2ae81a5194d02f65b680bc80fb1bac0ad84d3071629ec5fa85ff036a2fdc5b3832916c201f418184b116ad08fe2698d1f01322d842c48b670bc608fa121c25b17fd08e6292859904723232001c2430006147a108c21106ba22cc2b1832710cd158e1ae8211013222ca1aec21106ba158620e88e48aa716dc0124011818a1054008854f8076043a153c369074102063758bf501c2019c044815b0716134c53d8081021d02e608d8aef054e04a424980b88a9b031c6608524845b038c0708d33009e08b40eb421187fa150c108852d04220eb4464454b818e15ec42d859882570e2c269812a861b0a145cd41e9870e0a5c66c830d02c2215c0ea81e889e708d4403421189e6150c1fe412b97ea1bac53d80e10256019c02e83250421150e02e85590aee165a0f3c353050a079a29dc3b5069113ce1c184f307fa0d8c128c57b18f6369c2cb82510aaa162a29cc419103d13ce29c84f288a7106448842cf864a114c16784851606023c60545398c3214ca29ac38d05fe238428a80f88a67107448444f3870613cc1b28d1707f913ce4ee84f3075a22aa279c28506de12dc5b243b18bb62b6a1cdc7a1046a1ef20d0c72316ca0d4c3c540a38dd6056c5fa844909a617fc0da84af03420e6c05184a3076213cc02e452f88421eaa216c5c9085914b630c88c88a5316dc2b140cf83fe033a293c2e705a51496063857b0c9a166224dc3710c010e860da85ff0716185468f8bf507421baa099c08f02c2067c094813303c9006e18c8387036a023c5808161194e126c0cf804703ca086c278801a8a3b00dc0e8451b86f6321a28ac3190aba357402b85f08a27173c5d285f10b0e162403c450f818a3302202ccdd0be90856050812d010105665d18214813f056404f40f5870e03d20e8c405169a0eec0e8450d86722faa129c25306d20d321d0c3a116f1044e0898b8081cb0d0412880e4828b00240a2442f80461b6c5c842bd86ae093415e412d853a04b4217450b8d420ae20efc3a302aa077a204c08f160907ae1c381ea842b2d7410a84088a130c0458a82ee849f021c127812a833b067466b42bd8b0a14520f4c0e1011e04ac0cf40f3811e0c5c079415f857a184a05cc0c303ae07a40af80b88a0f0dcc354450582c612040d3413981060082095c12b02720082280c12b004113fe2f28ac289fb09341428cd0832324f40c8439389a20e4a097c16b025d13de3e687ce89eb1fa420b87e684bb097438644ed93be06dc2cb44e9852216b2271c0930391136e1b782fb05221a0415c4131850a0bec1488130891b184c17d82bc80630a1401844778f8a1f8c09287d887f32b4c1fc8a248323185427584a909a60e2c2ff819087970bf40b8c17118e1070e2e78315174a0e142c4858718ee07ec19c81c286cf0d9c405812310390d9e08f812111790c2e1bc85c30e290bbe18083510721065e142819685870bfc15c42bd95ee0ae61a9836f12d505f65d2831f057a0f2a0b8c11f02e103fe28e8596817b0a5c1c485cf174a0c3c2c3858905dd016e0ea80ff01c2016c0be802f067202f40498077085d083602985f083bf18fc15c402586c606d41c3830f052e325c31b82c31b260834012805303bd00ae1b380c300550bc6269838b1ae22fd213fc15504fd0a3e147880d02462082177c1fb03871224177402b8dd62fd40bc802b03850b060a08844854b037c677422185a220da03dc0c3061607fc58c82c1049e01ec04282211931077e1528c00838b31744094105870e077c0ec848f03aa03fc0b480930dba041401d81c485df17dc17882ef0aba309a0a0c37b028109be1b8826e88d31a7c57a8d988897112c455445d9aba220215cc2fd0571115e26a80f88897186444b4445908a186442c443b86a61fd2068c4bb09c502be63180af01a10916045824488731954309443586fa17f4607434786fa0d1a218c2630b21102e2bc8d5a87ff0ed454c42bd8a8201b205cc7630171009615e8024822b13dc08a40f7870e03da1d1c37907fd08ce1a883a281fb08cc07e42cd87160b32200c37112a50ffe0aa896487fb106420e88fa87f70d5429143e185fe0f821fbc41911d10f461e883230be10fae180835112d50f9e41a82d186de0a1416843e186aa1b3a1edc121115d0e4e02881dc85a70d4c1c9413f8076041a097c02d0215027e25684d1013e02f44a040b389a204bc09f80bd0166075c02881da827f1344097813f03d201440eb82d2827f0d9409f81c285a7077c1a082d312810f462e385b500450f1e4ee83a3174d070656f81c0877f29d45ae8a8c877b00f401d82c116190ee62478400876f2f3412443af849e02921d4c2451b5a2cca021c04304d50e9e2ca80050b15032621580c88173008405c80a4874b176438643a386b2205a101c55d0656080a12cc32304b10e662da85590bf101be215846f00de2eca1cbc289072d0e0e210836086ff10ac23d8ce286c310743dc434388f610ac26785cd12ba0cf64a58b1108dd03361de80cd08090cc66198268833b)) (q (ReplayFast.packedGroup 6 0x4c2076ccd519ae0cfc11640cb819603b411a8890819712d441488ab01770a1439140a3914e34dc44b4093881a205a01ac897006a205a02fc42b033900d60d582bc803b1084065801d00be00d4170405f81960074375815b17ea075c044838b09a629ec049810e806b0574051401d803a00d421082e0806b00740658059095e00d466b8cd519960cdc0e480bb00be01ac66a833702c634dc0bf850508ea0cac2f1879304262b2c55f8a051a1e2b2201ac0cb0342007413a842102221ecc2108059110e084425c87a5050a09342c28411006a35cc3d641a1803a067e21087c2826731f4478401d803a032c0ae841918fa23a2092cc7d11ed0076065801d02ba0eca00ec0cb024a084400e813311ba0bec16982e7123904ce092821102ba04cc20c88d482670a141a8841108a5049658081d5070e0c6c247813310ae0ce414e84e28197067c065812508421022092c12509d6032c0cf8275034210843d041a1884212d41b782850341032e06584eb0249032e092838b09a6067c0df830704ea12d469186d70db21b0c324870d0196090a183c1250716134c0cf830703ba09d40a783f31a450c1e40b81bf833e09d469186df0c4e06fc1088351072d06fe092838b09a6067c02c87bf1a461b5c36c86c30c9206fc19680cb83ba053c06541bf833e1efc69186df0c4e1b6432482110e1a06fa092c421060e04940cf8408860f1084092819f073504960cf84e7024a084438686490db2348c13a8d3705d1090e02c87a90d922222092c4e7033e084438686490db234a4108812508420e341b7874b12ad06fe168878a833f06fc121819f17ea0384375806701121124183808108750c1e040830708322272183c94d083a23e2121c19f17ea03843758067011208442248d7909aa06fc38686490d421b6469184430102106421b41bf833e020429c419f8422139c1ac83b1160205841c384b3060e0c4c26b86d90c9206fc08e819f011e090a0f2c38703c90c1e1a384e7087a016445288ef050a0dbc4ab841d060d0ec621e84e718fa06ac10883b107ce0eec47743e784220f9c1fd82fb09e50fee25c8cd506d60fea1f3c1ab114a236c142897909b50ec610881ab076223bc1f38892876306ac1d8891511ae04c445043b1876203b4279c235111903b66168aeb01d90ec645282d10d3e1c0c1d844e7887a208c401823518fa205221ec43d04221c3432486d90575110e07682d1111d10f663e881709e620a221dc4d500fa23b221bc07d11cd104e142841185f6141a206cd371049102e20c8800881331f43d741e582c210240d3885701120a740f243f38dae1b0c065c0cb19cd0eee1dd874e87cf23ac15e88ca87a310d446643bb912610d446543b787e635da02cc2a304220a9402c83b7004e12d426b86df0c4e0b4442243b7854a0a8c108883480b30a8c63e80588767106444f43b191b230b448c435d9a4610a421e4335904a19e440943058c3a21c216dc8e50c322422161c8290c32205a141c2a300b109ee3aa87f084b7179c163425589aa10843cf879a831728e42088ae0817b104c2088ae30a7e2b82057c35b015d01a606e878480b331a401384590422135402c8069031618643e587f1017a05dc3ef867902ae195432b86490c4609542db825b0fae14c43e48ae5023a0ecc3ea425b8b6e135405e87df0cf22bd434f86570c46055c25a82b905f21f542ae85f10fce16ec6334255835a12d43f58429126a10344b08696831701a4182805904221f2a034c7e500b3009c22c821107fa0fd412d856106de18640c584370a6216dc02c825506c615ec637827b02a6348432a864900d2340c0bb817d192e0e74414406994d201a4532427b83160ff42db857b18de20c202cc211004e096c2b0818b07fa135429885b70c320dbc13d8d2115ea1a7c02c844b0a6a0ae202cc02706de348457a869f0caa19240a983fd0b6e10dc22c821109aa02f40bb82c314c229a45728adb09ce047405386f50aa21b9c1dd8443050615c402c80011ace00dc2aa852b14c509ee26a8459088a02f40bb884102aa0bfc52d83231061062e30c836f08b213540c581531a421954324827b05b620a46a0891885b702f40bb848914c10b0e40382c3102509ee1b7818b0c320ff4602811d12920bfc26a827b123202f446c427b9a42195c32186550d7a09ea0c5c3fd09aa111442880bd1082055417f818b0b561fea0c5cc0515d2047441a818b0c8a0ae2141cb4d07da127464a85b700b215946b3858903a109ee16c85bb08b213545848cc305f2169424485f284b7050416083fd04f614c469186d90dbe1924313825b0af620c41d887fa84f70b041fe8d230db21b7c324862704b62ba44288d410ff5096e1f382c084a32bd428d4221964a09d2013cc69004d06962c98595026b155401b402787fa009c072c41d1209009e0d2825b004e039412883d081cb03941ae4027826a009a0b3c55d076d009e1108251102e184c2258adf0caa09342108649004e06fc08e852911da345430986590cfe196c06f837b035a1f9447b81670bfa09ec2c288cd066a0b6c14140e586c60e0c63d80c7081603921dbc3b70b2904d609a856107a31864299835d8dfa15fc230841d113108862e381ed0dfa00dc011c587004615642cb4135826a088212dc2a5034909461b182510705069610881a510a611142e385cd03da) (ReplayFast.packedGroup 6 0x28407740a7823e048c40a40a1814201e4088828302b60dc41fe8137078e050450b865515ea192434f8161177a34540e0888b1186029c15c811705fe22b20b0c80f07d6201a0a0c141183602220adc283102e1f9424f88b2827f192428541118222028403c828301da04fc1fe813706d2056c3e58199106904fe09f87fa822301e4050828307fa04dc1b4811102b704dc1d0415982aa0f2a076c2111075028e10f8d1e81430ff403c81250ac203b418d838901a62e9405485cf0d36161c24b848f0932081c0ac81650142100c20380371aca166c051822682b31a4414f85b9006e14841dc40ed82b2049425a837102b6195c31186590cfe0dc420e80ed11a622640fc80df02ae0a144808b9b081e24d20acc15901250496092854a82bb023c6c0832b02cd056e06f81d282b3084403382a3054d053e1e888f680f301e41fe8b2501dd04b628780f881df107416d408988c21f5a03cc12d07fa004425780c508b21354044807907fa04b41418137002203ba0a0c7df0fb600c43eb40ef8506024c20e80ed91a6226401888b880f304b41fe8011095e031422c84d500f202265d280a90b9e1a6c08b8499192a1224201858d006e32442fb85ef0b3a00240ba8319044e022203cc3fd018a03b468b8339066e0cec07782a100f22d6c28e40ed88b213540968489098a0ff400881770506345c20a8337052603bc59880ed083a20f4530412d87fa143c20e888081df172c6a240ed88b2135424487cb0fba1f840ab894680bf017c05d80ed01de050441d40ed842202ee02f83fd01da02ec2628011058212d41808351025902ee22c80ed0546017c1fe812909aa053c3a687fb035a054c28c8817038604dc0bb8813066a201c1bd89730175053e07683fd047e017c3a684b5102e08cc0a740ed87fa03b4592805f096a345c1a7834711ee053e180812d86de148a076c05f0e9a03b440b882906160712076c05f0e9a0c041a880ed1051017e09482830fb6017c09683fd164a04a4141845909aa1f240d581370fae08fc3e581c30c260dec0bb87df0caa055c14889731a9104b609483fd00be2c9414187f10f9206ac09b87d718ba0af43ef405f82520a0c3ed812900be1f9208bcba50152173c34d8587192a01e45fc803680bf0ff402f8129050604dc3e582310fad004e009811704a5017e1fe805f002204b202fc05f02520a0c09fc2b3054d017e09487f100be042e09487e480bf017c11a81290fad017e094828307fa1164063857b065e042c64a8d1903ae07740b4814f00bd04b61fe84b502522ba420a80c50fe21f5c3f2812d09fa016c06a8b9f027e07aa09cc0c70af608e46064137818e15ec2cc8525047a043a099c0df1b1504b609687f080bf1f7c3f887e500be1fb2096c7d70fbe1f941a9841282530ff400e854b07fa0074092c57b1aba12ac063857b0a4a2d3424e868e822b0df41ba88ce82231074421406780ba2fd437580e301c215e40ad8067005a083a083c371072100ae05c802a81e713bc08a40ef82fe0a0a013c2a3004d02c61fa83fc81070a140d74059998202c46c0404f99e6101200ecc7d003a020c07784270f65007600e84811561007602780ef003a23b409b8485035221e200ec08301de007402c8845116623c469186d715ea19e4466831b01e60ed447240f39a461b6435e842900b20d7421f82a905560efa041c0ef010623a2077c0ef01e6108c44c40f381de020c44f40ed897203b2077c0ef0106007406540ef86a60a145d040838842020c1b040ed86e6148a041c04f1a2e0cec20a81291abe031469384af003a03b40878083192603ba076cbab0272041a027c04f0ac102f60478d74809f013c05e80d51999032e20e8419108d02f600e8092806b00d4660404f809e158205dc2911aa1028e5ae8ca681271074426404f809e024c24283431472062c05e83cc8127024c00c841d0462226a049c01d014612dc1d68093106d028e00e87f5046a1ff2027c04f0146107447140a3809e028c05d8059074a22ca05dc04f102d028e00e8844809f0a9400e80a30ff6013c15d40a3803a028a027c6d9009e192429b40a380b220ea044c38905ed013e36f862705a100d6653855d08610076027801d006a12141948088806b013c1c584d3006a00741368035009e01641b4801d0176332c0518d1e81772fd402740a3871617fc0da80d30d561852044c5b300b901f60b0864e80bf0a4417d8894809f108402780350f49013e63e80350f6600d411a87c2806b00d43758bf501c2019c044801d009e071c02c84d500be01f2049c36f017501f603e82a680bf020401a404f88fa017a01ac01d090a013401a8891006a032c00e8485009a08d463e88cc806b00d4076804f0126028c079821105f60fec45340f3803a071c205409381da013c25c821106f2007424280930356044421a87070c1216ec33a8132812703b400e81c70126013c10882fb0a4d013e4558125003a013c108803506da0bec15a891081db00d41d980cb185a1c1c2fe801d038e0844148837506ae352420981ab18fa205a065c8ab003a00d40278c7d11ee2534488404f838e20a2026c31b03c900d602c801d006a12ac5808cd903aa0584079849901c2085409681590042013c044804c806b057400e8485042231f407680cb11ee23c401a88cc81970dbc065891d104a237445381118356))) (q (q (ReplayFast.packedGroup 6 0xc45440b18162000c0fe40b78d4a0ae2058c0030f620a143d1409f80062212049c003120d022600188768103000c2d040578006231c46f846900ad007e001801e80df000c09d406d8006231a034c0030f81017e64f802f80061f04013c003083e241a00ecc9f0033000c479400f8b4a31fa001c00f0112000c17a400f8842003c01783fd003208441518003004e007402f81ab0e9a31c41ac8647027224744558cdb049a23844ca8c6080bf017c013800f07fa2c943e14027805e006410884b7001e23dc1b78026805f003c3f8800f000604a40cf40198126000c00c802f000602040948283001e1fc446485d918e100be0018019005e017e0078828805f000c00c802e804f0d44013402f810201a41bd84bb000604a4141800f11ee1fc44648351060204ca013c003059500763e1800f8006003c14181290705004e2e7809e801f003c108800f1076004c001801d00be0ff4094800f004e12ec09b8ba70fb623141378b6d11590076007852e8027003c01388b2801f00741fe817f001e0a8c01385ff005e06d41c5861509d618d43638d1f0dd6161c09b8012805f00bc0078003003a0dbc1d586a10d4e192434e8c710ff612ec036402f803a05fc013802f018a13ac5b68343016100be001801d02fe009c36380b6803b00bc001801d09d61b1c05d87ec803b00bc001801d00ba18d42328203000604a412a402f80de000c040812907fa02ec1518137005d020600180eb146e020406e87908103000c117406f804e000c0858080801f01bc007800306de0eac353869d011312dc036406f80060e0c1fe82a3026e02ec0088129001e00be3e580890fda15fc37e400f81020ff4060800f09d6032a007c5cd099e06cc2ff842b09ca11ec23783ed07de01bc007802f0a7e185c22640cb8182000c0408129004e2db405840c58006009c05d88f08183009c040800300be23c205bc0eb146e037c4224081804e0ba2036c00309ad01a659283fc804f1314013823f07f9009e05b86410102000c26a806907fa017c0e1802680d302dc32080f30102000c13a84e100da03ac0bb8a3714da01a40a9815510721d343fb40b780060d7c00e409f87122e940be831f1aca161c2ae8d630e8d020618e828280ff088c2e982f280f30c64106406d8b9e0c541c284a118ee01b4578400380060e0a02bc3510b0500de18184a28007000c270800318fa0a0c433800318ba000c04c82f9006e31f41fe8b2500f21ffc3ea8c710c96190c3238af5023e05c40c68073021a043c06a80b7018201fc4188151060900de02b800318fa0ff4141803680f3000c1fe83850c82015c15f803798ba009e09b81411105000e01b8057004e044403c800300ae009c04083fd026e00dc1b7827b0896065c161407980060dbc01b8057004e01e404083fd026e14b413d844b06020a14177869f0d462bd4321809f0c26111204fc4d1082a345c08e83370c0d000e04f8057004e0ff409b803701a2157418c8d5d0b2a000c2a083a6813f015c01380370222020404f8037022a015c01383fd026e09ec466844b058608cc148824d035631c432386950bfa23da04fc03700ae009c04083fd026e09ec08888cd0896027c22281ad12da053c32a409f80f202041fe80c5013e2f0c5cf8d17066e153c1c94081806e020430c8057004e01e4065813705da12040688603194e15740478b2d1682283420c88fc81a300dc22b40cb806e01e41768057004e120422b86030656329c2ae85f70bf22e3c0048cbe8103020402b8027026e0fda040c03700f20bb402b80270222112c1fb8081058603bc0d58445029e10e2040c4d5025901e602b803711e2186448e403780ae009c01b80ed118a0ff437e81370afe22cc230888a806f01e402b802701020ff427585cd03da2db437e8cbb026e15fc19f836b068602c401b808908c2228c0688890806f0d4402b802707fa04dc3e58835108221441428291024614242d2814b006e357441840b1908a233447680d10fc9020603c8057004e1fb405888f10602243409b88a705721a7c3508af50c92184c63888530022209203cc057004e01e407688c506f61bf42bf88b301be184c20c8659117e19fc092830d111501e6072807902b202045b686fd0afe0d0c0658125027e056c30986550c921c3423088a282b71184403413f9082214441a87fb05f604fc38640cb8196184c20c8655103e3224485408182b201e402b885308322434092808082b3039403c805711e20d0c4228817074a23b2072c05707fa345c19b8cbb01c90206453828501022374050c1f51749020624688a680f3015c27580810832243202bc0a118fa0a0c02b813707f9015e0508c7d08b213540ac831507fa015c2ae85151aba165451082e516a616bc244405780ae057403c88310ffe127c43340578142056418a8c7d00f21f243ed83fd02b6157428a8d5d000a16542d28a2100ae15040fd84410fd5056e0508c7d0fa905660ae80a118fa01e40a087d502b2056c3ff415990821fcc0ac883a82830c9c2ae8d5d0b2a000c2a0814082bb028463e807918ba084427087d50ffe0564437415b82b6127c42e415b82b2219a011c03700450506130800309f6086c0048b328047008c2c9411788ee029c1ed406b9672316403581d8806b36045e68034822314b445940ef89aa15341b480f90037153400d815c8143) (ReplayFast.packedGroup 6 0x23ec0558289027101060448033012612a402084c911a609d414480dd010d02263dc8033806601e666280928067024c26f808901260dcc241888100f2241448087e7018a3484019865510322c3c2814079920a2134049855d000a36346ae8605129e0e9c08b84f909de150429e8d35000216e42e1807911a5022664f8092810b13ec2cb408198f2234c0f786ea806722e4298803311f62414228890080e3055417f8da880af124426c405182820f941f48a52809f1e3c3ce8795018a1e6201ac15302a221b200fc08906020362001c1cd071a03c400f80eb01b6000c0768a2c80070dc401a80db039a0e3407880eb060228bc0018319004500d66cd82ee8057363c40c835506de23ec4268d3b0f71008e015802301ca027c00f832b09c20064040803185122a02015c0690046039404f802b194e08a42ae86030656023c167803100e2151c56b81a9034e0f540274031812630cc184402b80d2008c0728035013d008e017810b00ae006417f803101820144077815500560454011808d010a05c403640858b0a042c17f85810e121c3c345862705c6087404f82b90115008e08580ef0716185468f84650b1216ec04f808504fe01b4011808b9a6a02ea011c10b06da0bfc1428cf5024a35940114085813e0bfc344868b0c921a8c15c80bb1a6a01b408f8ae48057042c077815500320bfc042806d005602ec0458093097a0f2404d808d0b86118c1d1409b9a3e028c27f8ac681170a1400c402b81de042c0158d83011a077c079408582fe14c401980f3024a024c244854507fd014601880c1010a02cc036810b00ae0064275808d00a202ec098828512ed014601880c1010a05fc05980570032042c17f809b013e02f4275808d0b0a052c26881370186360c064811b024a04b40798d4301260ed454c897f153a1794045846700a211e205eca9515020a1405d81370186360c092812d01e614ec049408580ae006408a83550062030408582ff01360214219816b017a027c375808d0b0a13440ed855d01c60b242e8853f0002299c16e8a7c81c7134409e847908e203cc2f28afd0a9102f6268822b165a11e204dc4d101c605ba042c0310182015c00c84d102160bfc04281d717ea076c0468585013609e454880fd0219026e5fa808d0b0a006408582ff09a2026c15c812f0175026e2618019022a0d54085836d0d3e1a8438186490c1a34542dd80f3085611ec233846e810b00c40608057003204540d58085011a052c2c2809f011703c4085855d0116026c12283a914ee2cb455989fb18722a9a04dc2050402053c03640858c2a347c2c3809b013e022c2ad8209075100c6018805789c2027a018c17f00ae007408582ff02a200c4042809f02b20c8c2ae8d35175a049c33d80e914b50216085801d05fe0db4046856d15ea1a7c042839106aa02f2042c01d010a040614280ba810b0074085808d0202054417f81cd02fe0d8c07c81ff0aba0c8c5d680850532296a080c56d15ea1a7c17f836d072a0f8405ec353022a02ec490809e8063015c00e806d06a2042c148815105fe0db405e86050062040408883ab08021a7c24582768063047408f8123022a03cc2568343039603bc01880ba82031c4437a806d06a20a440a882ff06da040432a86890d42073c16f8271020d040603683510522054417f86490d0a0ac415681f10a22056c077810104a21a7a0adc2ff018a35ec2df85a6820332ec1a1834101e60ae46a080bb04ca045205ec01d00da0d44085829105fe0db40d6808d029615b405e865515ea03bc342861f0d3e041c0ad811d023e048c08a80f3095a04040e585a504ae02ea02bc10b003201a403782ff00ad056e2638da080af0064144805682b3057c05d402180ee07cc010415782ea025208bc55f1436162a053c117014e2022069c36f06fa034a076c28901d9053e26d80ba829717f4046412f89a204bc0ed4113888e044a0a0c9e307c6279a09fc87505fe21aa09dc49317c904e61aa82808267123c577412d93be0cc2062c30102462522043c5c30b0a0a541998b8a80cf03140ff806705aa02d4043850081ff145c07f412982fe06ec5c440038006323a092c003121d045600188268223000c30d410b8006237a079c003122d03be001891a81db000c45840e580061fba06fc0030fa50366001886481ab000c43f40d3800623d2068c2ff02a20dc414480d90379007600188f301be0354068800311e600744a78844803b00743f2800301da233406988f70b860ddc06f88f305b20392076c8e50792000c47984c101be121c49e87e511ee054c0b9800311e6117c21480e5890623b206fc00309be23ca06ac47f11e1034e00188f319560346474841711c9032e1aa8bd91a8103160ff83631632093c5fe408d8006247a033c3630642023410586250aae0a6c02a40598032006e0018c9f0036231c48d882700b22154033800306e2231c04088df0522055c33c86570d160b7c10e86031109019e00180d3074a245a01ac0350c05016603382a68037000c64f8059018a231c48d8827123e243c48b8373003621543868647013e2bd46538d4b01aa08941318d5c8037000c2a6836900362212062c00300b2327c4638827123e000c48d8917085217f40d584bf04b901660018485193e016444240bd8006231c04084e911bd01660d480590179030600188548177)) (q (ReplayFast.packedGroup 6 0xc0098069004a13d402d81150aa60dfc00a8009017e09a40258047007a014408f806c802b004c03480030aa60e1c00a816d02d201dc3b1802d03ae0294134826b02120fc41cf83390b22162c27785d30a822bfc10c4015802601a41c3801501c202d40f08499075d00560098069070e000c012805b0aa6003c1bf8d5d0042005428682f7068a010c2cb401597ae00542c887050a82162c2788063078600ca00acd8718222f9c0f08015092e123c2278454804335740098069092a00840ea8bfa8043075401040258aa610b4255857b018e14940668bdd03a20c6403b807e802703c400c800306fe09d41c3806b01020a24542400f80061214026802e8007000c034801318ba003c66d81e901720162007c00300d2317400c80f30026010407281151a82192c35f80370286009400780ee806f000c0348013008204540728c5d003203cc090806d02920c0401b809e800703c462e8002802701a405d8c5d002604541ad80f3049a0044046814b00320a1400c811503560df41c38cdb0986161402e80e51a82032c32382f901b501760f4805880270e1c0918bf719b600640778285063201ac0094041814e03840618aef0236123c07a403786322902001c06f00da006401b80e501e6008c03783010006045409480318632027a001c3010006008c0348123063200c2001c019000601a2009c08115860d2c564401180820174008808500460e34009813301150046008805d06be0062008c0690022000e02f800301c90176020805d010b008c00c8d7d0385017600880c10176008c14280a0802300443638011006f026c0344011806e0e2c68f86eb171a00440748cd50256180c091805880232fd40708d1f0dd6025430a858709a606d42ff812702fe010409180111a3e1bac1ea84d300ba02a42ae808502f21ddc05e41278a860eda01bc54317ee134c0da85ff096200da03ac09700ea27c2091c17b013d04766a9879881eb153c07a4119894e2f7208bcca10372035448641138aba007a088c2ff10d9042e4fa80cf13f1041e4f380c513c9041608280d1019e282a082ca0701562b3a07fc0d1153503f60688a7081db17b412d40eb81d602cc0648a1081d728540688ad881bb2a840598aaa81b3310437c810e803f007c54d80b31549007e06780c5152d004e00c804100261a6c31a80ed00360f34034827501d6037406c401381fa0be400980fd01ca007c2e7804105f2157428984890bed03f631a801901da01b408a80e9023e03045b6894901dd03b6187801281d3039465584f48007000c0604091951e03244f9408f811e0244047886905fa217a044c24904962f5c04440bd878202f2071c0090789037e2418c9080eb01d406f40db8e0619f413e8694806f1bac30a8d1f17ea025401b40bd955a2a8c05e8a9881b302045184017884a005a06ac417002d03461f28016819f0f8c00b40c987be005a062c3dd002d02f61ec801681670f5c00b40ab87d2005a038c29700e100861c3802080cf0c5c033407d80fa11da00dc38d0035029e66c81048147064c089409b81e2017a04ac46b0231024e28b8b76800f078c003409186020bfc42e408f89ee1f4200ac0150289010602084cf011702a40114089986600ca03ac075002d021e20f801680c301840ab400d801a005404a407980f2005a028c01700a21bcc4b140818792005a03ec17f014d01e66648a0707be2b32038c30f16b1015e07f83c480670c2400b402b876a005e00b8c6900561384430402b80560c44440402b8126234c6508c7d0fce0bf4015881906b224042368079120900ae00b802b09c20352015c017005612bc2628cad11a6132411089090b86000414684de802f005c472402b802e23940498c65023a2fdc25484df1656026426484dd03360dac1c082f9096613d446884e1056e20ba00bc017012600cc49e88d306de015c40c8355010e01f427a82ff0056120c23f827500e21edc65788f88057024c019893d11a6021c00b805700fa13d417f881906aa0dbc1c6802b00ba02041cc832310e60e4435086490f36367443d4081812600cc043801700ae00ac3dc8081083622d2040c0330126347c2dd801709d609d4043805700fa13d449e88d30512065203ec093127a132c2ff838d090e022401581b50716347c02e81dd08ca1714178807d069a0da410188730126347c2dd8081117102260498487064a0e6402e802a810f00cc655809280af00cc0498cab0066024c157893d11a6005c0c884f50f7203444264017802e24240498c6d010e00cc049893d06de234c64f8ca510322c3c02087e705fe032c1c888ff0d3e126c33e8687059a2122020c4cb08fe015c0204087802e242414288990126329440c893d11a62c3c26584a5193e0acc2a584f5011211fc04389008113024c49e88d30996129402b8041010e23fc424887d093e096445b408780e235043238af50c26212a020c5cd067a11ca019c909002f021c42680330f72010444c828b002d021e04980330f72253c04540418066024c02088b9010e213444081ff0646157469a824b00c60ef40488c79090e0962043c08904ce1954324808f010e2062047c089008222e444080cf0117106c47d40418066017c02040879b3a022c47d404186a202241b98041109a1f9c18082891961010604483730fce0c040208819010e022e2bd845c810f) (q (ReplayFast.packedGroup 6 0x1600085ed001e001402d8075019202ac5524005829a165a001c0770215000601180051b120004001809900220024016800b00c2001a005c55d000900260008003001200f402040098002001400480231b1217842f3801300060264008803900b2006417984970772157409a8d67011e01a2004c023000a36240054007801a0072002c02300060014008800f011201ec3ea80170099001600180231782007a000c0030046004427a8001002a002400280071782005e0828185021500160368017002a008c000801109ea000c0078c7517ae2f040448004802b0f3c0004007804600045eb85e105e61bcc5dc801109ea02640078015028e012c00385fa8013008c0048d890001005e01a80008013000c026800100462f02000c0170006014401285e1002e004427a80030046003c013803100420004004800d00e600a417980550056051c2ae8bca80570d5401d802b0306295c1c78a4a80572b042a482dd11ad00a60018023001a00440078029046e1b04076828f050e00ba004c00f02a6214400487fa800300840188027004a178400b801109ea000c007802b007e000460081488057000c011803706920e1c2ae811115a500860118021001e244c015890c8043004427a800f02a60554010800100a62142000c003004e0004006c07901d60e3c02e4001804a004401885e10bce005c04c800f0aba003401b825f00020cfc22d8067011e2a3a010c01109ea054c00b8033004218f2019c00f10a200ac42740318062004427a80230066054c06a884e807f00ec22d8acd0306294201dcad103062952019c04704e9009e04c8023004e035447340278022005c013809909ea0554010863d1199009e00884f50132009c0a98844804f026401188f0804b000c00f40178022000c00580170226025a00bc00b0046005c5cb80210075005e005801109ea000c04c800f004e018c60e801701da0094017807d06ce2a3c1fc80b3069100be52680b3149d009e005800301320044007801f00d6307400b80dd01da00941c7807d148a02cc5214017807215741e9400b800603ac03c809900ba0e3c00e40078aba04fc00b811c8007004401180070006008401f802702f2002c0ed4027801e02040034003800e00fc0078003070e002c013400399220f040178033000500fe003800f005a0362003c05b001e30cc04c8011007a001c2f385e101261ed40db8bbb01da157404880450026023c00c8407092e19cc09a4007800e010c008805b00ae011401f8049009e039c07d878880af003c02b4043804600440ba800f0f6a30cc0118011008601c45b98246800f003c003805680b7008c007805a806b008c6c44005820a01341798005006a0b5c416404f80de013a038c17502ee0bac37085f080df01bc0c08187019229ba037c04f00de060c4f680c513d5010e0118042809f041c04280c914b1010e007801100f6020c038807f1866010c02281a3006609d40458c5d0faa021c0274043801e004403d84ed007a004c016840702ea010a038cc3301461bec1b2807081170c3c16340858156041a041c02300f6003c008817902ee020601683c080ff01ec5ed800f021e011402b407b879e007a026c04d015603f203bc0ab01fd01d64fc80c513ed01be50480c5141501b6010801880d72a140598a8280c7018c05980cf15a901a654680b3151d019e16282c706c6085a031cacf018a2b3202fcb990b29017602e80b301a2280a02eca0101922b1202dcb39079a13bc07140558f8e0154408405980c62fb2028c05114bd01560aa81510ff1014e015883e80a302cc52e403b972e343401d838702d207da026c9e9019e27b2025cbb902060432001c1190005011e08b80028087037c00140419652000a01ec13b000500de3a4800280670274001403182f6000a017c0f7000500b64a78002804f2c2c0014025960e000a011c47f0005008626680028037137c001401989ba000a00ac4a90005004e25380028023121c001400f8906000a002c00501a2033c50c400595ba02ac5074003813e00141c6800300460c642ae851300210016270801c8007003c0028115004e023400180c100d20074011809f00f6004a007c027011a000c0608069003a161423080bb026e03540924005803a008c007806d00320394180801b0376047c5208149085a2a0404f81010aba09040028015074d006e01880228033009c03481bb001e007400d82ed0045003e00e808d000603040078013847602ea007c023001e03941b1801d06aa000c060830f0c2619543248d1501e616dc1ce8c96801f009c034802300ce027a003c03f000d0026214818e800f01140874003804618d462e800900320404046800306fe03bc25f80090176093400c835300260494069800f02960e1c016805b024614c40348025063200840368d2b015a020c34f86a1016e1c0c33b85670ad2079c2c780db0c1a09cc0d885c10b7a035c003402d817609341a98125011a052c08a81ab18c633d4057809f0c8e0be42b3855d0b1e036a012c0b100d2157403a402180da0c0407240138012000c216801301f206946ae83190aba14542bb89230b6e2882009c019001202ec11a808c8013003c001842d0aa6004c034805b004a13d4004857300aa15e400c801580a604540368301023e027c5728319085e088c325807305e6190c0c44009801e) (ReplayFast.packedGroup 0 0x36008c00280010bda001c001806500bd001e00085ed003e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18420 : (runProg 6 (evenMask 217) (s18420,get4 s18420 0) p18420).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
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
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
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
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [9] [12, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [12, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6235 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6291 := (m.poolC false [10, 63] [60] 0 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6347 := (m.poolC false [15, 63] [60] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  intro h16 h20 h23 h39 h40 h44 h46 h62 h80 h87 h88 h100 h103 h120 h124 h126 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u104 := (R u40 Z2030 40)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s18420 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5093,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z921,(R Z6819 u88 88),Z921,Z921⟩,(R Z1971 u104 104),(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R Z167 u20 20),(R (R (R (R Z5380 u20 20) u62 62) u100 100) u126 126),(R Z167 u20 20),(R Z167 u20 20)⟩,⟨(R u23 Z1173 23),(R (R (R Z7423 u16 16) u80 80) u88 88),(R u23 Z1173 23),(R u23 Z1173 23)⟩,(R u124 Z2278 124),Z3542⟩,⟨⟨(R Z374 u16 16),(R (R (R Z5772 u62 62) u100 100) u126 126),(R Z374 u16 16),(R Z374 u16 16)⟩,Z1425,(R u113 Z2521 113),Z3875⟩,⟨⟨Z567,(R (R Z6312 u16 16) u80 80),Z567,Z567⟩,(R u93 Z1580 93),(R u23 Z2802 23),(R (R Z4730 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z5172,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z970,(R (R Z6935 u16 16) u80 80),Z970,Z970⟩,(R u40 (R u39 Z2039 39) 40),Z3328⟩,⟨⟨(R u65 Z232 65),Z5488,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1304,(R (R (R Z7452 u16 16) u80 80) u128 128),Z1304,Z1304⟩,(R u109 Z2325 109),Z3615⟩,⟨⟨Z472,Z5886,Z472,Z472⟩,Z1453,(R u113 Z2556 113),Z4075⟩,⟨⟨(R Z613 u80 80),Z6440,(R Z613 u80 80),(R Z613 u80 80)⟩,(R (R (R Z1658 u80 80) u88 88) u128 128),(R u113 Z2934 113),Z4806⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5256 u62 62) u126 126),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1036 u88 88),(R (R Z7191 u16 16) u80 80),(R Z1036 u88 88),(R Z1036 u88 88)⟩,(R (R Z2159 u44 44) u46 46),Z3433⟩,⟨⟨Z286,Z5632,Z286,Z286⟩,⟨Z1354,Z7578,Z1354,Z1354⟩,(R u45 Z2395 45),Z3715⟩,⟨⟨Z503,Z6092,Z503,Z503⟩,(R u93 Z1490 93),(R u113 Z2614 113),(R (R Z4246 u62 62) u126 126)⟩,⟨⟨(R (R Z695 u16 16) u46 46),Z6556,(R (R Z695 u16 16) u46 46),(R (R Z695 u16 16) u46 46)⟩,(R Z1760 u100 100),Z3016,(R (R Z4896 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5342 u20 20) u100 100),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1119,(R (R (R Z7300 u16 16) u44 44) u80 80),Z1119,Z1119⟩,(R Z2212 u44 44),Z3489⟩,⟨⟨Z328,(R (R Z5707 u62 62) u126 126),Z328,Z328⟩,⟨Z1383,(R (R Z7781 u44 44) u128 128),Z1383,Z1383⟩,(R (R (R Z2487 u80 80) u104 104) u128 128),Z3765⟩,⟨⟨Z544,(R (R Z6235 u16 16) u80 80),Z544,Z544⟩,(R u93 Z1529 93),(R u113 Z2719 113),(R (R Z4547 u62 62) u126 126)⟩,⟨⟨Z776,(R (R Z6749 u16 16) u80 80),Z776,Z776⟩,Z1828,(R u124 Z3086 124),(R Z5002 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5116,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z925,Z6830,Z925,Z925⟩,Z1975,Z3234⟩,⟨⟨Z178,Z5432,Z178,Z178⟩,⟨(R u23 Z1209 23),(R (R (R Z7432 u16 16) u80 80) u88 88),(R u23 Z1209 23),(R u23 Z1209 23)⟩,(R Z2290 u100 100),Z3574⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R (R (R Z5788 u62 62) u100 100) u126 126),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,Z1440,(R u49 Z2526 49),Z3883⟩,⟨⟨(R Z586 u16 16),(R (R Z6336 u16 16) u80 80),(R Z586 u16 16),(R Z586 u16 16)⟩,(R u93 Z1592 93),(R u120 Z2818 120),(R (R Z4749 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5192 u62 62) u126 126),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z986,(R (R Z7053 u16 16) u80 80),Z986,Z986⟩,(R u45 Z2084 45),Z3351⟩,⟨⟨Z261,(R (R Z5501 u62 62) u126 126),Z261,Z261⟩,⟨Z1323,(R (R Z7459 u16 16) u80 80),Z1323,Z1323⟩,(R u109 Z2359 109),Z3619⟩,⟨⟨Z486,Z5992,Z486,Z486⟩,(R u124 Z1458 124),(R u49 Z2576 49),(R (R Z4114 u62 62) u126 126)⟩,⟨⟨(R Z617 u80 80),(R Z6484 u88 88),(R Z617 u80 80),(R Z617 u80 80)⟩,(R u49 (R u1 Z1679 1) 49),(R (R Z2969 u60 60) u62 62),Z4827⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5270 u100 100),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1040 u88 88),(R (R Z7200 u16 16) u80 80),(R Z1040 u88 88),(R Z1040 u88 88)⟩,Z2178,Z3452⟩,⟨⟨Z290,(R (R Z5652 u62 62) u126 126),Z290,Z290⟩,⟨Z1359,(R (R Z7659 u88 88) u128 128),Z1359,Z1359⟩,(R u109 Z2409 109),Z3722⟩,⟨⟨Z508,Z6128,Z508,Z508⟩,(R u93 Z1497 93),Z2626,Z4318⟩,⟨⟨(R Z721 u80 80),Z6580,(R Z721 u80 80),(R Z721 u80 80)⟩,(R u39 Z1770 39),(R u124 Z3029 124),(R (R Z4919 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5352 u20 20),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1144 u88 88),(R (R Z7304 u16 16) u80 80),(R Z1144 u88 88),(R Z1144 u88 88)⟩,Z2224,Z3496⟩,⟨⟨(R (R Z349 u87 87) u103 103),(R (R Z5723 u62 62) u126 126),(R (R Z349 u87 87) u103 103),(R (R Z349 u87 87) u103 103)⟩,Z1402,(R u49 Z2495 49),Z3799⟩,⟨⟨Z550,Z6260,Z550,Z550⟩,(R Z1552 u126 126),Z2744,(R (R (R Z4584 u62 62) u100 100) u126 126)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z6769,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,(R u40 Z1837 40),(R u124 Z3093 124),(R (R Z5027 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5132,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z929,(R Z6847 u128 128),Z929,Z929⟩,(R u40 (R u39 Z1984 39) 40),(R Z3259 u128 128)⟩,⟨⟨(R Z189 u100 100),(R (R Z5452 u62 62) u126 126),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u29 Z1255 29),(R (R Z7440 u16 16) u80 80),(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R u109 Z2314 109),Z3582⟩,⟨⟨(R u1 Z408 1),(R (R Z5816 u62 62) u126 126),(R u1 Z408 1),(R u1 Z408 1)⟩,Z1444,(R u49 Z2531 49),Z3888⟩,⟨⟨Z594,(R (R Z6343 u16 16) u80 80),Z594,Z594⟩,(R Z1627 u16 16),(R u120 (R (R Z2889 u88 88) u104 104) 120),(R (R Z4782 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z5206 u20 20) u62 62) u126 126),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1019,(R (R Z7073 u16 16) u80 80),Z1019,Z1019⟩,(R u109 Z2121 109),Z3359⟩,⟨⟨Z270,Z5603,Z270,Z270⟩,⟨Z1330,(R (R (R (R Z7473 u16 16) u44 44) u80 80) u128 128),Z1330,Z1330⟩,(R Z2381 u126 126),Z3639⟩,⟨⟨Z492,Z6024,Z492,Z492⟩,(R u29 Z1473 29),(R u49 Z2589 49),Z4167⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z6512,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,(R u113 (R u65 Z1705 65) 113),(R u124 Z2976 124),Z4854⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z5296 u62 62) u126 126),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u93 Z1077 93),Z7248,(R u93 Z1077 93),(R u93 Z1077 93)⟩,Z2185,Z3458⟩,⟨⟨Z294,(R Z5666 u100 100),Z294,Z294⟩,⟨Z1364,Z7695,Z1364,Z1364⟩,(R u109 Z2421 109),Z3737⟩,⟨⟨Z518,Z6148,Z518,Z518⟩,(R u29 Z1501 29),(R (R (R Z2653 u20 20) u56 56) u60 60),Z4447⟩,⟨⟨(R Z747 u16 16),(R Z6640 u44 44),(R Z747 u16 16),(R Z747 u16 16)⟩,(R (R Z1814 u100 100) u103 103),(R u124 Z3033 124),(R Z4941 u20 20)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5362 u20 20),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u23 Z1154 23),Z7356,(R u23 Z1154 23),(R u23 Z1154 23)⟩,Z2237,Z3505⟩,⟨⟨Z353,(R (R Z5741 u62 62) u126 126),Z353,Z353⟩,Z1409,(R u113 Z2507 113),Z3823⟩,⟨⟨Z557,Z6288,Z557,Z557⟩,(R u29 Z1556 29),(R u120 Z2763 120),Z4651⟩,⟨⟨Z883,(R (R (R Z6781 u16 16) u80 80) u88 88),Z883,Z883⟩,(R u109 Z1917 109),(R (R u124 Z3100 124) u128 128),(R (R Z5056 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z5155 u62 62) u100 100) u126 126),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z933,Z6872,Z933,Z933⟩,(R u40 (R u39 Z2032 39) 40),Z3274⟩,⟨⟨(R Z193 u100 100),(R (R (R Z5471 u62 62) u100 100) u126 126),(R Z193 u100 100),(R Z193 u100 100)⟩,⟨(R u93 Z1286 93),(R (R (R Z7446 u16 16) u44 44) u80 80),(R u93 Z1286 93),(R u93 Z1286 93)⟩,(R u109 Z2319 109),Z3595⟩,⟨⟨(R u65 Z447 65),(R (R Z5852 u62 62) u126 126),(R u65 Z447 65),(R u65 Z447 65)⟩,(R u124 Z1448 124),(R u113 Z2552 113),Z4027⟩,⟨⟨Z606,Z6416,Z606,Z606⟩,(R (R Z1653 u80 80) u88 88),(R u49 Z2895 49),(R Z4788 u20 20)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5235,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1029,(R (R Z7157 u44 44) u128 128),Z1029,Z1029⟩,Z2144,Z3413⟩,⟨⟨Z281,(R (R (R Z5615 u62 62) u100 100) u126 126),Z281,Z281⟩,⟨Z1347,(R (R Z7484 u16 16) u80 80),Z1347,Z1347⟩,(R u45 Z2385 45),Z3651⟩,⟨⟨Z499,Z6060,Z499,Z499⟩,(R u93 Z1485 93),(R u113 Z2604 113),Z4207⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z6536,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,Z1736,(R Z2997 u126 126),(R (R (R Z4866 u62 62) u100 100) u126 126)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z5312 u62 62) u126 126),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1107,Z7259,Z1107,Z1107⟩,Z2189,Z3464⟩,⟨⟨(R u23 Z308 23),(R (R Z5691 u62 62) u126 126),(R u23 Z308 23),(R u23 Z308 23)⟩,⟨Z1374,(R Z7740 u128 128),Z1374,Z1374⟩,(R (R Z2482 u104 104) u128 128),Z3759⟩,⟨⟨Z536,Z6196,Z536,Z536⟩,(R u29 Z1506 29),(R u124 (R u120 Z2665 120) 124),Z4491⟩,⟨⟨(R Z771 u80 80),Z6692,(R Z771 u80 80),(R Z771 u80 80)⟩,Z1821,Z3042,Z4980⟩⟩,⟨⟨⟨Z163,(R (R (R Z5371 u20 20) u62 62) u126 126),Z163,Z163⟩,⟨(R u23 Z1167 23),(R (R Z7409 u16 16) u80 80),(R u23 Z1167 23),(R u23 Z1167 23)⟩,Z2241,Z3531⟩,⟨⟨Z365,(R Z5754 u100 100),Z365,Z365⟩,Z1413,(R u113 Z2512 113),Z3854⟩,⟨⟨Z562,(R (R (R Z6303 u16 16) u80 80) u88 88),Z562,Z562⟩,(R u29 Z1566 29),(R u120 Z2773 120),(R (R Z4687 u62 62) u126 126)⟩,⟨⟨(R Z905 u20 20),(R (R Z6787 u16 16) u80 80),(R Z905 u20 20),(R Z905 u20 20)⟩,(R u40 Z1937 40),(R (R u124 Z3104 124) u128 128),Z5067⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z5095,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z922,(R Z6820 u88 88),Z922,Z922⟩,(R Z1972 u104 104),(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z172,(R (R (R Z5406 u20 20) u62 62) u126 126),Z172,Z172⟩,⟨(R u23 Z1174 23),(R (R (R Z7424 u16 16) u80 80) u88 88),(R u23 Z1174 23),(R u23 Z1174 23)⟩,(R u124 Z2280 124),Z3547⟩,⟨⟨Z380,(R Z5773 u100 100),Z380,Z380⟩,(R (R Z1437 u20 20) u60 60),(R u49 Z2523 49),Z3880⟩,⟨⟨Z568,(R (R Z6316 u16 16) u80 80),Z568,Z568⟩,(R u93 Z1582 93),(R u23 Z2805 23),(R (R Z4731 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z5177,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z971,(R (R Z6944 u16 16) u80 80),Z971,Z971⟩,(R u40 Z2041 40),Z3333⟩,⟨⟨(R u65 Z233 65),(R (R Z5492 u62 62) u126 126),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1307,(R (R (R Z7454 u16 16) u44 44) u80 80),Z1307,Z1307⟩,(R u109 Z2328 109),Z3616⟩,⟨⟨Z475,(R (R Z5894 u16 16) u80 80),Z475,Z475⟩,(R u124 Z1454 124),(R u113 Z2557 113),Z4078⟩,⟨⟨(R Z614 u80 80),(R Z6452 u88 88),(R Z614 u80 80),(R Z614 u80 80)⟩,(R u49 (R u1 Z1669 1) 49),Z2942,Z4808⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5258 u100 100),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1037 u88 88),(R (R Z7192 u16 16) u80 80),(R Z1037 u88 88),(R Z1037 u88 88)⟩,Z2164,Z3434⟩,⟨⟨Z287,(R (R Z5636 u62 62) u126 126),Z287,Z287⟩,⟨Z1355,(R Z7634 u88 88),Z1355,Z1355⟩,(R u45 (R u39 Z2396 39) 45),Z3716⟩,⟨⟨Z504,Z6096,Z504,Z504⟩,(R u93 Z1492 93),(R u113 Z2615 113),(R (R Z4247 u62 62) u126 126)⟩,⟨⟨(R Z718 u80 80),Z6560,(R Z718 u80 80),(R Z718 u80 80)⟩,(R Z1761 u100 100),Z3018,(R (R Z4903 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5346 u20 20),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1140,(R (R Z7301 u16 16) u80 80),Z1140,Z1140⟩,(R Z2214 u44 44),Z3491⟩,⟨⟨Z331,(R Z5710 u100 100),Z331,Z331⟩,⟨Z1384,(R (R Z7829 u44 44) u128 128),Z1384,Z1384⟩,(R u49 Z2490 49),Z3773⟩,⟨⟨Z545,(R (R Z6236 u16 16) u80 80),Z545,Z545⟩,(R u93 Z1531 93),(R u113 Z2720 113),(R (R Z4548 u62 62) u126 126)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z6754,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,(R u40 Z1830 40),(R u124 Z3087 124),Z5005⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5118,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z926,Z6833,Z926,Z926⟩,(R Z1976 u104 104),Z3235⟩,⟨⟨Z179,(R (R Z5441 u62 62) u126 126),Z179,Z179⟩,⟨Z1215,(R (R (R (R Z7433 u16 16) u80 80) u88 88) u128 128),Z1215,Z1215⟩,(R u45 Z2304 45),Z3575⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),(R (R Z5800 u62 62) u126 126),(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,Z1441,(R u49 Z2528 49),Z3884⟩,⟨⟨(R (R Z588 u16 16) u44 44),(R (R Z6340 u16 16) u80 80),(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,(R u93 Z1595 93),(R (R Z2839 u87 87) u103 103),Z4753⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5193 u20 20),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z988 u87 87),(R (R Z7069 u16 16) u80 80),(R Z988 u87 87),(R Z988 u87 87)⟩,(R u109 Z2110 109),Z3352⟩,⟨⟨Z262,(R (R Z5508 u62 62) u126 126),Z262,Z262⟩,⟨Z1327,(R (R (R Z7460 u16 16) u80 80) u128 128),Z1327,Z1327⟩,(R u109 Z2360 109),Z3620⟩,⟨⟨Z488,(R Z6004 u44 44),Z488,Z488⟩,(R u124 Z1459 124),(R u49 Z2577 49),(R (R Z4115 u62 62) u126 126)⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z6496,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,(R u113 (R u65 Z1695 65) 113),(R Z2970 u60 60),(R (R Z4836 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5271 u100 100),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1041 u88 88),(R Z7228 u88 88),(R Z1041 u88 88),(R Z1041 u88 88)⟩,Z2182,Z3454⟩,⟨⟨Z291,Z5656,Z291,Z291⟩,⟨Z1360,(R (R Z7677 u88 88) u128 128),Z1360,Z1360⟩,(R u109 Z2411 109),Z3724⟩,⟨⟨Z509,Z6132,Z509,Z509⟩,(R u93 Z1498 93),(R (R (R Z2650 u20 20) u56 56) u60 60),Z4326⟩,⟨⟨Z722,Z6588,Z722,Z722⟩,Z1789,(R u124 Z3030 124),(R (R Z4935 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5354 u20 20),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1145 u88 88),(R (R Z7305 u16 16) u80 80),(R Z1145 u88 88),(R Z1145 u88 88)⟩,Z2231,Z3498⟩,⟨⟨(R (R Z350 u87 87) u103 103),Z5732,(R (R Z350 u87 87) u103 103),(R (R Z350 u87 87) u103 103)⟩,Z1406,(R u49 Z2499 49),Z3800⟩,⟨⟨Z551,(R Z6268 u44 44),Z551,Z551⟩,Z1553,(R Z2757 u56 56),Z4599⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z6770,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,(R u45 (R u39 Z1873 39) 45),(R u124 Z3094 124),(R (R Z5040 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5136 u62 62) u126 126),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z930,(R Z6849 u44 44),Z930,Z930⟩,(R u40 (R u39 Z1987 39) 40),(R Z3260 u128 128)⟩,⟨⟨(R Z190 u100 100),Z5457,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R u29 Z1260 29),(R (R Z7442 u16 16) u80 80),(R u29 Z1260 29),(R u29 Z1260 29)⟩,(R u109 Z2315 109),Z3585⟩,⟨⟨(R u65 Z434 65),(R (R Z5841 u62 62) u126 126),(R u65 Z434 65),(R u65 Z434 65)⟩,Z1445,(R u49 Z2532 49),Z3982⟩,⟨⟨Z595,(R (R Z6344 u16 16) u80 80),Z595,Z595⟩,Z1628,(R (R u120 (R (R Z2890 u88 88) u104 104) 120) u128 128),(R Z4784 u20 20)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5215,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1023,(R (R Z7078 u16 16) u80 80),Z1023,Z1023⟩,(R u109 Z2122 109),Z3375⟩,⟨⟨Z275,(R (R Z5606 u62 62) u126 126),Z275,Z275⟩,⟨Z1341,(R (R Z7475 u16 16) u80 80),Z1341,Z1341⟩,Z2382,Z3641⟩,⟨⟨Z496,Z6032,Z496,Z496⟩,(R u29 Z1477 29),(R u49 Z2590 49),(R (R Z4182 u62 62) u126 126)⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z6520,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,Z1712,(R u124 Z2986 124),(R (R Z4857 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z5301 u62 62) u126 126),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1091 u87 87),Z7251,(R Z1091 u87 87),(R Z1091 u87 87)⟩,Z2186,Z3460⟩,⟨⟨Z296,(R (R (R Z5670 u62 62) u100 100) u126 126),Z296,Z296⟩,⟨Z1368,(R Z7696 u128 128),Z1368,Z1368⟩,(R u109 Z2424 109),Z3741⟩,⟨⟨Z519,Z6156,Z519,Z519⟩,(R u29 Z1502 29),(R (R (R Z2654 u20 20) u56 56) u60 60),(R (R Z4462 u62 62) u126 126)⟩,⟨⟨(R Z748 u16 16),Z6660,(R Z748 u16 16),(R Z748 u16 16)⟩,(R Z1815 u100 100),(R u124 Z3034 124),(R Z4947 u20 20)⟩⟩,⟨⟨⟨Z141,(R (R Z5363 u20 20) u100 100),Z141,Z141⟩,⟨(R u23 Z1155 23),(R Z7363 u44 44),(R u23 Z1155 23),(R u23 Z1155 23)⟩,Z2238,Z3506⟩,⟨⟨(R u40 Z357 40),(R (R Z5745 u62 62) u126 126),(R u40 Z357 40),(R u40 Z357 40)⟩,Z1410,(R u113 Z2508 113),Z3830⟩,⟨⟨Z559,(R Z6291 u128 128),Z559,Z559⟩,(R u29 Z1557 29),(R u120 Z2764 120),(R (R Z4666 u62 62) u126 126)⟩,⟨⟨Z900,(R (R Z6782 u16 16) u80 80),Z900,Z900⟩,(R Z1920 u103 103),(R (R u124 Z3101 124) u128 128),(R Z5057 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5156 u100 100),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z934,(R (R Z6886 u16 16) u80 80),Z934,Z934⟩,(R u40 (R u39 Z2034 39) 40),(R (R (R Z3285 u56 56) u60 60) u62 62)⟩,⟨⟨(R u1 Z195 1),(R Z5472 u100 100),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1287 93),(R (R Z7447 u16 16) u80 80),(R u93 Z1287 93),(R u93 Z1287 93)⟩,(R u109 Z2320 109),Z3596⟩,⟨⟨Z455,(R (R Z5855 u62 62) u126 126),Z455,Z455⟩,(R u124 Z1449 124),(R u113 Z2553 113),(R (R Z4042 u62 62) u126 126)⟩,⟨⟨Z607,(R Z6424 u44 44),Z607,Z607⟩,(R (R Z1655 u80 80) u128 128),(R u113 Z2921 113),(R (R Z4789 u20 20) u100 100)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5245 u62 62) u126 126),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1030,(R (R Z7188 u16 16) u80 80),Z1030,Z1030⟩,Z2156,Z3417⟩,⟨⟨Z282,(R Z5616 u100 100),Z282,Z282⟩,⟨Z1348,(R (R Z7486 u16 16) u80 80),Z1348,Z1348⟩,(R u45 Z2386 45),Z3707⟩,⟨⟨Z500,Z6064,Z500,Z500⟩,(R u93 Z1486 93),(R u113 Z2605 113),Z4210⟩,⟨⟨Z671,(R Z6544 u44 44),Z671,Z671⟩,Z1755,Z2999,(R (R Z4874 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z5316 u20 20),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1108,(R (R Z7296 u16 16) u80 80),Z1108,Z1108⟩,Z2209,Z3465⟩,⟨⟨(R u39 Z309 39),Z5692,(R u39 Z309 39),(R u39 Z309 39)⟩,⟨Z1375,(R Z7748 u44 44),Z1375,Z1375⟩,(R (R Z2484 u80 80) u128 128),Z3762⟩,⟨⟨Z539,Z6200,Z539,Z539⟩,(R u29 Z1508 29),(R u120 Z2667 120),(R (R Z4506 u62 62) u126 126)⟩,⟨⟨(R Z772 u80 80),Z6696,(R Z772 u80 80),(R Z772 u80 80)⟩,Z1822,Z3044,(R (R Z4989 u62 62) u126 126)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z5373 u20 20) u100 100),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u23 Z1169 23),(R (R (R Z7411 u16 16) u80 80) u88 88),(R u23 Z1169 23),(R u23 Z1169 23)⟩,(R u124 Z2271 124),Z3533⟩,⟨⟨(R u40 Z366 40),(R (R (R Z5759 u62 62) u100 100) u126 126),(R u40 Z366 40),(R u40 Z366 40)⟩,Z1414,(R u113 Z2515 113),Z3861⟩,⟨⟨Z563,(R (R (R Z6304 u16 16) u80 80) u88 88),Z563,Z563⟩,(R u29 (R u23 Z1567 23) 29),(R u120 Z2776 120),(R (R Z4702 u62 62) u126 126)⟩,⟨⟨(R Z906 u20 20),(R (R Z6789 u16 16) u80 80),(R Z906 u20 20),(R Z906 u20 20)⟩,Z1956,Z3105,(R (R Z5071 u62 62) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z5097,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z923,(R (R Z6828 u88 88) u128 128),Z923,Z923⟩,(R Z1973 u104 104),Z3211⟩,⟨⟨Z173,(R (R (R Z5410 u20 20) u62 62) u126 126),Z173,Z173⟩,⟨(R u23 Z1203 23),(R (R (R Z7425 u16 16) u80 80) u88 88),(R u23 Z1203 23),(R u23 Z1203 23)⟩,(R u124 Z2284 124),Z3564⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R (R (R Z5777 u62 62) u100 100) u126 126),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,(R (R Z1438 u20 20) u60 60),(R u49 Z2524 49),Z3881⟩,⟨⟨Z573,(R (R (R Z6324 u16 16) u44 44) u80 80),Z573,Z573⟩,(R u93 Z1583 93),(R u39 (R u23 Z2807 23) 39),Z4734⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5181 u62 62) u126 126),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z983 u87 87),(R Z6991 u128 128),(R Z983 u87 87),(R Z983 u87 87)⟩,(R u40 Z2043 40),Z3337⟩,⟨⟨Z244,Z5493,Z244,Z244⟩,⟨Z1321,(R (R Z7455 u16 16) u80 80),Z1321,Z1321⟩,(R u109 Z2356 109),Z3617⟩,⟨⟨Z478,Z5942,Z478,Z478⟩,(R u124 Z1455 124),(R u113 Z2558 113),Z4095⟩,⟨⟨Z615,(R (R Z6468 u44 44) u88 88),Z615,Z615⟩,(R u49 (R u1 Z1675 1) 49),Z2946,(R (R Z4811 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5266 u62 62) u126 126),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1038 u88 88),(R (R Z7193 u16 16) u80 80),(R Z1038 u88 88),(R Z1038 u88 88)⟩,Z2176,Z3437⟩,⟨⟨Z288,(R (R Z5641 u62 62) u126 126),Z288,Z288⟩,⟨Z1356,(R Z7643 u88 88),Z1356,Z1356⟩,(R u45 (R u39 Z2397 39) 45),Z3718⟩,⟨⟨Z506,Z6108,Z506,Z506⟩,(R u93 Z1493 93),(R u113 Z2616 113),(R (R (R Z4306 u20 20) u62 62) u126 126)⟩,⟨⟨(R Z719 u80 80),Z6564,(R Z719 u80 80),(R Z719 u80 80)⟩,(R Z1762 u100 100),(R u124 Z3026 124),Z4910⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z5347 u20 20),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1142 u88 88),(R (R Z7302 u16 16) u80 80),(R Z1142 u88 88),(R Z1142 u88 88)⟩,Z2215,Z3493⟩,⟨⟨(R Z347 u87 87),(R (R (R Z5715 u62 62) u100 100) u126 126),(R Z347 u87 87),(R Z347 u87 87)⟩,Z1385,(R u49 Z2491 49),Z3793⟩,⟨⟨Z546,Z6252,Z546,Z546⟩,(R u93 Z1532 93),Z2731,(R (R (R Z4582 u62 62) u100 100) u126 126)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z6755,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,(R u40 Z1831 40),(R u124 Z3088 124),(R (R Z5010 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5121,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z927,(R Z6841 u44 44),Z927,Z927⟩,(R u40 (R u39 Z1978 39) 40),Z3237⟩,⟨⟨Z181,Z5447,Z181,Z181⟩,⟨(R (R Z1227 u20 20) u56 56),(R (R Z7434 u16 16) u80 80),(R (R Z1227 u20 20) u56 56),(R (R Z1227 u20 20) u56 56)⟩,(R (R u45 Z2312 45) u46 46),Z3578⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),(R (R Z5805 u62 62) u126 126),(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,Z1442,(R u49 Z2529 49),Z3885⟩,⟨⟨(R (R Z591 u16 16) u44 44),(R (R Z6341 u16 16) u80 80),(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,Z1606,(R u120 Z2867 120),Z4757⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5196 u20 20),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1017,(R (R (R Z7070 u16 16) u80 80) u88 88),Z1017,Z1017⟩,(R u109 Z2115 109),Z3355⟩,⟨⟨Z263,(R (R Z5596 u62 62) u126 126),Z263,Z263⟩,⟨Z1328,(R (R (R Z7468 u16 16) u44 44) u80 80),Z1328,Z1328⟩,(R u109 Z2362 109),Z3632⟩,⟨⟨Z489,Z6008,Z489,Z489⟩,(R u29 Z1469 29),(R u49 Z2578 49),Z4123⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z6500,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,(R u113 (R u65 Z1701 65) 113),(R (R Z2972 u60 60) u62 62),(R (R Z4847 u62 62) u126 126)⟩⟩,⟨⟨⟨Z87,(R (R (R Z5275 u62 62) u100 100) u126 126),Z87,Z87⟩,⟨(R u29 (R u23 Z1044 23) 29),Z7238,(R u29 (R u23 Z1044 23) 29),(R u29 (R u23 Z1044 23) 29)⟩,Z2183,Z3455⟩,⟨⟨Z292,(R (R Z5661 u62 62) u126 126),Z292,Z292⟩,⟨Z1362,Z7688,Z1362,Z1362⟩,(R u109 Z2412 109),Z3733⟩,⟨⟨Z511,Z6136,Z511,Z511⟩,(R u93 Z1499 93),(R (R Z2651 u20 20) u56 56),(R (R Z4362 u62 62) u126 126)⟩,⟨⟨Z724,Z6592,Z724,Z724⟩,(R (R Z1812 u100 100) u103 103),(R u124 Z3031 124),(R Z4939 u20 20)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5357 u20 20),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1146,(R (R (R Z7306 u16 16) u80 80) u128 128),Z1146,Z1146⟩,Z2235,Z3500⟩,⟨⟨(R (R Z351 u87 87) u103 103),(R (R Z5736 u62 62) u126 126),(R (R Z351 u87 87) u103 103),(R (R Z351 u87 87) u103 103)⟩,Z1407,(R u49 Z2505 49),Z3811⟩,⟨⟨Z555,Z6272,Z555,Z555⟩,(R u29 Z1554 29),(R (R Z2758 u56 56) u62 62),(R (R Z4614 u62 62) u126 126)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z6773,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,(R u109 Z1905 109),(R u124 Z3098 124),(R (R Z5045 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5141,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z931,(R Z6855 u128 128),Z931,Z931⟩,(R u39 Z1996 39),(R Z3261 u128 128)⟩,⟨⟨(R Z191 u100 100),Z5459,(R Z191 u100 100),(R Z191 u100 100)⟩,⟨(R u29 Z1267 29),(R (R (R Z7443 u16 16) u80 80) u128 128),(R u29 Z1267 29),(R u29 Z1267 29)⟩,(R u109 Z2316 109),Z3589⟩,⟨⟨(R u65 Z440 65),Z5842,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u124 Z1446 124),(R u113 Z2549 113),Z3990⟩,⟨⟨Z600,(R (R (R Z6347 u16 16) u80 80) u128 128),Z600,Z600⟩,(R Z1629 u16 16),(R (R u120 (R (R Z2891 u88 88) u104 104) 120) u128 128),(R Z4786 u20 20)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5220 u62 62) u126 126),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1024,(R (R Z7080 u16 16) u80 80),Z1024,Z1024⟩,Z2133,Z3392⟩,⟨⟨Z276,(R Z5608 u100 100),Z276,Z276⟩,⟨Z1342,(R (R Z7477 u16 16) u80 80),Z1342,Z1342⟩,(R u45 Z2383 45),Z3642⟩,⟨⟨Z497,Z6036,Z497,Z497⟩,(R u29 Z1483 29),(R u49 Z2591 49),(R (R Z4183 u62 62) u126 126)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z6524,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,Z1723,(R u124 Z2987 124),Z4858⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5305 u62 62) u126 126),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1095,Z7255,Z1095,Z1095⟩,Z2187,Z3462⟩,⟨⟨Z300,(R (R Z5678 u62 62) u126 126),Z300,Z300⟩,⟨Z1369,Z7699,Z1369,Z1369⟩,Z2435,Z3756⟩,⟨⟨Z522,Z6164,Z522,Z522⟩,(R u29 Z1503 29),(R u124 (R u120 Z2659 120) 124),Z4470⟩,⟨⟨Z767,Z6676,Z767,Z767⟩,(R Z1817 u103 103),(R u124 Z3035 124),(R (R (R Z4950 u20 20) u62 62) u126 126)⟩⟩,⟨⟨⟨Z159,(R Z5364 u20 20),Z159,Z159⟩,⟨(R u23 Z1158 23),(R (R Z7400 u16 16) u80 80),(R u23 Z1158 23),(R u23 Z1158 23)⟩,Z2239,Z3527⟩,⟨⟨Z359,Z5746,Z359,Z359⟩,Z1411,(R u113 Z2510 113),Z3843⟩,⟨⟨Z560,(R (R Z6300 u16 16) u80 80),Z560,Z560⟩,(R u29 (R u23 Z1564 23) 29),Z2770,(R (R Z4667 u62 62) u126 126)⟩,⟨⟨Z901,(R (R Z6783 u16 16) u80 80),Z901,Z901⟩,Z1924,(R u124 Z3102 124),Z5058⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z5158,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z936,(R (R Z6902 u16 16) u80 80),Z936,Z936⟩,(R u40 (R u39 Z2035 39) 40),Z3318⟩,⟨⟨(R u65 Z221 65),Z5474,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1292 93),(R (R Z7449 u16 16) u80 80),(R u93 Z1292 93),(R u93 Z1292 93)⟩,(R u109 Z2322 109),Z3613⟩,⟨⟨Z459,(R (R Z5862 u62 62) u126 126),Z459,Z459⟩,Z1451,(R u113 Z2554 113),Z4051⟩,⟨⟨Z611,Z6428,Z611,Z611⟩,(R (R (R Z1656 u80 80) u88 88) u128 128),(R u113 Z2928 113),(R Z4792 u20 20)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5248 u100 100),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1031,(R (R Z7189 u16 16) u80 80),Z1031,Z1031⟩,(R (R Z2157 u44 44) u46 46),Z3427⟩,⟨⟨Z284,Z5618,Z284,Z284⟩,⟨Z1350,(R (R (R Z7488 u16 16) u80 80) u128 128),Z1350,Z1350⟩,(R u45 (R u39 Z2393 39) 45),Z3708⟩,⟨⟨Z501,Z6068,Z501,Z501⟩,(R u93 Z1488 93),(R u113 Z2612 113),Z4227⟩,⟨⟨(R Z692 u16 16),Z6548,(R Z692 u16 16),(R Z692 u16 16)⟩,Z1756,Z3011,Z4888⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z5340 u20 20),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1111,(R (R Z7297 u16 16) u80 80),Z1111,Z1111⟩,(R Z2210 u44 44),Z3467⟩,⟨⟨(R u39 (R u23 Z310 23) 39),(R (R Z5696 u62 62) u126 126),(R u39 (R u23 Z310 23) 39),(R u39 (R u23 Z310 23) 39)⟩,⟨Z1380,Z7757,Z1380,Z1380⟩,(R (R (R Z2485 u80 80) u104 104) u128 128),Z3763⟩,⟨⟨Z541,Z6220,Z541,Z541⟩,(R u93 Z1527 93),(R u124 (R u120 Z2672 120) 124),Z4535⟩,⟨⟨(R Z773 u80 80),(R (R Z6716 u16 16) u80 80),(R Z773 u80 80),(R Z773 u80 80)⟩,(R u40 Z1824 40),Z3051,Z4991⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R Z5375 u20 20) u100 100),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u23 Z1170 23),(R (R Z7419 u16 16) u80 80),(R u23 Z1170 23),(R u23 Z1170 23)⟩,Z2272,Z3536⟩,⟨⟨(R u40 Z369 40),(R Z5760 u100 100),(R u40 Z369 40),(R u40 Z369 40)⟩,Z1416,(R u113 Z2517 113),Z3866⟩,⟨⟨Z564,(R (R Z6308 u16 16) u80 80),Z564,Z564⟩,(R u29 (R u23 Z1568 23) 29),(R Z2785 u126 126),(R (R Z4703 u62 62) u126 126)⟩,⟨⟨(R Z907 u20 20),(R (R Z6790 u16 16) u80 80),(R Z907 u20 20),(R Z907 u20 20)⟩,Z1967,(R u45 (R u29 Z3121 29) 45),Z5072⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5100 u62 62) u126 126),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z924,Z6829,Z924,Z924⟩,(R Z1974 u104 104),Z3219⟩,⟨⟨Z175,(R (R (R Z5417 u20 20) u62 62) u126 126),Z175,Z175⟩,⟨(R u23 Z1204 23),(R (R (R Z7430 u16 16) u80 80) u88 88),(R u23 Z1204 23),(R u23 Z1204 23)⟩,(R u124 Z2287 124),Z3572⟩,⟨⟨(R (R Z401 u80 80) u104 104),(R (R (R Z5781 u62 62) u100 100) u126 126),(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,(R (R Z1439 u20 20) u60 60),(R u49 Z2525 49),Z3882⟩,⟨⟨Z579,(R (R Z6328 u16 16) u80 80),Z579,Z579⟩,(R u93 Z1591 93),(R u120 Z2815 120),Z4738⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5185 u62 62) u126 126),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z985 u87 87),(R (R Z7038 u16 16) u80 80),(R Z985 u87 87),(R Z985 u87 87)⟩,(R u40 Z2045 40),Z3339⟩,⟨⟨Z247,(R (R Z5497 u62 62) u126 126),Z247,Z247⟩,⟨Z1322,(R (R Z7457 u16 16) u80 80),Z1322,Z1322⟩,(R u109 Z2357 109),Z3618⟩,⟨⟨Z483,(R (R Z5972 u16 16) u80 80),Z483,Z483⟩,(R u124 Z1457 124),Z2575,Z4099⟩,⟨⟨(R Z616 u80 80),(R Z6472 u88 88),(R Z616 u80 80),(R Z616 u80 80)⟩,(R u49 (R u1 Z1678 1) 49),(R (R Z2967 u60 60) u62 62),Z4812⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5268 u100 100),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1039,(R (R Z7196 u16 16) u80 80),Z1039,Z1039⟩,Z2177,Z3451⟩,⟨⟨Z289,(R (R Z5645 u62 62) u126 126),Z289,Z289⟩,⟨Z1357,(R (R Z7653 u44 44) u88 88),Z1357,Z1357⟩,(R u45 Z2398 45),Z3719⟩,⟨⟨Z507,Z6120,Z507,Z507⟩,(R u93 Z1495 93),(R u113 Z2617 113),(R (R (R Z4308 u20 20) u62 62) u126 126)⟩,⟨⟨(R Z720 u80 80),(R Z6576 u44 44),(R Z720 u80 80),(R Z720 u80 80)⟩,Z1763,(R u124 Z3028 124),Z4915⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R (R Z5350 u20 20) u62 62) u126 126),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1143 u88 88),(R (R Z7303 u16 16) u80 80),(R Z1143 u88 88),(R Z1143 u88 88)⟩,Z2223,Z3495⟩,⟨⟨(R Z348 u103 103),Z5719,(R Z348 u103 103),(R Z348 u103 103)⟩,Z1394,(R u49 Z2492 49),Z3794⟩,⟨⟨Z548,Z6256,Z548,Z548⟩,(R u93 Z1534 93),Z2734,(R (R (R Z4583 u62 62) u100 100) u126 126)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z6758,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,Z1834,(R u124 Z3092 124),(R (R (R Z5019 u62 62) u100 100) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5125 u62 62) u126 126),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z928,Z6846,Z928,Z928⟩,(R u40 (R u39 Z1983 39) 40),(R Z3258 u128 128)⟩,⟨⟨Z184,Z5448,Z184,Z184⟩,⟨Z1254,(R (R Z7435 u16 16) u80 80),Z1254,Z1254⟩,(R u109 Z2313 109),Z3581⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),(R (R Z5809 u62 62) u126 126),(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,(R u124 Z1443 124),(R u49 Z2530 49),Z3886⟩,⟨⟨Z593,(R (R Z6342 u16 16) u80 80),Z593,Z593⟩,Z1624,(R (R u120 (R Z2887 u104 104) 120) u128 128),(R Z4768 u20 20)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5198 u20 20) u100 100),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1018,(R (R Z7071 u16 16) u80 80),Z1018,Z1018⟩,(R u109 Z2116 109),Z3357⟩,⟨⟨Z267,Z5601,Z267,Z267⟩,⟨Z1329,(R (R (R Z7472 u16 16) u44 44) u80 80),Z1329,Z1329⟩,(R u109 Z2364 109),Z3633⟩,⟨⟨Z491,Z6020,Z491,Z491⟩,(R u29 Z1470 29),(R u49 Z2579 49),Z4163⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R Z6508 u44 44),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,(R u113 (R u65 Z1704 65) 113),(R u124 Z2975 124),Z4852⟩⟩,⟨⟨⟨Z88,(R (R Z5283 u62 62) u126 126),Z88,Z88⟩,⟨(R u93 Z1076 93),Z7239,(R u93 Z1076 93),(R u93 Z1076 93)⟩,Z2184,Z3456⟩,⟨⟨Z293,Z5662,Z293,Z293⟩,⟨Z1363,Z7691,Z1363,Z1363⟩,(R u109 Z2420 109),Z3735⟩,⟨⟨Z512,(R Z6144 u44 44),Z512,Z512⟩,Z1500,(R (R Z2652 u20 20) u60 60),Z4442⟩,⟨⟨(R Z745 u16 16),Z6596,(R Z745 u16 16),(R Z745 u16 16)⟩,(R (R Z1813 u100 100) u103 103),(R u124 Z3032 124),(R Z4940 u20 20)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R (R Z5361 u20 20) u62 62) u126 126),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1147 u88 88),Z7344,(R Z1147 u88 88),(R Z1147 u88 88)⟩,Z2236,Z3503⟩,⟨⟨(R (R Z352 u87 87) u103 103),Z5737,(R (R Z352 u87 87) u103 103),(R (R Z352 u87 87) u103 103)⟩,Z1408,(R u113 Z2506 113),Z3813⟩,⟨⟨Z556,Z6280,Z556,Z556⟩,(R u29 (R u23 Z1555 23) 29),(R (R Z2760 u56 56) u62 62),(R (R Z4615 u62 62) u126 126)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z6779 u16 16) u80 80),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,(R u109 Z1906 109),(R (R u124 Z3099 124) u128 128),(R (R Z5049 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5146 u62 62) u126 126),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z932,(R Z6863 u44 44),Z932,Z932⟩,(R u40 (R u39 Z2031 39) 40),Z3263⟩,⟨⟨(R Z192 u100 100),(R (R Z5462 u62 62) u126 126),(R Z192 u100 100),(R Z192 u100 100)⟩,⟨(R u93 Z1281 93),(R (R Z7444 u16 16) u80 80),(R u93 Z1281 93),(R u93 Z1281 93)⟩,(R u109 Z2318 109),Z3591⟩,⟨⟨(R u65 Z446 65),(R (R Z5845 u62 62) u126 126),(R u65 Z446 65),(R u65 Z446 65)⟩,Z1447,(R u113 Z2551 113),Z4006⟩,⟨⟨Z605,Z6412,Z605,Z605⟩,(R Z1630 u16 16),(R (R u120 (R (R Z2892 u88 88) u104 104) 120) u128 128),(R Z4787 u20 20)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5221,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1025,(R (R (R Z7081 u16 16) u80 80) u128 128),Z1025,Z1025⟩,Z2136,Z3395⟩,⟨⟨Z277,(R Z5610 u100 100),Z277,Z277⟩,⟨Z1343,(R (R Z7481 u16 16) u80 80),Z1343,Z1343⟩,(R u45 (R u39 Z2384 39) 45),Z3649⟩,⟨⟨Z498,Z6040,Z498,Z498⟩,(R u93 Z1484 93),(R u113 Z2602 113),Z4203⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z6528,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,Z1735,(R u124 Z2988 124),(R Z4861 u100 100)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5306,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1096,(R Z7256 u128 128),Z1096,Z1096⟩,Z2188,Z3463⟩,⟨⟨(R u23 Z306 23),Z5687,(R u23 Z306 23),(R u23 Z306 23)⟩,⟨Z1370,(R Z7734 u44 44),Z1370,Z1370⟩,(R (R (R Z2458 u16 16) u44 44) u46 46),Z3758⟩,⟨⟨Z531,Z6184,Z531,Z531⟩,(R u29 Z1505 29),(R u120 Z2661 120),Z4487⟩,⟨⟨Z768,Z6680,Z768,Z768⟩,(R u40 Z1819 40),Z3037,(R (R Z4964 u62 62) u126 126)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z5368 u20 20),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u23 Z1160 23),(R (R Z7407 u16 16) u80 80),(R u23 Z1160 23),(R u23 Z1160 23)⟩,Z2240,Z3528⟩,⟨⟨(R u40 Z360 40),(R (R Z5752 u62 62) u126 126),(R u40 Z360 40),(R u40 Z360 40)⟩,Z1412,(R u113 Z2511 113),Z3845⟩,⟨⟨Z561,(R (R (R Z6301 u16 16) u80 80) u88 88),Z561,Z561⟩,(R u29 Z1565 29),(R u120 Z2772 120),(R (R Z4686 u62 62) u126 126)⟩,⟨⟨(R Z904 u20 20),(R (R Z6784 u16 16) u80 80),(R Z904 u20 20),(R Z904 u20 20)⟩,(R u40 Z1936 40),(R (R u124 Z3103 124) u128 128),Z5061⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5163 u62 62) u126 126),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z960 u20 20),(R (R (R Z6934 u16 16) u80 80) u88 88),(R Z960 u20 20),(R Z960 u20 20)⟩,(R u40 (R u39 Z2037 39) 40),Z3325⟩,⟨⟨(R u65 Z227 65),(R (R Z5479 u62 62) u126 126),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u93 Z1293 93),(R (R Z7451 u16 16) u80 80),(R u93 Z1293 93),(R u93 Z1293 93)⟩,(R u109 Z2323 109),Z3614⟩,⟨⟨Z471,(R (R Z5868 u62 62) u126 126),Z471,Z471⟩,(R u124 Z1452 124),(R u113 Z2555 113),Z4055⟩,⟨⟨(R Z612 u80 80),Z6436,(R Z612 u80 80),(R Z612 u80 80)⟩,(R (R (R Z1657 u80 80) u88 88) u128 128),(R u113 Z2933 113),(R Z4794 u20 20)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5249,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1035,(R (R (R Z7190 u16 16) u80 80) u88 88),Z1035,Z1035⟩,(R (R Z2158 u44 44) u46 46),Z3432⟩,⟨⟨Z285,(R (R Z5623 u62 62) u126 126),Z285,Z285⟩,⟨Z1353,(R (R Z7511 u88 88) u128 128),Z1353,Z1353⟩,(R u45 Z2394 45),Z3710⟩,⟨⟨Z502,Z6088,Z502,Z502⟩,(R u93 Z1489 93),(R u113 Z2613 113),Z4231⟩,⟨⟨(R (R Z694 u16 16) u46 46),Z6552,(R (R Z694 u16 16) u46 46),(R (R Z694 u16 16) u46 46)⟩,(R Z1759 u100 100),Z3015,(R (R Z4892 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5341 u20 20),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1116,(R (R Z7298 u16 16) u80 80),Z1116,Z1116⟩,(R Z2211 u44 44),Z3488⟩,⟨⟨(R u39 (R u23 Z320 23) 39),(R (R Z5700 u62 62) u126 126),(R u39 (R u23 Z320 23) 39),(R u39 (R u23 Z320 23) 39)⟩,⟨Z1381,(R Z7776 u44 44),Z1381,Z1381⟩,(R (R (R Z2486 u80 80) u104 104) u128 128),Z3764⟩,⟨⟨Z543,Z6228,Z543,Z543⟩,(R u93 Z1528 93),(R u113 Z2708 113),(R (R Z4546 u62 62) u126 126)⟩,⟨⟨(R Z774 u80 80),(R (R Z6733 u16 16) u80 80),(R Z774 u80 80),(R Z774 u80 80)⟩,(R u40 Z1825 40),(R u124 Z3081 124),(R (R Z5000 u62 62) u126 126)⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R Z5377 u20 20) u100 100),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u23 Z1172 23),(R (R Z7421 u16 16) u80 80),(R u23 Z1172 23),(R u23 Z1172 23)⟩,(R u124 Z2274 124),Z3540⟩,⟨⟨(R u40 Z372 40),(R Z5768 u100 100),(R u40 Z372 40),(R u40 Z372 40)⟩,Z1419,(R u113 Z2519 113),Z3868⟩,⟨⟨Z565,(R (R Z6309 u16 16) u80 80),Z565,Z565⟩,(R u29 Z1569 29),Z2787,(R (R Z4704 u62 62) u126 126)⟩,⟨⟨Z920,(R (R Z6791 u16 16) u80 80),Z920,Z920⟩,Z1969,(R u109 (R u93 Z3147 93) 109),(R (R (R Z5086 u20 20) u62 62) u126 126)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18420 ok18420)
