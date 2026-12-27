import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s32395 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211609) (lf 57349) (lf 57349)) (node (lf 1269899) (lf 864770298527350800) (lf 1269899) (lf 1269899)) (node (lf 4094074925) (lf 112155421147176) (lf 4094074925) (lf 4094074925)) (node (lf 1990885) (lf 1098987171132375110) (lf 1990885) (lf 1990885))) (node (node (lf 7305658333200028598407) (lf 10201096216) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 57728185999399) (lf 7379508360984463310872) (lf 57728185999399) (lf 57728185999399)) (node (lf 118210990497927) (lf 109962840309806) (lf 118210990497927) (lf 118210990497927)) (node (lf 15906726059) (lf 118756651761676) (lf 15906726059) (lf 15906726059))) (node (node (lf 7527046286980976582788) (lf 864785697394393132) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 385041) (lf 7895990175650529263644) (lf 385041) (lf 385041)) (node (lf 61028197523471) (lf 13422411848) (lf 61028197523471) (lf 61028197523471)) (node (lf 7852466233) (lf 130853024677926) (lf 7852466233) (lf 7852466233))) (node (node (lf 17044108140563) (lf 7379382255796850196496) (lf 17044108140563) (lf 17044108140563)) (node (lf 101717107859607) (lf 7896017198347805163550) (lf 101717107859607) (lf 101717107859607)) (node (lf 119311374549144) (lf 747682760361295894) (lf 119311374549144) (lf 119311374549144)) (node (lf 3522845) (lf 8560118003799113007142) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1335435) (lf 3342691) (lf 1335435) (lf 1335435)) (node (lf 86441664369572064459407374) (lf 6641530511643681980440) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 4228309039) (lf 6715425585324827770924) (lf 4228309039) (lf 4228309039)) (node (lf 7315693637) (lf 140753864188020) (lf 7315693637) (lf 7315693637))) (node (node (lf 110510650499205) (lf 900805692213452828) (lf 110510650499205) (lf 110510650499205)) (node (lf 11611234443) (lf 8265006119719660945432) (lf 11611234443) (lf 11611234443)) (node (lf 57729259970569) (lf 100067638165556) (lf 57729259970569) (lf 57729259970569)) (node (lf 130307833233580) (lf 127552879132686) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 96217938911367) (lf 918829986596020270) (lf 96217938911367) (lf 96217938911367)) (node (lf 16308936883) (lf 8264961085922410414108) (lf 16308936883) (lf 16308936883)) (node (lf 12470512451469747699730) (lf 882790748243132424) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16577847519) (lf 130855037943876) (lf 16577847519) (lf 16577847519))) (node (node (lf 118207768879239) (lf 6715326490739862650896) (lf 118207768879239) (lf 118207768879239)) (node (lf 35737953558569) (lf 918821190637289502) (lf 35737953558569) (lf 35737953558569)) (node (lf 1728667) (lf 15570526312) (lf 1728667) (lf 1728667)) (node (lf 3309867) (lf 9002983986652628320312) (lf 3309867) (lf 3309867)))) (node (node (node (lf 9463472261) (lf 3375485) (lf 9463472261) (lf 9463472261)) (node (lf 29140078370853) (lf 86871619387416) (lf 29140078370853) (lf 29140078370853)) (node (lf 141300197728441) (lf 7896071249239915102252) (lf 141300197728441) (lf 141300197728441)) (node (lf 1892455) (lf 17180983304) (lf 1892455) (lf 1892455))) (node (node (lf 13624270987) (lf 918821190502735902) (lf 13624270987) (lf 13624270987)) (node (lf 130303739125901) (lf 6715326497336932417564) (lf 130303739125901) (lf 130303739125901)) (node (lf 128107668906181) (lf 7896125296833490157620) (lf 128107668906181) (lf 128107668906181)) (node (lf 7852679251) (lf 134150351650836) (lf 7852679251) (lf 7852679251))) (node (node (lf 79724123619464) (lf 918839882200645667) (lf 79724123619464) (lf 79724123619464)) (node (lf 99517816152213) (lf 123155772080156) (lf 99517816152213) (lf 99517816152213)) (node (lf 122610110881991) (lf 891797947766325260) (lf 122610110881991) (lf 122610110881991)) (node (lf 3326211) (lf 129757942218856) (lf 3326211) (lf 3326211))) (node (node (lf 13745439023113) (lf 6420241635954756255760) (lf 13745439023113) (lf 13745439023113)) (node (lf 106115288719541) (lf 11543085096) (lf 106115288719541) (lf 106115288719541)) (node (lf 6510338127) (lf 1071946881670430756) (lf 6510338127) (lf 6510338127)) (node (lf 3408193) (lf 9003056050843736145988) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1543626759) (lf 819744752043212816) (lf 1543626759) (lf 1543626759)) (node (lf 100617059360903) (lf 6715389545532692463640) (lf 100617059360903) (lf 100617059360903)) (node (lf 1613893) (lf 7527082325669036064814) (lf 1613893) (lf 1613893)) (node (lf 16577781927) (lf 1153029265873731592) (lf 16577781927) (lf 16577781927))) (node (node (lf 112711552835723) (lf 105564055535656) (lf 112711552835723) (lf 112711552835723)) (node (lf 131403384938639) (lf 10469310492) (lf 131403384938639) (lf 131403384938639)) (node (lf 12249124504285601153092) (lf 123157516910646) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 7986667575) (lf 7969822184643240591382) (lf 7986667575) (lf 7986667575))) (node (node (lf 10182728842672787832836) (lf 639043) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1499191) (lf 7084324430306089467934) (lf 1499191) (lf 1499191)) (node (lf 1777753) (lf 972862741193359374) (lf 1777753) (lf 1777753)) (node (lf 3244301) (lf 8560036937906308562980) (lf 3244301) (lf 3244301))) (node (node (lf 119307280507017) (lf 8264925050528321617936) (lf 119307280507017) (lf 119307280507017)) (node (lf 1564861) (lf 12080021544) (lf 1564861) (lf 1564861)) (node (lf 193520556818520) (lf 1071957876786708536) (lf 193520556818520) (lf 193520556818520)) (node (lf 3424585) (lf 9003056061838852423768) (lf 3424585) (lf 3424585))))) (node (node (node (node (lf 548883) (lf 3490139) (lf 548883) (lf 548883)) (node (lf 103914386137229) (lf 109960827043856) (lf 103914386137229) (lf 103914386137229)) (node (lf 499757) (lf 639016) (lf 499757) (lf 499757)) (node (lf 1990887) (lf 1071975468972752984) (lf 1990887) (lf 1990887))) (node (node (lf 40133852274697) (lf 89620666974236) (lf 40133852274697) (lf 40133852274697)) (node (lf 7046766629) (lf 7896017195049270280216) (lf 7046766629) (lf 7046766629)) (node (lf 1035937878814244998) (lf 112161863598126) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1071986469458493610) (lf 135249326424076) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 43433863553039) (lf 918828887084392492) (lf 43433863553039) (lf 43433863553039)) (node (lf 4362444817) (lf 7379508363183486566428) (lf 4362444817) (lf 4362444817)) (node (lf 12322920488879339945998) (lf 8265105225299742343240) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 1693418338862694456) (lf 107764488110136) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 30238650327059) (lf 8264825971336519286800) (lf 30238650327059) (lf 30238650327059)) (node (lf 135802505322663) (lf 819741998834958366) (lf 135802505322663) (lf 135802505322663)) (node (lf 761939) (lf 1071941933532561430) (lf 761939) (lf 761939)) (node (lf 3473695) (lf 9002983976757023670310) (lf 3473695) (lf 3473695)))) (node (node (node (lf 7158066364012550996100) (lf 3457393) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 999903581552459926) (lf 702645109988229144) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12953575599) (lf 98967589650476) (lf 12953575599) (lf 12953575599)) (node (lf 6778560549) (lf 82472499068936) (lf 6778560549) (lf 6778560549))) (node (node (lf 7379382255801213173892) (lf 85767142006812) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 15771984011) (lf 7896125281440327368728) (lf 15771984011) (lf 15771984011)) (node (lf 119310502125765) (lf 7527136372163099492404) (lf 119310502125765) (lf 119310502125765)) (node (lf 1957999) (lf 135249460641806) (lf 1957999) (lf 1957999))) (node (node (lf 783713206245908618) (lf 864790088998453300) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 1482805) (lf 7896071240443822080028) (lf 1482805) (lf 1482805)) (node (lf 1761367) (lf 1062934733338279944) (lf 1761367) (lf 1761367)) (node (lf 140753998954686) (lf 118760544075846) (lf 140753998954686) (lf 140753998954686))) (node (node (lf 118209782145171) (lf 711647911196475408) (lf 118209782145171) (lf 118209782145171)) (node (lf 3825655849) (lf 10603839518) (lf 3825655849) (lf 3825655849)) (node (lf 6510321741) (lf 16375513115) (lf 6510321741) (lf 6510321741)) (node (lf 3424565) (lf 9076843020541638803512) (lf 3424565) (lf 3424565)))) (node (node (node (lf 10000375941) (lf 3473789) (lf 10000375941) (lf 10000375941)) (node (lf 99517413499013) (lf 783709901133512728) (lf 99517413499013) (lf 99517413499013)) (node (lf 140750441922748) (lf 7896107278036934131756) (lf 140750441922748) (lf 140750441922748)) (node (lf 7449927719) (lf 1153011673687425032) (lf 7449927719) (lf 7449927719))) (node (node (lf 15944059559947) (lf 107212987547678) (lf 15944059559947) (lf 15944059559947)) (node (lf 1062944631225090188) (lf 711654508266242076) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14564270217) (lf 117659824472116) (lf 14564270217) (lf 14564270217)) (node (lf 16577880243) (lf 7969885233938512265236) (lf 16577880243) (lf 16577880243))) (node (node (lf 12013707411) (lf 12885450816) (lf 12013707411) (lf 12013707411)) (node (lf 101716973625493) (lf 810734797835272222) (lf 101716973625493) (lf 101716973625493)) (node (lf 135804250415255) (lf 1071941932861472780) (lf 135804250415255) (lf 135804250415255)) (node (lf 3482023) (lf 17181769832) (lf 3482023) (lf 3482023))) (node (node (lf 48929945346057) (lf 7379472327789397770256) (lf 48929945346057) (lf 48929945346057)) (node (lf 864792845495992472) (lf 819750793317302312) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 6375989279) (lf 882796796832153638) (lf 6375989279) (lf 6375989279)) (node (lf 3178821) (lf 8560262136579375169606) (lf 3178821) (lf 3178821)))) (node (node (node (lf 4764917767) (lf 9664225296) (lf 4764917767) (lf 4764917767)) (node (lf 1035927981531652258) (lf 94568200896536) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 112713432342661) (lf 7084369475098456277038) (lf 112713432342661) (lf 112713432342661)) (node (lf 860233) (lf 1153030365385375752) (lf 860233) (lf 860233))) (node (node (lf 95118293082253) (lf 112155286634531) (lf 95118293082253) (lf 95118293082253)) (node (lf 1071961176664260750) (lf 6641602571436743295004) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 15906480331) (lf 8265042170506912530496) (lf 15906480331) (lf 15906480331)) (node (lf 16577781975) (lf 91270471270436) (lf 16577781975) (lf 16577781975))) (node (node (lf 99516339626131) (lf 123158389325902) (lf 99516339626131) (lf 99516339626131)) (node (lf 34638307581975) (lf 6715398556030482104350) (lf 34638307581975) (lf 34638307581975)) (node (lf 5973401625) (lf 1098963530759962638) (lf 5973401625) (lf 5973401625)) (node (lf 3244303) (lf 8560118002699601379364) (lf 3244303) (lf 3244303))) (node (node (lf 119309428007061) (lf 7527082309176361648144) (lf 119309428007061) (lf 119309428007061)) (node (lf 1564851) (lf 918834384642424872) (lf 1564851) (lf 1564851)) (node (lf 15101305049) (lf 891820488761327684) (lf 15101305049) (lf 15101305049)) (node (lf 3490125) (lf 9076897081329353392216) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 1204357) (lf 3440993) (lf 1204357) (lf 1204357)) (node (lf 990895282651873428) (lf 112159850332176) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 12953559197) (lf 15033172008) (lf 12953559197) (lf 12953559197)) (node (lf 1925315) (lf 1071984265065775208) (lf 1925315) (lf 1925315))) (node (node (lf 79791760605864921497911300) (lf 878296495806578716) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 3825541129) (lf 819738700300075032) (lf 3825541129) (lf 3825541129)) (node (lf 48933166964805) (lf 963865983540903982) (lf 48933166964805) (lf 48933166964805)) (node (lf 7315693645) (lf 8707836057283482812428) (lf 7315693645) (lf 7315693645))) (node (node (lf 81604190059559036492267526) (lf 11543085091) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 532521) (lf 7896017197248293535772) (lf 532521) (lf 532521)) (node (lf 15101173905) (lf 117661435084876) (lf 15101173905) (lf 15101173905)) (node (lf 208914994790460) (lf 129754720993336) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 84023517546404981246148614) (lf 6641530507245635469328) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 9076653869361651925142) (lf 7527136360068471586846) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1827037) (lf 11141341222) (lf 1827037) (lf 1827037)) (node (lf 3227941) (lf 1153052357631524902) (lf 3227941) (lf 3227941)))) (node (node (node (lf 2483101701) (lf 3277175) (lf 2483101701) (lf 2483101701)) (node (lf 319523) (lf 711652306692849688) (lf 319523) (lf 319523)) (node (lf 12819292319) (lf 7527091331768779194412) (lf 12819292319) (lf 12819292319)) (node (lf 15638241445) (lf 107761266884616) (lf 15638241445) (lf 15638241445))) (node (node (lf 900803498022609028) (lf 13087506460) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 24741897609229) (lf 1008889885857792024) (lf 24741897609229) (lf 24741897609229)) (node (lf 15638012103) (lf 8265006135112823734324) (lf 15638012103) (lf 15638012103)) (node (lf 16040911023) (lf 1153052356020912142) (lf 16040911023) (lf 16040911023))) (node (node (lf 9346855575561) (lf 13087703092) (lf 9346855575561) (lf 9346855575561)) (node (lf 64325255864341) (lf 918820091125661724) (lf 64325255864341) (lf 64325255864341)) (node (lf 65426780905495) (lf 698136016963354636) (lf 65426780905495) (lf 65426780905495)) (node (lf 17248813248) (lf 135253218738246) (lf 17248813248) (lf 17248813248))) (node (node (lf 118209782145159) (lf 810727101253877776) (lf 118209782145159) (lf 118209782145159)) (node (lf 4362543157) (lf 8265105202209998159902) (lf 4362543157) (lf 4362543157)) (node (lf 6241755165) (lf 2097307) (lf 6241755165) (lf 6241755165)) (node (lf 3506487) (lf 7969885260326791331908) (lf 3506487) (lf 3506487)))) (node (node (node (lf 13221666949) (lf 1597475) (lf 13221666949) (lf 13221666949)) (node (lf 1026915284114751620) (lf 900803493189976088) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 565315) (lf 7896125292435443646508) (lf 565315) (lf 565315)) (node (lf 16040927463) (lf 9002758780282980319240) (lf 16040927463) (lf 16040927463))) (node (node (lf 42333143932933) (lf 94568939094056) (lf 42333143932933) (lf 42333143932933)) (node (lf 1433647) (lf 774704900767809564) (lf 1433647) (lf 1433647)) (node (lf 5302231115) (lf 105565330604086) (lf 5302231115) (lf 5302231115)) (node (lf 958579) (lf 118757322850326) (lf 958579) (lf 958579))) (node (node (lf 14161436819) (lf 13423370312) (lf 14161436819) (lf 14161436819)) (node (lf 134702859460757) (lf 918821190502776862) (lf 134702859460757) (lf 134702859460757)) (node (lf 135804653068487) (lf 698139315632504846) (lf 135804653068487) (lf 135804653068487)) (node (lf 3178761) (lf 134156391448686) (lf 3178761) (lf 3178761))) (node (node (lf 48932092846101) (lf 8264916043329066860560) (lf 48932092846101) (lf 48932092846101)) (node (lf 105565532897432) (lf 95662746484776) (lf 105565532897432) (lf 105565532897432)) (node (lf 1827031) (lf 1062940781927301158) (lf 1827031) (lf 1827031)) (node (lf 3293509) (lf 9076770970644182138950) (lf 3293509) (lf 3293509)))) (node (node (node (lf 11208302727) (lf 878287699444989976) (lf 11208302727) (lf 11208302727)) (node (lf 2751782949) (lf 7084333434206809341976) (lf 2751782949) (lf 2751782949)) (node (lf 8412634141899923931268) (lf 100067235512366) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 128108541542600) (lf 8707908112678497615880) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 112710479093893) (lf 117660831105064) (lf 112710479093893) (lf 112710479093893)) (node (lf 4362461229) (lf 7895981168451274506268) (lf 4362461229) (lf 4362461229)) (node (lf 15906480325) (lf 8265060184905422045248) (lf 15906480325) (lf 15906480325)) (node (lf 7986913385) (lf 127554355527716) (lf 7986913385) (lf 7986913385))) (node (node (lf 99516339626117) (lf 15033172035) (lf 99516339626117) (lf 99516339626117)) (node (lf 93696104730989123407855638) (lf 783713201815928862) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12691792317210438467608) (lf 738675560972320788) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3162391) (lf 8560181053094384680996) (lf 3162391) (lf 3162391))) (node (node (lf 972878684850667668) (lf 7084369458605781860368) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 1466523) (lf 918839882200645672) (lf 1466523) (lf 1466523)) (node (lf 1153045214564942040) (lf 1071964473856475204) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3457359) (lf 9076897090125446414440) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 1204359) (lf 3539297) (lf 1204359) (lf 1204359)) (node (lf 10551816850382935736334) (lf 123154966773776) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1564735) (lf 7527055302971760164908) (lf 1564735) (lf 1564735)) (node (lf 8929278100447367282850) (lf 1071986464089030764) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 84122371432583) (lf 819740898585133084) (lf 84122371432583) (lf 84122371432583)) (node (lf 1400875) (lf 7527136356769936703512) (lf 1400875) (lf 1400875)) (node (lf 48933166964745) (lf 7084369478396991160372) (lf 48933166964745) (lf 48933166964745)) (node (lf 7315497005) (lf 91268994875406) (lf 7315497005) (lf 7315497005))) (node (node (lf 87420906365063) (lf 819750800632234030) (lf 87420906365063) (lf 87420906365063)) (node (lf 1466419) (lf 7527091322972686172188) (lf 1466419) (lf 1466419)) (node (lf 15034056848) (lf 698134917183275016) (lf 15034056848) (lf 15034056848)) (node (lf 17249001711) (lf 108864805060676) (lf 17249001711) (lf 17249001711))) (node (node (lf 87421443301511) (lf 711647908646338576) (lf 87421443301511) (lf 87421443301511)) (node (lf 1515577) (lf 7527172388865490616350) (lf 1515577) (lf 1515577)) (node (lf 1827027) (lf 13288128539) (lf 1827027) (lf 1827027)) (node (lf 3211559) (lf 8560181064089500958776) (lf 3211559) (lf 3211559)))) (node (node (node (lf 4630618117) (lf 3506553) (lf 4630618117) (lf 4630618117)) (node (lf 1368227) (lf 6715326495137909162008) (lf 1368227) (lf 1368227)) (node (lf 1564831) (lf 7379562415175108132908) (lf 1564831) (lf 1564831)) (node (lf 16443547845) (lf 129751499767816) (lf 16443547845) (lf 16443547845))) (node (node (lf 9597722763) (lf 774708756708950046) (lf 9597722763) (lf 9597722763)) (node (lf 7315234853) (lf 711654505716105244) (lf 7315234853) (lf 7315234853)) (node (lf 128106595147913) (lf 7896107282434980642868) (lf 128106595147913) (lf 128106595147913)) (node (lf 909417) (lf 108861583835156) (lf 909417) (lf 909417))) (node (node (lf 79724190736521) (lf 12215148598) (lf 79724190736521) (lf 79724190736521)) (node (lf 93091568025198314593337364) (lf 10469621788) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 103367511432038939215052822) (lf 738675560435449868) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3219847) (lf 130856380121176) (lf 3219847) (lf 3219847))) (node (node (lf 7896026202252887867526) (lf 918813493921382416) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 35737953443865) (lf 864785690750451752) (lf 35737953443865) (lf 35737953443865)) (node (lf 14832738461) (lf 891802896575283236) (lf 14832738461) (lf 14832738461)) (node (lf 3473723) (lf 8560262135479863541828) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1006706695) (lf 89619861667856) (lf 1006706695) (lf 1006706695)) (node (lf 30239724216359) (lf 963853888912687128) (lf 30239724216359) (lf 30239724216359)) (node (lf 1614019) (lf 1008900880974069804) (lf 1614019) (lf 1614019)) (node (lf 16577847527) (lf 7305793433487435923464) (lf 16577847527) (lf 16577847527))) (node (node (lf 95117487743115) (lf 98959536488483) (lf 95117487743115) (lf 95117487743115)) (node (lf 61026049777679) (lf 864776894657396764) (lf 61026049777679) (lf 61026049777679)) (node (lf 15772246155) (lf 8265042165009354391606) (lf 15772246155) (lf 15772246155)) (node (lf 134706416615604) (lf 134150485868566) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 29139004465171) (lf 13690830915) (lf 29139004465171) (lf 29139004465171)) (node (lf 9002857885867424759956) (lf 1008893184392364062) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9076798002144061571222) (lf 747682759824424974) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3326217) (lf 17181868148) (lf 3326217) (lf 3326217))) (node (node (lf 10330573028832560971784) (lf 7379481334988652527632) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 516147) (lf 864790088797028392) (lf 516147) (lf 516147)) (node (lf 1585320401457348696) (lf 140748629696550) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3227975) (lf 9003056051943247773766) (lf 3227975) (lf 3227975)))) (node (node (node (lf 13355835527) (lf 918841536568459288) (lf 13355835527) (lf 13355835527)) (node (lf 3825541159) (lf 7895990173451506008088) (lf 3825541159) (lf 3825541159)) (node (lf 47834058006599) (lf 864786791201767470) (lf 47834058006599) (lf 47834058006599)) (node (lf 15638249672) (lf 78074720927756) (lf 15638249672) (lf 15638249672))) (node (node (lf 7526974222789667537028) (lf 878297596391964716) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 3154452497) (lf 7379481341585722294300) (lf 3154452497) (lf 3154452497)) (node (lf 15906480269) (lf 117660629778496) (lf 15906480269) (lf 15906480269)) (node (lf 7986815033) (lf 101166210285606) (lf 7986815033) (lf 7986815033))) (node (node (lf 810731505810817156) (lf 6346364587667236257808) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 101717107957911) (lf 7379508364282998194206) (lf 101717107957911) (lf 101717107957911)) (node (lf 123709622395033) (lf 1044920335634071572) (lf 123709622395033) (lf 123709622395033)) (node (lf 3391773) (lf 1153040262869221412) (lf 3391773) (lf 3391773))) (node (node (lf 253979) (lf 100065222246416) (lf 253979) (lf 253979)) (node (lf 4362575925) (lf 1008911876090232872) (lf 4362575925) (lf 4362575925)) (node (lf 843811) (lf 972886381565771846) (lf 843811) (lf 843811)) (node (lf 3408215) (lf 1153055660998295662) (lf 3408215) (lf 3408215)))))) (node (node (node (node (node (lf 90117) (lf 3359067) (lf 90117) (lf 90117)) (node (lf 1286173) (lf 105562780467216) (lf 1286173) (lf 1286173)) (node (lf 4094074909) (lf 13690830888) (lf 4094074909) (lf 4094074909)) (node (lf 1876163) (lf 1107994370387132486) (lf 1876163) (lf 1876163))) (node (node (lf 1122313) (lf 963877532842246168) (lf 1122313) (lf 1122313)) (node (lf 57727112241161) (lf 7527082313574408159256) (lf 57727112241161) (lf 57727112241161)) (node (lf 127008023044231) (lf 7896107279136445759534) (lf 127008023044231) (lf 127008023044231)) (node (lf 16040943819) (lf 127552744914956) (lf 16040943819) (lf 16040943819))) (node (node (lf 1171471) (lf 864785690951942188) (lf 1171471) (lf 1171471)) (node (lf 4362444841) (lf 8264925057125391384604) (lf 4362444841) (lf 4362444841)) (node (lf 12322920488879339946054) (lf 1008916274136858696) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 7047159865) (lf 134151559610406) (lf 7047159865) (lf 7047159865))) (node (node (lf 30238650343447) (lf 684626313432203280) (lf 30238650343447) (lf 30238650343447)) (node (lf 135802102669479) (lf 8264952079822667284510) (lf 135802102669479) (lf 135802102669479)) (node (lf 1008925627905540248) (lf 882790749182656534) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3359007) (lf 8707691956389057855526) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1597579) (lf 3285391) (lf 1597579) (lf 1597579)) (node (lf 105014031999119) (lf 6715317487938654404632) (lf 105014031999119) (lf 105014031999119)) (node (lf 4228309023) (lf 7084360466799689891884) (lf 4228309023) (lf 4228309023)) (node (lf 7315693605) (lf 76974940848136) (lf 7315693605) (lf 7315693605))) (node (node (lf 110511187370117) (lf 900827138327379996) (lf 110511187370117) (lf 110511187370117)) (node (lf 15772000427) (lf 109961363914776) (lf 15772000427) (lf 15772000427)) (node (lf 57730333745161) (lf 7896026217641687826484) (lf 57730333745161) (lf 57730333745161)) (node (lf 1067481769849749676) (lf 129751902421006) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 6420178585566483398790) (lf 918841538044854318) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 12282388627) (lf 7527136358968959959068) (lf 12282388627) (lf 12282388627)) (node (lf 16309215443) (lf 891797947497889800) (lf 16309215443) (lf 16309215443)) (node (lf 16577847487) (lf 134153572876356) (lf 16577847487) (lf 16577847487))) (node (node (lf 118209782161559) (lf 7084261372214724771856) (lf 118209782161559) (lf 118209782161559)) (node (lf 35737953558553) (lf 112160789856286) (lf 35737953558553) (lf 35737953558553)) (node (lf 1663131) (lf 15838576667) (lf 1663131) (lf 1663131)) (node (lf 3211569) (lf 9076770962947600744504) (lf 3211569) (lf 3211569)))) (node (node (node (lf 10000343173) (lf 3391869) (lf 10000343173) (lf 10000343173)) (node (lf 88255274378863047984037892) (lf 7895918115857467949080) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 106115624304824) (lf 8265006130714777223212) (lf 106115624304824) (lf 106115624304824)) (node (lf 7047274567) (lf 7969732104954111623176) (lf 7047274567) (lf 7047274567))) (node (node (lf 13624500363) (lf 918821190502998046) (lf 13624500363) (lf 13624500363)) (node (lf 130303739076749) (lf 7084261378811794538524) (lf 130303739076749) (lf 130303739076749)) (node (lf 119310502109321) (lf 12080234548) (lf 119310502109321) (lf 119310502109321)) (node (lf 16577896691) (lf 135249863294996) (lf 16577896691) (lf 16577896691))) (node (node (lf 1543675923) (lf 918839882200670272) (lf 1543675923) (lf 1543675923)) (node (lf 134702322573461) (lf 8265105201110486532124) (lf 134702322573461) (lf 134702322573461)) (node (lf 122610110881943) (lf 972862741059141644) (lf 122610110881943) (lf 122610110881943)) (node (lf 3350935) (lf 130857453863016) (lf 3350935) (lf 3350935))) (node (node (lf 31337759301653) (lf 6641602564839673528336) (lf 31337759301653) (lf 31337759301653)) (node (lf 101717107974297) (lf 963864884028997672) (lf 101717107974297) (lf 101717107974297)) (node (lf 6510338079) (lf 1098968479434702884) (lf 6510338079) (lf 6510338079)) (node (lf 3506497) (lf 1153049061109858372) (lf 3506497) (lf 3506497)))) (node (node (node (lf 2617368583) (lf 900827137522073616) (lf 2617368583) (lf 2617368583)) (node (lf 127005875364007) (lf 7084324427007554584600) (lf 127005875364007) (lf 127005875364007)) (node (lf 97926681079912863791333380) (lf 810743595673223214) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15503777959) (lf 7969885227341442498568) (lf 15503777959) (lf 15503777959))) (node (node (lf 86321394720901) (lf 107215269134376) (lf 86321394720901) (lf 86321394720901)) (node (lf 855780147877691534) (lf 963856087935942684) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 12249052438445024641036) (lf 7527172407557188288576) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 13798700558169410289718) (lf 8560117995003019984918) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 10182836929063844724740) (lf 1597518) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 31339772698647) (lf 7527046288075924013086) (lf 31339772698647) (lf 31339772698647)) (node (lf 6510288983) (lf 1044920335231418382) (lf 6510288983) (lf 6510288983)) (node (lf 3293453) (lf 8707610890496253411364) (lf 3293453) (lf 3293453))) (node (node (lf 119309428007063) (lf 6715425569931664982032) (lf 119309428007063) (lf 119309428007063)) (node (lf 1548467) (lf 963869282075574312) (lf 1548467) (lf 1548467)) (node (lf 193520556802136) (lf 1098979474550980664) (lf 193520556802136) (lf 193520556802136)) (node (lf 3375437) (lf 9076843038133824847960) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3318163) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 121506572181645) (lf 7896107262643771342864) (lf 121506572181645) (lf 121506572181645)) (node (lf 499741) (lf 117653516173352) (lf 499741) (lf 499741)) (node (lf 1892547) (lf 1098997066737025112) (lf 1892547) (lf 1892547))) (node (node (lf 40134926016521) (lf 85766403588124) (lf 40134926016521) (lf 40134926016521)) (node (lf 31338833158153) (lf 8264952076524132401176) (lf 31338833158153) (lf 31338833158153)) (node (lf 8486466154191170060422) (lf 7896125293534955274286) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1941613) (lf 17181016076) (lf 1941613) (lf 1941613))) (node (node (lf 25840603750411) (lf 918841537910636588) (lf 25840603750411) (lf 25840603750411)) (node (lf 532525) (lf 7527082315773431414812) (lf 532525) (lf 532525)) (node (lf 12322920488879339913230) (lf 13690847308) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 1693418338057388088) (lf 108863999754296) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 47830836371475) (lf 5829873768000938803216) (lf 47830836371475) (lf 47830836371475)) (node (lf 135801968320663) (lf 100066161770526) (lf 135801968320663) (lf 135801968320663)) (node (lf 778315) (lf 1098963531296833558) (lf 778315) (lf 778315)) (node (lf 3522847) (lf 1153040263003439142) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1089541) (lf 3482023) (lf 1089541) (lf 1089541)) (node (lf 999903581552459918) (lf 85772107743256) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12953575583) (lf 7896017206044386557996) (lf 12953575583) (lf 12953575583)) (node (lf 15906709733) (lf 90169080578056) (lf 15906709733) (lf 15906709733))) (node (node (lf 900799099506311300) (lf 107212853329948) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 8633859947400709554314) (lf 8265060162915189489688) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 128106595147973) (lf 864790089736650804) (lf 128106595147973) (lf 128106595147973)) (node (lf 7449960527) (lf 17181032462) (lf 7449960527) (lf 7449960527))) (node (node (lf 783713206245908614) (lf 98961281417251) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 64324987412501) (lf 8265006121918684200988) (lf 64324987412501) (lf 64324987412501)) (node (lf 65426915254343) (lf 1071941932593037320) (lf 65426915254343) (lf 65426915254343)) (node (lf 140753462083774) (lf 127556637229126) (lf 140753462083774) (lf 140753462083774))) (node (node (lf 100615985488007) (lf 86871082516496) (lf 100615985488007) (lf 100615985488007)) (node (lf 3825655833) (lf 963857187447881758) (lf 3825655833) (lf 3825655833)) (node (lf 794717) (lf 16375832692) (lf 794717) (lf 794717)) (node (lf 3359031) (lf 9003074058645175894072) (lf 3359031) (lf 3359031)))) (node (node (node (lf 11074117765) (lf 3506557) (lf 11074117765) (lf 11074117765)) (node (lf 125906229502117) (lf 810731499300388888) (lf 125906229502117) (lf 125906229502117)) (node (lf 140750441922744) (lf 8265042159511796252716) (lf 140750441922744) (lf 140750441922744)) (node (lf 7986798663) (lf 7969741112153366380552) (lf 7986798663) (lf 7986798663))) (node (node (lf 24740957921293) (lf 10940039198) (lf 24740957921293) (lf 24740957921293)) (node (lf 1062952877763674252) (lf 86871887822876) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 15638012041) (lf 123157382692916) (lf 15638012041) (lf 15638012041)) (node (lf 16309182643) (lf 9002983966861419020308) (lf 16309182643) (lf 16309182643))) (node (node (lf 14161191059) (lf 13087801408) (lf 14161191059) (lf 14161191059)) (node (lf 134702591025317) (lf 819741997224230942) (lf 134702591025317) (lf 134702591025317)) (node (lf 135804116164807) (lf 1098963530625744908) (lf 135804116164807) (lf 135804116164807)) (node (lf 3514795) (lf 134156257230956) (lf 3514795) (lf 3514795))) (node (node (lf 48932092846103) (lf 7527046280379342618640) (lf 48932092846103) (lf 48932092846103)) (node (lf 105565532897460) (lf 864786790262095912) (lf 105565532897460) (lf 105565532897460)) (node (lf 15101321431) (lf 891803996086911014) (lf 15101321431) (lf 15101321431)) (node (lf 3195205) (lf 8707836089169320017990) (lf 3195205) (lf 3195205)))) (node (node (node (lf 4765048839) (lf 13087408144) (lf 4765048839) (lf 4765048839)) (node (lf 1035923583015338118) (lf 7895981166252251250712) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 125907571875973) (lf 7379517380278345973806) (lf 125907571875973) (lf 125907571875973)) (node (lf 860201) (lf 8560262102494514708488) (lf 860201) (lf 860201))) (node (node (lf 112710479126669) (lf 112161125400616) (lf 112710479126669) (lf 112710479126669)) (node (lf 1071961176664227982) (lf 6715389547731715719196) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 13758980237) (lf 918839882334961728) (lf 13758980237) (lf 13758980237)) (node (lf 16577781943) (lf 101166076067876) (lf 16577781943) (lf 16577781943))) (node (node (lf 86321931657349) (lf 14362632278) (lf 86321931657349) (lf 86321931657349)) (node (lf 65424633159703) (lf 7084333437505344225310) (lf 65424633159703) (lf 65424633159703)) (node (lf 6510288969) (lf 1107970730014720014) (lf 6510288969) (lf 6510288969)) (node (lf 3277077) (lf 8707691955289546227748) (lf 3277077) (lf 3277077))) (node (node (lf 119309428007049) (lf 810727102998806544) (lf 119309428007049) (lf 119309428007049)) (node (lf 1564843) (lf 963870381587218472) (lf 1564843) (lf 1564843)) (node (lf 141302345474265) (lf 972885282054144068) (lf 141302345474265) (lf 141302345474265)) (node (lf 3539277) (lf 1153055659521900632) (lf 3539277) (lf 3539277))))) (node (node (node (node (lf 1335429) (lf 3473761) (lf 1335429) (lf 1335429)) (node (lf 990895282651873420) (lf 8265060158517142978576) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12685058221) (lf 1008923970718318632) (lf 12685058221) (lf 12685058221)) (node (lf 1925283) (lf 1099005862830047336) (lf 1925283) (lf 1925283))) (node (node (lf 79791760605869319544422404) (lf 783712101566103580) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 7046897705) (lf 100065759117336) (lf 7046897705) (lf 7046897705)) (node (lf 57729259987013) (lf 1008901980485697582) (lf 57729259987013) (lf 57729259987013)) (node (lf 893005) (lf 9003074034455920082956) (lf 893005) (lf 893005))) (node (node (lf 81605370723237347941498886) (lf 11544059948) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 335889) (lf 8264952078723155656732) (lf 335889) (lf 335889)) (node (lf 15101141137) (lf 123158993305676) (lf 15101141137) (lf 15101141137)) (node (lf 208914994659388) (lf 134152767569976) (lf 208914994659388) (lf 208914994659388))) (node (node (lf 87421443301523) (lf 7379400270195359711248) (lf 87421443301523) (lf 87421443301523)) (node (lf 9076626847213796245654) (lf 864777995108745246) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1810643) (lf 12349300792) (lf 1810643) (lf 1810643)) (node (lf 3309861) (lf 1153055656166457382) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4630585349) (lf 3408249) (lf 4630585349) (lf 4630585349)) (node (lf 352291) (lf 6346391613663047041048) (lf 352291) (lf 352291)) (node (lf 1564855) (lf 819749695416352812) (lf 1564855) (lf 1564855)) (node (lf 16443613413) (lf 108860778528776) (lf 16443613413) (lf 16443613413))) (node (node (lf 1006739467) (lf 963877533110681628) (lf 1006739467) (lf 1006739467)) (node (lf 59926403964941) (lf 117657945423896) (lf 59926403964941) (lf 59926403964941)) (node (lf 13490512009) (lf 7527172400960118521908) (lf 13490512009) (lf 13490512009)) (node (lf 131407344877742) (lf 82473304375316) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 1140973581) (lf 1008913530995081268) (lf 1140973581) (lf 1140973581)) (node (lf 64324987297813) (lf 112160655638556) (lf 64324987297813) (lf 64324987297813)) (node (lf 103367511432038939215151174) (lf 698139315498287116) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3162371) (lf 17181491270) (lf 3162371) (lf 3162371))) (node (node (lf 6715326495144419672198) (lf 819734300642836496) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 31339638497305) (lf 783720896249823272) (lf 31339638497305) (lf 31339638497305)) (node (lf 761885) (lf 747687708499165220) (lf 761885) (lf 761885)) (node (lf 3522871) (lf 8560181070686570725444) (lf 3522871) (lf 3522871)))) (node (node (node (lf 13221798021) (lf 684626312694005776) (lf 13221798021) (lf 13221798021)) (node (lf 1026919682161262724) (lf 918817891967893528) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 581699) (lf 8265060173910305767468) (lf 581699) (lf 581699)) (node (lf 16577798375) (lf 1153012773199069192) (lf 16577798375) (lf 16577798375))) (node (node (lf 42334217805837) (lf 107213926793256) (lf 42334217805837) (lf 42334217805837)) (node (lf 3154436111) (lf 783712100156768284) (lf 3154436111) (lf 3154436111)) (node (lf 5302214667) (lf 7896071254737473241142) (lf 5302214667) (lf 5302214667)) (node (lf 958565) (lf 127553416003606) (lf 958565) (lf 958565))) (node (node (lf 7748434236364146507923) (lf 963880284506996808) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 134702322458773) (lf 86866653413406) (lf 134702322458773) (lf 134702322458773)) (node (lf 135804116066455) (lf 698140415144149006) (lf 135804116066455) (lf 135804116066455)) (node (lf 3211529) (lf 135255903092846) (lf 3211529) (lf 3211529))) (node (node (lf 48932092846089) (lf 6641611572038928285712) (lf 48932092846089) (lf 48932092846089)) (node (lf 105565532881048) (lf 11677319208) (lf 105565532881048) (lf 105565532881048)) (node (lf 14967038111) (lf 1071947981182058534) (lf 14967038111) (lf 14967038111)) (node (lf 3342661) (lf 1153040265150922822) (lf 3342661) (lf 3342661)))) (node (node (node (lf 13355786375) (lf 774708756306296856) (lf 13355786375) (lf 13355786375)) (node (lf 31338833174565) (lf 7527055291976643887128) (lf 31338833174565) (lf 31338833174565)) (node (lf 1026930679425286276) (lf 7896026214343152943150) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15638249700) (lf 8781695088973470040072) (lf 15638249700) (lf 15638249700))) (node (node (lf 112711552835717) (lf 123158389325864) (lf 112711552835717) (lf 112711552835717)) (node (lf 3154485265) (lf 6641611578635998052380) (lf 3154485265) (lf 3154485265)) (node (lf 13758931085) (lf 12885540928) (lf 13758931085) (lf 13758931085)) (node (lf 7986913369) (lf 129753378816036) (lf 7986913369) (lf 7986913369))) (node (node (lf 6641530511650192507012) (lf 15033983072) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 93696104703966975552176150) (lf 95668115193886) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 123709622509769) (lf 747682760227078164) (lf 123709622509769) (lf 123709622509769)) (node (lf 3408153) (lf 8560262117887677497380) (lf 3408153) (lf 3408153))) (node (node (lf 972878684850667656) (lf 7379517363785671557136) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 1400987) (lf 105558351282216) (lf 1400987) (lf 1400987)) (node (lf 843877) (lf 1098986071620747332) (lf 843877) (lf 843877)) (node (lf 3539279) (lf 1153055660595642472) (lf 3539279) (lf 3539279))))) (node (node (node (node (lf 1335431) (lf 3162467) (lf 1335431) (lf 1335431)) (node (lf 10551960965571011592206) (lf 5829873772398985314328) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 4362592311) (lf 783720898397323308) (lf 4362592311) (lf 4362592311)) (node (lf 7047258181) (lf 1099009161364930670) (lf 7047258181) (lf 7047258181))) (node (node (lf 110510650499207) (lf 878301993364799516) (lf 110510650499207) (lf 110510650499207)) (node (lf 3154485291) (lf 864774696573861912) (lf 3154485291) (lf 3154485291)) (node (lf 57729259986953) (lf 7379517383576880857140) (lf 57729259986953) (lf 57729259986953)) (node (lf 130307900154029) (lf 101164599672846) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 96216999387271) (lf 864786790262095907) (lf 96216999387271) (lf 96216999387271)) (node (lf 3691421747) (lf 819740899323330588) (lf 3691421747) (lf 3691421747)) (node (lf 15034024080) (lf 10402988040) (lf 15034024080) (lf 15034024080)) (node (lf 17249001663) (lf 118760409858116) (lf 17249001663) (lf 17249001663))) (node (node (lf 100615985504407) (lf 6346391609265000529936) (lf 100615985504407) (lf 100615985504407)) (node (lf 35737953558581) (lf 900806792127774750) (lf 35737953558581) (lf 35737953558581)) (node (lf 1827019) (lf 13288824902) (lf 1827019) (lf 1827019)) (node (lf 3227943) (lf 9002902921859335503928) (lf 3227943) (lf 3227943)))) (node (node (node (lf 2483200005) (lf 3539321) (lf 2483200005) (lf 2483200005)) (node (lf 1400995) (lf 7084261376612771282968) (lf 1400995) (lf 1400995)) (node (lf 1581121) (lf 7527136367765052981292) (lf 1581121) (lf 1581121)) (node (lf 16443547813) (lf 130851011411976) (lf 16443547813) (lf 16443547813))) (node (node (lf 11476770955) (lf 878296495940796446) (lf 11476770955) (lf 11476770955)) (node (lf 7315234829) (lf 6346391615862070296604) (lf 7315234829) (lf 7315234829)) (node (lf 14564270277) (lf 8265042163909842763828) (lf 14564270277) (lf 14564270277)) (node (lf 893033) (lf 118757188632596) (lf 893033) (lf 893033))) (node (node (lf 9731956877) (lf 12214362166) (lf 9731956877) (lf 9731956877)) (node (lf 93091568025198314593222676) (lf 963856087936253980) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 119311441748167) (lf 747682759690207244) (lf 119311441748167) (lf 119311441748167)) (node (lf 3260675) (lf 134154915053656) (lf 3260675) (lf 3260675))) (node (node (lf 7896026205551489900678) (lf 9664004112) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 4362543145) (lf 900814488306286632) (lf 4362543145) (lf 4362543145)) (node (lf 123160135041180) (lf 972867689868099620) (lf 123160135041180) (lf 123160135041180)) (node (lf 3522875) (lf 8707836088069808390212) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1543577607) (lf 107212047712272) (lf 1543577607) (lf 1543577607)) (node (lf 88858040197222780681601030) (lf 1008889885857480728) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1630403) (lf 117659287601196) (lf 1630403) (lf 1630403)) (node (lf 16040911047) (lf 7969876220142187741192) (lf 16040911047) (lf 16040911047))) (node (node (lf 112709673787531) (lf 98966985670696) (lf 112709673787531) (lf 112709673787531)) (node (lf 96218744414351) (lf 900805692213231644) (lf 96218744414351) (lf 96218744414351)) (node (lf 1053954476615417994) (lf 918834384776822838) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16443654324) (lf 135249997512726) (lf 16443654324) (lf 16443654324))) (node (node (lf 15944596496389) (lf 13691805772) (lf 15944596496389) (lf 15944596496389)) (node (lf 9002839869819446395028) (lf 6420241643651337650206) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9076770979996205891734) (lf 828747553117241358) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3457291) (lf 17181884534) (lf 3457291) (lf 3457291))) (node (node (lf 84122774184073) (lf 783705505234534416) (lf 84122774184073) (lf 84122774184073)) (node (lf 516123) (lf 900818886352863272) (lf 516123) (lf 516123)) (node (lf 1585320401457348696) (lf 882806692436803640) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3293511) (lf 1153049061244076102) (lf 3293511) (lf 3293511)))) (node (node (node (lf 11208417415) (lf 83568118489112) (lf 11208417415) (lf 11208417415)) (node (lf 2751782921) (lf 8264925054926368129048) (lf 2751782921) (lf 2751782921)) (node (lf 98531217785703672605851654) (lf 105564793733166) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15638233288) (lf 90169349013516) (lf 15638233288) (lf 15638233288))) (node (node (lf 7527046280383705464964) (lf 810742501865848876) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 385065) (lf 7527055294175667142684) (lf 385065) (lf 385065)) (node (lf 130305886822541) (lf 123158187999296) (lf 130305886822541) (lf 130305886822541)) (node (lf 7986683961) (lf 118758396592166) (lf 7986683961) (lf 7986683961))) (node (node (lf 810733704834072708) (lf 6420151563962208682000) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 135802102669491) (lf 7527082316872943042590) (lf 135802102669491) (lf 135802102669491)) (node (lf 123159866687688) (lf 1071941933398343700) (lf 123159866687688) (lf 123159866687688)) (node (lf 3440925) (lf 9003056033251550101540) (lf 3440925) (lf 3440925))) (node (node (lf 1286299) (lf 8264961079325340647440) (lf 1286299) (lf 1286299)) (node (lf 4362575917) (lf 13422362664) (lf 4362575917) (lf 4362575917)) (node (lf 106994141370981130044981282) (lf 1044943975603830854) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3424599))))) (node (node (node (node (node (lf 548869) (lf 3391835) (lf 548869) (lf 548869)) (node (lf 10478164998020038606868) (lf 8265006115321614434320) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 499765) (lf 963882476215304232) (lf 499765) (lf 499765)) (node (lf 1876131) (lf 140750777180230) (lf 1876131) (lf 1876131))) (node (node (lf 13745036271623) (lf 711654507528044572) (lf 13745036271623) (lf 13745036271623)) (node (lf 3825541157) (lf 810731501045317656) (lf 3825541157) (lf 3825541157)) (node (lf 1035945575462789314) (lf 8265042160611307880494) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 16040943787) (lf 129751768203276) (lf 16040943787) (lf 16040943787))) (node (node (lf 25840603766799) (lf 900827139401121836) (lf 25840603766799) (lf 25840603766799)) (node (lf 3020234769) (lf 6715425576528734748700) (lf 3020234769) (lf 3020234769)) (node (lf 12322848423038629232654) (lf 117661166649416) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 1693418338862825560) (lf 135251071254566) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 47830836387863) (lf 83572547584016) (lf 47830836387863) (lf 47830836387863)) (node (lf 135802102669463) (lf 7084369466302363254814) (lf 135802102669463) (lf 135802102669463)) (node (lf 123159866572952) (lf 891797948437413910) (lf 123159866572952) (lf 123159866572952)) (node (lf 3408159) (lf 7969885243834116915238) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1335443) (lf 3375473) (lf 1335443) (lf 1335443)) (node (lf 855771350710796430) (lf 7084252369413516525592) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 4228243487) (lf 7527082324569524437036) (lf 4228243487) (lf 4228243487)) (node (lf 7852564549) (lf 78074452492296) (lf 7852564549) (lf 7852564549))) (node (node (lf 110511187435657) (lf 918820090991370268) (lf 110511187435657) (lf 110511187435657)) (node (lf 11745452171) (lf 8265042148516679974936) (lf 11745452171) (lf 11745452171)) (node (lf 12101532535098123534404) (lf 8264961099116549947444) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 130307833036972) (lf 130851414065166) (lf 130307833036972) (lf 130307833036972))) (node (node (lf 711647915559436422) (lf 13087653934) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 16308953267) (lf 864776895597117468) (lf 16308953267) (lf 16308953267)) (node (lf 14430134419) (lf 972862740790706184) (lf 14430134419) (lf 14430134419)) (node (lf 140753999085790) (lf 135253084520516) (lf 140753999085790) (lf 140753999085790))) (node (node (lf 100615985488019) (lf 7379409277394614468624) (lf 100615985488019) (lf 100615985488019)) (node (lf 4362543159) (lf 7896125284738862252062) (lf 4362543159) (lf 4362543159)) (node (lf 999920077649821850) (lf 15838961772) (lf 999920077649821850) (lf 999920077649821850)) (node (lf 3244337) (lf 8707908139066776682552) (lf 3244337) (lf 3244337)))) (node (node (node (lf 11074084997) (lf 3416479) (lf 11074084997) (lf 11074084997)) (node (lf 88255274414891845003001860) (lf 8264852997332330070040) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1153027620231151800) (lf 7527172396562072010796) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7047274535) (lf 8707601867903835865096) (lf 7047274535) (lf 7047274535))) (node (node (lf 7453250302387237781643) (lf 918841536971112478) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 846771849111306380) (lf 7379409283991684235292) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 128106595131529) (lf 963869282075787316) (lf 128106595131529) (lf 128106595131529)) (node (lf 16443662547) (lf 17181081620) (lf 16443662547) (lf 16443662547))) (node (node (lf 5570207763) (lf 105558351306816) (lf 5570207763) (lf 5570207763)) (node (lf 103916265447589) (lf 774706000279437342) (lf 103916265447589) (lf 103916265447589)) (node (lf 135804250415303) (lf 1044920335097200652) (lf 135804250415303) (lf 135804250415303)) (node (lf 3416479) (lf 134155988795496) (lf 3416479) (lf 3416479))) (node (node (lf 48929945346069) (lf 6715389541134645952528) (lf 48929945346069) (lf 48929945346069)) (node (lf 106115288719513) (lf 1008900880973791272) (lf 106115288719513) (lf 106115288719513)) (node (lf 6376054863) (lf 1107975678689460260) (lf 6376054863) (lf 6376054863)) (node (lf 3522881) (lf 8781713136357328388164) (lf 3522881) (lf 3522881)))) (node (node (node (lf 4764852231) (lf 918813493921603600) (lf 4764852231) (lf 4764852231)) (node (lf 127005338427527) (lf 7527046284777389129752) (lf 127005338427527) (lf 127005338427527)) (node (lf 11953940559313576148996) (lf 98967723868206) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1908841) (lf 8560181037701221892104) (lf 1908841) (lf 1908841))) (node (node (lf 95117487743109) (lf 109962102112296) (lf 95117487743109) (lf 95117487743109)) (node (lf 1071961176664260774) (lf 1008892084880736284) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 12249124504285601153036) (lf 900825483825446976) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 16577880279) (lf 9002983967960930648086) (lf 16577880279) (lf 16577880279))) (node (node (lf 86321931657363) (lf 117653516173347) (lf 86321931657363) (lf 86321931657363)) (node (lf 65424767508519) (lf 94568603549726) (lf 65424767508519) (lf 65424767508519)) (node (lf 53332287348761) (lf 1062934733740933134) (lf 53332287348761) (lf 53332287348761)) (node (lf 3162383) (lf 9002758795676143108132) (lf 3162383) (lf 3162383))) (node (node (lf 101715094446217) (lf 7084360451406527102992) (lf 101715094446217) (lf 101715094446217)) (node (lf 1548459) (lf 1008905279020367912) (lf 1548459) (lf 1548459)) (node (lf 15101321433) (lf 1107986673805738040) (lf 15101321433) (lf 15101321433)) (node (lf 3391821) (lf 1153049062452035672) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 1106053) (lf 3375457) (lf 1106053) (lf 1106053)) (node (lf 846763051944411276) (lf 8265042144118633463824) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12953559221) (lf 123151745400872) (lf 12953559221) (lf 12953559221)) (node (lf 1892515) (lf 1108004265991782488) (lf 1892515) (lf 1892515))) (node (node (lf 79790579942186610048679940) (lf 107212853018652) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 57728185999397) (lf 7084369463003828371480) (lf 57728185999397) (lf 57728185999397)) (node (lf 1035945575395639430) (lf 8265060175009817395246) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 893035) (lf 7969732107153134878732) (lf 893035) (lf 893035))) (node (node (lf 43432789794823) (lf 94568939372588) (lf 43432789794823) (lf 43432789794823)) (node (lf 368657) (lf 810733700068573212) (lf 368657) (lf 368657)) (node (lf 15101173961) (lf 963882476215320652) (lf 15101173961) (lf 15101173961)) (node (lf 1693417238545760312) (lf 118759604551736) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 47832446984211) (lf 702640709391581200) (lf 47832446984211) (lf 47832446984211)) (node (lf 7010591510958326464662) (lf 8264961087021922041886) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 680011) (lf 140747891458070) (lf 680011) (lf 680011)) (node (lf 3178789) (lf 9003056034351061729318) (lf 3178789) (lf 3178789)))) (node (node (node (lf 872488965) (lf 3506545) (lf 872488965) (lf 872488965)) (node (lf 8191210140077751713934) (lf 7895909108658213191704) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1581247) (lf 8264952087519248678956) (lf 1581247) (lf 1581247)) (node (lf 16443580645) (lf 91268592222216) (lf 16443580645) (lf 16443580645))) (node (node (lf 900803497552822404) (lf 10940022812) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1417261) (lf 10201186328) (lf 1417261) (lf 1417261)) (node (lf 110514274869385) (lf 105565196386356) (lf 110514274869385) (lf 110514274869385)) (node (lf 7449731119) (lf 1153012773601722382) (lf 7449731119) (lf 7449731119))) (node (node (lf 783713206178758790) (lf 12080930868) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 31339638464533) (lf 7527172387765978988572) (lf 31339638464533) (lf 31339638464533)) (node (lf 48934106488855) (lf 1098963530357309448) (lf 48934106488855) (lf 48934106488855)) (node (lf 135255903944894) (lf 129755660517446) (lf 135255903944894) (lf 135255903944894))) (node (node (lf 118208171532423) (lf 774698303698042896) (lf 118208171532423) (lf 118208171532423)) (node (lf 35737953542185) (lf 117658348077086) (lf 35737953542185) (lf 35737953542185)) (node (lf 6510321693) (lf 16509747227) (lf 6510321693) (lf 6510321693)) (node (lf 3408183) (lf 9076897063737167347768) (lf 3408183) (lf 3408183)))) (node (node (node (lf 13221601413) (lf 3539325) (lf 13221601413) (lf 13221601413)) (node (lf 810742502000967812) (lf 819738698689347608) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 140750441906360) (lf 918828887218683948) (lf 140750441906360) (lf 140750441906360)) (node (lf 7986798631) (lf 8560036922513145774088) (lf 7986798631) (lf 7986798631))) (node (node (lf 42333143965709) (lf 10603749406) (lf 42333143965709) (lf 42333143965709)) (node (lf 8707709974640019669132) (lf 7895918118056491204636) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 128107668906121) (lf 7527136373262611120182) (lf 128107668906121) (lf 128107668906121)) (node (lf 1108019665060905138) (lf 101165136543766) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 12013723795) (lf 109964249645128) (lf 12013723795) (lf 12013723795)) (node (lf 134702591025301) (lf 864777994169024542) (lf 134702591025301) (lf 134702591025301)) (node (lf 118211661586583) (lf 1107970729880502284) (lf 118211661586583) (lf 118211661586583)) (node (lf 3547567) (lf 135255768875116) (lf 3547567) (lf 3547567))) (node (node (lf 31337759285257) (lf 774698305979777040) (lf 31337759285257) (lf 31337759285257)) (node (lf 864792845495992472) (lf 900815587817930792) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1843423) (lf 972868789379727398) (lf 1843423) (lf 1843423)) (node (lf 3227973) (lf 8781623065464292442182) (lf 3227973) (lf 3227973)))) (node (node (node (lf 9597689991) (lf 963877532305375248) (lf 9597689991) (lf 9597689991)) (node (lf 1035927981061849222) (lf 8264916047727113371672) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1026932878649893058) (lf 7527091332868290822190) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 7047028777) (lf 8707836055084459556872) (lf 7047028777) (lf 7047028777))) (node (node (lf 112711552868493) (lf 112163272884264) (lf 112711552868493) (lf 112711552868493)) (node (lf 8781505959233624260750) (lf 7527046286976412385308) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 130305886871693) (lf 112163071557696) (lf 130305886871693) (lf 130305886871693)) (node (lf 16577650871) (lf 107763145932836) (lf 16577650871) (lf 16577650871))) (node (node (lf 99516339658901) (lf 14362001475) (lf 99516339658901) (lf 99516339658901)) (node (lf 93694038668630720082395158) (lf 7379481342685233922078) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 6510288921) (lf 140747891392526) (lf 6510288921) (lf 6510288921)) (node (lf 3293461) (lf 1153022670682914852) (lf 3293461) (lf 3293461))) (node (node (lf 828746454143238280) (lf 98965710602256) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1564827) (lf 1008906378532012072) (lf 1564827) (lf 1564827)) (node (lf 17248821469) (lf 1044942876092203076) (lf 17248821469) (lf 17248821469)) (node (lf 3359055) (lf 9003074085033454960744) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 1597573) (lf 3490145) (lf 1597573) (lf 1597573)) (node (lf 8117414155484147122316) (lf 9664315408) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12685058205) (lf 6715398563727063498796) (lf 12685058205) (lf 12685058205)) (node (lf 1990851) (lf 1108013062084804712) (lf 1990851) (lf 1990851))) (node (node (lf 79791760605869320014209030) (lf 878297595318222876) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 7046766601) (lf 7896026202248525037592) (lf 7046766601) (lf 7046766601)) (node (lf 40136939708425) (lf 117659421818926) (lf 40136939708425) (lf 40136939708425)) (node (lf 892973) (lf 1153051256375050252) (lf 892973) (lf 892973))) (node (node (lf 87420906365067) (lf 11543273516) (lf 87420906365067) (lf 87420906365067)) (node (lf 532497) (lf 7084369465202851627036) (lf 532497) (lf 532497)) (node (lf 15034056904) (lf 14362001486) (lf 15034056904) (lf 15034056904)) (node (lf 208914457788476) (lf 135252279214136) (lf 208914457788476) (lf 208914457788476))) (node (node (lf 100615582834835) (lf 7526974222785304559632) (lf 100615582834835) (lf 100615582834835)) (node (lf 9076653869361651826838) (lf 105563719991326) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1810635) (lf 13153894427) (lf 1810635) (lf 1810635)) (node (lf 3326245) (lf 7305793459875714990136) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1409392645) (lf 3424633) (lf 1409392645) (lf 1409392645)) (node (lf 417827) (lf 6420178589958019465240) (lf 417827) (lf 417827)) (node (lf 12819226783) (lf 100067101294636) (lf 12819226783) (lf 12819226783)) (node (lf 15906676933) (lf 118756383326216) (lf 15906676933) (lf 15906676933))) (node (node (lf 2885787659) (lf 1008892084880957468) (lf 2885787659) (lf 2885787659)) (node (lf 4094009381) (lf 123155503644696) (lf 4094009381) (lf 4094009381)) (node (lf 128107668906183) (lf 900818886755680308) (lf 128107668906183) (lf 128107668906183)) (node (lf 7449976937) (lf 101165002326036) (lf 7449976937) (lf 7449976937))) (node (node (lf 1140973577) (lf 864791188510081078) (lf 1140973577) (lf 1140973577)) (node (lf 93089501971846011145191444) (lf 7896125283639350624284) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 103366625961301253300994070) (lf 698140415009931276) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 3187075) (lf 127557845188696) (lf 3187075) (lf 3187075))) (node (node (lf 7895918115861830975622) (lf 864770297587630096) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 3825639465) (lf 810742494416699432) (lf 3825639465) (lf 3825639465)) (node (lf 15101305037) (lf 828752501791981604) (lf 15101305037) (lf 15101305037)) (node (lf 3359035) (lf 8707755023276515573828) (lf 3359035) (lf 3359035)))) (node (node (node (lf 7231862348606289805445) (lf 878287698908119056) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 8412526040113556504708) (lf 83568118530072) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 614467) (lf 11543363628) (lf 614467) (lf 614467)) (node (lf 15638257863) (lf 8707691939896383438856) (lf 15638257863) (lf 15638257863))) (node (node (lf 81000834017446539126980612) (lf 95668450738216) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 7449468967) (lf 810733698323644444) (lf 7449468967) (lf 7449468967)) (node (lf 15772262603) (lf 8265006136212335362102) (lf 15772262603) (lf 15772262603)) (node (lf 958517) (lf 129752439291926) (lf 958517) (lf 958517))) (node (node (lf 1220629) (lf 112155421147203) (lf 1220629) (lf 1220629)) (node (lf 6936804533563976614036) (lf 10603528222) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 9076798002144061571270) (lf 10403037198) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3227913) (lf 17181818990) (lf 3227913) (lf 3227913))) (node (node (lf 10330573028832560988180) (lf 6715398548333900709904) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 516157) (lf 1008901980485435432) (lf 516157) (lf 516157)) (node (lf 1826975) (lf 1098969578946330662) (lf 1826975) (lf 1826975)) (node (lf 3162439) (lf 8707908146763358076998) (lf 3162439) (lf 3162439)))) (node (node (node (lf 10134610055) (lf 878296495538143256) (lf 10134610055) (lf 10134610055)) (node (lf 22542605918217) (lf 783709903281045528) (lf 22542605918217) (lf 22542605918217)) (node (lf 1026932878448541828) (lf 7379562416274619760686) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 128108541542600) (lf 9003056017858387312648) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 112711552966797) (lf 783720896249823267) (lf 112711552966797) (lf 112711552966797)) (node (lf 385069) (lf 6715398554930970476572) (lf 385069) (lf 385069)) (node (lf 15906611405) (lf 963875879145553984) (lf 15906611405) (lf 15906611405)) (node (lf 7986913337) (lf 135250937036836) (lf 7986913337) (lf 7986913337))) (node (node (lf 702645114753925252) (lf 5829855753602429288464) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 93696104730989123407757334) (lf 7895990176750040891422) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 123709622509721) (lf 882790749048438804) (lf 123709622509721) (lf 123709622509721)) (node (lf 3424537) (lf 8707836070477622345764) (lf 3424537) (lf 3424537))) (node (node (lf 972878684850651272) (lf 7527091316375616405520) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 855787295240175770) (lf 12885426216) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 827459) (lf 1107993270875504708) (lf 827459) (lf 827459)) (node (lf 3342675) (lf 1153052362329145452) (lf 3342675) (lf 3342675))))) (node (node (node (node (lf 1597575) (lf 3195235) (lf 1597575) (lf 1597575)) (node (lf 10551960982613777399830) (lf 6346382606463792283672) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4362592303) (lf 95669054717996) (lf 4362592303) (lf 4362592303)) (node (lf 7047258149) (lf 1108016360619688046) (lf 7047258149) (lf 7047258149))) (node (node (lf 110511187370119) (lf 864776894858919964) (lf 110511187370119) (lf 110511187370119)) (node (lf 90068884478223274941366282) (lf 105563317338136) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 57730333745221) (lf 7527091336166825705524) (lf 57730333745221) (lf 57730333745221)) (node (lf 130307497500845) (lf 107761669537806) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 96217938927759) (lf 864786796906020910) (lf 96217938927759) (lf 96217938927759)) (node (lf 12282405043) (lf 100066027552796) (lf 12282405043) (lf 12282405043)) (node (lf 123158994157712) (lf 738675560167014408) (lf 123158994157712) (lf 123158994157712)) (node (lf 17248936159) (lf 127556503011396) (lf 17248936159) (lf 17248936159))) (node (node (lf 118208171548823) (lf 6420178585559972954128) (lf 118208171548823) (lf 118208171548823)) (node (lf 31339772813353) (lf 109961766567966) (lf 31339772813353) (lf 31339772813353)) (node (lf 1826971) (lf 14496235547) (lf 1826971) (lf 1826971)) (node (lf 3309863) (lf 8560262128882793775160) (lf 3309863) (lf 3309863)))) (node (node (node (lf 4630683653) (lf 3187075) (lf 4630683653) (lf 4630683653)) (node (lf 1466531) (lf 7526983234382605828120) (lf 1466531) (lf 1466531)) (node (lf 1441187619047702584) (lf 864785691690139692) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15369543845) (lf 134149546344456) (lf 15369543845) (lf 15369543845))) (node (node (lf 13624254603) (lf 878297595452440606) (lf 13624254603) (lf 13624254603)) (node (lf 59926403915789) (lf 6420178592157042720796) (lf 59926403915789) (lf 59926403915789)) (node (lf 15638012101) (lf 918833285265195060) (lf 15638012101) (lf 15638012101)) (node (lf 202317522370664) (lf 127553281785876) (lf 202317522370664) (lf 202317522370664))) (node (node (lf 9731956873) (lf 900825483422752832) (lf 9731956873) (lf 9731956873)) (node (lf 101716973740197) (lf 1008892084881047580) (lf 101716973740197) (lf 101716973740197)) (node (lf 135804250415315) (lf 828747552983023628) (lf 135804250415315) (lf 135804250415315)) (node (lf 3293443) (lf 135254426697816) (lf 3293443) (lf 3293443))) (node (node (lf 7896026205551422750854) (lf 963849490866176016) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4362543129) (lf 918828887084204072) (lf 4362543129) (lf 4362543129)) (node (lf 1826911) (lf 1044925283906158628) (lf 1826911) (lf 1826911)) (node (lf 3350935) (lf 1153040265016705092) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2617319431) (lf 878296495001272336) (lf 2617319431) (lf 2617319431)) (node (lf 88859811084653856798556166) (lf 6420241640352802766872) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1663171) (lf 123156845821996) (lf 1663171) (lf 1663171)) (node (lf 16040911015) (lf 8560172030501967134728) (lf 16040911015) (lf 16040911015))) (node (node (lf 95118293049483) (lf 98960543219752) (lf 95118293049483) (lf 95118293049483)) (node (lf 131403384971431) (lf 918820090991149084) (lf 131403384971431) (lf 131403384971431)) (node (lf 1679437) (lf 7896125297933001785398) (lf 1679437) (lf 1679437)) (node (lf 16443539636) (lf 17181098006) (lf 16443539636) (lf 16443539636))) (node (node (lf 29139004497941) (lf 963882483530252364) (lf 29139004497941) (lf 29139004497941)) (node (lf 9002857884217955877012) (lf 6641602572536254922782) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9076798002144061472918) (lf 882790748645785614) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3178765) (lf 6789149506826970382372) (lf 3178765) (lf 3178765))) (node (node (lf 101715094462613) (lf 95667175669776) (lf 101715094462613) (lf 101715094462613)) (node (lf 417819) (lf 918833285130780712) (lf 417819) (lf 417819)) (node (lf 1585320401457348696) (lf 891813891691561016) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3342663) (lf 1153052359779008582) (lf 3342663) (lf 3342663)))) (node (node (node (lf 13355901063) (lf 107212584894488) (lf 13355901063) (lf 13355901063)) (node (lf 7046766631) (lf 6715425574329711493144) (lf 7046766631) (lf 7046766631)) (node (lf 98531217821732469624815622) (lf 7896071250339426730030) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040960235) (lf 101164465455116) (lf 16040960235) (lf 16040960235))) (node (node (lf 7527046286980976582794) (lf 819749701120606252) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 4362461201) (lf 783712102304301084) (lf 4362461201) (lf 4362461201)) (node (lf 8707854107422429315212) (lf 112163608428616) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7852597337) (lf 127554489745446) (lf 7852597337) (lf 7852597337))) (node (node (lf 810733705035423876) (lf 6641512492847125954576) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 105015777091751) (lf 810734799580200990) (lf 105015777091751) (lf 105015777091751)) (node (lf 1008925627905540248) (lf 10403102742) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3473693) (lf 1153049058962374692) (lf 3473693) (lf 3473693))) (node (node (lf 1302683) (lf 7379562399781945344016) (lf 1302683) (lf 1302683)) (node (lf 4362575901) (lf 963880277192015912) (lf 4362575901) (lf 4362575901)) (node (lf 1892581) (lf 1062958374113345606) (lf 1892581) (lf 1892581)) (lf 3473751))))) (node (node (node (node (node (lf 90119) (lf 3473755) (lf 90119) (lf 90119)) (node (lf 10478164998020038606860) (lf 900799095546380304) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 4094009373) (lf 1008918473160097832) (lf 4094009373) (lf 4094009373)) (node (lf 1925351) (lf 1044953871208480856) (lf 1925351) (lf 1925351))) (node (node (lf 22541666230281) (lf 878288799225069596) (lf 22541666230281) (lf 22541666230281)) (node (lf 2751766537) (lf 98966247473176) (lf 2751766537) (lf 2751766537)) (node (lf 963880284776317062) (lf 918829986730311726) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 15772246187) (lf 134149814779916) (lf 15772246187) (lf 15772246187))) (node (node (lf 43432789811215) (lf 918828892922937388) (lf 43432789811215) (lf 43432789811215)) (node (lf 368681) (lf 7084360458003596869660) (lf 368681) (lf 368681)) (node (lf 12322920480632667160590) (lf 123158724870216) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 1693418338862825528) (lf 17181229094) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 47832447000599) (lf 7895891089861657165840) (lf 47832447000599) (lf 47832447000599)) (node (lf 135801968418983) (lf 7527091324072197799966) (lf 135801968418983) (lf 135801968418983)) (node (lf 778333) (lf 1044920335768289302) (lf 778333) (lf 778333)) (node (lf 3440927) (lf 8560262118987189125158) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1597587) (lf 3408241) (lf 1597587) (lf 1597587)) (node (lf 999886538786652302) (lf 7526974227183351070744) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12953575607) (lf 810742496161595436) (lf 12953575607) (lf 12953575607)) (node (lf 7852564517) (lf 81372987424776) (lf 7852564517) (lf 7852564517))) (node (node (lf 684626317392527492) (lf 918841536836894748) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 15772016811) (lf 918817892102406168) (lf 15772016811) (lf 15772016811)) (node (lf 13490512069) (lf 7379562419573154644020) (lf 13490512069) (lf 13490512069)) (node (lf 130307430383788) (lf 134149948997646) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 783705509597364358) (lf 864790088797028387) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 8929043885775664726162) (lf 105563585773596) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1089988771729391762) (lf 1044920334828765192) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 140753999085758) (lf 17181474884) (lf 140753999085758) (lf 140753999085758))) (node (node (lf 118208171532435) (lf 7526983229984559317008) (lf 118208171532435) (lf 118208171532435)) (node (lf 31339772715033) (lf 8265060166213724373022) (lf 31339772715033) (lf 31339772715033)) (node (lf 1810525) (lf 15973179502) (lf 1810525) (lf 1810525)) (node (lf 3375413) (lf 9003056044246666379320) (lf 3375413) (lf 3375413)))) (node (node (node (lf 13221568645) (lf 3441021) (lf 13221568645) (lf 13221568645)) (node (lf 88255274414894044026257412) (lf 774702701744554008) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1153027620231151800) (lf 109962706092076) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7449927751) (lf 9002749773083725561864) (lf 7449927751) (lf 7449927751))) (node (node (lf 1155085) (lf 86866653634590) (lf 1155085) (lf 1155085)) (node (lf 1062952877763674276) (lf 7526983236581629083676) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 15638143177) (lf 1008905279020580916) (lf 15638143177) (lf 15638143177)) (node (lf 16577880275) (lf 7305739396888977145876) (lf 16577880275) (lf 16577880275))) (node (node (lf 10134659219) (lf 12886237248) (lf 10134659219) (lf 10134659219)) (node (lf 103916265447573) (lf 783713199668396062) (lf 103916265447573) (lf 103916265447573)) (node (lf 119311441649815) (lf 1062934733606715404) (lf 119311441649815) (lf 119311441649815)) (node (lf 3449251) (lf 135255500439656) (lf 3449251) (lf 3449251))) (node (node (lf 31337759301641) (lf 7084324422609508073488) (lf 31337759301641) (lf 31337759301641)) (node (lf 106115288703129) (lf 810743593928343592) (lf 106115288703129) (lf 106115288703129)) (node (lf 6376054815) (lf 828753601303609382) (lf 6376054815) (lf 6376054815)) (node (lf 3547567) (lf 1153052359644790852) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2617434119) (lf 107212048023568) (lf 2617434119) (lf 2617434119)) (node (lf 819750800901554310) (lf 774702704026288152) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 11953940561512599404548) (lf 7896017207143898185774) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 860263) (lf 8707754990291166740488) (lf 860263) (lf 860263))) (node (node (lf 112709673787525) (lf 109964249595944) (lf 112709673787525) (lf 112709673787525)) (node (lf 1071952929991475342) (lf 6420241642551826022428) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 13758980293) (lf 109964048269376) (lf 13758980293) (lf 13758980293)) (node (lf 16577880247) (lf 1153051257046138902) (lf 16577880247) (lf 16577880247))) (node (node (lf 99516071190675) (lf 117660831105102) (lf 99516071190675) (lf 99516071190675)) (node (lf 30239992635415) (lf 7895981169550786134046) (lf 30239992635415) (lf 30239992635415)) (node (lf 5973401673) (lf 1071941932995690510) (lf 5973401673) (lf 5973401673)) (node (lf 3211535) (lf 1153012775078117412) (lf 3211535) (lf 3211535))) (node (node (lf 119307280490633) (lf 7379508356586416799760) (lf 119307280490633) (lf 119307280490633)) (node (lf 1548443) (lf 864791188308672552) (lf 1548443) (lf 1548443)) (node (lf 17248821471) (lf 140749837656120) (lf 17248821471) (lf 17248821471)) (node (lf 3457357) (lf 9003074076237361938520) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1138821) (lf 3408225) (lf 1138821) (lf 1138821)) (node (lf 990878240020267148) (lf 918813494055895056) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12953559213) (lf 14362001448) (lf 12953559213) (lf 12953559213)) (node (lf 1990891) (lf 1062977065811017832) (lf 1990891) (lf 1990891))) (node (node (lf 79791760533807327459983364) (lf 774704902311346204) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 57727112224777) (lf 7527091320773662916632) (lf 57727112224777) (lf 57727112224777)) (node (lf 1646665) (lf 11677581358) (lf 1646665) (lf 1646665)) (node (lf 7315742797) (lf 8560181039900245147660) (lf 7315742797) (lf 7315742797))) (node (node (lf 43433863667727) (lf 107213927071788) (lf 43433863667727) (lf 43433863667727)) (node (lf 4362412049) (lf 98966515908636) (lf 4362412049) (lf 4362412049)) (node (lf 13758963857) (lf 1008918473160114252) (lf 13758963857) (lf 13758963857)) (node (lf 208914994790492) (lf 127555697705016) (lf 208914994790492) (lf 208914994790492))) (node (node (lf 47832447049751) (lf 6420169578360718196752) (lf 47832447049751) (lf 47832447049751)) (node (lf 9076653869361651925158) (lf 7379562407478526738462) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12765570287955020955674) (lf 11007123492) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 3195173) (lf 1153049059096592422) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1409359877) (lf 3252619) (lf 1409359877) (lf 1409359877)) (node (lf 303139) (lf 8264843990133075312664) (lf 303139) (lf 303139)) (node (lf 12819292335) (lf 7084369473998944649260) (lf 12819292335) (lf 12819292335)) (node (lf 15638241477) (lf 101164197019656) (lf 15638241477) (lf 15638241477))) (node (node (lf 900803498022609030) (lf 10469531676) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 3020251173) (lf 963853888912998424) (lf 3020251173) (lf 3020251173)) (node (lf 14564270279) (lf 7896071253637961613364) (lf 14564270279) (lf 14564270279)) (node (lf 16040943791) (lf 1153051256509267982) (lf 16040943791) (lf 16040943791))) (node (node (lf 1187857) (lf 12080144436) (lf 1187857) (lf 1187857)) (node (lf 64325255864357) (lf 109961632350236) (lf 64325255864357) (lf 64325255864357)) (node (lf 65426915254295) (lf 1107970729612066824) (lf 65426915254295) (lf 65426915254295)) (node (lf 17248821441) (lf 134153707094086) (lf 17248821441) (lf 17248821441))) (node (node (lf 118209782210711) (lf 783705503087001616) (lf 118209782210711) (lf 118209782210711)) (node (lf 35737953542169) (lf 123155906297886) (lf 35737953542169) (lf 35737953542169)) (node (lf 761933) (lf 16510050422) (lf 761933) (lf 761933)) (node (lf 3424567) (lf 1153055657374416952) (lf 3424567) (lf 3424567)))) (node (node (node (lf 11074183301) (lf 3383707) (lf 11074183301) (lf 11074183301)) (node (lf 1026919682631049378) (lf 864774695634141208) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1597507) (lf 112161729380396) (lf 1597507) (lf 1597507)) (node (lf 6912794663) (lf 8707610875103090622472) (lf 6912794663) (lf 6912794663))) (node (node (lf 42334217707533) (lf 13087522846) (lf 42334217707533) (lf 42334217707533)) (node (lf 1062952877763625100) (lf 8264852999531353325596) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 8560262138234951729288) (lf 864791189248278582) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 2007157) (lf 108861718052886) (lf 2007157) (lf 2007157))) (node (node (lf 14161207443) (lf 13422362691) (lf 14161207443) (lf 14161207443)) (node (lf 103915996881045) (lf 900806791724859422) (lf 103915996881045) (lf 103915996881045)) (node (lf 135804116164759) (lf 140747891376140) (lf 135804116164759) (lf 135804116164759)) (node (lf 3383707) (lf 17181802604) (lf 3383707) (lf 3383707))) (node (node (lf 48929945329673) (lf 94567664025616) (lf 48929945329673) (lf 48929945329673)) (node (lf 101717040857240) (lf 918829986595848232) (lf 101717040857240) (lf 101717040857240)) (node (lf 15101321375) (lf 1044926383417786406) (lf 15101321375) (lf 15101321375)) (node (lf 3260741) (lf 9002983994349209714758) (lf 3260741) (lf 3260741)))) (node (node (node (lf 10134560903) (lf 1008913528579162128) (lf 10134560903) (lf 10134560903)) (node (lf 8486322024707295297670) (lf 6715398552731947221016) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 918844288368394372) (lf 819750794927980590) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 7047028777) (lf 1153040260990173192) (lf 7047028777) (lf 7047028777))) (node (node (lf 95118293049477) (lf 1597480) (lf 95118293049477) (lf 95118293049477)) (node (lf 3154485289) (lf 94568469331996) (lf 3154485289) (lf 3154485289)) (node (lf 14832738501) (lf 7896125303430559924288) (lf 14832738501) (lf 14832738501)) (node (lf 1112522164304265398) (lf 118758262374436) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 99516071190661) (lf 15033720928) (lf 99516071190661) (lf 99516071190661)) (node (lf 93696104730989123407855654) (lf 7527055295275178770462) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 5973286937) (lf 698140415546802196) (lf 5973286937) (lf 5973286937)) (node (lf 3326229) (lf 7969885242734605287460) (lf 3326229) (lf 3326229))) (node (node (lf 972861642219094152) (lf 8264952072126085890064) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1466539) (lf 900825483422728232) (lf 1466539) (lf 1466539)) (node (lf 17248821465) (lf 1062957274601717828) (lf 17248821465) (lf 17248821465)) (node (lf 3408207) (lf 1153051262549065832) (lf 3408207) (lf 3408207))))) (node (node (node (node (lf 1138823) (lf 3514795) (lf 1138823) (lf 1138823)) (node (lf 1302559) (lf 117657408552976) (lf 1302559) (lf 1302559)) (node (lf 12684992669) (lf 7084333445201925619756) (lf 12684992669) (lf 12684992669)) (node (lf 1990819) (lf 140753058881640) (lf 1990819) (lf 1990819))) (node (node (lf 79791760605869320014209028) (lf 810733699330375708) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 57728185999369) (lf 8264961083723387158552) (lf 57728185999369) (lf 57728185999369)) (node (lf 57730333745223) (lf 123156980039726) (lf 57730333745223) (lf 57730333745223)) (node (lf 7315497005) (lf 81373390077966) (lf 7315497005) (lf 7315497005))) (node (node (lf 96216999387275) (lf 13087637548) (lf 96216999387275) (lf 96216999387275)) (node (lf 11215908652483279650832) (lf 7379517370382741323804) (lf 11215908652483279650832) (lf 11215908652483279650832)) (node (lf 13691846800) (lf 123159664394326) (lf 13691846800) (lf 13691846800)) (node (lf 1711431637323710524) (lf 17181376568) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 118207768879251) (lf 85771570872336) (lf 118207768879251) (lf 118207768879251)) (node (lf 9076653868811560468630) (lf 7896071241543333707806) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1810587) (lf 13154607172) (lf 1810587) (lf 1810587)) (node (lf 3162407) (lf 7969885253729721565240) (lf 3162407) (lf 3162407)))) (node (node (node (lf 2483134469) (lf 3449251) (lf 2483134469) (lf 2483134469)) (node (lf 1351843) (lf 6641539518842936737816) (lf 1351843) (lf 1351843)) (node (lf 1564847) (lf 7896026213243641315372) (lf 1564847) (lf 1564847)) (node (lf 15906676901) (lf 127552476479496) (lf 15906676901) (lf 15906676901))) (node (node (lf 80396297311661228071944203) (lf 89620801191966) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 3020201997) (lf 8265105198911463276568) (lf 3020201997) (lf 3020201997)) (node (lf 119310502125705) (lf 109963242962996) (lf 119310502125705) (lf 119310502125705)) (node (lf 909421) (lf 107762072190996) (lf 909421) (lf 909421))) (node (node (lf 1140957193) (lf 100060793061411) (lf 1140957193) (lf 1140957193)) (node (lf 93091568025198314593337380) (lf 8265060165114212745244) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 103367511432038939215151126) (lf 10403020812) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3195139) (lf 129756868477016) (lf 3195139) (lf 3195139))) (node (node (lf 7896026205551489900690) (lf 900799095143464976) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 3825639449) (lf 819749693805658152) (lf 3825639449) (lf 3825639449)) (node (lf 15101304989) (lf 882795697320525860) (lf 15101304989) (lf 15101304989)) (node (lf 3391803) (lf 1153030369411907652) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1105927) (lf 878288798419763216) (lf 1105927) (lf 1105927)) (node (lf 1368103) (lf 10200875032) (lf 1368103) (lf 1368103)) (node (lf 680003) (lf 963864884029276204) (lf 680003) (lf 680003)) (node (lf 15638257831) (lf 1153022668803866632) (lf 15638257831) (lf 15638257831))) (node (node (lf 86321394720907) (lf 107214061027368) (lf 86321394720907) (lf 86321394720907)) (node (lf 7449468943) (lf 819740897712603164) (lf 7449468943) (lf 7449468943)) (node (lf 13758980235) (lf 109963377180726) (lf 13758980235) (lf 13758980235)) (node (lf 16443654372) (lf 130851950936086) (lf 16443654372) (lf 16443654372))) (node (node (lf 15944596496403) (lf 112163272900684) (lf 15944596496403) (lf 15944596496403)) (node (lf 9002857885867424759972) (lf 963857187447570462) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 8191327264458147414166) (lf 738675560569667598) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3293449) (lf 135256305746036) (lf 3293449) (lf 3293449))) (node (node (lf 10330573028832560988168) (lf 7084333429808762830864) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 499763) (lf 819754091852234792) (lf 499763) (lf 499763)) (node (lf 1843297) (lf 1107976778201088038) (lf 1843297) (lf 1843297)) (node (lf 3211591) (lf 8781695123058330501190) (lf 3211591) (lf 3211591)))) (node (node (node (lf 11208351879) (lf 864774695835664408) (lf 11208351879) (lf 11208351879)) (node (lf 57727112241189) (lf 95667712540696) (lf 57727112241189) (lf 57727112241189)) (node (lf 1630279) (lf 7527136368864564609070) (lf 1630279) (lf 1630279)) (node (lf 128108541542600) (lf 1153049057083326472) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 6346382602072256233604) (lf 783720904101576748) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 4362461225) (lf 7084333436405832597532) (lf 4362461225) (lf 4362461225)) (node (lf 14832738445) (lf 1008911876090347584) (lf 14832738445) (lf 14832738445)) (node (lf 7986815065) (lf 17181212708) (lf 7986815065) (lf 7986815065))) (node (node (lf 810733705035423890) (lf 684626310882066448) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 101717107957927) (lf 7084360459103108497438) (lf 101717107957927) (lf 101717107957927)) (node (lf 119311441666201) (lf 891797948303196180) (lf 119311441666201) (lf 119311441666201)) (node (lf 3375389) (lf 9002983975657512042532) (lf 3375389) (lf 3375389))) (node (node (lf 237595) (lf 819734302253563920) (lf 237595) (lf 237595)) (node (lf 1548349) (lf 963875879145439272) (lf 1548349) (lf 1548349)) (node (lf 843843) (lf 140750642962500) (lf 843843) (lf 843843)) (node (lf 3359063) (lf 1153055660864077932) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1204363) (lf 3260771) (lf 1204363) (lf 1204363)) (node (lf 10551960982613777399822) (lf 6420169582758764707864) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 4362592287) (lf 7895990184446622285868) (lf 4362592287) (lf 4362592287)) (node (lf 7852630117) (lf 1108019659154571380) (lf 7852630117) (lf 7852630117))) (node (node (lf 84122371432581) (lf 878307490923020316) (lf 84122371432581) (lf 84122371432581)) (node (lf 11745468587) (lf 7896071238244798824472) (lf 11745468587) (lf 11745468587)) (node (lf 48933166948361) (lf 819754093462863924) (lf 48933166948361) (lf 48933166948361)) (node (lf 130307833233612) (lf 118756785979406) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 96217938911371) (lf 864786790463569966) (lf 96217938911371) (lf 96217938911371)) (node (lf 12148170899) (lf 7896026204447548293148) (lf 12148170899) (lf 12148170899)) (node (lf 1728595) (lf 747682759421771784) (lf 1728595) (lf 1728595)) (node (lf 17248936127) (lf 129755526299716) (lf 17248936127) (lf 17248936127))) (node (node (lf 100615582834823) (lf 6641539514444890226704) (lf 100615582834823) (lf 100615582834823)) (node (lf 3825655861) (lf 8265042151815214858270) (lf 3825655861) (lf 3825655861)) (node (lf 1728715) (lf 14496784472) (lf 1728715) (lf 1728715)) (node (lf 3162411) (lf 8707836081472738623544) (lf 3162411) (lf 3162411)))) (node (node (node (lf 4630814725) (lf 3219847) (lf 4630814725) (lf 4630814725)) (node (lf 1351717) (lf 711652309242986520) (lf 1351717) (lf 1351717)) (node (lf 141300197744825) (lf 105564659515436) (lf 141300197744825) (lf 141300197744825)) (node (lf 9003074085041038983332) (lf 135249057988616) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 11476787339) (lf 864777994370547742) (lf 11476787339) (lf 11476787339)) (node (lf 95119232770189) (lf 6641539521041959993372) (lf 95119232770189) (lf 95119232770189)) (node (lf 13490495625) (lf 112162266251316) (lf 13490495625) (lf 13490495625)) (node (lf 7986913395) (lf 129752305074196) (lf 7986913395) (lf 7986913395))) (node (node (lf 9731940489) (lf 900827140743299136) (lf 9731940489) (lf 9731940489)) (node (lf 101716973740181) (lf 117658213859356) (lf 101716973740181) (lf 101716973740181)) (node (lf 119311441748119) (lf 882790748511567884) (lf 119311441748119) (lf 119311441748119)) (node (lf 3318163) (lf 17181638744) (lf 3318163) (lf 3318163))) (node (node (lf 1253401) (lf 1008885487810969616) (lf 1253401) (lf 1253401)) (node (lf 3825541145) (lf 94563234840616) (lf 3825541145) (lf 3825541145)) (node (lf 6510338135) (lf 1062939682415673380) (lf 6510338135) (lf 6510338135)) (node (lf 3375425) (lf 8707908145663846449220) (lf 3375425) (lf 3375425)))) (node (node (node (lf 4764803079) (lf 878297594512916496) (lf 4764803079) (lf 4764803079)) (node (lf 88859811120682653817520134) (lf 6641602569237720039448) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1728707) (lf 6715425586424339398702) (lf 1728707) (lf 1728707)) (node (lf 16577781959) (lf 8707745983091911983112) (lf 16577781959) (lf 16577781959))) (node (node (lf 112710479093899) (lf 100059182333987) (lf 112710479093899) (lf 112710479093899)) (node (lf 131403384971407) (lf 85767141785628) (lf 131403384971407) (lf 131403384971407)) (node (lf 59928551661581) (lf 8265060179407863906358) (lf 59928551661581) (lf 59928551661581)) (node (lf 2023543) (lf 1153012774138593302) (lf 2023543) (lf 2023543))) (node (node (lf 29139004465157) (lf 1008918473160097859) (lf 29139004465157) (lf 29139004465157)) (node (lf 9002857885867424645268) (lf 6715389548831227346974) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9076798001593970114710) (lf 891797947900542990) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3195149) (lf 7969741127546529169444) (lf 3195149) (lf 3195149))) (node (node (lf 101715094462601) (lf 7895990169053459496976) (lf 101715094462601) (lf 101715094462601)) (node (lf 11584834534455200006170) (lf 98961281417256) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 193520556818524) (lf 1044936279022436408) (lf 193520556818524) (lf 193520556818524)) (node (lf 3375433) (lf 8707908156658962727000) (lf 3375433) (lf 3375433)))) (node (node (node (lf 13356032135) (lf 10939990040) (lf 13356032135) (lf 13356032135)) (node (lf 31338833174537) (lf 7084360455804573614104) (lf 31338833174537) (lf 31338833174537)) (node (lf 127008023060679) (lf 8265006131814288850990) (lf 127008023060679) (lf 127008023060679)) (node (lf 15906726091) (lf 108861046964236) (lf 15906726091) (lf 15906726091))) (node (node (lf 7527046286980775231620) (lf 878301994438541356) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 532527) (lf 95667980976156) (lf 532527) (lf 532527)) (node (lf 61028197556295) (lf 8265060189303468556360) (lf 61028197556295) (lf 61028197556295)) (node (lf 7852597305) (lf 129753513033766) (lf 7852597305) (lf 7852597305))) (node (node (lf 1237015) (lf 6715299469142098378768) (lf 1237015) (lf 1237015)) (node (lf 135802505339063) (lf 98966650126366) (lf 135802505339063) (lf 135802505339063)) (node (lf 123159866687640) (lf 738675561106538518) (lf 123159866687640) (lf 123159866687640)) (node (lf 3490077) (lf 1153055656032239652) (lf 3490077) (lf 3490077))) (node (node (lf 1269907) (lf 7527136352371890192400) (lf 1269907) (lf 1269907)) (node (lf 532541) (lf 1008916274136809512) (lf 532541) (lf 532541)) (node (lf 1925349) (lf 1071965573368102982) (lf 1925349) (lf 1925349)) (lf 3539287))))))
set_option maxRecDepth 524288 in
private def p32395 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x197430c51038f2e1d42880c65d00e209aa87fc6d513d943f6048878f8f1e43ee41f87528f4b20bc3d250f98e3a169287bc45308f643d604887d58faa20f43a850f38032007c09250f1853e0b8a261c4590986011c23950ef8c321b1c2d250ed8bae1cc2875c4c10ce143a63288672a1cf213c3da48438b8217623a2c8430e8a203c2ee50e5883a10f2871c3fd087920d642387090e8f1d1c41a50e18cd61c3286fc5ab0e1d118e2288462a1bb20f43ea50dba1b63bf41388ef0a1b70a2413e8ee8a1b308bc12150d780de02a286ac977077a26d24c3c98712fe063c4ba50d3880a1c42868c6510ce1433e6d78d9f0dee3682866c7610f21432e359829f07e94326196861d00760912863c14702e9431621c90b88203175421c872a81fb03f40078100a03310c480c50c38ba21bb439450c183f2108c0c1821ca17f07e4212810f043d42f620486990e2942ee40a88170f8542e60fe8228a16f173439790b5885a1caa3fdc5c703f2061410d844d8a6e05f63fd878682ef05dc008817c889708dc022863b0696094a058c44d07c2112a057c0b1001a02ba859c06f015d1ce6028846e8e6f002c39c8736a1631a0c26d50af817a13ac07d50ad8a9e1692246c07d09191dd641b8774891b116c2a9865f091942ae21b872ca15318bc23650a78c6219d2852c61d04851db611c876ca10f116c843476d870209b239fc73f0ed9428e11c865704d542863168672a13f0c941fa509d863a0e3a84dc05102f142660a381b8a12f116411b80530051425614f82c4a127359c2d250918c7a014c23847d190161f42847c83f0f1d423636186eea1170e6c52550898962195484050878a8e12bc245508582920fd23cac04f06a605e23a1c7430f291dbe3a1876e818b0804062508381820492243c45b090d420622d8488a0ff196c83ac66305c941b622d90748e9b1e2c2ef874d10311e0e8368782a0fb141483dc7490f1141e682e8840a0ef09bc32e86610e5941d63318488a0e719841365071847209ba837c14703651dfe2db877e8fdb1fb4836c84f101941ae14f82e8a0d305341fa506788b61232832d0550bbd418e22d86630919414e0fd9052a0c308e4331826ea0bf10442244761905e1d82828c1fb20a1417642787ec8f9f058c3e7876b90461daa82dc6c30dad416641f87caa0af198c13647f7909e1fda3f8c779101d1d263a487f0a0ab402c40747fb8e8e1fea829c5b920a31044109504f8fa2202c3c9504d881e0bb2400c7cb107e20027ffc5b91ffd412e0fe82010249412636a84050e25411e33e86a0a08b1ea441b88469e873d0435b8f42a07f0a7c172503b8ca619c281cd0390dfa1bfc78650399e1e1c0479a467b9e1e3cd437d8f468cf319e42fe867aa06f3c4c79d87031e8940d616283f5047e0c6419b50318e96212a812c0c70d160bb2414c749105140862039030a02f402c3cf49f3881e110a3cfc40320691dce1e390028e9f03c4109471f847608f41fa42ed853e0b2a095c12b0a2214342f785e70b6a1cbc38f877319ce1e7c810902505da0c544f942ed87760ff420d843d0f821d1442182ed0dbe1cb4358867918ea0dbe37986f11e690bb620d83bb07fa40dc21e87bf0e9e1eac14f9039207e05fc81d902904520c641b78257202e0bb438c86b11e2a19e419e8f4704ee3bd280bc17f2082410c1e88f0d1c5e072480b504383de0cfc0f9504180da02ac0078124a0770fc4187903aa07f0a7c1b883750632095c814903f1af940e61e5866b1e1e40e478a503f83fa08046d7871905da40f603a8124a077279c33590291b4236bc81cc6530cf140de1fe83b1062a27cc2d986d52047106c81150358b661b54389503388364052817d01f0879409618a85110a1a26da4c9c7c10ef321143bc479f99ce40944c947358e6a1e7c14e422b824208aa505c14f0451269622e845f0b49218e19e90288ee71dcc4fe831317dd1dce3b98863134a4084817902d07620c544f349a583f6367c1ff8a0b1b2626941e19017862a2602505c6fb0e061c046d78da1202e36aa431c773206616846cf8569062a218c50586ed0aaa1cb42ac865b00fa1222819c3bd205e4082818c5b30d2a1c524c9c315132540be7ff83ff134a40b618e9028934b0c544c989a513ce16cc815c41f0daa408e21e901f0e251dce0fe8229203205fc0d79025062a264c4c08a0b20460ffc2d983bd0ad23c341bc902913ce1b540ae871303aa210c4228772a0530a7c20983f4a04f07dc2d98204a04b3ffc810502386162722810c30b062a272280fd00b0f812a061de83b11501407620a816d0421406e109820f082a05e280ac31b06e131d62d987128e3f1c7c80a831518e940660fe819b0451405e3759010a02b0c0438f50138ca240463168670940f18e423949d98f1a1e5e41e87968e3f27f417f89d882571444286812b140e10e421b871f134a04a44ec810f202104ae18a812aa0231ab4752412b8e5e10e421b871f19ca2e3c63a81070d5a3a94094c129002e04aa3e2c74d0f89206e39a881b0bf5403e0a38028a01b07f4115500b908a210a804c7bf200f213c3c15005818e0b2a801c40d0885400620982c69fff07ec07a877f882e084a3a5c74b0efd3ff62e085de9ff7183c30381fd045206740cd86ee842307ec10845e383ee16b41fe82048bc307e42e1841f0439161e2f185870bc1) (ReplayFast.packedGroup 6 0x96a23ec45308f90976118825c845710d411547c7893a47823d9c7c70f651e2e3e3878a8f031f1c3c047a1902e1e823f4c81710291ef640b87e88e831ef43a047598f7a1d6239ec80b0e791f6e40587da8ec7202c3b140b7905602da3f3c82b0fcd1f8641b87e08f5320dc3d4475b908a1d6a39dc8450e751f9642287e48f6f213c3db47ab909e1eaa3fac82310611d7e41f875e8e6720f439945fb904217ea3dcc81f0bf5163e403858e8f6f200c2c747a19012163a3adc8050b1d14863fa852087bf1ee41ef473b8f6e0f7a14ec7a1053902de3ad80b680171cec00547338e66002a39ec73d00151d063a0800aa29718cc8a551ef8cb612128d7c065235d44ee0f5913aa2cf01ac8b3438989320e221afc45b06bd095611b8254a20308e488042438c46090a858c45d216142fe2e490bea1930a34864473988b21ce28f6c42913e542a622c90a88edb01ec3b6508780fa421a3bfc1fb0efd054e0ff8152855708ec155426b847209aa134c23904d1136e22e84da841b07ec106420f83f6083a10ac1fb0429094e11b8252849f08dc1274251846e0942133c23904cd11be22c846e88eb116423a448b88b6122a193c23d064d149e22f8526849b08dc126422783fa089a116c1fd045908960fe822498eb102c63a447188b211c2236c45908d941ce03d9072a377197c8dd516580f64592861c4332185418603f9060a123116484851eb89e611c28f4c3ef07d60e3a8f3c0290c1609aa8f2c193005142ce08a8028859f077c85942c985920f9416751e3893a11928f0c03d08c9477e03991dd8cb642021cac4b708b615141ca51858c6a4612816c42f2059476e1948178a3b30ddc1fa51d7801e049a839c239071641ca8eac2390706198413446a78b721a9a136c23904d944e632f913888cb114430d8464a38f114c8e3506380fe418a8e9c14b0b494746228846484bf08c412f5159846246bc16c9158a39f19648bb51cd826202428e5c63320b5415e11c9056a39300bc0e78092a38f14b423e514d8462453282bc38120ad4716322915ca38701e4833426d8cc209b28e0c67d0d3d46fe3e58092a36b07948da5183a20602322a8c5512305450603e9140a37b01e488a51bb88b601f42a9848aa3731954244c45b00e612223b2c83d0ec946de00f812c83cf079c8dac0430159457e317915ea367123c33c51b18cae19c23dac84f0f6a0f7a875c62f21d54576118827b22b945f6329917ca35f191c280847aa35b183c35951ab86c6459a8d4c1e7008602a28d3c45b0caa12e424451a58472415a8d1c1db0159468631690e888e71164239519f88f6467608987690fb1466e33991998bfe1aca8cbc3ef05c545f68be86eea32b194c850519387ca0b8a8c8c657098a44d23b8c83d0ee1461622c804d2309463e1a3833f07e90d961188364a31b0d340bb51418caa116c25a9140a317182c3068028a3130de41fa518785a2049a1b5c45306d6451c8b385438a861f6a8c2c4fb08e1460e2a585a4a30315240dc51578ba21caa1c4c05f22ad0e1e1c3838907e9207641f881d0bf545fe3159174895719542559134a2fb1804339517b803e03fa326c62b0ce50d963268364812f19f43514095886e0fd2000c0950002025a136c38304d945e6228803308c945de33e86b2a133077484c515f88b2457a8bac6530ce545268a4869ea2e718ac8b450fb8ef21e123e5d0fb0f9545c6104817aa2df00cc2cc516d846219341b5825ea2bf01448af516b8c5a45a632b8672a2cf08c4327825ea2cb195c3b65163847209b28b0c4390baa1ca28afc4c108e54576169825ca2b70b4409651598fb6150c12e515788a6192c295847ca2ab10e48a9c5d52171454682c87d6a29f1bbc32c90b68a87202c3ce453f8a8614fc2d2514d85aa09728a5c6a12293183c36b459988a21894232455d8d5e18622adc55b0b321572836c07f20d9281e22c8a06a27b0dac89e51478c9614c423e475790161d5a1cac65f00e6122a1c9c39307d20e528a2c04102724472864c22f219144f6118913ca28710b43b9482f84620b4c12e81110f361da64178768a283151c245513f802200340d9513d8c8a019c12f448588b6121289dc4cd015d0d7e03c848886b70d7c1f1835aa0af01fc82b51398a8a121289bc4bd226b18bc338513387fe102461151318b2244be2198728837706ec75a81cf1e1906ee0e681d31d7506de0dd8019036d3bc689791311de20a2c7875131851e0a5c775512f9c6e38bc1468e2aa25b08dc025824c873b0ecc1ce83ad151944ae1df83bb14fd1b760a381728db71b7430086da8d4f007c06f901a8d4b1a9c2ff86a4a25313242f842558c7a09521bfc0b901ed0dee1bf837b07e9449e217838ca24b051c0da51238fca21143f751218c6a411a121c22f006e0af4121511f828e05e288ec0b901f5439e1ef90e71081282e0fe8a0b0b4909be11c866104dd446e214906aa0d3103c2168448845341a411447bb87be1f1c3dd47af906e1eba31cc4590c7211d2109c1fb0425446605c80f8a22f08040fd80f8a22b02e40925113867e05ca888c23b054200a287bc05f21ed0d961b2825e9fd310a42214fad8036186223dc45308f53e8e7d686ff0dfa3e8a7d6cfad0e063fa2887c45300d611f2886c31d07e9442e0f181b49f3b1bd43798f9ca2130f9c1f982c4a20f01440ba51058472)) (q (ReplayFast.packedGroup 6 0x4d9e18d839f066d4d9636a90d2a6c703ac82953618d3216bc38b535f8b5e42f29aec4d109c9449e1309126a6b71a4c38a5215884e48529acc6d5267520e63f48838a6af105c074820d02ca05ac04c911126594d4e0729352a6ab0a7c21b82e8a6a703640145351863a0d629a7c7490a114d3631a8472a6971e8442553498dc2200a9a3c753011d4d163de84e0a687134427053418cd61c2a99fc5b70efe084402480dd02ca00a299ec1e90be14cee18d9325880a4c9299cc4230b8e063c370822106e21ebc3c353378cba09a299ac5b704214cce03b82e8a65f105c997533184c2046c171532f8b6e4b62996c0e9041a0b2c162816b264d4cae1659329858a4c9e31b8252a64b0ce43d488470e254c8e20585b30d161c52990c16d06b14c7e20792f6a63b1b3c1ac531b81d2083298cc5cb0aea17c298bc4d10a111c1e3358706a62b01dc01453138daa32da988c7e90bb14c3e1a686daa61b173c80c52ed886a4bb2985c5630b0d4c2632f8484a60f103c97c5305818e1a2c165530382ba0812980d00b20914bfe1ae92fd87de0b1a97dc3eb058d4be6216872f089146b68a7865923594bde2148448a5eb10a417452f38b6e4572978c18706e14bbe18d87b4a5db047442752eb8e5e4ba6216905ea5cf047417452e58cae09a23bec7e70ef94b8e32f84888f7b1ef442552e18f3e1b5496fc8470e8e1c3296ec4db0b494b6e42487e709c94b660748212a5af0b1496ac2a30d3d4b4e31986d90c1e1a7a801c4270782400a968c04f04994b3e3a48504a59b18c412752cb8b6e4142964c5b7042525ee03e8486906f017424c864f01261f5423e44d38c5249421efc98312f6043c4ba43698c620d9e0228250856b12e441b42af80b204d4046420b839a0cb43c78000831b01240bd81fb0416169205bc22f08a61d4c3a8908f0f2e437486c916708f611f415a82af06d20d9c0c683df0e6e134c05b500f80ea403a963c64f04b94b16928813721f94b0e03b9216a36f01d48db81bca58300c409b90fd25294afe90b82e1035e04b295ec13700014aee2e68728a57301e48ee52b78ca2429a95ac03303a646fe8df8598a56741640198464a38f01dc8e352b1809245c40bd871f1ec14abe3a88797102d4ab630491aca55700bc24f91d0a55318f402982508a8318f42a052a7850e189c199808d254b1e3c1225279809e49e290ec62924394a8e2e9900ca5430034129529f8c6243a28b8c04922e14a7631e805324594a6e135902d22c54a663fc8532a52f013423752958c3a4942949c63d00a611d2948c4270ee54a3e05e90b0a51b1a14155528b8066024a944c14b0a4d4736016805923994a1e02783532499150602984728a77150429d85a4a50b139c2d2528383a60002940c4a7103d49fe314846321b21374156911ca4fb18bc25e881ea4f70144503481f809a207a8a6c649229949e631892778692094a939c32f24e549d63148462a4cb195493252738c4e0912938c6310ce5135626a8688a4df0c741c8526d8c920972935c09122060972934c4c70ced499e2638678a4cb12c41af44b58caa12d433b5263896219d2930c66304d5497e03b922ea4bb00b4098925980b2496292dc63122d149668d787d5011d495e399875d01a9435e0f090d6a4ab0114055525380da04e405c9186a4a300dc15b90d8865b00f41968244a49f019c1b1825ea49b18ec129524b863a10bc1c852498b221562923c5fd04a1491620982eca487065c0a9524184fa0b4c5e6523f80de077c056523d808a01c4917523b8c62094291cc03f0c52474419692378fa61d0c122523580de029a919c289093a48c631490d9209e4742917c6570c6248b68b1826b04a640b4128522b8c7a094a914c047097e02aa913c0450499489603880a6a34f01cc8d3522387320e4c1b18beaa44301b4053521f82da10542dc8210a43b00fc8ed8244a4371914141825ca4331cc421f872ca3e31e5c8c39167003e47c28c3c64f00d61e5c8c3825ca42f0b8432e9070a167051c8599124a38f0b843b5406980d2471a90ac3c50885484e26e869ea42317743ad880ea33b01948d782d72339483e18e8354a41b1984135520b8c0e1a7a904c68501760aaa903c42b089148163289176a40718ac87452018cd6266252ac66b14a947fe21983f4a3fb1de42f151fb87ca084a8fcc379037147de32d9066a3eb10e48f9c5d5201947c61b081b8a3d7061c23e51e194a22ff40c28b4ea38b0b4c12e51ab808e18bc238515d882208427b4c31f02a53d7603880aa907b20f47b4827d1eb945468a8847ca2b3175411351478b9e089a889c073090d20de0398836a14b135c06250779b72169239ec73d0f3940e63df843ca06f018c169864504b940ce2a19166a03718ac3384f9d8c6a11c27b0c0d70051213e2e7900c908b1cbc058483f8b6e083a41ec29304f23d823b5c65d04d5002e3b5800a8917198c24548378caa122a2aec6590ab920be031882e906307ec80d482b8c8e4562411c23920ed208681c9036903f11648f5481780b2471240ac05d22b90dae035836a9017114c8a3480980d646aa0a4c1492225201e3788f9c900b08bc852420583ee081210cc1f90431087e0fc821e8e9f16e43a74247845e091a122c22f0489081e0fb820688cf11442334803873640ca110c1f9044108760fc821c843707e410d425b8462) (ReplayFast.packedGroup 6 0x353a6c5c7191bcd35be14a80330f8e16646c98d8b026e4af404881bf1ade01740fd8dd5231a35ca6b7cd6f1b1707ec6998d4b069a05dc0df81dd0126016c69a4d6f83f607f409b92bd012206fc0e4805f1ade41bc0bb834d1b1535be6bb90571add3886019916f08c6137470fd3cb1c36387c38c8e20a79718cc8e591c11c394f2633e9104a787116422d84cea4d307fc0fd8174a317072495e514b8c0e1a8a2a3c1ff03fa151c0da513587e60f9c8a586db202709241624e198c6a12ec238c4f108e1380602f828b1c01383e13f8e0183a6024a6dfc1ff0402462a68cc62b24d1130631784c123611e463c88242800f001c6d248bb895e477242ec0b302660352003c3e707e60b2c42e88bb000e346c68c80471b2e165c2d1804709fa0aec26f8c4e9a8f366c2498da09a3334640228043277e1aec6a28d470ca2132c8084d479a6634e41f383f11a960d746a340079a6e001c3d2c6bb1b411e463c987572579001e3d282870c4649443c9875711762174015820103fa422400392c5239a017c02e8d5f1b7e372a003c0070ca2123c3c884950932380489b8dea9c03165c32885a321d613f46fb88f98bde14523c8c3e7050e188c92887930fa20aec01583f305961e448758de909be119a3c8ce01047e0f9c1f88df9093e37a4028835d1a8e35da003c2870c4649443c88761026e0aec01588f901aa001c962848f202523e601588f9097a13748544db58ca244da47cc4df0c5a188c3288671050e123c25892c500be37a23d2c7a5026e0aec04188bb07ce0fcc16588f91a3a26b432885a30b2e1a4c5de84fd0a1e44d247cd29f11751e9645d885d07ce0fcc1658db5253e194413582d105220e6409b82bb07ce0fc447c875523421e941ab831707622ed26e8c20103fa36fe170812c9b6b22ec32892711b6a09b46e29267234236ec3798dc2849f0fc42d0826d049e1b326a3c33318511e8e84787a29a530e0489f49078b864e6247cc1370056168c2ce85970b4223e404892bd00be016c0e990771afe45046dd48f9826e00ac2d1859d0b2e168447c82af011a355c02f926520ed23e60e681d3038e35c46dd8d7f00a245046db84951b7122ee35b8da690bb0f9c1f982cb1aca23e41f383f3059607fc1f682011c1e4efc48388bb05d20b9411c802910ba34a435b8d489a53137c9e4485da77e07ec4488d471b7e033442e813d27860a1c69448bba77e07fc10088f71176386416a8dd123cf08e48f348bb91ee08040fe812d03fe08049e382390052116445d53c988b21adc6f853bfa7924efc6a34e0f91f20f9c1f982cb0b4607fc1f68597040213f422c802904720b949e293c711ee4f247078d46a7930adc15d8dbea78f4f1c16b82d31ba54f1e2d1859d0b2e16846ac82d521254f1610081fd0259383e69d8d311a720b4c15c88f69acb07fc10093c691f335941f383f3059607fc10088f905720aec9e38d38921b08040fe812d20960b44097926a91f335941f383f3059623e42d181ff0b2e080470784fd121a4f146fe8d1d278f094411b860300514f161f383f305964f02487c41f0879241e0ff8201120e242c014490d87e607fc1f6820103fa0b8c47b88bb0052243445c93c5120d22ee0fe890f121622ec9e2c10f1aba137c69853c183fe080446888d30051383e1f383f3059623e40ff820108b2425c0148e0f11a2456c2628d1d9a3a09c41438d1e9a3b36cc13d8d1ca2b7456c144827d1b65456e6de82711b9d383e1f383f3059608040ff8459005223e48ad8e0f0c1a181414482710cea373a8adc20103fe425c6c74e0f840207fc22c88d1005137f609e904a9acb0f9c1f982cb11f207fc1008d471ba2359401482371b7e0adc6f7c27111a135961f383f3059623e46e88d47040207f422c845b1bde37f401c864f00d6383c6df82b70c5209c486c8d650f19383e30182509acb1e5c8e2825d22b6359247cc1ff040208e4014860311f2351c70782511b7d383e301865d056e4f0470793c3050e19d42658d28a7870adc46953c18512234a47cc5970b46116427e93c10572242c9e188f90c0643a29e1c60308b2137c35d90e91bd94f06301845927820aec48584df04a236da9e0c2511a7123e635d8d4491ef07fc10088f911ee00a29dfc2b91a714ef60c2821aa53b198c03f929c849f0d2c12753bb81a6081a9dcc6830b494ede11d823905c54ed62d69302a767069c0d68028a76316142ad53af8b524d729d6c4310ba606bc85c53ab8b5a4e523fec431033608923a4c5050e921ff29d4c5d3033a42e29d3c431035608929d2c5ad272a1fc42ee53a38b8216b49ca93a18fe2177a9cfc107043e4e763c18586a737167c2cd8558a733087c9cbc7830bb94e5620380cb040d4d862d792db26c14e4e0b6835a85d701e42af42e785d60fac1735371882a4dc285ec5a90e8a42f29c8c30717dd4e3e9a58714a6eb1bb49ba4c9b87620e9464d51e9a3d20b929c6c1a103e54e2e21b872aa71316dc80e538781d6083a9c2c31117754e0e216872f26f14e0618d9338a6ff1984134537d818e08329bdc5ab20914cf618c83f4888f16dc2088211085a1cbc2e6933d088d4de620683c7088d4dde03b8266a6eb068c1c853738b9a17c29b8c16d04194c760aa931ca6df10a43b9536d8b5e1c529b5c14b0d8f1b1c293506f870201ec83753698c6e093a822d045066d))) (q (q (ReplayFast.packedGroup 6 0x8c43b2879704ba096c08885f703121cca95fc5790aea121294acdbf21014986006812c906f37fc6c48dd3106e38228f1c5b308161c52804c27b1bb1386e804843c9bfb12842518dea9bf301fc9304dc78b661c526d5c3ed0b3a1caa6a3c2951b4134be6d0827d1b2123ae13d82951b9d239e1488dc68017002c0b148e38cb645da41bc1c90a5a20da127c0071a6e04cc09b8d5500da346a003c007049e11c447148e591ce2394249849d1bf1239e6f48ded092e37aa472d3c51bf511c631a8047097e11c2471d2bf252a093c1f983e711c608dc11c82c522b6234469788e5056e37f411c8d3b07da4edc69882d311a923960fd88890c1a08dc69c80d3019623ac42c850f21024f0447248e391ce0f9c1f9824f11c60114162802b257e4a546d58d371b2e0adc6b587930fa2478c6cf84c91776351c8ee8e1a9b5701146c748e7849e238c02292bf0512363a471d2bf049e07fc100802911c60a4c144827d1b56029c30188e69b574afc10081ff0052238c1498603049e001c1f983e7279613249e682c51b26112c6cf86fd1b554f2e13e82890526239c05653c1892636e2473cdbf1b1e36446c982530786458a471c60308b64a5400393c104a6238c42d93cb11ce4f3e6a38d96a7971844301850f0d3d238e12783ed025e029c18a88e2a78307ec446845b257e0fcc1f382c5278234bc83b849311ce4f2c69b53cd8c22180c28786a2a797034c06588ed0a1e216a9e2c4911c0d4afe6d09295849e467e2658678a3071ae46a44d65808a3592697cd2f1a7d41de2d1859d0b2e16846a082b720ed36ce6d982d31aad43d64c689b901a626b26efc3f307da467a697c2b71b6d238e3b988e29a570244881914c9a4b01748c1914c921b05044d7424f921a093c6d04d238522377a127c24f000e18ac87a86731a560fcc1f686570caa194c68f82e505aa499c6978d230b3a168469285550a56325287ac24f07da167487a91b38ca61cb287ad1b321ea0fcc12783ed05d2001c315926304d64f1c90b827b17a5485e69d8dd31b96370c6ac519f85ca4f128c6c02d006634fa87ac0070c56093c10083f307da07f4096916905c9433686680d4849f001c901824ea12f425c24c84951bd5425e6f4849f1bf141d6018802d1a71388631590d0849f001c7109121121a35146938ded005a093c83a8dbd09a618a43c98757212e4b148e6805d1ac637446e75097891e12548ee8dfaa0eb19f431b86a0849f19f413d82870522373c6de8ddf0472197431b8d65049e005430c4e21921a38846d0438980be43d41c4506f8e32385a710c651000e0f9c1f982c50c6e19ca6e2c48f1b8a12548688dfa9b8b123c8688dec921b001c1f981ff07ce08044868dc51a42425c16291209a43123c8ee8d210946128424d910a9a43348c2498d209b8b243424780071b8a128435c8df11c0b18d48374de38d7237c2696c3f307da08040fe812d20ea0d7a486c1ff040234b468d82951c42425c6f1802d026e24347028d6f00be02443a990590d72462e2328df09c371ae46d34e05921a346c69682951c0a0fcc1f6820103fa12bc70d90810cc60b9409681409c0b1ae47044ddb80b2016c6b090871aa535be35c8dfe921b34b410081ff1c42425c6ed910b1a36378c09b802d000e18dc14a8d6f11763814320865d1b9601744868091255e357a702c61b0cfa00b43598e050ea6416490984629c0b00b48e680911abe01741708dca9adf001c6968e211bb6381410081ff212e19946fc8d6f23b9381633e8637046e16741f68e051bf2116c32d861920ce1b943944e0591763812885cdeb117637a26edcd1b1a5a38846f18137005a08040ff9097052a190c02f80910ea243746f38529231637ac0ff81fd1bee1c646fa86f91016376c8858d82a317346c6968e211bc604dc14a802d00be462a6f1c20103fe425c6a18d3f0d72352401988bb1bc646346a04e219a3634b400383f307ce0b1435c8e211a8634e46a48031117635046f1918d233b448469f518d80be0a548c5c0910ea6411e82c84649c431ae468d82951a5a3884823805f2582363a710ce211176369a710ce211b7544d625d906f89e211b26f1c12f2096378a2a3c5471b05411e14a85a30b3a165c2d0907725821ae402e80591bfe372c8e38d5e9c430a5496086b900ba01647048dcd1ba2358270dd04b095e26dc6f1c135026e34c26e2c6b91a55370e05981330a0246726c6c065233d35ae14492949a5b001c1f981ff07ce08046968d6b1a4218d484b82c50d72411c6954d6f800e18dc11b867d03fe0fc42d082012786133c014865b0c321c6489a86cc9ad70a5400381ff04021c0c37e86f71ade425c6b591cb1a96378c6e192c10d72017402c8e1b1baa35a41c192169ad70a546a68dc525821ae402e80591c3a375c6e88d6a9adf37cc8e58df49a5b001c37e86f71a5a0a546b74d2d9a5a472c6974d6f800e1bdc38180331c4235bc3e4879721ba1ae48c5918d1b1a41bc02f8de70ad2024a95ed2bd0cba19646eb52bd9c3a19846e94d8d9b1a196c32f8e1ca31b017412e83010121462e0038e210d721bdc32086430c8a3634837cdff1c061c647024e218dee1ae43a990590c3638826b6cd6d0e3235aa6f3c05f08f936362b0859d0b4208048338d8d1bae156470e8d4d257e47346b54d8d891a363438c8d49231636226c6cd8d2316) (ReplayFast.packedGroup 6 0x34825422f82220d2c6b781131b4a07ec100805f01221d4c82c908f0d720d942328df1045e13ec40282ad01fd0d96026918a86973694015803300621ae4117c1fb040237c41178dc084db04ec825422f89f60b0c07f4111800e044403b822f0fb2044c003811100ee08bc6d2847b04da0d2c1b2802d23050d960038057049e044c04887510f2e486c16a800700ae044c12780910ea601dc03a800d1b4a20dc70c92b31be10d2e0038057049e35146e78e11005a34aa136c007001a09b2117c47b000e00346d2822f04db37146b2826d1bf508be0888da50cfa001c03a807708f6015c1278113069608bc6a08dcb1b0a00b404887510f2e486c89e82d127ae380a117c113049e001c02b847b022201dc03a8da50cfa0d2c0068365045e1c646a74365822600b404887530ea21e5c86e8d7d0c86369433e880b00d20d9490d82d127ae38349598e191be90d966eb87191bb10d2e6fd8d451b9e361c016864f06d6024470a8751279a4f5a117cd451a6a34ec6a6849b06d5044623d8111045e37ec6af81131a82369413691cd0ea61d7c01680b30c6e001c006824f069635ba136c48f09421d546f4422f9b4a044431b847b000e015c006824f022608bc24d864306ca01ec1c4802d012243dc3a9875120b21d7c86e85f904da1ae46b3426d80f6354c354826c8bf3001c03d8da50c6e003412780b30a0209b46c4834b8cfa094415685f884db190c02b8da50c6e202c034826d069638246f587378cfa13c434f434b801a369470c8df11bea1c646fb426d9b4a18dc006801d07e2168430d846309ba1d9439b8253069609b436693c91c3909b68e0826c8ecb369437f8e1e8e6f37846c58de48713190c24d81131b4a34c469a87690ea61d4482c90dd00d2350c70c918d08ca34fa1b2c6430936001c02b800d022636941f983ed05c60d948c6802d1a6234ec40b882b0f3a35243ed867d1c3211f49eb8d430a5635321b2c083000e0204321849b00ae093c08985a30b3a165c2d081fd01221d443cb90dd08fa14a439b8d59229a459c8498361036e35b404887510f2e0e241b28d6103c6356a39bc49b000e015c127811301221d4486e87970ea641641f683f305c600348d781130936369481b92170cfa1acc95e83891b9a386434f8dc909ba1cce30d8462845f001c02b800d049e044c6d28d451ac600b46b280910ea21e5c1178d8700f6373c2f9c64f102908be6d28d631a8a001c0068d651b8638441278057022600b4048875121ba202c8378e14822311ec0038057049e044c6d283f307da07f488490751b8a02443a98751211e43746f68453121a0b44171826105d201ec0888dbd1a8a358c6c3822f258a0adc05987370be62d140c5847c8223114c127800700ae044c83a80910ea21d9486e91090c8611f47038d571a7235fc05981110316063c46f87329c0f093c00380570c3a044c6d292c127a646726f6cdfb20ee20146dc4dc5a212001c0068d651bf612846f491211add359624d8499092a381c70c8dec9a6f355c8d78dc09a47140487b490d8106093c089890d2212093c041814105ea26b2473c4a726991f666e786b91ba51da68e68d3688f7001c1f6807907e601fc171824f0106044c23d93c712191d9e83287148eab13c4848447b87da001c03c83f300fe0b8c4718da482273694473917311d611ec6b9800700fe239c8b9847b0c6e35cc003800d04a20ab46918253069223ac03b807b00ae093c1f9859d07da168414a8dfb1af235146c38d63005e07043aa811304da0ba4708855f1c2a0b5c9ec4755816637ec31b85011c2219f434f84dd09e203546e2875f268d17e690980d488f70a541438dbc822719f447383f10b4223ac32e8d230eda0a541438dfb1ac6361c6de845300be04d431b8d73000e351400e800d005a02cc882825304a20d241a582ad1af21b340e0814323aa0b4408987670ed21d7c39b87d90eaa21742fc847b011e13746f6848f2121348e14a8d2291cf45fc32686570ca218ac6b28d1b11ce181c80486790b3a4864286869ea013359468d864d0cae4022473c27b11cd35ce0258d7284db0fcc1f691d5266609b29f1c4dd0d494f86315920322eb45d439653df8dda0e5a8b9cd651a3536fe0d181f09ae718dc16182509acb35cc6b291731b2135966b282791b2535ce6b28d93052636826b2cd6503d635cc6df826d22e6433a9eec4f9222d456e09c80069b7f35cc6b28d2f0cf2028c6df864c9ae7359404e80711a5e18ac901903b07da16743964d6587e60fb46b98d6500da01c4039806f05c636046a98d8504fa0b4c6c392031b1214046474d659ae607fc0fe8007008202b46df8d6522b635f40da81b3070a4f728add15b0eda35fc1448d869acb0b0c6b253dd8b3a168425c84cd0aa935ce6b993db801a010400353d98a6232429ebc6590d6549a626286789ae735cc09f8007013601c433c8d2e9ae705fc2ce85a1015e029c26484cb096601c42ab92691ae609f46bc8dfb27ae381a6b9c5a10b3a05fc2ab8dcd1b9635cc9ebc52d038a2aca9eac7cb23914f3616893cca7a7017c019809127a31d4c82c91d0a79b1e5c12e425b84f60b4c0e38363055e440c12d53cb87e60f9c0fd820101f203f402582c688f7125423d53c5827e010405553c183fe080411c807f005143f6314803f21fa436225ac631096917de13a80908313)) (q (ReplayFast.packedGroup 6 0xe32415c2e505d202e498a481788264bf41ab48158b66081a405c6d5066d1f662dc82128f1f033410347718c664f221bac0330c360dd49e8809286eb190c019861b0ad245448e8437386ea0f641b947498e9214d23b4c049041245ec8b8476580ba486a2a3c4b3278912de847921c88f713148dc436b807e18a48e8433380de051c0ed81b8841707fc100820a845f18cc8a441918c6a44d2000c0011a3608bc0c8806d22b506466d2833306d606440398471071106469ed81908713365c6cf84911b350dae11793db0666044c6d2819107e616741f685a103fa01cc04d807100de02641718557179a478425b422fa7b6369411781918322001a117c22f27b60ccc0898da50b3a16840398071013a01b4037855706d60fb41f982e303fa26bc4bb8999137a061425b422f82260ccc1c48007049e08bc0398da508f626da25bcd8105a6354a23dc47111c908be1c481131b4a3884003806d07da01c41f982e3278e08ba1c4d3db03223692136c62904d90cb6314803f06590cce199838900e612dc9ed929488cb03b434f4463830635f21c4c0011a364f6c231838924ce36941f983ed08e20644003807100da0b8c232806d1aa9119603893cf24823642231d2671b410e26264833284db00fc13643338002346a196c599066648da117c24f135d064609f93dc82b300fc31490d8800336940ac832d032200041c4822f212d0e26933800086d704bc9ee824e86a701e4825432d9b4a0004315832d0caa498a196cd9b02b200040ff81fb065a00b4017836b231a41d4699915f24f2350c69e817b06a61c046a5436b865a00c46c78d731b490cb602f81590002044c6d281fb04020cb41b5822f09f24f7409d80ff025e0ab416180910ea2437469b90fd1aba46bc6f8436b9b4a480c0004365803a3eb2196cda50002480c196805f0226093c04887510f2e3694000862b06d645a41b2436b80be093c048875121ba1e5c003807700ea0dac23e8389229a3604263852d1b990e26003807700ea11dc263883686d7191c3278dd2865b36940008e2100be044c12780910ea21e5c315832d23620d9623b9217278e4b1a196c05f049e02443a88797000e01dc6d3914d1b2109b6231904f21b108be25e934c82b30004117865702b108be1368191001a001c6d280010c56044c117800d000e01346e48dcb092a00ac6e98ddf0c8e356409a8d2284db06440068007009a00040898da504ae01741369097065a377c9e383650ea21e5c8a6825d0c9e37fa1b2c00d000e01240158091012604d41c481cf1ac10cb600680070c5608ba136cda504da0002117c67d045d09b600680070c5613e42638d190c0e1a8c07284f90a2d08be34f80f30d410646000865502b319346d241118c520cb2046c6550c56498a000c083022636941f981fb07da0444000848f230a368424d84a11bfa13e46f4822f001a00ac024804b1a4235d46db8df11a5a0ba430e8d5d00b204d416b8ad304da023469287530ea2372484787710cc6122c8308245210e14a41b081590322360a136c1bf0382151a117c45b022636940fd820127824f7407f8dc902760ab416186451aba36dc40a803113b22012105c237009600a2000cda1022236941058001006600c43b2822e8003082c0888da500020d941b5826d06ca369427c845b08ee044c9e08dd1009a01240258d5d1aea36dc02c8135221602440e78753254e423c2328df286d70444105800108b60dac9e0804d1bc50dae088820b00020d940898da50eca37241b5805d1aba04d423d80908ecb18d4940447ba78e11ea1b2cda509f2044c006805700fe01e488b812f11ce02446e492af1ab900061058111022636941f981fb07da08040008365001a015c03c82e309f2238c9ee80ff025e0ab4161809121fa36cc23d43658002082c0888da506ca09b61f983ed11c609b4171436580020444089836b278e0d9402c847b0bf304d4048447b8ea21e5c90d87d88003082c088800108f601fc09a836488f7116c9e0804b00fe374409781131b4a07ec27c80fd055a04d49188d56871304d46a840018222082c22d93c10096012403f81131b4a00046b886b909f235ec6e88d5100b243f415686a48003044c105845b27820444025807f1b4a00043a99059211e13e42cc87c70712044c6d288bb1b76382c232c8050c660ab404b438980fe0fcc1f6836b05d237e21b5c10306c90006331807f0122000402c81cf1bb637441b2c6b90b4616742cb85a104da424a117cd731b6d082e0888da5045e082c015803300620d9427d8d9686cb07ec10080ff058636dc31a8474841736941058365025e4f721b2c20b1b4a0d9427c811300be02443a9908f20b2369433e81fb040203fc15682c3100a11946db86350d3d0d960898da503f6080427c93dd027603fc6af82ad058601646dc80910f1e2012105cda50cfa0d9427c820a86cb012c024800d02260ab40728365211e20146c7436586ca07fc0fe87530fae02440498135037e366c321847d0a52412c0da8d510382354a1b2c20103fa017c02e80591b96357c17081228417012c024804d022607ec0fe80fd025e0d943a980910002017c02e805b037e37a46bb8db91b96361430d820b1a5237721b2c1131b4a423c8238d751b6e187412286a3066618cc6f9422f822208bc0978da50b4616742cb85a1026a1ae484993dd0697) (q (ReplayFast.packedGroup 6 0x4a6e03a81b283b30efc04381d88a6f174c11645098b8a41743fb85090b1a14da80fd01f18e949d6215900ca3c30efc0eb51c58ba606bc116506fa0de35da6e5c42b0ee50a5e14b8dcb1c5d46ce2ea89a48ca319448d95135932610f2226c5c708993c0e7818a9717f1449e13b8ef8a09701b403882e29f03067c8934e219c422fe41df8aa09a8f104c12491c4952f0ea41df8a9684cb099421b8d469bfb102c3c74dcb852a09ec7c04d47862a09942168dca9a5f102c813426584ca3702431ce7705123922132d2bd24ea0a7c13291e1067b04bc28c42659a5e4af419e9275082604bc6a3865d04ca446c88a82ed0d16218a6a3d2751a5e04bc95e83c1067a0a7c8b18deb003a01c4957913521d246346a38d1a9a5f49d419e81fd053e462c816929b1bd201ec8ac433da57a0f0419e9275053e0b8c81f8413025e1abc358904b003a4b14697824b21b619341634d2fa07e43a46978dfca58b04bc89a92c19ffe1462957c00d002e104c12582c7058a1a7407c513596b22fb45728c0d0846102c6dd91350f09412e14f8413024a412c88a8023058a092c8c650299ca609f473b433da57a49d414f82e3023e04840fe903f0826462c84990290e3e36dc19e864d21b623cc957929500514af68f69274a5670c741c652af853e104c4798ae5231a37fc6e84df3881637ca89cc40b0b6644e293ac30124e94a9e85c807520194a56209817101de0832940c0a724c6010c106527586262f52931c041014d45d68749174a48b0fbc16251b9a372394a920c6791d4148d689f9234a46f149c2d25233a4660a2c13f8ee8a46738b41398e2a852f0a5c140827f1c6d0a5e77e82971c5947ce79b8f390d6a3cd289ec25923e5374620582031ba240c489e523186820fd290ec413049205c41aa521b80de06e2897c40b225d486602082c4902f092c40b4727a66e4dfc3935217802206e2909c2e905c619748fcc07122c547ce1d48ef884df01c4137518d886e46328f0c4131bea03d41a482c4a39b10d481451c581de0b12830d37f20c2099c03d855aa373392413b8e76a363106c1d1843c9be7409c63a81551be546ae3988f16a33b0ffc38951998dda1cb2855c6b12155463635886af1bf93866334870c906f10cc1e1831d033620dc1c886611c31462e21b86b105ca19846d348238872175441151838b26155a8bfc06d00ea07ba8bdc1e3217145ce20f8dbaa2e341b42ad515b834212042ad51518b26167c27e5149847a380289ecd7b180d44e638a9031102944d680587790b66205438a80c70d164912897d00b0ef2104c2d98d19102a1c541f79304a22f0a8c1fa510b83324792884c06d015537d607a8df4a20b10e408191f2a12f109410f509383fe0c7c81450778b66102c83782049c1b048470650758e6245826c3d35f0f7a361a6c1c105084a360a70cc83703363864135506fa06231d2827d00d0172373a823c07b04d540de2ea9018a01316ec2d24fada01a02fc6e74fa38dae0d627d0c16902e200a2781c3bd074a2a5a710c3bb077a296a6c3c5af0d32361a70fc67d058d387626b8dce9c3301dc8ac4823904601dc8f94e158bfa4662708c18703a9383e1f783e506ad383608f80289c17059c0144e09a172282c0dc46cd86421b32629c69518a5381e7aa86b51e91380e2d785b3166d380618f80289bff1a7412582c69bfb104c814871f064218626fdd0310e2937de803821e9beb16e410a4df38d9e0d72373c6eb0dcd37c60b480289bdb0c3c1848bc49bd70b946f482e89bcb08446f28212971b107c20d8b8c9bd301dc8b14de5809203ea6f1c2130422012488e4de19dfa3c143788f029bbf008c0934ddd87ea0cf41624ddb86420fd26ecc6010bfa1bba6ebcbd5181a42fc5ac4dd387ea1c7c15186189b6f104c6db4dd1980e1e3c5724dcfa172403403a812688eb013423a4dcd803e06e26e5c30118fd37269eb91609b8b13e428c4dc1862a37026e1c6931e9d37061898bf89b7b01c41334863853e104c0008863058936ee08385c9043d36e612482c89b6f0b1c6d9c33d07e9369e2ea84390e59363e1a482c89b171ac430c46e78dce18626c4c3bb17c9361e067935c89ab0a8c26a4d858f8a10f26c1c5c7043d360620b80f5059535fe21883f49afb063c2e3821c9af71a4c9b64d778b664e526bac29f200135c681085b320624e526b7c6951e9d35b618c83589acf05b420a82149acb10541084d63850e4b126b0c8e726ad357e01d92a686eb124c1ba425b80ba096a6aec5c1273d356e02e8e0e9ab312647004d5785124b026a9c03f24651a9e00786a69aa310cc9ba4d4f8b8e4ef26a6c4152641352e20193029a9300fc9184d45829a47e26a1c0632389148622b8520853b08cc14e473584661cd2692c4071a49205620588148a8f01cc2a34d41807e49d269fc06b258d34f624f916e9a7700f42cc4d39882e4b6269bc27d206d34d622d91389a6710ac4274d319f461bc437c86f71f411d3e0fd874e845707f41154d2d898a46aa245c07f0915095602982549a5710ac9d44d298b52177a692c5b12775348e2d684030ada17743f893b49a4342448c282c49a33102c2d987792016081498e8c74937b1734897478f8b621e3a486c417267d239e074937091cb1cc408048df8b7e16b42ee444d889a0872005c0b3006a002a45dc5c7030a087241bc19b0862) (ReplayFast.packedGroup 6 0x389409b8e7888eb13ec23a4689a0e61552154c2a90d11396e7dc8e5b1cc639aaa46c407040951b611b946ca91710347f45489817e0fd26bfc1fd1afd521e7d08210a8a334644074fb9a8a23ee424a8fc8a8db08ec1634e638926398aa28c49b09423ec2a20d45128820c3ca365441a8822662a42c68b00010c7e292831ea90715ac57c5481a6be266aa3fc62d0c620d5aa3ec62f08e551ee54e856519f12eb62b18baca8f310548a4835906ae08dc7d0547787fe243aa3ac17f23fd51ce0668abaa8e3170c3a6821aa8df2d846928ac296cf2d9c34c8ba481cf039c0145243863a10cc1c6431f863e490a9cbc5c3272e086a4efc9d51afa277aa36c99b060651428ddcda7087246ec85c4dd38826374a705c0491c154bfe20992fea8d718d423644758c6a11d2a24d44907760e945a550658b864192711c1350266388aa34c0070b4936ce2b68db2a4ab01cc92a54678f0608728ffc5c3272e087282dc0cf01962b1a6d9c56315650d161a28db29f0f0c748ff4f739bb2416a7afc1ef069207ca725ca4d074a293a721cf731c8609dc1478e4a9c87390c1418f5e9ee73dcc73582751f0d51962a490b8a8c7158c67c54618c12149aa2fc19d0aee155a959c07500ee4acaa20c30916890bbea2082eea88b10540fd8e018e3e38041fa543f85ae0b4c78042efa88a50fc1778bb8a88b305c5e5830513ad5106a229440a8bb18242fe86d6a8b715b45205459a8b6516417e830f168d516e4ce89a305ee2662a2ccb6b05f22d323ecc0eb0fb1515e805935ea8ab170c20f94538bbe1e0c10f5451969a2d8418289a2a89f09f469f544d8ada2a72a25c425120d51265a683a917090bbe17782f313694e662e1841f27314abe7688e3503823aea7d1c3590d864abc7d154478fd2161aa20d44113820c0c4d7544586120bf41878bb2a88715b438545338b7e14ca6e6c0171b994d8634c840926c1510617882f7135950fe17c82ef138d50f600c800d02f550ee2e3818f044150e6165804f264d50961e280b09b8f102c3bc900b102a371c0639424a7bb16cc9ee902084573704216905f045550de89692d1041950d61fa837705c550ce35886ee9ba31b5466543659ba20d9430c41b580ea06d2091c123253550c6077816b04194b6600792d8a85f077c85c53db801e0034092521ba7b6486aa16c045014d048e00f8019024543be4d290ee86cb0d940118122a85717449c554298d920c9a115c3130455509e0fb81f9159d4fd62dc816b27e9506642090209beb105c6fa54178cf23d22a06c15d16811c4634a871086730fe419c53f581e2083a9f8c3ff0e2938762cd8e1ca777104490347118daa1c4238bc4050e2d47968058d7a98a71a4c629422b8456370281ac4032819375e162867d0c6e1a7a405c23f10153746010801b02450cd600f8019024d08ae9dd8dd7081e08ac5728b5927e22b942d9826517ca10b4a0c422ba776375c14f842d081e09940fe85d50e3e2b945f288f3066a2fb436a839f1ba240d48f6822b217203cc07091e5079d0cd61328be515ca10b49dd840f1bae0a7c0fe83f50632175480c941714b60e640ae8334a1a71ef49ae4dd7a1a6375c57250d397aa434c5f6842104ca2f945f6831b0baa2b942d9842d217205fc36a839f0f3e4c94420815d0f56296c1b88d2b0dc2304a869c5d515ca16cc1328be520324fd281ac405206a0b2c3d4868b108e434aa12c68b05914bbe21092ee9c2315a470853ed88164fb2a11d0250f8147163658525064d335666a91c5196133561d8839f19a9508618d8336a83f007c07c541d880a35eaa0dc7631b095066a0b83c527eb4fd452d541793e64eea813c32307210cd620185b3066a409aa0ac5b327e91cf6229873ca82706140ea5411820e353aa07c5b126b946662199198a38b0e94652477b8862471239ec06b0e7a34fa3a7c74f0ef5503680b87c128170ec421e476388161d8a946c2df25195026024837ea80f04048b08ffb27ad0db6171825706d94eee9dd8bc49baf09945f2879f1082401c6eb54058c6e4feaa01c26105c5500614f82ed058e4ffe02593fd8c62094a9fdc04504a54fe631686730c121b629fbc63105914fd69ee879e8ec71de48059027066231d214ec76305394fce32b8de8a7e32fb48128785260a30329f7c41b0879409620585b30ef2402c81243358ef61e043d4884d066a1c5411f868b058d4fb66fe90311af535f62118d7ca04b20548128714a7d74dfc99b872ca7d3064c193522b80a648aa9f3c2990f694f962148444a7bb212c3a58d4aa7b7004400c80a6a49b0b2c163804b2499449e8938f0ea7b3012c0248354a7a718d42674d8b8d5e362a90bd3c7242e03ea9e8c00d02e94f3617482e500ee44529e3c017001a03ea9e2c43508914cfe99f804506a909961329302a78318b436b86090ce54ef63528f4ea77735c4572539f8c6218b41ad539589f21a929bac15504294db630786070ddd20ee3d9883aa6af0c145fc534d847608e417253478ba21cb299fc355255e0942999c62b0ce6181c350532183560694014531da5fa4c5603d82e2a60b108c6dd530386260c345e252fd85d20b8c978c65d22c54b660068126a58f17546e7528d817e4a32962c6e125e14af629285a49be31e1c3a7c77503a91a9e20a81fb0b72487c3a786a71be23592957c3550c760d626bfc31d1afd))))) (q (q (q (ReplayFast.packedGroup 6 0x256e397937292171a4c34a890a92af14ac768494b8b96155a479c69f059123be2e88556914f10ac95146a389f21a8a18bc2b7062e134a437c42921e119de33b88a7092e21bc22c89331e39229e437845b08b23c62437c6770922127422d89331e5521ae2db85f090bb188ca604851857205623d1c2e1024d0c5e3d183168cef116c794848f0c16180c33b84591e6a124c78d481b856e3a423e7cfb90932128c24f8fb28d8317442d246ab8922125c72e4665893a3992312cf1b1e52125471a46218b86108c7354599815222aa27fc44f0152184430188b10b721a7c4ad8693098e3d0433588ee889f258c30886030f9a16e434f85a70662113c26589731ffa203c80586210c22180c34f84ff1e821bf4387444f8b72169c2478331278619944b9844f09fe38e2227c44f09ff1a4c4ad444f9ffa204c414880f201620342e0845b089e116478f8f2d1b461c3c35e80330c4a166432384ff0d5621443e4881b0d821eda3e6c0a91161188679b86bb1e690e2621a900c8663188419880a907121d84451462181520e2428686210ec2229a310c0a90712143430886030d3e1a4c31047618b6e5352310c6211e9d0e260fd88b08663116c22c83308153116c22c886b01520cc619891d907110cc6198862188ba117c2f384678bda1692198d4e108b63ccc24891d91e7d02a6435848f08b6116449980a91e323c7424d84971c623c6c1988587101e402c63a846703d61bfc7844467803a005405643318152116422d8f1910d624cc78e84971e36126c718848f003a0054056845903d63c2414988f2815321ac499848f003a252c24a849109263cd471b89511e1e02a4063813f102a46a43bc87811d7a203c426858718ea0cc443740a990d6252c2498933091e124479a84951c6e2544787801d002a3a0c01c895708ce46a486b80a91d7a3b4c0df81430c42203c2c389728c431d8c3e7895c88cf21ac499894b09263a0c308860308ce0ab415d86a11e81119e435894b092624cc24a8e37027a3a8474189570072124442e87610f9a257440788270b0e25a428086bd0c42119a4aed00b18ea189423349578c22180c26e84df0d3e3d024a8c01d002a49da4a5c86b1266123c22d801d002a3cac250849d1c663ca44a592771e15252e30186150dae21ac22d89331e561bfc7974933891e182c3018670924b0ec44874923a062349239dc233046a1cea476c425296923162d9934523c521ae43e897312a2144c4a8850d12b64fb4435487d90fa256c4a8850f10d635c44928315129521f6462887d101e1de4805881509be478a43ec9510b66161c2ef85bd0b8616fc2e0845b08be23244b3856d10f92316a70897312a245e4a2f89330a1e1cc44ae89510b6623144ab880f0b8252cc48594ad12460bec476545fa9c225cc4a885b308b6117c40a8779101e177c2de85c30b7e17044648967294a21f6a2f887c918b177c2de88c4926724cc435495d881616cca5c8d7b0d26162c9a24933819645e4a7089730e6224962d989251266177a492c80f122e52b41808924918b116c22f85870bbe4c2c2b685c312ba21e4a2f88c4a9c345e422c85e70bda365c4d254df82aa34baa6ec40b1af5536e2068448926717044b1486f90de099449954d98c16180c33954d78d9e055483b54d58b9a26928ecc5ef1b6247624a6c5c1129947662f285e9134945e622c8f268f97186c25087cb22f10df61be91d88d0319f434082e8a29717f48a554d382ba2b828dac071236947ae3cb90dd23d6097aa68ceef050e38d2297c4090d2a16ac38a452b8a563b3c2978f308a5714b42958edaa99f1be47e854cd8b9a146aa65c66b0cd22ffaa64c03f23a1531e4078ffc825704ac2f8502f881640bc8f1527783d602b23e5c7cb1f0549ae13d813700ba49aa199c3610a520cca478c05f005e0734049486d809e49da39ec8f1062621b2118c2310e79531630d84a122f140ce8198f62a517128494554c38a82143494949d98c9e09c46a189d902b1530615c90d8a97f005c26d4e8d85723a32a5ec5e90a7552ee0ba937902f552e63498766a96f104410654b5820a52c2a59c4090d2a1d9aa58c5c30b56514aa57c5c30ecd52b62079024a957041ca2a54a9874a4fbaa53c5cf085642e28d1c0330c4247421f8c06f0086468a1f6c3f107da0e323cdcd4310ba1d843cd510f80da02a22fbc0310bed3e0e02e827b01213d8e327910e9c9f3bac77c82751c5d09ce7b18e451caa09cc7274f639f060a2c13f8f629f073dac13a8f82a7a300649e854a58ada161aa51c183084647faa50c5b30bb2415463a549f886a17548fa90b903263832a4ec43d2176161aa4dc6550909526635c870aa8170fe4a0554978b7e158c2ee52a184d2099c2fe92a086eb017c1ba4d5980623562a1dc4232875380e2d58e02a92b103c90353b588064ed29a6c3f300021a2c1f382ca816f01ac05b51f180ea47c293fc03f24fd20ae9a6882a831301840c4538f87fe4e3a996c4172659488e0bf9222a16701d485947678b561d9a89ac3fd2269205e3168816a92715b4519549188121c4aa47c017001a03faa33cd25185d44d689a8206863f059c18f53a1820a512a818d03126bd22ee20f88baa00b346440a83ef2009438e20f90e293bf277c4ce5097820a425a73cc017001a03da735d4670bbd398e2e193a09c4b203c2ef4e239c46) (ReplayFast.packedGroup 6 0x180c30a8365117a113c4558ea4917b220c08288c891571ab42cc4891885240fa16ccf051ea60b64754487981d20b1243ac1830c4119b629784ff90961fa4a5240a78152029c44888b112e622ac22fc5c129650cfe1e0926e814f0cfc336844f085a13fc8ae85910e5a029c2b0845e814f22c44b9833f014e4d8ca76890b0c06185436b86110d4219b443a8f4b10f2400c49844ff814e10b439e9363116207ec336844f0c22182c013801d002a008c0bc9003231e458c15582e7117a13fc828433f814e4d8c20881fb089e18440138615004610ac39e94ff0baa369c8fa82ab218a22f41fa8385296e0cfc19340a78cda22c422788ff08561cf48d985d51b4e16e485c851d2302029a47fc917116225cc2d588ef29da177a477c80f201614ba467c4090d2a52ba43cc5ab004e00740d988ef0b0e203c80588792946233a43cc52f11fd0a161428f6b05223912142c285050e395243ac879217a21d2053c60b0c06007400a80a72351235e8dc8275051e3e3a469ce651ded20f641e8285224d216e1e393928cdb22c44b9842d1146234c20884430cda228c42d860b089e007401183c522c6049417348d3910e170c05494fa9147113c6d385d528bd216e30586030ce60054128866d004e007401191e721b6234c42d82f311ad215682485630e891c8605488548cef1b54a50466d8cda143c0528953121622c44b985ab0c060054128861529b24f0c2b085d90dae203c390900b114519b645889730cda19dc482894d296519b645889730ac219b4482894d0b5619d63a2852e8cdb180c30586750c221a84227895126c622343368f4292a722c44b985c10b7e53b4695896692a322c428a4721881a1c84748493f8ada1772499c411242922f600a8023027603ea458c44f216d227e4ae869e9107220c42f81071179220e087810910ad21f61438271051239323e6c42b03fa180c00a829f058e36dc1294761878a47b2390c3e90ee517ae081890688bb3df413e8f6688b73ecc9da44599cc222c4734426d857209b21c4c11d0711113e3e6844f0bd624cc22d860308ba185422c87610b7213f4a7580eb0e42533426386d71eb63d243788f588ec3242c7a745eb92661d8422d844f0e3a21f42f5873090fb26946d2890b03f621f4441889e9267116c4b1489f913e24fa458c4931ced227e18589048ec3116c30886030d42254c3b0893312e622c44a8845b089e1584308860b113e16f42e885d90af61acc407887d25ee402c48583f70e29258e30886030d41254e2c8889f8ec224cc4b988b112a6227c4a8845b089e1584308860b12c6143c35994ed0b0a4bdc2ec936f07ee203c80589310e2524ce4a8844f0bd218442e6893292a71d844a9495188b61d8439786030c2a1b5c30886a112e61c6422785610d5239ac34a89509cd73d342c3881310521af43788f4a92c7184430186a10b76242c4b1495181522242499c60b134a1acc1f392f690fb005422e8459004613f428780f68ec31d840fd887d29d6269427fc4ff0a29228e49890de90fb1c74974445b88b61d84308860b0d6610dc43e8d39258121f620b81fb0c22180c2dc85190d3e21f244fc6110c16540222dc6110c16254c22d86b3086e39ac28791b1113d21f614f860b0c06007400a887c913f1844301869f1146227c188888c91470a7c3058603003a0054207887d85960b1c09d922d05c5116e73589730c16180c338844f08b625cc398893310f9116e22d8459081e10b4221887d0cd23c747958951246521f643e88a2911b02a444651b1803a001c076844f0a2a131c3d2c7a5000139ae8ec844e92a702a442a83131119220e305860308b6116433893ce880f101c15d82068e7b1044221444f8cee113c39e888329d639aa441c33112e619dc2e8871d12a6158c79f473da362113c2878883066225cc2b195050ba21cf2a82d4eb0f99220e22784cb1b3e3cd435d8f371e7e13d438e89a4889f220c6cf83310a2a3cfc38e844f1349220e198860b0a2a180ca8291a888bf0cc44b9845b004e007422f950711055416198851912e6116c013801d08be541409e888323ea17442aa95078aae1bb40d955058a32540e0528514aa031acca7fc11d23e953f61ff8d7a8bb716b42ed4871815221c2a7dd4b3112124ce22c89331e4d53e62cc90bf112b02a444a48b18b5a22c2a7bc509101a1762a7ac7e7102553ce06393aea9e31fb42ec50bba17610f2a2fd01928bd46ce0fe91b2910f02a444354ef8bb24c06980880e913f02a444f48ef88b6117c2b088ef1b6553b62e085c31191176e2ed87f1276953ae0fd85b9134953a621985d5217245841c280b0a9cf1b547d754e58f065292a71c42d07e9220e2b68563110553861d886d507fe4124992884d07b23612a6ac027002a105c07494c182f20832a5dc40d21e152d63598da6a303009c00e83852301517e30586150dde4e1e21c93a8a54716e49c35233892a38da8f2cf6504f6391a8d8c60b0c0646a622d84590ce6133a8bcd1e5101d43c618e83c106b140c61ff91b09f730c741e08427071924ce22d8f331266124c7a44fb38fe2161a75ec66b288522ce43888b3030a221a498c6d512613a461ae81e906ad39ae05488a29ccb390413a8f069cbb4c5c82e87769c9f48cc727459d8b3a17c26d1c125223525a621694ba8ec307ec3b049639b4a26924aecfff0d41)) (q (ReplayFast.packedGroup 6 0x39ee2e790b89c9309c41448f8c91130c444444def8b5637561ff83b1205535a62d588ad11fb4154a4b48fba68e3a1415cc2bb057239ea47bc2b71aa522e62e190c0915b16ac8ce48aba03e10f2384c5690dc21c22218c431047208f40d793de90ff170c2d6843d0f861fa42ef4873a0164dea41ec5c30ada1b662d585dc8c1b21fc455892c85630ac43da42d7881252e207bc5c3212d008616b82d51d59006e21680f70c1a08ec00d8025047a00841e39003081a21cc47e83f503fa22e40d984628043183441e86050472004c11d801b0c2e08f445683f5000e008436c813905c623dc47d8dd505a635a2456c4410c0a08e430b82370db223ec7c98def1efd1836306860501ee19cc11c8237256103de34a80f6907b03dc41e88ad081a392430282390c2e08dc36c871f11a20ae47bf4e49847208dc47d93730572392413d8f66915b112441ec0f7047608f441e83f5046e08e468e88ac907b11044568237047220f430686050ce5479636a892c915b1a54468471f915a479207bc00101ee1c7a9d9cf7b04fa3d9207bc0f70d4318343028239046e19cc86d40f791a2104420683f71112236c2d980f70f02213436a871681ef16cc3098605046e081c35093468043004c00d802103f603dc0035393847608f4207946d290a0fd2456c28704e23942455c15d11591896455862491f71b5447d53738daa236a098c1311c814d4e0e58e34a68f0aec15b8ef2871b0f841c65321885e0a7c17481fb082e0fd419183250c22037407780289f5725748fa4f9fa6423e7c3798faaa6431bd437d8fe6a5d31a5434989ca92a30ba44a882e2a5cf469444852b384ca283272cc6ab1cb14ac641e88d0a557005c00680f88e9f1d3c6975015831e0e7c37084232029386e70d821c86b30c741e18358a50716c40669134a4ff3c5478686f71e1d213e21a884e9cbb39743c7522f88f2142a8fec1850aca47fa8f3c435023a0892885c435221547662b285dca367463c1e751b1822a00528c6c4110b6e4b248c68210a3531ba43728618a31b529c7b08d328c230a7c3085181853e41ac308c2e305da184416251498b9a1cbc2168728a24f401c2f05111a9ea1382885c5cf109e005485c50f9899239026f8cdf10439431680390be9bcf16dc9b947d58c9e379c3ea8f82a167028c04e8028a01f09ec8a64fb3807247423d1c0770f453e8615d80d49ec302e402480149eab127c9414efda01a3a461f082129cd74164a6445f980b217e2732c079090d398e69b9103055d395633e865b0c313936a5883d50ecd3916420884b200e1d2c10f800b9a5e002c40a4a0b8872282a073c195033e039a706c13b2239382e7c386ee9c0319fc05e84da9bbf13a487c4015802a403a6e9c015293d369600a94869b470054a3c4d8f802a374a6c6c0152291362e00a8e009ac30054a224d5d802a382a4d2c0151f4125ce00a932092cf00548854963802a362a353c0150d4d257600a8e0c92a700548c646e7802a1b9a415c0151055254600a93c88ee300543b8490d802a24324a6c015276524c600a92b0922f00549a9490b802a3582482c0152165157600a855c91ff00548884619802a1862014c01500512326840860709b522f609e91089167013c91748b1a7aa4aaa455c8ab1c66124471848ab893e126478c48a3808e11ba25bc14703b6010c25b489b809249fa44ac6950d263092446c07103cd221e32b91f88bef01742fb402d85aa00b4935488387fa16b4731820690e30054217829f063a40b48498201269a4f6401492b32805219e216934681cf005406d80e690bf00540718f6090af3b3471781c11d691ff63fe8a4f0762292a3fec3b7077a2f623e6d4d317c11c86a3d8cfa8c23005431b93c88417005410580068007363400190f68c17182c71b827b1df9182e14a827d1c59180e20f91fe8a6314c479445998f8a113e1fe94a8870f04743fe4365a3fa203a198c3f9075e10f2054c43525cd029e2e98388803b1734392401586620054398844f0c16180c339801d1ea9009e219872a80470a547a4401d8d723d2200ac01d002a008a00ec8b10b5625ca00ac42d014e0074308860b0c06005401387730ce6094c86d888d01d24d8c4794023885a22c44b980230152170c1b28886815310b401183650152221a1b2c0a7003a184430180e926c61cf4a6a94b70d3e363a054c8b112e6177c4069007085a008c22788710ada528c1c3810306ca174439686ed0152226a1c3c0a7089e446ca7c4365a8e202a445940238856029c00e840f088622c44b9844f29fe369c2ea88a3217246041b2801d0c22180c9b1869f00450d962278599112a21c4356856d1e71008e21580a7003a103c221860301d252dc43682c8803b0d9400e842b0c22180c011869f070e1c842c88dce8e4346cc00e4387814e103c1c3436586ca029c7ff8720803b0d9405388b112e6113c00e802310ae219c092911b10be220c21294b0870f1f348f6436586ca029c45892c086cb0d948fa844f06ca07f46d38387003a377a1c3c0a7081e113c305801d053e22441c3916286cb029c227801d0046368c458836512e6225443888870b3215b42128d5c867f109c19f46158782427222dc56d08b50d961b28027814e113c305802708520a7c3b08dea804f009c00e80150046479a1b2c8a3089e029c4488895089e029c44886110c16) (ReplayFast.packedGroup 6 0x1ec13391631e620b44320865d0936000c2808f5288f70a546d78e631e0a11ec94e8f3088f711ec24781350c7a1aec92c8f4d0e6e3d4a23dd0910d7613c47a6425f84be0622199c5411de9097e761927d097a3a2423d8f05066634b48488e3f1dea130412f8f3c866712f431784f1066511ee25e862f011a3bd43aa83339e9a434435b8f52859f18bc93e84bd21a23a2492e8f52857349dc78a425f826e073c02f8d5f04bb45ac7ab4243a4ce3cf20acc47b02b1064648080b682b324047a380b78d723d4a046c0b71e62023471f807312023d4c84486b91e8d023605b8f310062090c79281911e8e195412e849f1e7a421c9328edb1d52023409a81591d1109760c88f4704863c94314803100ba02dc79888591d1202349328ea88323090c79280b71e621aec0c886b91e9a0b444718f528487017405b8f3104e2090c7a3825d229a34dc7a98ea9094e4ae212ec0310f321e5c84789d91ad621742478e89230a3d32121c0b7031312ac798408d85a602dc7988271031221747a68191011a3d1a0c8c05d04e212843b2879713b1023605b808d1e610626169805d1b5e1e343c987970eae453412e85f91ea61904247849f1e7a3824242853b297a13dc28a4159807e0b4c13884d3016606243c640b7816e090c0ac8e3f092a12647928f3d1b6a3d4c35b81911e990566121848f016e193c035827104be3c9401f862909223cf4199913b1e2a0ae43cc908f24a221740ac92731d123d341568f5709f2452c80842b984ba350c92782d11d523b6c03691d721ad097e121848f016e011ca3e4243816e193c0358271047e17cc71f83330996097c792847124fa3d341648e890572090c4e4878d0f2e0c0412e425f816e17cc71f84cb066611dc1388e4504be0b3c78a45f3816e193c03580310be63a2442c813724d6188c2fb82d11e9a48147a945f3806202dc138927d1e4a18a42f9878d0f92217486c8d411e9a0ab49f145f38c9e01ac3cb825d1a860b44754813b017204a48c3807522a902de0358f470c3a36b42f98e3f10b202da2f9cf471b5a17cc6b587930d761f443cd4dad9e8e193c138848f0936124c71f8f25066617cc02380ab1ad601b43c68ea90f2e350a2f9cf471d1202dc24784931e4a12de2799296816f3a2430e864f00d609c46d684b71c7e00c44ec87970be61d9475482d1027602e409380751db647ac05b809293b300c430e87510f1a024418690d8896f09c425b87c90d761e6e7a6847106d63c9225bc79724a634dc75443338c9e09c409f813d1d123aa415b80371a861e6c4ec879909ba3c948478d2d100a3d1a12fc25f24723b0a12fc64f00d612dc3cc87d704be0ccc7b14e459e6209c4722913b1e7a3a462ad852b17f9391676d82711e2a20243cc905906d517de2fb8919a2062462708c7031e29382605e84eb216120d62d586d5106a41224b7c227044a164474849258066127c8df48dd893e4ad246cc011001a06e2455c5ef098e160a1fbc1ff122e4d32086d4ff0219062e2e085bf181504367048b55085e4edc14f82e304c2358c492934d07ea103c1fb932112de107c4558bdf11b2237456a85c90b6604343988be521861d342f08ffd28aa2f8c030880f23fa062c3bc800a821b16cc2e488dd11b2107c708884110962134803874b0f8a087c10e8205087a04340a181c31c8938466bd851117b922ae20f86d5076237bc48788ab0f822b948058d7b0a222b72704c42f276e0a7c17182611ac624949a683f5081e2fd2492c42f276e0a7c17182611ac6245c0ff83f5081e0fdc07280d901da031c990896f124a38244b991589c132ae47008b50924b24943498c02924b382489c8add15aa35ec42687c5124938265f88ad91c031a4c89c4da596a22d4c2d7869321a61c526b1c42f07c60c8c19289172301282e84f918092df104c438496b876208ea4a3c3fd0f7e1f0480387790bc20714102493991ce4cb2496c5d5141524760fe91cc8d571264355491980ba403a489c40f27c918562138614911b133444644ed89da380226ac69b09a9240625991de816f09c405b48dba54e382246ac42f286923466e692169197095c9114711882a3692200c4010e2122de1d592c490f30eac7084859806e358a40bc5d523751816315881688cb17448d4872888631cc4861423da2a646c48fa423ba176177211bd0c51019004e3028237002500860108eb105a63e4211bc40f28da1a2c000823b047a538a009c013046e0bfc18888d4846f004c48e82fb11c1004e009894708621812009c605046e08ec42c861308ca104c009485986220c5442c4613882e21e2302c01b12020c4446844658c26181411d8237058a1194a364889806e433486c4861a87e3a9416a8e988c2f09c41448f8e8b3b170c3a680f6886310a49c943558b9a1caa166c52725b900960ef81eb0ab1004e4968013111225bc8f283b10b5a0ff43cf8def1156212c465841b0fd224e4a4b843112d5004e16688890b3a0b343028013004a185c11e823702ea1b5c1ae841306a91c1e1fe88aa8c1b1d1c38342cd91120b341aac30b12250b361aa85b307fa08ec11b860d115644d481786d5018e1a2c16684131259183620f860d062222da306c41d08364c348fa8919023a0c54430435587320eec1d8830b11a2236c20983548b3b4794306907686af165c2ce4355847a08dc1ab94d706a9))) (q (q (ReplayFast.packedGroup 6 0xfe0188f47007e3c1402c8f310c86016c02e87d70d723d4c8e38f5b1d5217bc032847d0a5215ea02ec0031e4a016c01f8f0500e2079c76180311e8e186c82c908f1a763d5c02e8f15089639ac77a405d80e200c47a38daf21923bd4022863b08f5016e79e805b00ba00c47a380591d2248fc708405d80623d1c02e82891de9017602c803f1e0a01c40188f47008a0a4c15c8f151e7a48fc295855b1a09016e0188f4700063c9402080451d1223dc77a4059895600fe0468ef500063c940188f4700763d3431b86b91ea619f401f8ea900b23a2416186a280b3186c69b879920b23eca01fc08d1dea011445e403b898200c6018919f1c7d00c60018f250062127c121403180623c140018f25048600fc01d8ec300b24a7c77a405980ba18a413a88b0807700fc121803b1e2a00c478292791dea468402c92031e99016613a80031e4a18a402e80331eae34f44928d490fa606fc0e482bd0e863b6c7448245028e01248ed403f80623c1413d8f53048600ec78a80311e0a017401f8ef524f23b0c48c91c8807700c4782805d00063c94019827f007e3bd402c803b0f321e7482c8757012606fc0e681c71d863b6c0a3879522de3d5a02cc03f1dea000c792848f092a3cc432a90a6807700c4782827f00ba000c792803300761f243e990dd0eb2356c04980911e7a06fc0e3812f00b23b6c8a08f311ec614a48f8403b80763cc402d8edb00fa422202dc03b1e6200c478280031e4a00cc932825b1d5100ee01f8ef500623c1413f805d00063c940198daf101234fc8b38edb05a20d8402d87dd0eb2356c01d809301223cf476181bf025e013c0a3817906820d3c0348059807e3bd40188f0504fe017402c84c7256d01a603a82230245016e0188f0504fe459c1b08d3f05a2202476d8f630a52016c7a6920505b2369c8db405b8006468c79240599e0a3d4c16c926c807f00c427d403b892a23c2018c03f1dea00ec8cf8e3f00063c940188ec3026a0a1c75492651e621254196825c807f00ec8cf8e3f1b5e04dc09a8e891d52012c92f403b8076467c71f80031e4a00c4761803d007e3aa402c805b0fa61d64157808f050e125424f8ef51e6212d479e405ba33e01a471f403f8076467c71f80031e4a00c4761803d24ca3cc424a805f011e1d4c82c8d3b04b900ee8cf8e3f00623b0c0e681c11e2a459476d40318062195c0018f25007e38fc01d84c709623cf4798852b00be459478a829111ba42847ab403b848600fc71f80031e4a00c4294848b1e62125432b901b1e9a08e46d7852b22ca01ec78a88b300760a440e98ef51d521e44199403f806214a444684cb056a3cf41f8852a806300c493c8ef5007e38fc26591b4807f000c792803f22ca3b6c02d80690fa61d649338f3d093e0724143809280d3000c792926722d63cf469e8f56806300c433c403b9e2a0a44269865720363d340018f25092a00cc2fc87530ea2423c86e8851235e3bd495b8f52806300c42588f30806300c471f805f091e3c540018f251b5e0a4401d8077238e22cc7a98ef50c8e18a423e88590fae3a2482c908f0276226a01dcea9006238fc2478f15098e3cf402f80031e4a04d41488f5511ba1d4c7ab9059250e0dac77a40318062132c1f8403180e2428c32b91f9085e492c1c884cb008608e4038865723f20c8c01490a31b5e48f477a888d1e7a000c7928f5d022e358c26984770922156c5fe8cb904823122001c0311c7e00ec7a3800323223c12001c069000600ec7a3915f1e7a00c471f84c507e214ac2ad8edb011a3bd493c8f1504f2232a01dc031007638fa034c03102b238fa018c0b71e8e00c477a84bd0a8100c605b8f4703120a1c00180b71e8e457c79e849900be00c40468f0505163b6c0e480930ea61d4484790dd00d2191c7a9828d059e3aa2146c2e1240a21747a6428b811a3c1400180b71e8e457c79e91651e2a0a2c7ab84bd24f50a2e31380311ab20cbc14592a4816f11d4744828d091e129c798805f1aae02da23ac47504cd129e253828c86673d84744428d800649ec7ab86ff06663c542f98e3f011a3c14146849b09a50a361468bfa8be7000c8da84fb811a3c12146c003051a3c5427d8ef5051e09dc71f91b51e0913ee31e886c851b0a3419944aba0da3c1215cc2930571088e09382232911097e79e8e1108961bf47ab400384be3d1c00180b79dea1ae47a982670c7a1cda04bc4a706bd000e0018ea904be025c2608f4d1c7e02347828f47016e3cc424d805f1aae1ae47448f53017204ec3d140b7811a3c147a380b70cc60b848bb40979e8e00ee2388266800712ac00184bf1c7d000e255848f00063bd412f8f4705123b0c01d80590bf2355c2f987531d123d34847863509f620141568097016d17ce12f84c18d763d1a255c0031dea097c7a384ab1c7e016435d8f4d230a3a246ab84c10d72126c0068f5323ba3cc2255c047098212ac74444d3a0da3cc2260c2890c3a04cc05982b711121aec26e8f9d1e9912ae8c282668007097c7a38ec3000600d47448d7304cf1aec7a640038c7a014c12f8f471b5e000c71f826700e211ee916865d016d099e0018e3f0c7a097c7a38f051a6e1e643af84bf08e2424440f8f4d09ba3a2409980b31f41000e31e805304be3d1c7618135052a11ec0e681c11e2a3b6c0018f051a6e1e743ab8f83091e11ca001c38120ae) (ReplayFast.packedGroup 6 0x114422b845308aa16fc9088d9d1b2a12a46cc466384ce16ac2d7895e833f06540cf828a8c9319544b744a9895211ba31ec4ef04ce16e431e80eb25464fd40b2858312e21924466458384260f8432a82251dfa06642c182428cab046408a80288c7b18f4277464783f2191a31ec8690caa16e44668fff27ea245418489490c7a414232ac6490b1d05f622b845302f919260fc85bf0c8f115422b85ab2421190621a81e7044918f606f824322a918be08c93a68c47115c22a81f9242117de1ff85f689df163c2df852908ae11542d584ef242118762d585f991fa41222fbc45708aa08ec1ed92108be715f4466458f84ce25c22c1c59b07e113be133845108a636746cc84ef1b2915f6215808f22b913e60aa92a289df12a42be44c584b20dca133c2670b05111e22b84530bf1099e8a486df088e22bc2d9842d03ee13149c1892f04ce253c277896d08ae114c36d85670daa13e446685c70bf113e6277896d04ce253c2b385cd08a618f49868fcf127645ec1cf8f9a898b111c457872f0b9a099c27785810be216d42628958888f13bc133872f088e16046f344ef89de13e42c788cd09de15d444084f908a6452439790c30a92151449d81831d9d163ea538549229113e627c894509f2163c45f84ef22aa15242f791608b1f13e427785610aea21dc133893d0b96172422984550c3a1f7c803905d2182140c49a86a9233113be277858389f22522277c5cb09de1cbc43544ef88a2099c27784dd0b061cbc79f8f27215211bc7a48047094639022c1c4ef04ce131445044ef8e5e172c2288f270be213bc4ac44af88ae114c25744f98b1e160c27c83150616219499789088b1f160c27c858f062a21922c7c58309f2163c46192ed05fe24822c7c58309f222942d985f28b07163c28886230ade160c18a88528b07163c28886230ace160c21c93a912d9160e43488cd0b0625822c7c62f0b1e17da317c6230cd2173413384390c5e18f68fa92b9102d18be22884531e523c64795865121d517de45788cd0b6617dc4b04629a43e22022c7cfff0b1d188e133894e825716d4095461d88a2114c25245f783f2115c22a85f70b924e3a0bec18f1afa05f429a4619a572156a2c1c41f0b050af620b877f01ba084407782bc8b07041c2c145f988ea4a6227cc45108aa13e2252c669094913162288455098917ce2f9869312aa17de0fc845708a611542e4875b0fde1adc28145f383f2115c22a938f0b92255422884551189099e28982668b1f0c2c48a44f987fe16bc27c45078b6e105c3bf84e1865a08421ebc3d7116d099e133831510d1134e170839689770c741e18d5084cf099c2898868895f11d43fc853484cf1434269845108aa099c2578955118e1a4c15788c5115112be286895908a2115425785b1019a138c3f3884908164d6a257d0b70d521cbc26984e1110a379c2288453097612bc7db44e188a2114c22a8d33020616bc349850722461382133c5cd08a2114c22a8943128a22fc2d78693087213843f187eb0fce41743c088491bfa22742db92a723ea040c28386ad123e047c82482671251160e22984550b9241f410f455d877a51da27dc41f07fe087c80383bd2071134e286851309a513e66bd8693268913d6376855a89a707e422b845308aa25644b088690b5e172408392cf0b1d131634988c48983103488644b5857e0d12255c56d1535129e2538fc3092a3f6a253c4a109363eda245c107043611ee3c1930a88eb115422b875a88cb0e941d5839f14fd0fde1ff902287e30a2c8fd80c486eb4acc65d436b809e4ff21aac41704250d0665b8aa302ba2cba09cc13924c50cce319867f0125004e00983f6865f004c232423d802608f2196c0131ec10b6600990b281cf004c07342cf80263952161c01323510af6009910a8573004c99042b580263eaa157c01323190a3600988708517004c42f40158026005213fc0131ba5099e009871084bf004c877425d8026357212dc0131349091600989728487004c4b342398026258a111c0130d4d079e009895c8323004c3734189802625320acc013122d04c6009890c8247004c48240b780261572049c0130c3100a6009802880cf019c8b6402d8c9200b2047c5912171004e3508012803716ac2b585c129dd004e04788e100360ab4009408f8616004a046c68b227101a620a87d880cb1fa47fe405f8d2640ba02ec8d723723d9c1418f7c80b316ac7fe404b88263e1a01fc43706a900ee75581311d1500ce8d28688806309246c6400380623d1c0018f250066128471f849303223cc2019c04b1e0a00c47a386b91ea6197401d8f4d0cfa00cc17086b2806700c47a380031e4a00fc71f803300b23aa42fc875320b25312025c08d1dea00fc71f80311e8e1aec7a6805d026e04d47448ea900960b0c27c8e0c80bb00c47a3803f1c7e000c79280330f9500fe01f80311e8e0174782808d1dea132412f405d807e00c47a38daf0d721aec7a98f4d1eb619f42648f3d0dfa3d5c31987710d8a016e34f84f51bbd0166018866b1e8d00fe01f8e3f00b200c47a380031e4a00cc82c873309ba016c79e86fd1eae08bc133405b807e38fc02c80311e8e000c792803320b21ccc26e88f91eb501663eb875300063c9401f8e3f006600c47a382950d7217e47a98ea925723cc41ba805f0c863cf423e928b0a5206fc2c185ef1eb5)) (q (ReplayFast.packedGroup 6 0x1e6c812880f00b2177c2e18baa8f3716ac56690650e211e669808ffc8f2b1de48024791a1f64eaa3afce4f052e18c48ba47558c12183ca5a474382d603bca5b46a38fea1a8a15ec5b70579002e0c89160800b00140054741800a1d02364c005103917ee00285fa8d4700143dc448d8eaa1a8c67c83dd0ebe1d0c246850d0e5e285c6b890b722921ac4364831317851b26214840f12260a7c364837b0cf21e42364cdd90dde19c436483f50f23000435d8e168f0719a4a0b47658852103c14f918923d91bf68039418891b1d7c1ee87830e5e285c37e876509191e0e2da85cf0e5e17c428685808ee317240838e5c8ebf1d0c1ee872f142e41a407e8e8b0196316a3a1c743142d1a8e1ee86a30ebd1d96082810719211d7e50b831317ed1d6e2f78f1a8eb316cc6a5475795120eb452c43dd87ba1d5618a8a1687bb0f7467c4751a12640b40dc44af8b8215b425743dd942e0f743a4c3131825138636d8f3a87bb0f74270873e8e6f170455744e18e6e10448fa91550a32414c2dc84e08e6f285c39b840f0e863454812880f00b11d0e1898ae28e6f285c39b85c12966316a39bc73716751cfe64a8301142d1cde6b88c568e67376c70546f3880a52e21eeca17062a0f7467c46cd8b822eaa362c883026651521eecd17142e0f7437985c30e661b348f68fff0d8a2aa43498e4d020e2aba362c7330b5607ec43a86c506262faa366c5c30d9a16ac39981fb0b8610a439e887529661b1461b47338b861ccc20785ab0bbe203c805902520922c44516900310ea2c7a399c5c30d9a16ac2e194b315e2177c406880f200e1de48608d4b186e400c6154711a0922c42379c711142d1b9e812880e87bb285c2d587110b861b9c1ee87330de6177c7ff880d1916401ca5c90c1080a31cc8018c668e6723b450b43dd8dce170c2d588ed1602102c2ef880d101e401c3bc900b218208146a58c7518e605541ee8c668e230c4c5ab46fd86022dd237acb1f1a96328a362c5c30b56177c407900b101a401ca59841107821b1414f88d50206393410f868b0d260f546c087130daa3302379c5c311da52cc60f46e791da29e236cd4e501ed1b36a598a6a8d8b30ac353c5ab260220f2351d2f3259616dc0fd85cd216e452470486a1a6d61692344c435109e42e40c981e68cfb1724356810f217e41ec98b46638afe3cfa323c40f1f0e0f040c8824b1c1d18f680584008c530ef411d45f59ffa17ce80b880e8b33103418e83c128a1163e1ff81031bee12d2229c7792016114a271c425021e52c225ac7bf101a210421e86d90e0222b2246c1291d55114e002840b0b6634bc1038d7b028600d492b435b992a0bdc60740058b1e0014323858f000a114c21c835a88a3197c228445388a6233222bc599103111562e094b8800b163c00285ad08ae11540fb92110b82258223ac6ed067d114e2c785c3000a16b40fb84751c490d6e9d4835a88a3419c246807922b10f6e1fe93ee84cf0ff40c785c71c3508f629186cc800b099c002897081e310ac2e985f3114d00162d580051152001411e8ffd0d521ab4406880f11264174805843707b6040c078417d87f252a2078c0050a5e41ac44740df81be03c4014400582fa00141adc56d110108f67fe87ed08a5058636a83f6801310e411e40058b5605f422884550c5218f49b880c709c605f431e816d082a198c1ac893b26e218a426e81bf0b5607ec002929310b60d6c4a4839907fe4fbc3e1806512c10016194817d08a2002400285f51d6e3c8c0b0873f0f261bcc3808f2726be000c7848915048e1c6c25a8eec8cc705f431e9371018e18a43678663115a450c4a446638b56114422a84e390921f9c271463d8db616ac22b8455125e191c82486d5270e212c6d488cd0b861e82314c647270e18a42e188cc8c534e1c0df85ab08ae11544ac8629125e233431e90488c8f158c4b645838b7e52ca075d2a301d616e49fa81650b050e6e1cd83f68c7b07e49a5462382da0c7c9b8828b034202640f745f7a0a60cb48ae4447882e4c6a1eec6cf297505f61ee817d088d17ce19690b8888f111c4b645358b8242f2257c3ab083608ea223c58f088e163c25788cc8a6716ac29944af8b5612bc299d04909df511c42544afa70e10e42e885ab08a211549538881125e088c4ac94a50d264442229c45308aa170428144a98a4a069c0b48f6887bb17cc13388b507ba22142e18622888f170c32343dd84ce22d42c3880d20ba47d408188a907b7114c22a85c10a0905f6133845708a613bc25488b50b7e05f444285d522aa40640bf88990a6a12bc3ff83db07ba1ecc37083710752222a0bec4a902fa227421681f90c7a099c45a85bf09de115c22a84af02fe063c44c83c5088e1edc36f884124de412444b44af895218f413388b50b7e12ba0bec4a904ce22d42df867d02fa226431e8433083e115c22991ff0bba17dc0bf880d07321fdc29986df0cc519f6254888504ce12a445a85bf08ae114c22a915523ea22a40bf81030e91198e93783b1112d18f625485f384ce16ac45a44a989de18f425485f30b1e16fc331845108aa19f44a185d9217a203c48187e5082e4df4271467d8b7e115c22986d90bee203440787f7201614cc37a88ac8be7163c25494b70cc616fc063845108ae114c22a895909c61f8c3fb87b70a6a07e40bf85f28953099c4b8816b0cc6) (q (ReplayFast.packedGroup 6 0xa7c2948095213e135446a837d0472024c24793db129249340a49115209612043058de114ae40cc3e68eb886a7226c2e8819d01ee10a414f840f23da21943ec82010b4207fc12793cd01e61c64014904b1a3604d46aa835300ea157a3ecc40f085247b4432829f116236dc1a28ddb0d3a1f6416248b1879e47b2432c29f03fa21440798ddd079d214e17083928ecb103c605462d8002093c299c68b279513568f6829f081e0dec3b288d506fa4ec495c889086ef41245bf40f7833a0ddc6958129122a15dc20785d70ba210b428c8fff088616ac458880d101e401c3bc84d501ee12cc65c40f783de055407b44d58342065c0ef886501e6388a084c10916a50dde0ce840f06ee04a419a92d903fa174c215904f1816214c6ee844286ef067420784d5084e110c80188a70bae146448a85d123321bb495685330c5a37e41bb83810cba157c69d86b28c5b34b449a81b1127603cc71184cb285a436a299c5ab183e14cc57944e9a0aa4dea26ac19d114e175c28c8fff122a103c2e8842d103a110c1e7894f1a5a18b449484d510ce0b0c34e824b21b613a416484f701e623e48ca817525fd24a638c92ad126918b62e885191ffe48d4711860b1b8a1944339824b0c5a24a497f494f8b56307c4a78587101a401c1808ca29a77168488b4d2d8992131c3054d158dda185227ac1a309e934167d1833e89d3146427484eb059132e604e80a30aae14944324ca3968e22e45e44c738ada295a624c62b27ed30de2c985910aad235e8bb88d6983f15b44a74c0f8ba24662605c42b1a564eb45d5c3cf08852dd61e393fe95e72f1c2ce8b4891af235c35940f79a5e03da578d04915e529f616589490d3d276683692e307250d8e1b1903293533a9c09a8e3c934b412465f41b3a27e4aac0d949858ba607f46d385bb215925ce2ff825292e33cd413e8efa8367507c0d9496f838e389a4b6c29f081e4ca482641bb8376389c71781d11c6911ae235895892cf17f490549638b4224f24b0d2b925cd257e14f904b0156011490c468188520a7c207904d12921a0434f495d83fe42124acd2d7059125560828109147d09e613c8e52929f29242ce8a30929b0b144368949859618dc1624945a13e024a4a1c5c10de524f68e283f4923f00a43a480c48fdb0a843f64717a08a1c5a476c91f1e91067647690ed033a226c6d885d1127a4e2a476c8ed140623b41808c7a846f08dc7fe4919928624645c94943820e04245b548eda1da23b4a1588ed21da06746d8889b127b254c14f84131bfd24ee0d881a910c923b618a88ec926b22149cd855b0ab223e4240847f10ca024c079846922a124a689f90c6911f1c64447492180620b12482c41b083a31ba481c18922a903de56580f715fd223e26a82c28a1717042688504833b24840ce850b10321f14482450b9242016450a419d914224544908a150b82174c4478577033a0164406881920ba1f1448191f50206142a490c921062a33cc494892f8b5a17d2494c8a1124b0c545934921862a32b2285c6ed2332156c35484770a151b162d686c491633ff445885de923f124c7994919820a31e248bc0f310c915062a082c8922b175c28d48f187a63c5a447c17711e24eb41e6888f1d6924360bb88f11d8924260238f9c920b280c4f688cd135514762eb851c9207280c4cb844f13f123f647e8903092648ca481cf2b094238ca47ecf191e3a126c71848f983fe4af247bc04700a207ba432c86501c200a2478c997130a05744f648ed9406238e4ee82f7137512d61ff84b491c3170c2e089a891bb275c85f8a0091af0a8c1654095853e0252466c41f2815085620b874911fe05ac10a48cb8e623cfa463c6e5117e0c9c88b82c2918b170498b48c385960b2402788fe917f17f430085ff064e432a45ac5c328a522ce5e988ed16a9229606084da912f430c452888f912e1196232888e9163170c5d448afa7ae1caa44bc465112d22a60d881a90051229686183cd1e2d22867ff889a913b170c5d0489b8bae146244cc5d70861225e1de8893876229f243bd1c710ed223e54683b71931223636a8cac91170eac5f34889864e18248b148858b264922441c5851e7d22062b6898490ef0c741cb40938d3a1a6c049486590ca00a2438d3fd2456133a434c8ff0189129e84d8043099d1166253845890cb23fc852485f8b2a031242ed06d257240fa42dc0dd100b0684402474981ba1d2242cc56d15590d5620b85930a4a0d5410880ef02f1214e1f592a711fd21462e98435201a42e40d381e6903f15dc8ad481da66e4dfc43348178d521b7c4334809a7c25002402c19700511ffe0cb816503e11fd62bb87f48ff323fc1fa47f580520b649c647ef858a0b2431592d48fdb0374062859506a91f7e00c800d02f11f6611c93cc89d313a428c479b9b66345a3abc3bd0ead198e6d986628e9303bc014473f8d5a4c5a246ca170e7e123498387d8891b285c246873f86260c345e1448d942e1d2496087d9091a1cfc3ef936f081e1e6a3efd36f0852103c90a844303fa0a7c2ea915523160fd4a1781930eda0c9c30086730b561f7c3059025298e302a3efc5ab16761c443eed0551ff91f6650b831519f11f5e201820684ff1ecc13f47d3808e07d23e5d2ab22291f26969924c8f731b5466447b3882e50c23d1d3f504fd1e8606f90528d9b170c366479b8b56) (ReplayFast.packedGroup 6 0x365463184d1118a140c08184771bba06c40d492110a3e15546fb828b1ba537de3768c0f028a34546cc4ddda1861bb4607833f09aa36642c985250822084c8ae87df0515318e379900318c524ee49d85a91a5b170c2ef880d200e42fc42c493b9b2a051449d842d0b52109445a81030b86177c4069007217e203c805935f1bba34b439e80e912e6374e26481409a5b103c10b842d088625cc40e8d2d1ba5379e1e7873c9bbb30cca518a66927716a42e185df101a401c85f8425116a040c17a842d12761cf46ee897392e60b4c77d4ddd899205040748c549277170c2d485df101a401c212821d02fe1bb419f90bf101e402c10b8ddd085a174449d894d1ba537862b68a3e895712ac53a4ddfa0922df26d4c40b1b5137769af937b184d1a1e34384da9ba7203c805880d200e36bc85f94dd15bd345621683c11a2a49bc32e90469b5f537455c4dada6be2ed26d4c405157d3676a4781409b3316a4a6e8af09b2b175c28a46878d0e0fd26c0c5c11a5135ce2b6856b154535aea328f3e86cb070c1b240f5882e03d248fc8ff123d0d4e006835284cf108c13349478b5a251a4b9c97320c10d3e1a792308983109c2604d638126123209cc06d027118b6097862c9abf47b414f8429269a103c6ee4d5d8b8639326adc41f1c351c261d58708851b104c1464d59883a106c6364d57883a107c5b74d55889e286a4e5c093139535262b683bd083e16ac62fc3ff047530be0628028983f0ffc2d586298ada18a260dc5ad07fa08ea1edc3a307b52f2634993f08d4716b42d48afa8a430ff42f181c3121d051629081450d4629c458ac41f1a9129c62e185ab0bbe20643e294770776292248dc311179124161888a48828b14840a286a30d7d1b8ea5c85c116e11afe1888b468d470bfc290469985420a8c26d4691a6be30ba347ca9921823332325c41307a21e52290c1450a4231dc63c8b6b0b8616a42ef880d20ba17445389007218231a48cc86a909a2140c2b686ed10221d1c40988290a521aa4538891b0006192c5e583bf0cd61c3435e86bf0d221a3c35186e28a43051434c852119d62e44a7290be8a4305142d4885f0bbe2034803876f217e148242fc5c10b862e4a3b7c2fb16991a6654c8a9b147616a411b458b85ae4d7c34c858b25b50bf654c82d714c5058ea338b14828b051464482ff02c505160a28163183e0bf442f876f18360c249af89db109a12a43e293ad120a317a3b7c5a90b82177c406881920ba1f143b782d71aa9217e52e885f14e90bf60a28163183e10746a482fd05e2299a17ec5a90b82177c406881920ba1f143b782f114c205f417e8a5f095225e20a2c163028a307a62fc3312062317a6aad0311829307e60f82ff191d35261ff8d438ada0ef4a4e4d41a9ba287a60fc5a90b82177c406905d0ede20643e2880f201614a417f84ab29ba40c457a44ab81a2287a0ceca5d1a4a287a0b1cc1f033a33ac2558587101e402c9af937b187a058c655414583fa175c0a24c1f833a33ac59284ab1207161c2059178833b067463b82fb17e106762d5819c90a74dec58347b781ca0364481476f8ba646643bd86a9183d06762e085d70e6204042ef86a90339148617d8bf2833b203482e91051189058e254819c828b214c0ce40d183ee13442e085a90bbe203440787b70ef2402c40a8d2f209231d4068814502c61b443b785209163062485c4853a2aa069c2e9843909524eb420b8731116112a62e984a910a6038c06b86550312089a429c5d3095205c432481890caa214a60fc103118905c620a81710419217e2e082d690a740341f5885f1df90aa626c82a888ff174c23f854d0aa616946d386830d651d869cf8672864b04dc71741498816081a049c19d183e024c98f40f78ba2466437688528127067460f80f70ec2067460f80f726de34ac214829f081e174444d809327b643cc4b680e1279a201438c81490a460c9249ec93d0d8114ce0008533269934fe35486bc81ef03dc0ce8c1f1a7b220420785d7142a170496085ab0bba203c81289968f2b402c3ca49d3a6f6274a69dcd311fc1348687f8f3a99733e2c1388f78983f03dc4dd82fb13b92bce20594b884f30a4413c49739bf247541c0855a929f3bec13d8e34929b34b477d897104e219449388eee8f2b4c8c3ca493b881e174440e91990dda1974823826b0c221acc19f800d12e51fe6a1487f88c2318443594935a122348416349298d5a231248bc29504f63e3a463c295050e3df207acdf501ea2532458c729118e1caa432c8ff05891f66319835c8f4b153c36046118546387a07bc0f720d206721c9c1df03ba01544024149853e1c6419383250b420fd207bc19d01ee052444d80931a560a7c2078393112201dc88a8949111e219a1c9c0f7033a052444d809305c24dbc6958429053e103c2e8871927b625b40708805064a168449e83c507250c962af85590aee2172049c86f223610a42078093078a09846a883250646245c30840938852446c437865d053e1e94049852325fa46940d084d48f4b446c437936f08520a7c207904d058e03cc070880525fa4694129801909aa168445f44d58ba21c642af42b990de098415c43618ada16aca514353802222220a4c19d01ee10a420785d106a6400c40487a5033a03dc1a985d7113617448cc86ed0d62400c214840f23da20247ff93ad06c2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x75a17ec02b05fa029c44d42fd8b16024c17e46e591de20f22c5c02b0b1625cc17ec07f0dca0bf45b146e58b861c3c2b68587101a401c86086e508be336a387c56d0b0e203c80585ab200614bc8248c248b1700ac03f870f158e2e84a5285c1101e162c206900b204240945b1470f80fe00ac2e185ab0bbe2034407900721821c3c66d8b1908b63274206902508be30c2387c5eb201616ac387904916151c3e805845b204252b461246e596c6430461846e3958e352c5bd458b8b162dea03fc07f113513966678943193101fe03f85d3071200aa11cc41b074636120c4c41b1a8501fe03f8189047228ec272809312ea0c24519452187fe52e2272c07f031208e401585d70ffa135617e8a328473062403f8239012625d426a8a328473062403f823914660c1c51842fd8a5e212c3f4845f1bc2161a11cc18900fe00ac4b98a1b147e103c34991e3000221243f391ed275e08e406382fc89ab361c51f42fda3da357c1e74239812a0a7c21b8c0f11aa427c191811b03531b8c11c4189913601fc0c481a90b52170c2ef880f20162f2417e41a9805601fc44b81898b86062416b8a68831316a42e1802b0bbe204c414880f12e606a40c49069291610dc84987e5053e357c06380e502b220ac08d86a90d6221bc3b691a509aa16846db868b275e295435e41898b52170c2ef880f081e06220d4c5a90bbe203c207802b0bd6062681286f3144101fe27281a900fe024c0c484e506262d12272c18900fe024ca52880f201652020c4c5c305ae01fc04981890b8616a42ef88131052203c80584e50b8616a42ef880d200e43043498d5d020e30ca272c5a90dda303c35486a50d261af47a686f10e1d062603f85c305ae06221bbc42f2219058e4c580d3133501fe2d4852100fe161c2ef85c11bc102de20b80e905da184c34f407f90321f14407900b128e1394290816300fe00ac21b85d10bae1cc4a1587290dca02dc1bb8613882e0a7c07489488a6b0a7c309437786ee40c45af85351711251e03f8521172924fe08b811b005114862d485c3127e1484407900b0b522f22290c07f09ca170c4069007218233420e8c42f03f6105c14f80e91415072e1fe81d1128e243c3bb81cb224d07462f183fd128e0744487416380fe26142728163294a203c40c87790f8a51bc1858abb089e2d7a0b1c5c3114e170c2d4880d101e206480387790f8a15b486081630c060c2c2908aea930b01fc2eb87fd005525361e894491e2d225e2eb87fd8e6210dc2e8829f055a04bc6d888972716104c84989531292092c0ac82c71dee015c825862b0c6a39047a48f27050e128487e44e580fe22621bbd35f2925026e3fe83b3225501fe03f894d00560ddca2d85d708521cf40fd85a90d262ea42e084d10bb2203c3f284e5018e52dc8c782a504b6046c0a0809b0a290dde4a6945b0b522ea42e085d9101e402c1bb494d8b8600ac03f85a9129a25cc4c294a32182142ca2b8784930b0b5c61a4973853e240c277494d8822400c60786a912761a94a1b894d112a3bcc41e880f1026402c4148dad05121af24a6c5c30de524ee801829f09dd240e0748d5e914f16a449f47d58ada240a2f5c3c1291501fe015807f294a2034407900720164d7c9bd94dd15762ba42e190c120062baa03fc56d23da41a414f840f08525294406880f200e1f94805902526f617ac8018d5f2126031c07281591056046c437807b00fe13542d0894d1b6e170c860868b275e2c6a2f5c5a9157e170c8608d7b0d262c141ea80010bd62352371c15912911a66453842d0ba242e40d38655081e1edc6058249058a256434c85fd11ae26122ddc5a9085a16ec17a8b648b7703a439e94b717162dfc1cc815526b113be20880e90c2650e4a5b414589de14ba015c89b005605142dd8a73190e1704a52880d101e401c80586e318da1f548608b6e8fab10b42e890b9114e069c32a900b26f6117c6308c19095209246e38afa8dc71bb4607937b1a2a31822ddc02b05f6300a2c5cd23158d12ae6308d4b15f500ae255802b0353033c2d4858a805712ac01581a8895712ac0158093138214fe1898bb2895700ac18084aa8a1715b453444ab831206a69af884b0fd222042c341898126273a068d11f0419028606794728057051401581a901a210444b98b72805736540a281a901a21b8c21585d32172229c08a818901424eb40fe848f025e14a42eb8823095616ec29f856d0056229c08185290b0e38d477d894f101a1f545e8905d0a151b8e55e840b0dc503460a280d1082224ec4b9c4a9181524ee0d4842785f62d52068c1a9028a109c06888a70206216423fc5c11a521ab4406905d11890346294856d143603446f04427884e06a46ca848f025e051429485d70ba210b449d81fd114e045441190b9031200ac05085bb08fe14fc77d8e350faa3ca229fc5490a7e42c4433494da9ba2b2a49dc42d0ba2161c407900b1b5e20744a64427835236542d48145084e4eb4607945b0b0e24ec406880f200641743f2900b1bbe1cf435488c5020625cc2648141018e1a4c9d7493b828a4eb40d48587101e402c80185559b5235ea0d4c93b035215b453b41a9927616a42e185df101a401c10b8d95028a06a42e8842d103a25346518a488a3f170c6a090c129ba2bd20d4c1451276303c35486ed0ba216a42e185df101e402c406905d03f2) (ReplayFast.packedGroup 6 0x2034407881120ba402c3ba818b03fa1754a7f882323ea455422192a7020605fc1cc8d4503ae445c04182450c165374569892915bd09162ea865122fa52d20c5c189005606dc222948b0b5215942df85dd10221dd4407900b0bae062c0c394a30489062e2d485650b7e1774407900b031647f41ea935a888b00ac0db85a9031215942df85dd10221dd4407900b085a104c28f818b030e116c222839903ae1c9c6d7827b1dbd116e0c485a90aca16fc2ee880f2016147c0c58187005606dc40887750bae09146d783a703ae3b8414a88ab1dc509161cc81d71b5e3b4414a8515098e3b4a0c5d4dd15810626015818b29fe06220c5c02b048a15b42c3880d101e4174805818b08b6537459d445ba3ea040c49442458056062612287d51599034604d802b0312116c2dd8a030b5216fc2b285dd101e402c06884e5294650745bb45bb88b6285c2ae80d181d2105c8aa88d901a115762d4868e88af0bec5ec41898136115c0c489731a7906260c488ef29fe16a42df871111a906260158a1729fe1b344b985a91a52203440790070ef21bd4860818888af026c015855d08ae16ec2b285d70afe1b6c69045bb8b5215942df85dd10221dd4207842d0e7a184c0748399041a05543fe85bb16e5157604d802b08ae16a42b285bf0bba203c805851f11aa47d46cc81030b5215942df85dd101e402c406905d29ba507439f8b0c8a3f16a42b285bf0bba203c805880d200e01fc28f42458b86157204dc5d7013609142aad02d1b6217ac3984245813600ac2aa82451276225c4eb82fb1369225e2d48897114d24ee2d48a1718fa225c5cb947b128509162aa809b0056091440948a7972a01fc63d42458b5215942df85dd101e402c18e84130866175c12281fd222e227647287311b91214e80587791be509162d494dd10a506462098d7f054210cc18e81fd222e092c1248191048a369c43b915890a72bdc03f8ac2902731f417d8bf68c8f10cc209831d03f60fd41509117078248743238da3067e01ec84e4711a3fa0f54a5c4555a006026a0c5d4dd1601026e2d4809b0316155434085bf0aca1774406900703a21bcc4f241d183a2040c08e8d4f17291a060158cf88aab24ec69e418b8056062c22dc45b0b5215942df85dd101e402c429418b813600ac0c5855529fe23ba2aac5a90aca16fc2ee880f081e204c2d485650b7e1774407900b101a401c14f840f086615546a7810305c61a04130815900260c8c04a418b942e062c2de83890d99062e453880f20161c4204dc18b113a026a4a3c24522a922761cc843313e5062e015818b113a33e42b285d7111a15fc2704943a896043c67a489d8056115c44e85a90aca16fc2ee880f2016274c17d89ba913b16a42b285bf0bba20443ba80e9296e05543fe81d502fe45542138b7288af175c3cd857f0db61ee479d418b8056115c0c5889d11df16a42df85650bba203c805861d29ba264244ec4570aca16a42df85dd101a4174407900b10221dd444e8853a9ba214a44ec5d50866103c8fa91550c5e110c081817f034a0e041c281d702b2369c04188d70d521944462860b26f62f7a0c5ca170316116e594845b195d062e2ea81fd0866103c8fa91550c5e110c08a81a506f20e041c2824502b2445c6d386b30bfa19444ac80450c16062c3798be288af115c44e88d58b5216fc2b285dd101e402c2aa489d8b5216fc2b285dd00fe203c8058d9888af115c36688a688af203440790070ef2115c5c093b51599115e2e185a90ada115c85f8b3b1a963312388c5a915e61c4244cc6590e650dde1528376912f03a420b9295041a18bc0b488ff1afd20ae4ae81788b17061c2c5426384c62242409d00b204a4dec4c847fd8aca504a347cb9710ea334a309c42b01d234e4a5b85910e7a4a9c84c90b88bb74c543a8455d8b5221d45798b1e88af319c2ed8b0083132b346a58b80814f047498e91e680ff10948fe402b80fe062441585ab031201fc17e8a990056115c51381fb014e28f42e194550bbe040c40c87c50616299430981d126aa2a3c4a9817d1505115e0c4807f05fa2a642eb8431154e2a3c22b8ffc86cb170444e4189831201fc2ae809306ca15b42c388190f8a1a3ca5483fb062a272a347c9f5061230c22aec07f03120d9417e802b0bae1ff434744af8836107c5c34189831201fc17e856d0b0e23bc61d418985fa01fc01585291ac606240538b90831306242948d6301d2105c17e807f0ada170c1b28ccd0306108ca5183ab0b4e4dd46f8436585fa22620d6c5ab294633320c4c365035a01fc0c4899501260c24576418980fe06b404983650aba072c40993ad0b5a12bc1848189186112be4fa84af141d204e04989a716c64e8c5d0436585fa06b4049807f13fe30ec59193a319d5072e1fe85ad0b86107c0e585dd04760d948ff455d87f60ff457641ad8aba00ac08e877b00fe0bf40d685370d1f0c2c6268c310b82106c60f45379876117c67541ad886a047429b81ad0ef60a7c97e455d85fa175c39890c3294a0bf403f88190f8a204c40c87c5101a401c17e807f0b861574347481397222b1c2278b8685fb01fc17e88131057024c532845f154d204e03f82fd0056029c51e85c3102625cca598a64902701fc17e881314ca00ac05388cf1479204e03f85ab05fa289c01580a7147a170c207870f8dce177a2c5c087074e)) (q (ReplayFast.packedGroup 6 0xf7402585ab0b76204440c87750f8a00dc2b2903113fe162c5f84037999a27d41878be8805f0d94206842d0bae00ac00483dd0aca012c033802f0baa00dc8fa91550a3a4a9c2bf8dcd11b200542478d611b1a52dc46882bf05820d74777921b1e6e18e4a68826d1e3500de2eb802b00120f74033804b006e16ac2dd88110eea159403589950b162b72035c067009600242eb802b07ba00dc1d585650b5616ec4088775030e075c407900b18ea478c30f87791a5e055c40a80350e8e20343d5806b0b16032404288e90e821a3437086d1288617ec322837280d726e43708ebc806f16ac2dd880f20161de42b285bf163227d49d2881523c630c4063868b209a31b417c8be8805f175c015800907ba012c033802f0b561594a518ba2805f06b42b2858880130d940258067005600bc0048d11006e10e42ea809b22aa47d4a7f92a71b9a23646b0818b055500de2d58170801300bc1b2804b00ce00ac2eb80370b5615b42bf86630b76203c805806b030e3b440db8dcd11b217548fa8389001219540a6824480d714bc618402f825e012c033802b0122056c12383ab030e16ac2dd88190f8a20443a38775101e402c40687f70f5615942df81d503ae00bc38483d70dc22c8c4a0853928860dcc8f186d10da601aa123c067009616ac048802b06ca056c0b885bb101e402c3bc85650b7e333458c93f1077a306c6ac8407048e30c20b8c5650b7e05c41ff84af0c51056e66e8b3519de15b41d5841b0956306a048c5ab025e012c033802b0cc602442ea838923ea4554081817f02b60eac033804b0aca056c2d585bb10221d1c3ba880d0fee1eac2df81d703aa00bc37083730a72510c327849b050643dc5e786ad0a11056e63682fb17d102462d5802b00ce012c33185bb10221d1c3ba880f20161de440687f70f5615942df812f035a1a3ca5188c1158e102c697871323c61b841d5815b0da21b4c1b985392886075c035c64f00d6126c14180910ea61a34364468f8b5616ec407900b0ef22e1c58c91e300fe20543458c6d018e41343728c308cc733742b694a3174a17541c48c8b05f630122c4cb8713ea16ac9cb810719b5113622685892945189e3708834848b10e40fe8411296e0fd40e8c2ab241209120d6c187030a2e1a0b8c1ad1721012e02581d106ca226c8aa862f23ea069414581710ca90d9601585d70afe019c2b685ab0db63cec3dc85bb101e402c4d241d180ce2e8c03383650056074431385ab23fa107c67646279a9233ba0e8c04b03a2166621983c10e790cc62d585ba83a316ac015806700960cc42cc8ba30b76203c805880d200e012c03388bb0d1e1b8c0e88ceb282227fa198c59919de2e9466085ab083e0cc43e187e90cc5166631385ab0b76203c805880d200e16648fe807f1a9e0f5408187150c3a225415c8c608c4f2e943538cc08b3318745bd453786222b72255c5c11a19012e033802b0b5612ac02585bb101a203c803900b0a6e2c8c45d8ac703fa189c29782ff15da40b457d45378b5600ac03384ab009616ec29b859910221d1c407900b0bae478c36686e3077a1cc48b086df0d76510a371c52f18751b3618e81910826214a2ccc5ab0056019c255804b0b76203c3bc8d4b19520c445ee45378b5600ac03384ab009616ec40787791a96402c40690070b32102c8f186950b76203480385d70e6236c4366902d0a6e22ec5b146cd8b76203480385bf0d1e2e446ab86288d1f22ec03f8c768b3332a445d86e28097175c6778b3503962e94a0a8cc103fa33bc1858c51205a012c151889c895716ac033802b0b3216ec40784ab1666103418e83c11a3112ae2d5802b00ce16642dd880f20161de43138d4b102a478c063868b112a413425582fb17b916662d58b351a1a15b4a0a85c10bba166466046639ffa3432226c4230dc21132313c61d1615176e20892f68b7716fc8ec455d8b7e107460f409b882e03a404d406780ce10ec01585d71b6615fc465451f86222f0a1ebc41b07ae52a2123c43903fa091a272c5d508723eb2222cdcf0542012c6e64067888a019a22dc08723c11116097889a868b0f543c74269860e2fda0c5d28d048906262eb866280cf019c01585d70d4a36cc2bf86931e6d03462df94b8813745548fa88d902460832033c09b01a2019c2d4802b031212344f885652946268c0fe84390baa45549538dcd0ea2373a0c4c189087207f4015818b048f0a7c08e85db22b1062e015856d0312175421c84131046204c2d485bf0bba20443a38775101a1eac1e88247030e062c5e5842110f21c2445b81550d9e35b20c5c3a703ae075404181550315091e63482fb17cd06262d4802b036e15742b283d103122e145f38185077e3b320c4d4a3030e2d341d383d11d99019e209802b0bae10b40c481fb006e285c2b280670baa47d494a9155254e15fc6e680150ea235841068823057e3bec77782711375019e2d48a170aca16fc2ee880d200e07ec21684130bae019c4ef829f29160d146db8dc50589019e2b285bf0bba20443a3807f13421b841d59201288500de216841306520ab401585d71206184c074873d036e08346d9857f06920d347408eef1e763b444ac87ef006e189c2fe8dd91e6a091c134800305121e3477d879700cd06262eb81890a3109169b68da683170a5c3288760831310b420985a9005606242df85650bba) (ReplayFast.packedGroup 6 0x143c19a86ad0b8216ac26085630bb20bec406875717b5130617d8be2866b327c6628cb517be158c334833488af32bc64c8cab160e16fc2b186e10d5a16b4a7b42d58d5a23142b194f0805f050c01782fb149500be0a1845722aa1754262840f0eca10e4221802f070a0e046d384c10bae15fc6d9897117c100be0a1845723ea040c8aa817f098a1d942eb88230afe36cc77d82d51992330c65086e1005d0cc617a8c26805f0cc42b2802e88af050c0a984568ccf1b2c193445182860c044f6444585f62b521aec9c308be27aa17cc42b0e79050e21c81430ee61e3210cc45123ee369a0a1c5d5087207f417c9155254e131420981af0432400c2218d45222e050a167c5d5087245f42608da6828710e42ea8823292a175c6d9857f1df60b5479c87190d661304001945d0285086626281af0826175c3988732835f104c8fa811522aa175421c84a9005606bc38887b7088a086441182490886192416283990d3a0fbc44791751b4e4ab4167874f0bae1b5c1ae86670086143c6b985851cb6390c528474f8c9200ac34e82cf0492104c16283ef02fe175c36b835d02aa199c021850f1ae6161472d8e430e9e2b6a3cbc2f505f6291a3c7c2f51439131617a82fb178111162eb802b0e621c4219ac6e10752131441d870a85f3175421c81fd05f2024c22242f985f20bd44e742f985f20cd2260c65123350cd66398145178106e620685d5087207f48fa82fd22aa4a9c2728335098206e23b0cb39274a3152399c43903fa04048b093d70cb20a8c39946f5a476393a351d4b318791a46a598bb88a131a4466642fd85fa03c62dc915d01e2084a0a9c15303330bfc1888bc68323111c69c87b302ca16540cc41538dea0bfc3b081910f1e054c41b86a315ea0e949c391f522aa2c0457e810302fe16fc2b186e10bb2203440885090e8e52623c7c761033b002453b41918ec216b40c88837270e067440c87c5089e246a0ced497191636046484191840600ac004877d14f229cc46f880f102220643bc87470f8a06742f1844f08260554537831d0322483c1ae83990d9e4384524478d8bae16223bec56d0ac629e23b0c43b0bae1cc438887418e82323a3abd05d245d1d4e22f8a5c8e83117c60e47378b5a177446f85c119211c9e2b68a2a8e2303b420991610202196446b47098616315237bc5bf0e6d06be21c877b181e1bb40d7887682a740749b880e301ae054a37ac2ff062a2772378c9c108be276a371cd6313851b762b1848c888b11148aa46d38616309a368c6dd0c8b0124021814086f310ac0fe8379070a11041fa928d1b4d0a3e8968644832b065481342838b7234e213ac2751c8e3dec1418f6484ef004400681bc84eb09d413b828f1ca109d67c682751ce91b2675d8eb30392389a34cc00f24c11a3e6e88fae8ccf051c883464981ca36e21e7c3cf18fe0bec5fc457b837e19221f4c1f103da02942bd425d83e60d340f7422780f607ca0a9c2430b26164485c822707d2046432a825d02a5198e99f81ec810b0214840438d87c60e32327d12d244e0502325cbe506362fb230ac3c1063a51fc33991690ca61852324c5690f35191612a936909f918e61d88d888c53465c1cb432187de0c844a8461f814e16222fdc29f127112ae1e184aa814f0a7c053419981d219543248199123d16c614f82ed058a50140a043878e7e41e4a0e40a7870e10d405345898e62147229cc099005114762ea8439280d12ae18e901d02da10547d19130887b043c39f4407876243921ebc16702de00a211ec2c304790f3e18882ff17a9099e4c990e2846b0e941334233846608d43da4389881a0dbe1e780b085571a4c155941c86cb255453a810714690b9e50d818f14450b06202840b14410afe069935f055716bc869426d849200a2123c2ff05ea298a122c72b0e524ab432c93d70dde14f49dc42198ba622c20eac8930742422a0d6d42328ed062e1f282a51bc905c69ed910e81ef03dc242415ba2364f349ed896c82af16c434b80d31a4a1df49ae414d80060dbc79d86f71e89050e79a86f11e7503de732808481370c5452740919cb61f3c72c40858cb641b41734037810a00dc536830714b500de042803713120c4c52d4037812200dc042897314f60bec52d4091810a2aac3498037145e4fb44c4800129ba211c3d4884120ba44e4063840b013629ec0488a4523ea1a645588103156e171439f409188161a4c89c80c729ba211c3d480010122026e216840f08860e6414f80951abe0b1418c880b1515024653d867d1561021601b93070d4a02143978d6f14c9021601b93070d4a1cbc6e1406b92b20fbc3ec404b8cce19a423e4037953a00dc1888a5a806f2a7401b80850122026c025932f144e16cc6ea8a8301ee01aa002c143000903de2099025051a1f041cc94768123024404dca3d25da01aa048c04b265e289c2d98a8f07fe52a46ea87c10c962a0a042ca9d006e0214048809b25da0c445184091806e0244064c30b0622291a048c09101370bfc4824091883e0ffc3498d7b000221044268311205a401c3e2843d073204340818219043e05fc2e380f70ead021654e803707fe35ec42687c505fe021404894a914dd02469768a3927de0e845184085862221343e29477074a2932035c2ff14e5012e1858a64806f0c541888976805f1424406400980ce002401785d70056))) (q (q (ReplayFast.packedGroup 6 0x146e2d685a9144d024672d80910f9e1aac3324365a0fe470a19fc291052a3c3a174c435263a089216fc8c710c50b6e48b90288387070c4b742a7854e0ba2016c02d067e14a40c4402d805a0ca403f91f5023a226a111c8d922a900b62eb873122aa0ca403f91f5023a0ca403f91f50242088c19f85292006486c19f852920062364194807f0242047c206843503fa175c2bf8db31c6a362c3a882df05b60dfc79c8efb1d0200b4247851a867f0ca403f94ff091a358c19f840d05fa0d942c3880f20161664189855c8b3314bc4e7455d9812117c5e044c5853e104c80943df80fa086219fc33f065253fc03f43659102142c42c93a30e4d0cfe19f848d012603260648a9c867f0ca403f848d0bae1cc42e9843522c215b46b5418786ca0f7a03fc19d004601fc0c384c5005e1664520842507820c7420685291b6616ac8ff817f1f720cfc7d193d1241913160c38023033a00bc5208425098911ee23d8d7c898b14a46d985ab23fe063c5494187804601fc0ce802f030d07662978b64830f019c004840d0b5616ec407881120161dd42978187063a0f0468c8b65159615949b18df502aa26ac0ec88b2830f14a42eb857f0aca06dc5c581871da101fe011819d005e01fc17f8a3b09c62a6a03fc55d0b5601fc5ca4475947635f4546446b8bae298c2d5852f10961fa439085dc80cf16ac03f4023833a00bc011846b0cc6450c23a84dd00ce2aca23ac47508ae16ac11b8d63025e191c26289650215191e3238b3a8cc700bc0ce846b08ea16ac11b82f518ad191e9b1848c898b175c3cd447585f62d5a235c0232286008c23584c508ea0672301c6030a5e29a2301d4a3163a478c34a8c3488eb00ac9b1812f0c06043c42c85ab084a47fc0bf84750c8e528c514887b0215191e49b810b1635180e21285ab1a5a241a2c5c5ab0b8619d2262c19d0126131229cc97929462712262c5ab0b3a138c4c186e51399130604f85388917207489e446b833a00bc213445b88be2ea222bc0091551114e20585c3120e47fc2ee84518fe200121eec5ab27320bc40878c5486630024521410b8b5a10942e191ff120e1774030810b101e402c1ee41af80122a7a011c19d035e00bc198802305fe067422685ad046e33ca226c4e316490f768108452866b4e7485f41af805e075c0ce4023804606bc03488e700122a7c17b8a588047075c011820585fe33e2011c2ff0bae1cc4102831f26e2188c1458577013239045fa86790045081621285ab289a241c0878a9d0dca30f20ebc2ff0edd06be47380690055067e17f82f516c106760a18c64828b0c7420a816d26e2067c33141438286450c0a2400580c200141024145805e050c0eb81af16e605142b18c95097606720a2c12f0b8616ac2ee880f10321f140a2841318f651dc18883990f2a2b820a2c5c30b561774407900b0a5e1de40a28ae711ea0ffc9cc8603040e018411ac0b308a5075e0d788e718f60c2c60e41af96e608d419a85c30b561774406900705de358c6be8093101e06bc1e1912f03ae2bda0d7c1af18d108d65b98235066b158c198cd6305dd08d62e185ab0bba203c805816d082a08d41e193510d9e22b486f81450d263ffc63b42358b8616ac2ee880f201614bc4069007046a3ffc6b18d7d18d22f2463642358b86051418a89c0835f06bc24641d7862a263a0d7caff0d8a08d44ea419d98f631c457f841f074a054e1fe887e8287050c63241458b561d142978c16828700bc0a98a77028a00245b993630b8615b420685ab29461774407814318e20f043ca8afe828715b42e185ab0bba203ca51840d035e0c741e08d19028505160eb840d028a024c6b1877d0b7e06741988a1f11be5284406880f0d9e401c3bc8d7d1a5e29bc0aa90f0866306740eb814501261df46b1840d030a0cc418e83c1107a203c40887751a32263c22d8ad286630cc40c285bf13aa122c637419d83ae05146b185bf01261df451a899d157a161ca50880f10221b3c3bc87751a5e2d1c0aa858b29762da20a2c40d033a170c19a856d0b5620f4a51880f035e0c741e08d190289075e0eb80931ac61df42df85ab0bba2034407900720162dcc6be8c7114ee16ac8fe83d50e261b3c32341d7833a170c0eb8335a9662972198c1850ada11320ebc19d0dca30720d7c6e51829067651a866d16b5054e0178c7b02a629c451a4153962a2dca0a1c6e515cd00be0a1802f18ca372c3c64143805e054c0a18c65033a31ec215840d00d245540bf8741035e400c22182cf10460e640eb8a1f149229e437b8a6f0efa16b419841d78efa0cd439b88110eea075c041860b17a50cd657e8ad316022bd42d585c1066319ac37085d905ab20e438541b98f0221342974143805e319416a802f14ee002420685d706620f742b281b9066a16ac2dd880f10221dd457f86cd02850cd62eb83dd066a160c4e043358bae0f742b285bf028a4e9460e4331812603c42b686f10b0e203c3bc8145275630720a2c14515cd0b56017815318f5050e4ee8c710b162f4a017c1530bae050c22884390baa00bc9c3903723ea45549538219022a064c121809f066a115c16a840f02b2110c167851503c6133c029c05308d50b568fa8103270e0cc42e085ab05ea309416a8c2a88af45540bf91f5020640dc9c382f51846064422b4335805e11448aa91f502fe040c81b93870286) (ReplayFast.packedGroup 6 0x158c9d0421d9082212c803874b0439087e3bc8004843b0874002d00703f2087c1198004840f16ac2ef4189805a081c0c4814502da4a8c1ac843b06060a942eb87310d4a3d3c1b48bad16ce5124188823a86d3188c2bb867906c71aec7a4433183ea07b42b09474860700b4103833106c60da4181855c86d3158411a85ab18aa188ca5589ce86c70cc42b08207005a06249b7862328c50cc61ac830b06b210ec19885c3040e00b42eb85ab0e6217744069007095630d46be8c5a866300b4103816d0bae062495186230aee14520a2c3c3028908d62b18c5a840f0a941988b6506622bbc19885ab06b2107c20585c3065200b40df8c5512221d347fe85e108a2087a030c41f0816170c0fc85dd273247fc40780610ef21cec11a820686b30cc4016936f187d07662d585dd20aa0762198c331054a116a198c02d26de117c2e187090d450ace2e185dd101e07e4205873b08a506f62e08ac88373237c57741898312273c22f8a14831300b42eb8189243e14620c4c1b9031206f446785ab186a108c1ac8c54837b00b41b181bc831306e42e185ab03120c841598cd108460da2159d463097600b20dcc2a516ca2b2c0dc93aa83130c840de81890566280c016816d243e52dc9e386a500824ba405584c91e6d0ace0c485ab064200b4501840d078e0ddc2e185dd101e20644cb8779102a402c0fc840b1a32478c18c831d139e0acc3dd842313f106260c483770b8616ac2ee880d200e00b40de83d707f60c8419886a287f705b420a831d07864cfa1b1c3c7081a0d8a1ebc3770b860c840de83d707f616ac2e185dd101a401c982876087f700b41e3840d0b8616ac2ee880f20160fec9d294910d9e2c7414894ba87f700b41b18c3487af30fc9d28b2686ef0c8401682a526de2e521b1c31d05224cfa190c297061e0c245e04297939e0c0c4dd40a18142416c5b141bd805a06f41e183c707320a941908561052e05b480e81ef0b4e05fca2083630c4233421b1c5c307fe356a14bc2970b860c8401681bd07860f1c1cc85ab06c633442118a0306d30d6435143638b56170c2b083ff28ee356c3e0817f0ef207bc0aa85e3132e52ac59c4321852e00b40de83c3078e0e641904297805a06f41e382a5288108ee5aa8bf50b7e16ac20f91ff0476063c14b4359820e22d2190c5ab0b861774406900706421a8c5018331a60a3342190c5c3083e317a14bc3fb176d0a568d2829522c50a4618e8f8105ce0f5a0dec02d064207d40b7816703e60a94148840d0662157421b81bd0ba209e40d091630ebd06f60de829700f61bd2148c5d70e62390478b82910ab90cc630a802d09760c747c082e707ae483c95483590642517483384cf12290c86190818988520622190c561054a175c3988e411e2e510414885c30b561a449cc8135061626b2173c20106ed0a5e778829700f606f48b18011248d0a96a7f82a50aba0b9c18389ce85cf0c141878c3e85af0c1c4da42a5886a06263b9802d83120ca403f85d70aaa00b20d7c3a1035900b60c4832900fe03d4070829f086e0a4c01586f7005a02dc30386af1bd500b60d782d701c200b428d85df101a206480387c508ea0a946be8311149906be01582d701c206bc1888a5885af062407a832900fe240c07085ab082600b4149802b0dee177c406880f200e402c16b8a411afa288ca6e8a8e85af409451642a59aaa28e207ac89b03120ca403f80f5054a40b48768db0854b03840c48d63005a03d404981b71ffe0a9476e930b05ce261c406900708ea1b144a642a5a1da03d60c48d6301c2104c194807f053e00b4214948b0bd64c7c07a8d5f279a4c2c38c880d101e000c80382a51afa409451142a58dc228e2070c189065201fc2eb855501c10a4e21b9093082603b4149934d01290386194807f0bae03843988189086e424c0048413005a36c404a82931ac6024c0db8edd030a2532149c413053e03b406d84c505962524190802881c30624194807f086e424c004829f005a175ca4580f51abe03b407980e11ac6024c0148565036e412c0ba857f255d06260168189005600242d582930b7e525c407900b054a11ac1858bc914c90a960c480090b5600b41499497101e402c152880d200e35f48018a8f26be2982152ca3d26be28ca149c00900560cc45548a6b0b860b5a0c4c1891ae60a4c0c485d711050626287818881b70a9408b84d701b60312190c11b06410a4e0c482930a1e35ca14ac6610ab50a4e2eb829320061cc2149c18906c601a42eb857f005a15741b482950bfa0a4a14ad1691e6a0a2414a8eef06ce38d21b4cefb12e2253c13883691ddd0d8e016818900d20ca403f85d70e62400c13c82938bae143c33c858505263cd44b8829523f238d2149c5ab0526170c2ee880f2016180a149c45b168909e635886e910cd06d687981b483130ca403f850b086e06248ab85d121861ac439494db04f2191c79f4279831214a401685450a923ccc76e8915091e0f4478b82931d564f6c6f492211e0e09e41b1450b8a7231cc44083050a1514e601685d70e62400c2c583130b5626ac18385388b1700b42c3880d101e401c80585d30b86185c2c5821f084614bc5db458b820e162c5df42938cc60a441498e41099a3d22331d0d5026a43e2323c881289a0c24285461792ee26cc86089988ba714bc5a2445d8c2e11722ccc69326b9)) (q (ReplayFast.packedGroup 6 0x10f456f41f9837a0e7c18d801b0b521374194802501d606442a4840f15e2101436a81d90d262104423884916021c5c3a388291a5612ac11f8abd15f207e421180a515a620743da871f05321f2200dc1bd01d606442a4801b046a06f40758191081e0c6c21084050daa4dec0ec8841108e1ea49b3823f05f62b7416a80ed03f24f9c16242d5957234ac5714235837a009407581910a922bd457d86d526f60e7c423850f0e8e520c70c8af8837b00940ce8191085a1dcc222402581d606442a4840f053e47b42fd84290732009416a81bd16361a4c1a98001267906f616a85a9004a06f40758191081e15248f683990bf60a7c18d823506a610a456f8b3b26f61a4c3358279109237ac4148d3e86a716a420286d526f61a4c38b8849047e1f9ca7982c485ab009407581910a9217ec16a801b96322c6c00d850f162d0b5601281bd01d606442fd842305aa16ac3cc8b3085ab103c9b780ed0b62040ca5841bd81d60644207854923da0e642fd80a726de16ac5608ab91592101436a937b03b2006c99d8847159a2b140aa87a904f21744052857703de5084253876d10f900960758191081e15248f6931f073210a42fd80a726de0a7c55f8b0515aa2c342d585c30cd606f4585869309a200041fa815105aa2c4413c85d11bd6129c35487190d7a00944128827105a41743f287e90a064d0c421847708c2158426783e885ab158c37082d508ad06f62fd854926de2c148f680a7157e0e64214840f263e0a7c076904d269a143c2d882c512da0fd4584867912c2040ca02922b00220c640a8835301224ce4a14889103c62c4438e855e832303ac0de81911a72239c2fd8fff0b4e162c2f185c307ba1bcc67645e396ee2e4442f86f28b1706f407580e91a72169c7ff85e30bae5154081858a8bc706f407585fb0322148617f8b72837b2c9c0de8def037a14842eb858905fe2af2290c5ab01d6029c3cc8ac8837b06f42f185c30a41178e2f1860386222b522f1c3d701d60a4c29b41bd81d614e455f81bd05fe050a0dec0eb07fe0a4c56381bd297108d62e18563046a40522e9c5d126aa162c38c80e501b220142ac45c181b20a7c262831f02b2201404c8f5f2001162ea8181408b0b1b842b1823510050a461e182908b0710bc8f4455d881a185200fc017003d115e2d48842880f00ac22b42fd88220bf211ec60104790fe61fc840686a709241a9414591ce0512262c0e50989146e004851a8aab10447f440f1882203c22a4c40f2429151615680ea81c306fc070407f865201fa011c329004505460a8866682870ca40a14009837e0022253c43710110fc62538178803f007c1f84539814e00ba252c4790949142e09e921289d33e7c7a644ab8ad613a2075c0eb02da30a42d5904910961fa47fe8c5481d703ac46784aa8577142c15d8e8c8a17206c7ba450992ba05ea274c6690e0a205c35e44d78be61772255c30716a911d62df85c3172d116e2df845a88d716fc2d4885488b7158c4b5420789d2081a229c45f16f9114647094b2882b17cc2ef43fb82f607b21f4c56b16110f760ce823719550f5e17f819c872f10cc1cb437782f607fc8e9419b83364fa211dc5ab0b7e21544c84235a6221ec2075c0eb270e0ddc1ac40eb86ee175c11a80eb02da08ea1bbc5d706ee08d48aa819323ea19540b584390baa4a9c14594b70b110dde2eb823501d653fc28c40eba2aa064c21c85d5254e4e1c0fe80eb0b721e8c70e80df0b4a4144363907486d316ac42a43319b0e33ca11dc9ed1852330c6c38cbe846b08d40b68331047630fc1b48c28847705b411a833106ee160c2468d2b04762c9a1bbc9ed14060da669583598c3a1232198c23506410c0e43987c085e30c2c4e142a5862226c211dd3a319e508d6a7f9387047608d462d82f5192908d6a7f8234840b081464a423ba9fe00bc9c3861d167d08d601785630b7e19da0ecc563073e189a0dcd4ff005d067e3709340831f05bc05181f48313136c804416d86520624017814302da067c8a1802c82db0ca40c480230b56158c0ec8235065206240a184250372008c2df802d0bba47fc407818f201608ec0b692a3028a14241788c3484772bbc1788b2683b30ca40c480230a5216ac36e8329005a06240a18023046a07641e1831d03724e844cb8a031a9a1b3c6b44235865206240118563046a0ca401685ab0312050c21281b9004616fc29485d70bba47fc407817f20160a940b6852f15dd08d619485ab0312008c11a85290db908d6194802d078e06240a184250372008c48393a123fe043c4cb818f02da0cc41fd89f683b311ec4fc831519a106e61948189004614a401781b9175a16fc0ec41b986520624011856303720ca40c48143084a08ec2d680230b7e14a401685d7120e237c8ff810f101e05fc3bc948d05e2055415286a283730ca40c48143084a16b401185bf0a5208d4483810f03720f7435141b984060ca40c480230a5208d40dc880f0ef2050c21285ad23fe05fc11d802d0bae537c152c3c707d108ee1948189004616fc294802f04762eb415293a513550a961948189005e2d9211dc5ad065206240118529028600b4212823b063a0f0c15283030dba237c8ff880f02fe1de4a4682f102aa280c2068d0486071e446c142a58b5a14a411a93a1139d08ee21285ad0a5208ec36e91ff031e27e211dc5ad0467) (q (ReplayFast.packedGroup 6 0xbc08c8116830f01940178329022e103c216801b206e45540c985d5254e47d40fe84e525b20fd43fc8755033501960c385ab03f206749bd884b00ca29d20fcc18700fe16ac0fc8a3709c62a120fcd37b10961fa47fe8a3f1ffa170c42c85dc830f045c00d8093091a16fc0c383690339061e2d5842d030e167421341878036024c24687730c3a27b208cc09306b1045e08b802f01d605b42eb811905fa15fc36d8db30daa3cea08cc1f901d605b41608117005e061c08c81f714d20184297829b08be21049778aaf275a2a420c3c0eb14d2117c07581191ae2260a08bc0eb03b207e421285ab041e045c102802b02324d8c0c388b4841f03ac0b68224840b07640fc80eb041e08145564225846e2a12107c0eb09c6299a102c6fd217d07e6075875314e9076607584d4822f03ac08b861d05ea29aa0dcc99f06c2278a033c067133d06462d5879914510586180830d0a7d054e89692d1041d04663c78a1e821f121c4bd8079044903468898487014f01e40a040618c3a06e2029cdef1435009600d8009005600942e18053080e00b43798a8880a7006c01680090c3a2a1a012c01b021e53fc053806100360024012802b0dee014c3798406814f006c016802b0012054ca7f801b00120094068802b0bae17548aa8439254e1bdc08c80a7048d054e51e8a4308d628da068c01b005a00ac004815314fe28845418a8907fa03420a9c01b0012054c54c846b0d01054e00d802b00121bdc379831114a504663798a72822f187453c406180360184087c00914810186a7f801b005647d48aa8119021e0be42238613028e0e140308da6821f00243cb8a76814f111c0a388e500c30a2c223841711ae259c46140538036002401586f70a362152012c07f005e28da002c80f0ef2203480385e1083e0ff42e185ad021e001200dc01b014e03ac029829f004a080c2eb8061081e152497b936f0852143c0a981610ba215dc13c8963094e37ac2e986af0e32045c867818882c3170c2d6840b204a52e440794971981054e075805300c20094287840f014e006c2d6824303b2342a030c0a70b86006c07580530b5a0184209870e80c30184053801b004a143c2e181f915e632a2030c0a70b86006c075805307fa107c0a983a507760584030829329722fa2030c01b014e107c0a983a500c232820b0c01b014e03ac029841f02a60eec1cc85c30b1e0432053c0eb00a605849b780a716fe03ac0298161004a029c8f683990a1e1524207829f17522e2c18d8353174505860758053014e2e540b080eb00a6029c00d8b7f082606445c59423089d05860758053014e2e540758053014e006c2d685d707621cc410281611715081607580a7218618740a1c31116ad043e201880f28362062029c053033a050c21285c300360094102842d0a1e1dcc2058267021e52e465e42678b5a22d2102c01b0286014c0ce85ad040a008c1ee805307ad0816212801b0b5a06fc2b182b28287014c0ce80eb0a72050c21687730469050e029819d01d614e41eb876e80a7006c02980250286143c102824305f63002121c5c3080652e2102c5ad046d07e62e181f882870094029801b0b86100c287892f2972321a030c41f00c1014e07580250286014c21380eb004a050c029850f0036100c5b8845516dd014e207842d0886152405291f522aa4e1c08a82cf04860f7c0f184cf01ca11a40294143828608145b9876f02861484102d3870409050e2b185bf0036100c01280a50b5a050c2ec880f0ef21f5c06381410a1e040c16a8267172611fc5c842d58d7e2daa0a1c01b080600942d691f522aa40dc081817f0a1e050c1338ced08fe33ca133c41d08b5050e00d85bf0b5a31ec2c28c7080c30ec40a94025804a01840a141d9a04a531a030c0eb00c2103c0ec85c3003616b4387421f8e321562030c1d901d6006c2d6821f00c233946538ffd08261b9a030c5c3003616b42a281bf025e0ff420f8061096a08748038c750bc21c041338004843f076400d85ad1bde17d467241d981d6029c00d85ad17363ff4407900b0f3e40942098b788287050c00d8025037e07642e1801b03f316b420a41d9833a16b40fc856303b107e621285ad0565076601182371969075e10f87c08287009407581430a92075c5b682fb169d075e00d85ad01d614e49c381d90bf20bec5fe4143804a03ac0a18539033a0bfc5c74143804a175c2c48b8f03f22db2012c143086e03ac2eb81d70a924dbc33c8025051b03b428a4025881e0a7c82682c5004a5014915885d11f9075e2eb87310f05050e0a1801b0b5a06fc2b581d705aa0a340ce42d58036050c16a81d781d610b43b981d70a72067411ac2fb1691075e075840f085a110c1cc856b003619a49704143803616b40df856b046a0ca40a181d7051b109415941d781d60ca429c81d6846b15ac00d812f0f1a0a3411a8303033a249c085430380360b562d6856b0b86135a146c56b0b0e203c805828d0f3e2dda146c5f307ad08d62d685c30bba20643e283fd121e0ec41eb41d99906076463541f9883a06f6181940a83230f0c1464025a426050200dc19101d6103c2eb801b12164d8c07488e7041a1d0c0a081650a2a10b439e81e9127223fc03c887112b21fbc9e982c88037009407581910a92006c57a82fb15ad006e00d81bd032207e49bd81d91082417417d82d50b86) (ReplayFast.packedGroup 6 0x1c7494785a50b4e1c4c42387a9066e08fc163889f117e006487992fc822f24cc0704101800a304207ac00518b90386015851901270014398822b06163ffc4e8402b8e6200aa017c09325d6038418a8093005e03ae9c48cac81c3024c9c4802f13d9024e0028a190626304203fc00504c9019e34a8693189d00be294802f00ce001464b83010059019e8aa8193087247d42db85cf03f6373c06085a50d8e1d542934065800a3702029c5671c3100be0298315005d014e471802f805e4bac0298c7a80b31a543498c3a80a70c0401792eb140500be0028c97000a00b45d7800504561cc408293031ffe00bc4209007287624cc0028ce0805f001482485af1a2500b60028a18805700141158a048047001467b401b80f621ba005c29f0826248448e400981da4132002c023000a05b421b9093005a002c004801b01260a7c20985d7005e00ac011800502da10dc849802d0016006c6b1930b062a203480380531afa0162029c311136500ae011800502da10dc849802d0016002400d8093053e104c2eb802b005f07f46ed873120ea50cc080402b80120014016801b02da358c01184372126002c2d5949710221d1c0158b8528922d342b1819e805705b4016801b1ac620348038d7d19a100965c88ac327da268a005c41307860b9c148831d241e3e0413640058056002c00485ab005e006c0029133044a00943698ffd08be206411c8c20804b008c015800b004a16ac017800500360894029811d0ef606440ad85ba80a7081c1858052800b00bc011802b000a10dc08e9159053e0b8c03d92fd023a0e04188810c800b00bc00d800b004a16ac015800516fe072c3014005946e288454280051ff900be015831500160a92012c023001600bc012828300ca53fc103406580160024017802500360a0c89982250056107c6a1402f80ca00bc01540659ac63ffc01585bf00160ffca5c831513d1014e52f81cb15d100be18a800b05e100ae00580091959008e005819d05fe002c0ce802f0012008c00d807f16ee29fc2b683351955008e005819d005e002401180e116ee1b644f2402380160674017800900460c044d14023804600ac2d6800b033a08cc01585ad00120192011c00b0012008c6b180eb14fd00ae015800b033a00bc0048053089a2b0a029c00b005e3ffc0ec402b801600bc0ce8067001200ac23a8d6326162034803905d00a6360c48c8b930e7e2e42032c9d7046e2802030c3e5214901661888998805700ac04980ea80a723744d1400b80ca016403080f50c3a014c01280ed080a16ac00485d70daa4dec6ea81bd07620e6c423841907b21ea419b823f05921cc434e869b065e290c0058a9481eb002454e40618036016608c805380b200942d5805300c213e4a70406181d60024531845f153501662d580eb0012175c30e86d5091a01641cd843114c20c244bf4059a6f6212c3f480eb0012016454d405381d600242eb85ab00c2289430e8053145a1b541d890750dda0fdc511406181d616ac0048405153a03ac36a937b076240d4423884b07b21ea43a587e9066e052415b81f880a7014c512400980c2002400d802529fe4d8c07a840f01da0a7c14982cb0d16045c0c385ab033606e48128abf10ea2c120dcc785101e3ff45be88b9193d066e51b85c305821d9a0c3c19b01ea0184004802501da0a7c20782cb0d164d8ca7f81b90b56101438a87dd030d06e607a806100120094076829f081e0b2c34585ad080637ec9da419b80c2002401280f501da045c9a6840f085a0a7c1fa8319058a08fc165868b26c6006c2d5819b14460e7c20281b88337002400d802500c203d4a7f80ed053e103c165868b022e4d3421683f506320b1411f840303360e7c20185ab03731b5438b419ba95e28e208bc42d022e1ac4131419182da30ac22f8cc481eb002400d80f5044a05b4a52815b901e402c2978c2881eb0194004806129fe066a004c061085a064404980090baa03d42f5936f212649d411181e681eb06442eb92c100c2056c0c88093091a16fc20785ab01ea177c11a880e81eb024c24685bf0b56177c102880e80130184004936f01e900260ad81910126123410785650b0e203c4069007001201840dc8fff047506e6049848d081e267c0dc8d4f204a040c15c8990841f083c4508190841f01840ad8191041e024c24685bf0b56177c407823b881e08d6812831315a9083e049848d081e267c4be847b2616278c4078933040b409411d4191840a05b40ad820f046a00240c88c2908be35c4586423581d608960b68a5f08be2a12107c16d02b60d72103c45316b908160ad820502da081c1898bb4840f233c229420582da11444e141d981d605b452f88cf146d06468fa85b90bee45520adc0650232056c0ec80eb0c3a123417e85ab032203ac3cf86d5109641bc3f481f99ffa299a0adc0650232056a0ecc0650232066e10385c303b1056e075897908be260a08bc29f081e41349a6894482170a7c0ad406782da03ac52f82f312f9018603081bf001201fc0339363022e00bc0ce810b157e138c586410b8b5604bc2b6819b16fa24ac085419b846e08d20c3c6a71591019e030806700ca00ba033c117033a01840df807f0602267c03386e50dc5045e030806589fe4dea030c5d7022e01940178329030e066c0128fff00c21d9451686f70daa1e6ca50419b80ca))))) (q (q (q (ReplayFast.packedGroup 6 0xb060028cca8567001465842ab800a28ba154c00515490a960028c58853700146214297800a296a148c00518250a2e0028be484ff00145ea4279800a2f12136c00516b1099e0028bec84cb00145fc4263800a2caa123c005166d090e0028b40847700145724239800a301a11bc00517fd08d60028b3c84670014606422b800a3232112c0051605088e0028c92843f0014663421d800a340a10ac00519fd083e0028a0c8413001465d4207800a3212102c005189507e600680192981076614f8dd705d9075e2db901d00c1033e37490aa8197032c56880cf15b9032e06580cd1779066621b92ba82bf0c9473e41438b6e359206fc5b307fe438c89a8707205e1efc3e0868d0d261de4697815f06561ed405a80d50eba0bfc39a40538616001406f83b100a6050c5a1879f033221345d887c521c5050e06f805302864bb41ad414383ae1e7c1d8884d0f8a438c0a141d786222b8a0e5c52b0a62000a0b6c0a50cf1014e06f8053033205b400283b10f3e21343e290e3175d05b6002831115c9014e06f86d5076205b43cf8841108e21343d587470f8a0fe402981cb261a4bb48aa817f269231c20e5c3b10f3e21343e290e30a262e720b6c0df0daa0ec40b692ed0a22144c17f81ca82db2b2c28885130daa0ec40b685670cd21c34419900b283a14da0b6c16d1659072e57c8afb0ace19a496f94fc833353fc2c440df81be0c445f140df800a037c6168b130332187c5c14199837e171c085809281bf2c3c06f92ed033106f6328913681bf2dfc28885b307fe06fc20f85c7012608741dd94dd17b9024e20f85b307fa438c6ad81d70f7d0186017848d270e00bc24680930aea01840de80df079619e436d8820837b303c48084f481bf0184049802f091a15d42e585b70be2037405184cb0a1a12cc25f92270d4a1b6c31f84f507961ffc3fa80df02331c6415482c280c3046403081b9862a223205dc6d516fd0186049802f091a15d42e58061017604a421b812b0db606e49328651226e18920dcc02f091a15d40de40bb8176145a08cc0dd029103ee0d18c0f0dda186205dc09300c203749ed802f091a172c286911d107e16dc2ba8129086e1b6c35281fb017604640d081a303ba420c360854f0e5a4b0c27492e903721d7c0cf40bb8126018406e93db005e1234286911d107e15d42db86db03f602ec0d081dd21061e9406f40bb8126018406e802f091a14342db8de307c615d409481f3079610dc60786ed09a50186017848d012615d405d93f5032201840d081f301f60f2a0dece3d1e8a128c79d40fb805e1234049857501764fd40c880610342143406e84330dda156c177906d0c5102ee28b802f091a03ec08c81a3079600bc24680fb0232068c0d080930aea16dc06e81f502d6201405d92c907c20f9497e82ee817707ec10490af017624f421b82ee8233024c017848d096215d40f9855b0dda0f2a06fc0df037903ee36d802f091a024c2ba80fb03460f2c41040fb812600bc2468575032207bc0f9816b01f64b241f283cb0dda04649cd8c2e81f700bc24680930aea07cc0f7816b01ba082407d80bb079607ec017848d012615d40f980dd08660df417182ee837b34ec6988fa70df63fc206fc6cf100e34c47f187011f5101862dc80df0052018410941b99c7a04dc743419b800a37b20c6c0050db61a3a098c00518864d5c502410b800a18e465883b517f103760c38743005e1234695841702620a7c2148933263e258c4b680dd100a063408585d1043d0636017848d0aea06f2098c1870e863ffc017848d1a560634098819b0a2d067e36a8be0833b3f647e084911fc1066e017848d0342006400b881f090202743fa8129033506460b2819703dd063600281cb033a06e436d8dd1005e123437685d1030e10b49f587431ffe105c0fd90690e7a1c641cc819f0ff206440b281970aae07bc25c818c833f00140d0819f013a07bc38f8155180e2fb45f285af2675072e017848d037b15dc0dcc0050db637440dc419d800a061c3a1802f091a34ac36d8dd1037215dc40f819d02ca00a409487ec83730014a6586791e89067e240809d10e106763d984170422083442d8884833747540404191882e164c292821512c506367a286b91ea1061e049802f091a04c400c80170f663ffc08c851707961fd208cc6ed103e145a049c065000a27bc36a802f091a10c44fd8a050126284c2d7839a81c3019400289e1140a0bdc4df402f81c204649b7802e823303849c480eb80ca00b2070c0e125d6038408c80eb062a27b20adc5cf0d11046608c92eb01c10466070811902b6061c18a802f135609fc14b4187805e085c0c68187064106364fc901506161eb44e7900b1ffe5074508415b81c20464017815b172a280c13f87a3187e0cc4676415b99a2056c80a8c3f0c7a1eb20b6c5af1ba904660b683150231061e36a83b10b6e07ec20b8fff012a084418c815506724c943d385af200e342c8b98ba282db0464070815b061a30fa0adc77f1ffe031c67682ab19e5046608c8149852e0b5c4e3411981c21734017842f0b6e14a40fd8417053e04c43bf8fff0422427c00c82610a4e0634947903e81c3001407089ef000a0c4c5f240e181c203d408bc02d060a0402070c005022e00bc0708411085207ec14f8fff0e8609fc8f6931f12da0e641fa831902a2042c6e884050d5e) (ReplayFast.packedGroup 6 0xdf419181a905c903c64b9936301ea03c40abc307051503c62048307047208cc20086d509a2211c9b087a9018e08340aa82b70675039e0bb86db000a3b02054c42f0e7a02c48f680a915de1cbc183823a815302c48f680a90e5e036e1528307046502a6058872f200647b405480db04f219ac36a83b501e1036e80180db23da3fa421783e30722160c39e843b05a204bc8108157108e1f8418382c30472068c073872d0522418c28785910b3608dc33c83d7051e159c23c84a51ee20c5c74740a981621cbc06d8fe907ca4bd4081842f07c602a48f6900305da087c2e482cf072205fc8108841200e086a06dc0b1085e1cf48018fe907c6103c1c7839105c2193c14280db0e5e065436882c306960d6c1b7c307059d0d6e1d98eeb1d6a09040ae8aee86970c1c1ad419581ce06542608140850b1cbc14242f98d2a1a4c5de428982ae2d4a142c42f1fd2103c39e82f9200610bc7f483e3071e0b84207864f073e1a941428289234219e426684e88513193c1cf828505121454052834a85133e941448f6a86970efc01b433d885e4cc217cc2790476248c11c42c384f20a5c11d93dd05150afe2178628856b0c0418a8c7a84931b54104402b853600aa035c4130c92092403582c4855f0b0c1d682968537040417d94ff05f9096e2f78f48849f385487442299e7238ec0e48ed6844f0ef4445421983aa0e7453f41c19daa38e40e08ebe83a7074c1dc83a71999074e5f883a317d1073e0e98ed0838b1b240e281c1039e3b420e2ce35038a38a2105c69321a653720f3cd3523de00720e8c3d7282d073633c873107ae3d22062c2a101b2031426c8a7c837b026404f813f027a21a426041ab8b9a0fac14f82a3115e4aea034d38900d200da0d2c3f706220c1c14d411585f60bd413c40d7834a04540d580d705f62fba0d5c1a505fe035a0d2c40329fe081a0c9d4db06dd0456976872f022a14749d68389240d05a6a358540822b1cbc97694e902e5035e08a801525da05a4288949501ae2bfc6478c89057e30720b9d0b7235a45220b4c72f022b4bb463d811525da32546478511191213442e291f5020653f4420905d0a0a06942898c80822b045497693ad02e647d48aa819318e205a4a7e884d0f8a0c2c1ed8c1d0a0e2bfa0c9d2ed18f505ce9768a76822b144c9768c81022a4bb40b4c5111911045626e9155032647d408a84c125da4e1c1ef8439261a173c349851d02d205cc0d2cc9508f2323a0b9c5ef024505a621c896722ee369c7fd8dd90d3d048e7338fcb0946127c7ea81bd1f690476306884681e33c4c9fc8f0e81c747e4113916281af1a543498c18817f215c71481cd1d65023e349869516c5006e05f80010d16023c1f983e701e214cc9a682c70272082c03a8077003617ac06b80e31a35006e9a680f300021a2c1f381ff03f650040b9801b023a1f3452b411d80021aec6bc40f1840207f409283f303f610a403b806d1cf20b9468d824f00021a2c2d1859725d213f46da88eb0d2a26b2071c0e304f63642071c1fd052e09b423182668037347400d800d0415023e06b808f0cf20f5c6d040d787ce4be2047c3e70852110c04780bf823604ec003408f878e000434581ff04020b641f983e703f6040c1a5802900ee01e400d808f058e0dfc12793bf1359023e1e283c7073207fc10082d903fa21c42bb857906121064246401b9a3a4ff44758d2704fa347a00ac01b055e00b421580151a564eb42548de68037005415780f1067900562158015091a00bc05f801b22aa3734963401b817e10ac20880d723da0a7c04780ef045219043a481e70035035e05f842b08220be406b808f8426023c2c892a681af038c02480d702d20ad206bc0d701c702fc00a848d005e45742be85b911a1035e00a848d005e012488f9154817f45548fa8015091a00bc0d281ab0f4200dc15780bf296e1d248a2857f03760f0421040bf83560054246802f034a1e8401b82af0822108405f825a802b10ac157841126c600543178425041a084c2c8901924ea42e408a8123034a096c17c93bb009e15fc10c83790a2a1fbc1f84015a3ea0054309811d01c6035c32a81d1045100562158411041a084c2c892752172045400a816b11b1109607180d7128d023e10682132132023a210c57f0af60ec42704229885610440fd8229085610442c8895d22b90d4e03f8352817f02fc6bf441d852e06141364283886e0a7c14180e9082e07646f543f784ca0c2c13c4325864a4d9c104403188260fd46c5803101ca0fda0c6c731073606320cec19d080d1066145938104cd105636d83b107ae3f047ec8e75092a101e103840385f608da1fcc25311e50fde1f19244866f12743e38801066d0fa679a852d1e550f7615781d6800b0014a0643d9800a192a1e7c005079d00de002803686eb00141ba43d7800a532a1d8c0051ba10e960029426873f0014629439b800a33521c0c0051e050da60028a9686c30014710435d800a2e321adc00514d90d660028a7a86a700145024339800a343a19bc0050ae10cd60028d1686630014590432f800a3292195c00519bd0c960028cd8864300146834309800a2eba182c00515690c0e0028cfa85fb001464b42f7800a3422179c005173d0bc60028ace85df00145d342ed800a2e0a173c00515410b5e0028cf085ab001467442cf800a30b2161c0051515)) (q (ReplayFast.packedGroup 6 0x2cbc1fe890f02fe004c540801307320c8421d80530aea326c1dd80fb021902d6597803502a207dc05a817d083e03520bed00b02fe004ca7e83210a2232ca06ac76301bd02d680594fd064214445cc403585a20c840fe92ed062a272415e8b2f07fe07dc0be89e7205a247466b83190836113c3df87c10f6a1de480588151a5e53f48f18035016a1a3414e80d482fb0c8480b87c102fa335c9869415130106be1e48e2e82c7172410e40a18142058c4d341ad890e005c00c82cc8353071401b40bf90ae070c05f419d830a060c5f5419582ee00140ca419b8b3617c20cac0371d6a06260c483b907660aca0c4c265075e0a2a002c305000a0b020c3c52d1e5d05fe185938482cb0bfc1888bcc82a30c444db412da65e4e240c3411d8856173c0fe85b50e5e4f14122411389b61a0c153410384060d0469740ed8db6053206ccd7d05e502de1898296811b103ca0092030c560472004c10100120c4c016405b80fe00b2004d143001200c621689f280130024018809f03d6029433c83d70202016c915844b04a617f41d884890339016e01880a50cf215240048dbd21b500c6004829b20d210fc2a4808d081e016c05b80c701da00c470182fb044a088c105822a806308ec1198031047102de162814105920a84151810326ee04b434c8079016e256428784f10cf2105205bc2c90d3a312431986350a2a133c2bb83b1016e09d42de827f04660a2c1c3823880b7002414d8549011a103c02d81410d32094c4a48699074a0a6406c823b04ce0f64145826d08161e7c21190e681b34ff4950860a80b700242a492a116ea182c0804009a0d210fc2a4808d081e0a7c0b2805b00120b2c92680e504a617f46f5871d2802039412985ff01b205440ff81130129054614f82530bfa37ac45f800107621aec709405b881e1a2c9938637000200440068095064e22240a8860f00b622420b2c29f058a0b1c06c80ed0d16259c0008deb012a1c74357811382a20622046d069081e3ffc3a192c11a72242c2fd80e90a92239c2c98591041a05040b2808d087e07a40ee8939054623fc03c8557016f0fe470a8dd90e590236216873c804706fc74d8e9f1d3a3a840f283371d2d004e1498437098a424c49f906b0d5e02dc011805d0026023456e8311164502361498437098a424c49f906b0d5e02dc209802300ba004c04681d9018e2c9c2d785990f7a53f2046cb2506222b7a009c02300ba131421b9093127e0a7c171829308260314009807b22b20cf4825906b03b2031c358808d02262e840bf8cea8227131421b9093127e0a4c209906b03b2031c700408d898a10dc849893f0526104c83581d9018e16cc10582930046017414f843708261314849893f018a004c19e906b0d62076406382e3209601ec089817f199a172440a8777200e43046be803719de15d404685c082ff017414f82e3082606b489c839903a61a2c01b82c701c607b412586bb0bde0d3c3398e1682bb15d40f74113804601742628437212624fc14f82e30526104c062801300f6456419e906b03b2031c2d9840b1b4a044c5c38b91095e0e8489a41138526104c21b84c5212624fc83581d9018e00c62d9820a8047131421b9093127e0a7c171829308260314009807b22b20cf483581d9018e1abc05b80310226008c701815d04160bba0aece03041608e416b81af0655008e01183110465044e9b780370226380419c411382260bbc701820a822717240898e010655044e86087850ef22052018c4c5086e424c49f829f05c60a4c20980c5002601ec8ac833d20d6076406386af016e08d4123823b06620bc42d786930846044c9ae80950fc61f9c18c884929fa098c9b783690556060c0ae4013802600c20aed0070f560db408182210b9208d209dc26d22e608ca061c0c307e904c60cd81308247401c3df88cc823b45a4448405d8e5e00ce98f84290162112408e851100661a94289867929b64b440f283e520be1ce4a1e876902ba116447d8c46806702c42148449023a14441f294db263e4bb4054817f263a078c0ef811b0a26057433c805d08b217342f88593024600cc3058bfa824709dc5fd824d05bd017698e813b0236057497682550d4a19e498e846f08da09dc2fe85cb1bd2017447d90db1775017602e86db0d4a0be4091819f1fda125c7f3417f8852112408e851107ca02a4289850b0cf207bc2ba80f702fe11642368dd9257505fe289867904b619ac5fd415da0fe420208ec429032602a608e80f108524bb4054900325d61cbc376930725f2509405883e50a220e0c1c286a5006e0b8c0bf819505f20574773818515c506565a88b4505122ae20bfd3070e5e04f40ca415d8d4a05747a78f071d8a0be413892d11ded055e1f292f8823b03c4801872f260e144435288951e9d03c607880b101e202a498f842920be1bb48018383284a0b0c0ca922708ba19e4266834b0af632e2078c0a902ae400c38c811d07060f14220889102fe03c4161830715dd0476054842923da1cf40ab86df200604041838aef059e1e7c36a811c82af0e6480181a923da055c16741a9876a04020cac2db259a234a0bfc20305860d2ca0a836e815302a41e29149060a400c0bf9149076231d4425874b0eb20b020bfd14902fe176c11d8307263e2bba0bfc0a90732400c217844101e208ec1838aef053e0cf40098095213e) (q (ReplayFast.packedGroup 6 0x8c047cb9506222d52012c0a5233e008c0f2812303be07ac047850d0732455401280bb07861bb407640bb817606f418a898a837b106c4d59283174502ee4d08ac127da2e1a047c0a5233e008c0ef81eb091a023c001915501da0f0c3708b4b06222e12047c1df22aa12cc0ff80a50046079409181eb017637649b683cb0a1a1a7c04781bd0e3636dc14f945883ff08040ff82d8837b104c2e68357035606f421b9458837b2264395408f81fa023a05dc3c3014a123401181df03d602ec36d81879e76061c76c4023844219e40de82210046087445141bd804611c41108047024606f428b40238046088433c4023804608840f59113044d008e11086790246008c02388a308e208740dec4f31eba530c0a588fb21b62ee418a89ac804707ac0ef81230442089433c85cb044e01cc2a392e323ba41b4244939b0bfa23e4011809f043a04f40de808510c2452c1288232820b436c5d94023844207ac33c8227091241b403991dd0a52085c1cc904124aa008c0678104844f089c7958f3503aa3c72082c86121b604144d74233a1b623ec5d94227844e07b41038f18844f3ca40f18f1a844b164c44292e3129508860f2812307320884492850d044a4fb4113422b868a36ea113c31317e10896286841f21c64a0c3df900722e6342a111c5cb225212cc8c14221814a26ec05283111405066e2ca819a843b1444091421b86262b620f2c12303ae079409f883e842b077c09181cd0b9e42e421a92d9228d073609e9146824708541e28123060504ee1f48ed28247073405281df042a0f0c1e28123061e00b2091c02d051609948aa826d024604ea0e6c215078a073210ac1eb0202085401680a5043600241e3922704421b6c1d881d104463f84443821c8447081419a4221842a00b410d83c70012489c04c80a50202077c0f582950cf21b6c1d88e49276508767bb82711f11086e10a802d014a073210ac219025e085410d82190795086e09783528433002406c4215887600b4107c07f0795083624791d08417123c23e401b893e006a104c4a10035081e24e801a8117022c00d42058ace006a0fcc49b003507de24c801a83db125c00d41e9892a006a0f1c49300350756248801a83a7128c00d41d18cde006a078d07f01e1005600a80648397105c0fc418b853e062a035cd6700d504c6097813082d34a5c0b440538876014a0e1c12f07b906c609781d68353183c11e40cf8ba2033a0d3c3af07462f5a0bfc1d50432293a0bec31107ed05960d8811b04c20afa0b1c31106160bfc5d940a185920c4c050415980ea0baa0a8c1cb12ad053e287850d0059052ea6182c882131a1c2d24105820a04245a34105820a041c5e840a185f2032c74240898112006a047c6a50142023c742412b803619a47a4411da8c20472056c14b029e045a027c04f015a1912048c01b0cf2024208ec01b0ce21214048411783de06a2060c4ed09b603040a040e58cd2006a062c15910c902b607290950d31011602280732226045c20980ab015a144418f80c50051045e24485fd27f504361e781038026069207dc01b11da3c9a078d06323860b8a073c47900350366186831304f1035e1d880e681ab01fc16040c7818e0efc1dd83a91519031e1138e4a816b062415782e6812b024400d406ba0a2018201ac56f0037006c01a8ce6803703c400d85cf01f6036405a8b2f00d616040958cfd1bfa035c504406b81f602d45978815018e34bc0aa809501e2006c69994a7034e035467e8dfd1a4a2824623806b0ca9035600d80f1275a025420685cf023a04aa00dc01b012b02d459780fb01b2040a00dc0f10e5e03c498380f10036144435280d51e9d006e5ce80b5165e03ec6978155081a03c400d8cd7063a0f047d19148803703645518423016a2cbc07d840d01e2060c1d58a09229235dc36f8c47021a43043c387af06e20dcc18c825717f609646408095003621ba086c5c91a0103ee078872f085a03eca6d8cb681f71e0442680b50f3e2cba066c0cd281d03c606c82a901f6083c06b82f301e2335c086878502c64302086c0b5165e1de480588152042478c06382050d16413420340f181f602d4597820f01ae0bcc078820701b20aa4a0a8209081a0f0418e8d190f0a42fc10e40fb81b20aa405a8b2f025e50541ba40d981f64e0c06c86db26263d6207dc1d101b30364397810d01ae045a06cc0fb19ae02d4597840b0e5e0bcc08684230d2a408489c8841108e401c3d480d905ee05441e3936f040e122c11b415199ae02d459781f704120924192831b05610436004820481f71cbc05a8b2f001208146b8820f01520bd410340b581f64bac08680fb016a4d8c107807f01ba0c34102410d816a03ec9b1820f046e0aa404380af00fe0dd42dc8fff02a638ac120820481f700d407d810d05a903ee01a89fd016a0c347ff8c38816b02d410a803505aa00541798151016a00d416a80fb06520dd44818205060e08da0a8c2070cfa087207dc0b5041200d416a82150d264d9442387a9049210140a8820f080e03c4192823f0a6a1a9407d4151816a0c4c11b40fb8db64c4c7a540b581f61cbc05a40fb806a03ec4fe8035021b4cbc9c88c3881f704bc28b40b5816a145a06ac6930d2a311205ad32f006a4bac6718c390d2e4ef201ac16506160c5401a817f06424cbc5044035816a1f040a88035173a) (ReplayFast.packedGroup 6 0x1f6c025405b81ca3d0201cc901007203dc32e8071014a144c8fc826b0152016a01cc13f027a3c7c07b80a50a1e00dc7968ea31e82190c0978eff1d0a3b5413e82d3007202cc4178181046103de78f8f4103c63cb2022c4890bfa01141b340bf82fe02fc07b81ed1f6905fe7dd8fdf03c63f2a0bec3e125f505de0bb81f700363eda0bbce6903aa39820afc1e91fa504e62a89308826f172c69a854b08ce21ac6ce41358bde007600e81991c2904ce2f7822682634bac2db8d39026604c462041338b6e34e4185851e82634bac134412581ca3cd2090c1e91fb5047e6cf8d97003603aa087d1ef26121cb2081c0e51ce23f7c0fb8fd481f303e47368e5f040e39c207cc0f91f76074c7df40f98412006c7ef40c38186169207bc0bf1f7d03ce71a81ed1c6503ae71b81c31c69038601a8e3480a703ac181805b079e10c4029801302f9016e1b0805b0e6223c202dc3cf0206016a063c40f175502fe10381d51fa9026e9b180e90fdd00569c3802d002a016c002c6db000a05dc1d88ec0810f1b6c00281771d9501d614d802c80af0a7c217902d1055010629e8dd880570f848c94029862600ac04d82b503fa002c18a8265014200a4a0a902d17b100a605082bd0435002e01482b501420a7c00580410b9e0862020c1b107a206c40058137018e3a6a005c1b107a203dc01482b5014206c42868037025e010402b81b9086a048408f800b027244640248e7b11b215cc0dd4057808203dc01482b501420a7c0d8850d006e04bc15e8d4721e64a6c1009221034e06f426385731d9a38bc19f819c808303dc01482b501420a7c0d8812f00824f6c879929b244206e420b932b0e92143401b87df017d01060d8817f01ee00a405082ad056a0af421a8121023e173c2868037025e42e402088d90ae63c3402b84cb097e50b478781331e11015e0af804903750106097922101f2057a014c20f008206c41c0812f01c2015c9108e2f005201dc03a81211df23b3413d829704ce060c1364029808206c41c0812f00ae48840af80b91c5e00a40798037010e043a079c0b9025e13dc275892d0249015e097805b02620ab40d8838101ee003402b80f302be132c25f84c9285a3c3c7848f0d0267354c77540f381e6065202bc00d025e105c077928102bd0106107812f01c204c414f81b1070203dc168812f05d23a6c09a81331c5e39f42a384cb099248d402092631e163c3c7868ecd244a015c321852d1df2082c2a1944e81370c4c04d40f783a20f440e880f7006e02240d382151c5d03de0d3821503a204bc07b818700b606ba07bc1d107a2069c10a815f014203dc2f281d107a219e415a85b5034e085407984f309d6087421a885111b5087609781371d3646f40a540f783a20f4433c82b50b6a069c10a815f09e613ac1138d9324fe154407b4219886a4c7411641a783a2031a0bfc17f08ca0c3c0d34215825e07440574201862a08020f2c7011d3506c6015815b009a06c40dcc313062a0ad40508bf315b22d345f393050b66102c3c2900b0e26409420981b883bf39dc1038e6083a301340f241c3840e38c20b0c679044d04de18a8137020e080209bc31317e50136026815b260e0582026c15b009a2112001c00324fe1bec37c8f34809b056c98381c3017610a43b986db03a20134015812f1c7a26a409b917f222a3a1a0e1c0bb038610a43b9812f03be1b6c71e89a9026e502474341df885207463b981d08387056c2148773009a04bc97992cb02d61cf406e86db0176070c0e8c313033d070e0978e3d1e7626a488e850d09e6006c791415b84320192026c04d0af201940268579043101360ad82190099056e0268845025e15d4026802b078a07ac85b914925f2173432c8dd926da0f9c2f4903b04be382471193db1cca11cc0a5402f805e12320abc0bd03bd052e10a8e311c6e078c719404d82960134045867903a238da0a5c31517e9043e18a8264809b043c05082b5082604bc026410f805604bc36d81b9021e4104753410f82663a1c25b85470cf23c8c79781e31e89013621b895e8057013415a804d02c24c1c015404d809a00ae18a821900550286189830d062a2ee2026c04d03c9015611380510fa5013621a815b0022213c08f85cf21724ea40e1812f009a15e428682d9260e03f402a80a102ae0d9202ac773259a12f402a81dd1089028609780fd0d4a133c95480a0809b04bc21a93a9091a056c2e7810f0cf2087414f91ed081e45ec1138935009a13c40a5421d86260c3433c8bbf01ca039c7954215842a3c740f48f2a842b07e41048f1884030c4c5a641e5862a0c4c5fa41df89d6136a093c0b9222a214409341cd801a11ca0e4c013005906f67178f0d03923b320c3c08b01120a5a091c5b7005e4c64246403396aa00cc18989aa8067048c5b2803305ea2dca019c12316ca0c24019872f030d00ce184812316ca00cc0c3c30b1729048e1849307011d03b626782268177048c0118025013a028c1e383c503be07ac07690b722921cbc05d92f11bb245f4129845c81db048c0118025014a0f1c1e281df03d642dc8a480bb0cb22404246908d033e061a012c0230246077c0f58025017742dc4ad89010b26252a012c023024607ac01285b512b5009609180230a2e00941e2914f216e1cbc01992ac804b048c8a480238246077c0128023228e073410a91088047)))) (q (q (ReplayFast.packedGroup 6 0x4cc002415384460012091c1230009053e4ad80048293075c00241458336001202ec05d0009050e0f3800480d301a4002413d83560012097d319000904b60b980048243050c002411583320012089c75b000904364358004821745240024109a60e0012082d2f300090406a53800481ff52f400240f5937a0012077d2bf000903a69c4800481bf4be400240dda65e001206dc83f00090366894800481af42dc00240d58b960012063c5e50009030e2ba8004818315cc00240b78af2001205ac72f000902a62898004814f143400240a58be20012050c5ef0009027e2f68004813717a400240998bce001204ac5b7000902162da8004808b00140228511014a228c0b04045a34e001428880a5013e026400288bd027e24048368489010a259c022886111f60b24082409383e202ec0f7408d800a144c70280ec810f19fc06040838b9a001203ac03700df144400240659e823a0c26f8f1c80af001499780dd007e1f7c0028417053e16dc21b821312ba1d22027cf0d1d9a14b4785403f800a105c99a4013800a105c2db8013042100b604181128027001400980ef0efd005601f80048027001420b81fb265e037402b4009a5d600160098009037e00140378433002601d400481bf00ca0054016841701d2021c054873d296e0bf427781cb261e0fbc04686ed181e1dac1cb804f0241023600983b1001206fc03291250afe15ec77282fb083a0a42043c06f002600240df873108621b6c1d8857f0af63faa037c013001206fc050806f079a46aa037c42d00dd01ee32d807780a64202037c009037e01d400980c680a701cc05340138026040417d82fc802701d400a81c880130c14004801300a63ffc0d24053801201bc0298077073e1a943988ff50d723fba03bc0530026002400a802d11ce01bc39883b10db63fcc35c8ff880a7004c00a802d00a617ec473841701d2235c3d98e150c0e0fe2029c1a50013004c00a802d26c600dc8a18015002600b49b1803700121b6c1d880948027014c0028053002a00b414b807700260d2a03bc29705f60d62029c053001201d607a83070201014e0d2805301ae0c0c032835d048601d481a821e80eb090c032835d07360ab403a808d05d901d603283a50486005406f809280df02d403a8015005a021c972806f00ea195c043916300f6003400b93f325ca221c05a8015085a193433c8077005a026c16e850f028200dc1cf80ff000207048d985548137005401680750cae19e4043916300f646949f988870c9a01dc2878037073e131c7968ea30452140406d4087802a02d401680a905fa045403a8657016a005401680a924b6103c30880b50aba0054016807524b6103c04d8077181e021a05ac077016e030c05a91aa818702dc03a86570ce618140d240b7879e02dc03a865724b619346ba81a4816f0f4c03bc015005a01dc06c80a9016e0f0c0d285fb018502de03b80d9002a00b40548109002a00b403b807501b202a4398925b01aa042c05b8f6d050e395a06cc0d500ee01d432b83cf252224cc1e2826b208e006400683fa80ef01dc00a802d085a1dcc03a80090cae19e499990a10a1e0e7c1d88f4a80ef069403a8657002a00b403b92e50506043203bc015005a01dc009818c80ef00540168075110e195c838807b00ee07cc0a084c70519035e00a802d00260f3a03ad19f00e9035600a816d005901d603a8100816f1cc4145810b27f2539a03fc9670c9901d633c801500fe38b41388e2b0c6243a43398e3b0d6e01d471c407f8cf20054143827b1dd218c487486731e021adc77f8075829e259a032c075002b00540ad80b6802b01fc00a81bf084100560328015062609b200ac12f0029019603280d506020bf206ac0d70dda303c2e8812f00fe085c0df80d501b210447ff8355057207649ed8159024d035603f81bf01a9035e0df807f025a035606b80d4825b06fc03f8065085a379a089ce2926a606f2050c3b707560cba041c083037a071c0e740958d4a0e7c7a540818a4a252a035c0a10291007e00f90c302be1cc490a83e31aa1007e86181a30b9615d42f6801f010202ec4ec8dbf1296010c25d859f06ee01ac25b81608103007c86185ed0aea068c0f983c3078a19e403080810aea07bc2e5894b012a167c47b8376810315d40d181ef03e60f0c1e2801f00c250f40c0401f8aea14440d1801f03de1ce4040401fa18617b42ba85cb034602ec25d813d013e27646df894b0b3e14941bb801f098102060d186790aea430c28885ed028a07cc0f7809507860f140bf8181002e0034a1e807903f604b40a98163085e044c04041638d4a03e417c827502c622320c0d1dd181d05fe1c1917082ef074c00d8fc282cb077c737415f878a1cc20a2c4bb0db5034e5088693040600b40698a110d2600b485b872f22924e0c98f90ff0db6473c7fb40d3939e03f435280d30e5e3a52090c1a3223d02060b288a90aa20202086c0130185024e2e4809281bb4e2406e40e781ce3f22084c14500a502ce0bb8fbd02be39ba043c3b10afe02cc04340c380a60f2a059c57b060902361ae903480df004c04640638186042202dcfc3024239da025c1ad0c12121201cd19f007201bc02d80a50a26143c01b804b0cba47e4135876d01523c4408681888097016c7a0813d1d46029428780370992240477f8f2d1e6e018c69b879d0ad2) (ReplayFast.packedGroup 6 0x67c03383c5018603b48d2860a80d3030c0344067818607cc033806981da154c0854067818607cc0fa814700a3014405a800912d1019605d81f080c70344046405981060292029c1310919012e036812680830b2415d89ce8073043400d4019819643d2006c019001a11cc237860109ce48da010c569006e034c4cb401fa63e007612780d6802f02dc33c40158002145a008c0110cbe4204006846e802302142738138800f030c07784870bfa0732000c0a90cf2001c000801100f63d0a003c0a900de001c236822700020044054806f000e11b40508015002e012c7388fbf03d23f5200bc0a1015201bc003846d00020d8c01c4001802202a403780011e910046054806f000e11b400b800112ce007403486b90021007603791c0802f02a400b86bb007203e4050807b010d005e35d80a9002e028403991f2802f1ae47fa40159c0e3fba008cfc703c63f72003c01f0106001c2fe80110e560f84054806f003a19e41f589490d4a36ac02c80170136009c00a80d70bfe01042d28053114a11bc0a0826f00de1a94031802118f5018e037830b00ca313a02cc5ff0bfa01bc054835f09124c2484094bf026d005e04090a911460572008c06f0152028400080690cf247cc02c803500e9001e00380a10021001e003809b002301ec008400781523854003811b00de005c858801d003210dc0418601003e019c008814120960fbc1f283f300c614f42934067a0da47bc17183f30aa1001e054867923ba0044050800701f5004600380a902c1001e041801f00de02a4237800f001a42c400391dd0022169404d8066802302a4037846f0022180429380670a7a04d2033c0a900de228c0b490a91c0a019c081407b803e02a403d40779b3e07b46cd4069803e02a403b4065803e019405480f700d2078c35b8f2080d339fc26f8f1880a7031c04d800f001a136ca34401f8152007c06380bf027e0354029949b013202ca029c01f0132031c029401b81d6006c10481d31e35007e00f80a90cf2026c04f8053817e04fc054816502ee3f941048fbc803f02a400f8053014219e405f813f0152016e7a481111c81014e09f80bf015202440a281570c0e17fc03780bd01522324242807d273640ec054813f017e03ca00fc1190226168405f813f0152007c050814b0a76050a025c6bb00b5007e00f807501fe044c05f813f015203e4076804b12f647bc35b8228809702a405f813f01da41b403780ad01f201d42a68117009205d40bc80dd005a045c1a48068803f03fc08980bf027e01bc054811f014a02b4076811d0126007c4bd804a803f02a405f813f01da41b4037854d003e045c0f980530795024e05480bf027e03b4836806f015a16840ad854d022e07cc029843f012624c20adc13f00de02b4293411d8c02148c08e411f817e04fc05480a1023e18240778086823f030c05080bf027e02a42938019090e021e799808703c607e473040ff81fe0466054867881ff02a40378967017e04fc07f8485029503fe054806f0002029408985a1017e04fc07f814a8227169408980bf027e02a433c811e8227169405080a90cf2385c05480e48223082479340bf80de02a494b408d9c6e3cd40fb8f2a810f39dc0f48fc28037006c07540018142026434586790222023428b896700b20004043848502b6152c11780be811b145c0888679014202643458967010e0234000815b090a42042a6811727a203743524111814219e44848967021b122411340f381d6006c0e982090225006e79a801b1e39034607981d303f23ca2023c6530215009605386790186009401e8477044d009601280c3008e281c934882081570214061814e80e7081c35c8fc480ab02d40584045810a145a01ec03d01a2030c039809d02c100f606180bb007a010c0f880a3008a154c8d380e50cf5011605186790176028c0618054807b030c02280ab0966132c0868f2b037e14a406180bb01a2076c0af803d0e063ec201ec1bf0a52030c05d80d103b6057c402804501561c0c76481631f0a0a0401e81111ede030c37c86ff1fa23f4c7e7863b023100f601e861b0f261f4410641638186076c0df8529017603440af870320e6533a0afcf951f2e3e6419b8ec6821b030c02280ab096602ec0af810d1e15054e1a886da821b030c0a984b30219057e0618045015612cc2658f2a8233472c08c410d8ab61c643818fcd0dfe1ad47e791cb1f95034608680c3008a034405d8f0a821b49a4061804501a23cac38192690186011406880471f9212fc50386ff1f9d03460238073095a02aa066c0cd0fc61fac80387810455031609784b1186d02fe061814c8127030c06a8045034207cc049801f287a057c0864053808a03e40ee80590c463d7c821834702de059c1a6863f00d2400406283f30352014a034d0db05f1014e2418053291e05f46c7404b808a016404981f30e7203e40df8487090a03442fe886d009601a4a47817d0106043a025c4850bfa21b43038487001a00640bd81fb012a03740258099017d057e05a83ca82bb040c8f986bb0d6e3f5c0fb8e7280b301140768169008a03b484886a502060be402c82de817f0b7c17c4059813e053c02286a502060be41888058810302fc35d8fdb1fca07547e140058102001209bc1370009056e2338004826b04d4002401d803a0012098c131000905660ae80048267)) (q (ReplayFast.packedGroup 6 0x4e020806c8023013c00380010042003e00780468013029c0154007842e000c008801d00aa001c07280350036505a003c2170006004400e8007000201540538009016a042c06b86e922ee3abc3498b328023002405a802f016a000410b8017002100260068001008d001e03681bf0ad2061400c8003030a01540df82171dba021c7554001804e000402980090ad2061400980070033000c02a82170032021c00d40138002014c00481850ad2009c10b81b700323b72004c009004e004a010c0a7006d006e0508e9e803302847684013809e2a72000c009004e000401b8fff0191000600680090026000c02a80011d56028474f8035014e33b433e8c7b086e02540018ced0cfa31ec03f80551d56028474f81fb0d2601747518c3f045e015c8c781e51d4d00060048013004e085c033807700420224000807900860cb40048027005a156c37683d08027000c0138055042e036c01f8121272a1b6c027888d1e963a9c7ac80a1003201dc05c8001011a0712005c0810015003600180550b9213ea003c003218603d400680530dbe1aa42b480068017028471a400380062ce4004800b009e014461e401180a22bba005c00316720024008801300150046004804f009a31e2001c00300b63152001c003002200dc00d83bd083e017c685401b800600c41018217016a005c00d403180ca33aa00dc217003a000c0088037040600c400d803d03063b74038803a807b019466d403b80fa00ea00dc037218601b40c2801b1db900c600e80751d55006e07a83850061005e09e8059021610b4207891303b201cc037806906f64bf2008c04f000601940154003814e00f40018005009200140278a9a800719e40928035040a01b4042804b008a139c03d8063155a03946d080110036053400180168097009455640478436011a000c0010095001e0038046811b000481e408b819a011a044c001024d002e0058046805300a40234087800206d2041c089008d0206000817080ff00040c5403b8076011a03ec001246901ee04188f880ef00049ed40759232011a039c62d008d01c600081b280df00043e5406d80021232035c771008d01a600092aa80cf00048794065a7da011a030cdbb008d01766c3804680b735c40234059810642d202ac107008d01461868046809f0c54023404d8602011a00dc083010a018c00d854d250901260238001011202bc72080a101c1011e02380b5085a536c0008047001202d4007890c808f00045018311000226ea022c6790035010e06080e50cf202847a440418106039433c8205021e039a01ec0a7002b02d400a402f814e005200bc027002d000e001825c8057003c6764027800203a400780608047003c0c94021812a20c200ec0010251006634a8a62802f07bc47b817a802b19e4095400d8106009a003c5c7020e50443fd87890b1a4d3a002c017001a02dc050800500b602dc00340058142003405b80051c8100360f08014800b3d240fc8f328007001400a8019099602ec41080031ee600340008019002a02ec265882103e207fc001800501061b0c9448719091a1bac04f84b30b4a013c09d83330e0647ca002c00f0002005400c80a3099602ec0f88821000605240ff809d001a00f423b8153000a05ec1a1800f0e360fd447f806a8033006423b803d2225006600680150002026404f8517004a12348cf813b02a204cc03b806509ce1a8200ac0a1001b0074000800d096602dc011848c801b000400e8015010a006401081eb018e00ac2618dd9245201c41f6800c8057007433c911301f5008e79f8f330a5a3b72010c015003f021402c4019822a000400c800f004600742468123013607c4021801f220224040a8865927ae4ab439186850dde0e349218508803f007400c809b0b22123402284b302a2003c011919f004e3dcc4104019803a020c05280d9233e00643928027072a3764261801e8033240400c401f816e03ea00ec0c3007a04bc23b8c36803303ec70a84c2801f015400c83c5001e04b200cc019014210a49bc801d003e00840f580b08043006405080b7001e050c36d80a100423d1479781f91c81008687f819f0116390200fc01700310076037805d003202dc28b401980ce003c00c91430012035c0a78109224202140008255091a013407e80210081006605a800f003203b405883c5085a037c09683e501e100660858019000219e4053801d078a07cc1c581f5001e00bc8f6855d278201fc1b5806901fa01b200cd17d001f014433c8001001201442658047078e0f1400f800f014e01fc9fc80d50092067c00c80d7085a037c8ba802b1c290066084911905f20062024c0510996011c1e383c5003e003c9fe93f90e3e013487f401f8cae45948b1943d02b1003e0288047078e003c00f92cd016a029c0618123018a03f425e8392803f014405a801e808f014402380090092014406184cb03e607d40cb914302f5012602886730c62030c26581f30346038c053807f278207d40c7816b009200c4034806d84e6067c00cc0191d2501a672782f880a30144033c0bb00a9014603480c300ce0644028810480cf01340008067078e01a491580ab00da034c4c6406d8cd61b6c87f8f7b050e39d2034c04d00da01a40ac8067018603b41e280ab078e4c3c00091a5073228442d7810902aa4b4438f89b126b226ca036c067078e) (q (ReplayFast.packedGroup 3 0xc00281bf00aa085c01a80830016006a003c001016a0014006800f19d90006002800d001e00040178cec8003003c0008203042e016c0178007003a005c6274007800601547554005809e003c0088009000e003c008802b01ca00140018217002a007421b80130cf2009406780f3012e018a00ac00300aa4902008c003000e015410b802101ca0284008801d2481004607282170006015421b80130cf2033c7508039012e02040314007800e00bc01b4007801e001c015400f8002000c04586b70002000c02a85c900d64c5c1ea87f30f160182003c005003d00060278011000e000400780151449003e0278001001d) (ReplayFast.packedGroup 1 0x10066000c08580b50856040405883850045000e0008029011d00060008007014e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32395 : (runProg 6 (evenMask 217) (s32395,get4 s32395 0) p32395).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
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
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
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
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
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
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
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
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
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
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4089 := (m.poolC true [11, 38] [16] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4217 := (m.poolC true [14, 37] [16] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4261 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4437 := (m.poolC true [25, 38] [16] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4481 := (m.poolC true [26, 38] [16] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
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
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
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
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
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
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6329 := (m.poolC false [15, 53] [12] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6337 := (m.poolC false [15, 57] [12] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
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
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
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
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h24 h42 h56 h60 h62 h64 h80 h84 h103 h104 h106 h120 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u40 := (R u104 Z2030 104)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s32395 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3726,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u109 (R u93 Z664 93) 109),(R Z4851 u103 103),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1505 29),(R (R Z5382 u84 84) u103 103),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2508 113),Z6590,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z139,(R (R Z4095 u42 42) u106 106),Z139,Z139⟩,⟨Z998,Z4981,Z998,Z998⟩,⟨Z1800,(R (R Z5544 u42 42) u106 106),Z1800,Z1800⟩,⟨(R u113 Z2714 113),(R (R Z6939 u16 16) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z299,Z4326,Z299,Z299⟩,⟨(R u56 (R u24 Z1211 24) 56),Z5109,(R u56 (R u24 Z1211 24) 56),(R u56 (R u24 Z1211 24) 56)⟩,⟨Z1996,(R (R (R Z5761 u42 42) u103 103) u106 106),Z1996,Z1996⟩,⟨(R u60 Z3068 60),(R (R Z7419 u16 16) u80 80),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨Z513,Z4741,Z513,Z513⟩,⟨Z1394,Z5241,Z1394,Z1394⟩,⟨(R (R Z2292 u106 106) u124 124),Z6242,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨Z3458,Z7582,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3774,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z750,Z4908,Z750,Z750⟩,⟨(R u29 Z1564 29),Z5431,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2528 49),(R Z6706 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z180,Z4151,Z180,Z180⟩,⟨(R u93 Z1076 93),Z5007,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1834,(R (R Z5591 u42 42) u106 106),Z1834,Z1834⟩,⟨(R (R Z2782 u120 120) u126 126),(R (R Z7076 u16 16) u80 80),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨Z343,Z4387,Z343,Z343⟩,⟨(R u93 Z1287 93),Z5133,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2107 u42 42),Z5990,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u127 Z3254 127),(R (R Z7449 u16 16) u80 80),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z547,Z4772,Z547,Z547⟩,⟨Z1418,(R Z5277 u103 103),Z1418,Z1418⟩,⟨(R u109 Z2324 109),(R (R Z6326 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3524,Z7715,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3873,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z894,(R (R Z4930 u42 42) u106 106),Z894,Z894⟩,⟨Z1645,Z5458,Z1645,Z1645⟩,⟨Z2575,(R (R (R Z6792 u16 16) u64 64) u80 80),Z2575,Z2575⟩⟩,⟨⟨(R u65 Z233 65),Z4217,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1131,Z5061,Z1131,Z1131⟩,⟨Z1858,Z5619,Z1858,Z1858⟩,⟨(R u49 Z2901 49),(R (R Z7199 u16 16) u80 80),(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4517,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1341,(R (R Z5173 u42 42) u106 106),Z1341,Z1341⟩,⟨Z2220,Z6066,Z2220,Z2220⟩,⟨Z3327,(R (R Z7474 u16 16) u80 80),Z3327,Z3327⟩⟩,⟨⟨Z567,Z4799,Z567,Z567⟩,⟨Z1440,(R (R (R Z5320 u42 42) u84 84) u106 106),Z1440,Z1440⟩,⟨(R u45 Z2384 45),Z6386,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3615,Z7756,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4002,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z979,Z4954,Z979,Z979⟩,⟨Z1712,Z5512,Z1712,Z1712⟩,⟨(R u113 Z2616 113),(R Z6847 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z283,(R Z4270 u84 84),Z283,Z283⟩,⟨Z1193,(R (R (R Z5081 u42 42) u84 84) u106 106),Z1193,Z1193⟩,⟨(R Z1945 u40 40),(R (R Z5688 u42 42) u106 106),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u60 Z3009 60),Z7346,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R Z481 u42 42),(R (R (R Z4623 u42 42) u103 103) u106 106),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1360,Z5211,Z1360,Z1360⟩,⟨Z2242,Z6142,Z2242,Z2242⟩,⟨Z3375,Z7495,Z3375,Z3375⟩⟩,⟨⟨Z600,Z4821,Z600,Z600⟩,⟨(R u93 Z1484 93),(R (R (R Z5345 u42 42) u84 84) u106 106),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),Z6518,(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩,⟨Z3654,Z7820,Z3654,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3739,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z714,(R (R Z4861 u42 42) u106 106),Z714,Z714⟩,⟨(R u62 (R u29 Z1509 29) 62),(R (R (R (R Z5390 u42 42) u84 84) u103 103) u106 106),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u113 Z2512 113),Z6638,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z159,(R Z4126 u84 84),Z159,Z159⟩,⟨(R u24 Z1002 24),Z4985,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R Z1814 u103 103),(R (R Z5552 u42 42) u106 106),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R Z2731 u125 125),(R (R Z6944 u16 16) u80 80),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z310,Z4335,Z310,Z310⟩,⟨(R u24 Z1215 24),Z5117,(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨(R Z2001 u40 40),Z5774,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R (R u60 Z3075 60) u64 64),(R (R Z7434 u16 16) u80 80),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨Z524,Z4746,Z524,Z524⟩,⟨Z1404,(R Z5250 u103 103),Z1404,Z1404⟩,⟨(R u45 Z2298 45),Z6278,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3464,Z7615,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3829,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z773 u80 80),(R Z4913 u103 103),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1581 93),(R (R Z5436 u42 42) u106 106),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2532 49),(R (R Z6764 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z189,(R Z4159 u103 103),Z189,Z189⟩,⟨(R u93 Z1088 93),Z5023,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1846,Z5599,Z1846,Z1846⟩,⟨Z2787,(R (R Z7080 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨(R Z350 u103 103),Z4427,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1307,Z5142,Z1307,Z1307⟩,⟨Z2189,Z6010,Z2189,Z2189⟩,⟨(R u127 (R Z3260 u125 125) 127),(R (R Z7454 u16 16) u80 80),(R u127 (R Z3260 u125 125) 127),(R u127 (R Z3260 u125 125) 127)⟩⟩,⟨⟨Z554,(R Z4776 u103 103),Z554,Z554⟩,⟨(R u60 Z1422 60),(R (R (R Z5285 u42 42) u103 103) u106 106),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u45 Z2331 45),(R (R Z6337 u16 16) u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3566,Z7721,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3877,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z926,(R Z4938 u84 84),Z926,Z926⟩,⟨(R (R Z1656 u80 80) u88 88),Z5467,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u49 Z2588 49),(R Z6805 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z249,(R Z4224 u103 103),Z249,Z249⟩,⟨(R Z1144 u88 88),(R Z5065 u103 103),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u104 Z1862 104),(R (R Z5632 u42 42) u106 106),(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R u113 Z2934 113),Z7258,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4527 u42 42) u106 106),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1347,(R Z5195 u84 84),Z1347,Z1347⟩,⟨Z2225,Z6086,Z2225,Z2225⟩,⟨Z3335,(R (R (R Z7478 u16 16) u64 64) u80 80),Z3335,Z3335⟩⟩,⟨⟨Z574,Z4803,Z574,Z574⟩,⟨(R Z1460 u84 84),(R Z5328 u84 84),(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R u45 Z2397 45),Z6410,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3632,Z7776,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4023 u42 42) u106 106),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z984 u84 84),(R (R Z4959 u42 42) u106 106),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1751,Z5521,Z1751,Z1751⟩,⟨(R u60 (R u56 Z2645 56) 60),(R Z6855 u64 64),(R u60 (R u56 Z2645 56) 60),(R u60 (R u56 Z2645 56) 60)⟩⟩,⟨⟨Z287,(R Z4277 u84 84),Z287,Z287⟩,⟨(R Z1198 u88 88),Z5089,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u104 Z1953 104),Z5712,(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R u127 Z3042 127),(R (R Z7398 u16 16) u80 80),(R u127 Z3042 127),(R u127 Z3042 127)⟩⟩,⟨⟨Z491,(R Z4632 u103 103),Z491,Z491⟩,⟨Z1377,Z5223,Z1377,Z1377⟩,⟨(R u60 Z2252 60),Z6158,(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨Z3385,Z7516,Z3385,Z3385⟩⟩,⟨⟨Z607,Z4829,Z607,Z607⟩,⟨(R u93 Z1489 93),(R Z5354 u84 84),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u104 Z2472 104),Z6534,(R u104 Z2472 104),(R u104 Z2472 104)⟩,⟨Z3677,Z7830,Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3760,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z720 u80 80),(R (R Z4869 u42 42) u106 106),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1529 93),(R (R (R Z5398 u42 42) u84 84) u106 106),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2516 113),Z6658,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z164,Z4132,Z164,Z164⟩,⟨(R u24 Z1006 24),(R Z4994 u103 103),(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1820,(R Z5560 u103 103),Z1820,Z1820⟩,⟨(R u56 Z2746 56),Z7017,(R u56 Z2746 56),(R u56 Z2746 56)⟩⟩,⟨⟨Z321,(R (R Z4341 u42 42) u106 106),Z321,Z321⟩,⟨(R u56 (R u24 Z1219 24) 56),Z5121,(R u56 (R u24 Z1219 24) 56),(R u56 (R u24 Z1219 24) 56)⟩,⟨(R u104 Z2071 104),(R (R Z5796 u42 42) u106 106),(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R Z7439 u16 16) u80 80),(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩,⟨⟨Z536,Z4755,Z536,Z536⟩,⟨Z1409,Z5259,Z1409,Z1409⟩,⟨(R u109 Z2313 109),(R (R Z6298 u16 16) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3491,(R Z7629 u64 64),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3855,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4921 u84 84),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1591 93),Z5445,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2552 113),(R (R Z6783 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z193 u84 84),(R (R Z4164 u42 42) u106 106),(R Z193 u84 84),(R Z193 u84 84)⟩,⟨Z1101,(R Z5031 u103 103),Z1101,Z1101⟩,⟨(R u104 Z1850 104),Z5603,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u127 Z2831 127),(R Z7169 u64 64),(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩,⟨⟨Z354,(R (R Z4444 u42 42) u106 106),Z354,Z354⟩,⟨Z1323,(R Z5157 u103 103),Z1323,Z1323⟩,⟨Z2209,Z6030,Z2209,Z2209⟩,⟨(R (R (R Z3316 u120 120) u124 124) u126 126),(R (R Z7459 u16 16) u80 80),(R (R (R Z3316 u120 120) u124 124) u126 126),(R (R (R Z3316 u120 120) u124 124) u126 126)⟩⟩,⟨⟨Z558,(R Z4786 u84 84),Z558,Z558⟩,⟨(R u60 Z1426 60),Z5298,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u45 Z2338 45),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3578,Z7734,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z3946 u42 42) u106 106),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z932 u84 84),(R Z4942 u84 84),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5475,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2602 113),Z6815,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z265,(R Z4254 u84 84),Z265,Z265⟩,⟨Z1148,(R Z5073 u84 84),Z1148,Z1148⟩,⟨(R u45 Z1873 45),(R (R Z5656 u42 42) u106 106),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u62 (R u60 Z2947 60) 62),(R (R Z7300 u16 16) u80 80),(R u62 (R u60 Z2947 60) 62),(R u62 (R u60 Z2947 60) 62)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4564 u42 42) u106 106),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1352,(R Z5199 u84 84),Z1352,Z1352⟩,⟨Z2232,Z6102,Z2232,Z2232⟩,⟨Z3351,(R (R Z7483 u16 16) u80 80),Z3351,Z3351⟩⟩,⟨⟨Z581,Z4808,Z581,Z581⟩,⟨(R (R Z1464 u84 84) u124 124),(R (R Z5332 u84 84) u103 103),(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨(R u127 (R u109 Z2420 109) 127),Z6430,(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩,⟨Z3639,Z7780,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4052,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u24 Z990 24),Z4968,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z1761,(R (R Z5525 u42 42) u106 106),Z1761,Z1761⟩,⟨(R (R Z2675 u120 120) u124 124),Z6869,(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z291,(R Z4292 u84 84),Z291,Z291⟩,⟨(R u24 Z1203 24),Z5096,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u104 Z1962 104),Z5720,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u60 Z3054 60),(R (R Z7405 u16 16) u80 80),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z502,(R (R Z4655 u42 42) u106 106),Z502,Z502⟩,⟨Z1383,(R Z5227 u103 103),Z1383,Z1383⟩,⟨(R Z2264 u42 42),Z6178,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z3422,Z7533,Z3422,Z3422⟩⟩,⟨⟨(R Z614 u80 80),Z4838,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u93 Z1494 93),(R Z5364 u84 84),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R Z2484 u80 80),Z6554,(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3684,Z7840,Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3764,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z745 u16 16),(R (R Z4884 u42 42) u106 106),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1553,Z5422,Z1553,Z1553⟩,⟨(R u113 Z2521 113),Z6674,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z172,Z4143,Z172,Z172⟩,⟨Z1042,Z5003,Z1042,Z1042⟩,⟨Z1827,Z5587,Z1827,Z1827⟩,⟨(R u62 Z2754 62),(R (R Z7069 u16 16) u80 80),(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨Z331,Z4374,Z331,Z331⟩,⟨Z1254,Z5129,Z1254,Z1254⟩,⟨(R (R u104 (R Z2080 u103 103) 104) u120 120),Z5954,(R (R u104 (R Z2080 u103 103) 104) u120 120),(R (R u104 (R Z2080 u103 103) 104) u120 120)⟩,⟨(R u127 Z3242 127),(R (R Z7444 u16 16) u80 80),(R u127 Z3242 127),(R u127 Z3242 127)⟩⟩,⟨⟨Z543,(R Z4768 u84 84),Z543,Z543⟩,⟨Z1413,Z5268,Z1413,Z1413⟩,⟨(R u109 Z2318 109),(R (R Z6313 u16 16) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3500,Z7699,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3863,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4925,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u127 (R u93 Z1595 93) 127),Z5454,(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R u113 Z2556 113),(R (R Z6788 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u65 Z221 65),Z4194,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u24 Z1108 24),(R Z5057 u84 84),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1854,Z5611,Z1854,Z1854⟩,⟨(R u56 (R u24 Z2847 24) 56),(R (R Z7193 u16 16) u80 80),(R u56 (R u24 Z2847 24) 56),(R u56 (R u24 Z2847 24) 56)⟩⟩,⟨⟨Z380,(R (R Z4486 u42 42) u106 106),Z380,Z380⟩,⟨Z1330,(R (R (R Z5165 u42 42) u103 103) u106 106),Z1330,Z1330⟩,⟨Z2214,Z6046,Z2214,Z2214⟩,⟨Z3320,(R (R Z7470 u16 16) u80 80),Z3320,Z3320⟩⟩,⟨⟨Z562,(R Z4790 u84 84),Z562,Z562⟩,⟨Z1430,(R Z5316 u84 84),Z1430,Z1430⟩,⟨(R u109 Z2364 109),Z6366,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3594,Z7748,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z3986 u84 84),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z941,(R Z4946 u84 84),Z941,Z941⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5483 u103 103),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2612 113),Z6839,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z276,(R Z4261 u84 84),Z276,Z276⟩,⟨Z1167,(R Z5077 u84 84),Z1167,Z1167⟩,⟨(R u109 Z1917 109),Z5667,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R (R Z2994 u124 124) u126 126),(R (R Z7304 u16 16) u80 80),(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨Z465,(R (R Z4595 u42 42) u106 106),Z465,Z465⟩,⟨Z1356,(R Z5203 u84 84),Z1356,Z1356⟩,⟨Z2238,Z6118,Z2238,Z2238⟩,⟨Z3359,(R (R (R Z7487 u16 16) u64 64) u80 80),Z3359,Z3359⟩⟩,⟨⟨(R Z591 u16 16),Z4816,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u29 Z1473 29),(R Z5341 u84 84),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R (R Z2456 u40 40) u64 64),(R Z6446 u64 64),(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩,⟨Z3645,Z7784,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4088,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u24 Z994 24),Z4973,(R u24 Z994 24),(R u24 Z994 24)⟩,⟨Z1770,(R Z5534 u103 103),Z1770,Z1770⟩,⟨(R (R (R Z2679 u84 84) u120 120) u124 124),(R (R Z6886 u16 16) u80 80),(R (R (R Z2679 u84 84) u120 120) u124 124),(R (R (R Z2679 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z295,Z4316,Z295,Z295⟩,⟨(R u24 Z1207 24),Z5105,(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨(R u104 Z1966 104),(R (R Z5732 u42 42) u106 106),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u60 Z3061 60),(R (R Z7412 u16 16) u80 80),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R Z509 u106 106),Z4736,(R Z509 u106 106),(R Z509 u106 106)⟩,⟨Z1389,Z5237,Z1389,Z1389⟩,⟨Z2286,Z6210,Z2286,Z2286⟩,⟨Z3452,(R Z7551 u64 64),Z3452,Z3452⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4842 u42 42) u106 106),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1501 29),(R Z5368 u84 84),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2498 49),Z6574,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3718,(R Z7850 u64 64),Z3718,Z3718⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3733,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z671,(R (R Z4852 u42 42) u106 106),Z671,Z671⟩,⟨(R u29 Z1506 29),(R (R (R Z5383 u42 42) u84 84) u106 106),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2509 113),Z6594,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z141,Z4100,Z141,Z141⟩,⟨Z999,Z4982,Z999,Z999⟩,⟨Z1811,Z5545,Z1811,Z1811⟩,⟨(R u113 Z2719 113),(R (R Z6940 u16 16) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z300,Z4327,Z300,Z300⟩,⟨(R u24 Z1212 24),Z5110,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R Z1998 u40 40),(R Z5763 u103 103),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u60 Z3072 60),(R (R Z7420 u16 16) u80 80),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨Z518,(R Z4743 u103 103),Z518,Z518⟩,⟨Z1395,Z5242,Z1395,Z1395⟩,⟨(R Z2293 u124 124),Z6254,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3460,Z7583,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3823,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z767,Z4909,Z767,Z767⟩,⟨(R u29 Z1565 29),Z5432,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2529 49),(R (R Z6716 u16 16) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z182,Z4152,Z182,Z182⟩,⟨(R u93 Z1077 93),(R (R Z5014 u42 42) u106 106),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1838,Z5592,Z1838,Z1838⟩,⟨(R Z2783 u120 120),(R (R Z7077 u16 16) u80 80),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z347,Z4388,Z347,Z347⟩,⟨(R u93 Z1292 93),Z5139,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2121 109),Z5994,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u127 Z3255 127),(R (R Z7450 u16 16) u80 80),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z548,Z4773,Z548,Z548⟩,⟨Z1419,(R (R Z5278 u42 42) u106 106),Z1419,Z1419⟩,⟨(R u109 Z2326 109),(R (R Z6329 u16 16) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3546,Z7716,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3874,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z906,Z4931,Z906,Z906⟩,⟨(R (R Z1653 u80 80) u88 88),Z5459,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u49 Z2578 49),Z6799,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u65 Z239 65),Z4219,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1140,Z5062,Z1140,Z1140⟩,⟨Z1859,(R (R (R Z5625 u42 42) u103 103) u106 106),Z1859,Z1859⟩,⟨(R u113 Z2921 113),(R (R Z7200 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u1 Z408 1),Z4519,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1343,Z5178,Z1343,Z1343⟩,⟨Z2222,Z6074,Z2222,Z2222⟩,⟨Z3328,(R (R Z7475 u16 16) u80 80),Z3328,Z3328⟩⟩,⟨⟨Z568,Z4800,Z568,Z568⟩,⟨Z1442,(R Z5321 u84 84),Z1442,Z1442⟩,⟨(R u45 Z2386 45),Z6390,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3618,(R Z7758 u64 64),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4012,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z980,Z4955,Z980,Z980⟩,⟨Z1735,(R Z5513 u103 103),Z1735,Z1735⟩,⟨(R u113 Z2617 113),Z6849,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z284,(R Z4272 u84 84),Z284,Z284⟩,⟨(R Z1195 u88 88),(R Z5082 u84 84),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R Z1946 u40 40),Z5708,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R Z3025 u63 63),Z7347,(R Z3025 u63 63),(R Z3025 u63 63)⟩⟩,⟨⟨(R Z483 u42 42),(R (R (R Z4624 u42 42) u103 103) u106 106),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1368,Z5213,Z1368,Z1368⟩,⟨(R u60 Z2248 60),Z6146,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨Z3378,Z7496,Z3378,Z3378⟩⟩,⟨⟨Z601,Z4826,Z601,Z601⟩,⟨(R u93 Z1485 93),(R Z5346 u84 84),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R (R Z2461 u16 16) u40 40) u64 64),Z6522,(R (R (R Z2461 u16 16) u40 40) u64 64),(R (R (R Z2461 u16 16) u40 40) u64 64)⟩,⟨Z3671,Z7821,Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3756,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z715,Z4862,Z715,Z715⟩,⟨(R u62 (R u29 Z1510 29) 62),(R (R Z5391 u84 84) u103 103),(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u113 Z2513 113),Z6642,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z160,(R Z4127 u84 84),Z160,Z160⟩,⟨Z1003,Z4986,Z1003,Z1003⟩,⟨Z1815,Z5553,Z1815,Z1815⟩,⟨Z2734,(R (R (R Z6945 u16 16) u64 64) u80 80),Z2734,Z2734⟩⟩,⟨⟨Z314,Z4336,Z314,Z314⟩,⟨(R u56 (R u24 Z1216 24) 56),Z5118,(R u56 (R u24 Z1216 24) 56),(R u56 (R u24 Z1216 24) 56)⟩,⟨(R Z2002 u40 40),(R (R (R Z5789 u42 42) u103 103) u106 106),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R (R u60 Z3077 60) u64 64),(R (R Z7435 u16 16) u80 80),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨Z525,Z4751,Z525,Z525⟩,⟨Z1406,(R (R Z5251 u42 42) u106 106),Z1406,Z1406⟩,⟨(R u45 Z2303 45),Z6282,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3467,(R Z7617 u64 64),Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z35,Z3830,Z35,Z35⟩,⟨(R Z774 u80 80),(R (R Z4914 u42 42) u106 106),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1582 93),Z5437,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2549 113),(R (R Z6779 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z190 u84 84),(R Z4160 u103 103),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1091,Z5024,Z1091,Z1091⟩,⟨Z1847,(R Z5600 u103 103),Z1847,Z1847⟩,⟨(R u56 Z2790 56),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u56 Z2790 56),(R u56 Z2790 56)⟩⟩,⟨⟨(R Z351 u103 103),(R Z4437 u103 103),(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1317,Z5143,Z1317,Z1317⟩,⟨Z2197,Z6014,Z2197,Z2197⟩,⟨(R u127 (R Z3261 u125 125) 127),(R (R Z7455 u16 16) u80 80),(R u127 (R Z3261 u125 125) 127),(R u127 (R Z3261 u125 125) 127)⟩⟩,⟨⟨Z555,(R (R Z4777 u42 42) u106 106),Z555,Z555⟩,⟨(R u60 Z1423 60),(R Z5286 u103 103),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u62 (R u45 Z2332 45) 62),(R (R Z6338 u16 16) u80 80),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨Z3572,Z7724,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3878,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z927,(R Z4939 u84 84),Z927,Z927⟩,⟨(R (R Z1657 u80 80) u88 88),Z5468,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u49 Z2589 49),Z6811,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z261,(R (R Z4226 u42 42) u106 106),Z261,Z261⟩,⟨(R Z1145 u88 88),(R (R Z5066 u42 42) u106 106),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u104 Z1863 104),(R (R Z5633 u42 42) u106 106),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u113 Z2939 113),Z7275,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4528 u42 42) u106 106),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1348,(R Z5196 u84 84),Z1348,Z1348⟩,⟨Z2229,Z6090,Z2229,Z2229⟩,⟨Z3337,(R (R Z7480 u16 16) u80 80),Z3337,Z3337⟩⟩,⟨⟨Z575,Z4804,Z575,Z575⟩,⟨(R (R Z1461 u84 84) u124 124),(R Z5329 u84 84),(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R u109 Z2409 109),Z6414,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3633,Z7777,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4024 u42 42) u106 106),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z985 u84 84),Z4960,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1754,Z5522,Z1754,Z1754⟩,⟨(R u60 (R u56 Z2646 56) 60),Z6863,(R u60 (R u56 Z2646 56) 60),(R u60 (R u56 Z2646 56) 60)⟩⟩,⟨⟨Z288,(R Z4278 u84 84),Z288,Z288⟩,⟨(R Z1199 u88 88),Z5090,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u104 Z1954 104),(R Z5717 u103 103),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u127 Z3043 127),(R (R Z7400 u16 16) u80 80),(R u127 Z3043 127),(R u127 Z3043 127)⟩⟩,⟨⟨Z496,(R (R Z4650 u42 42) u106 106),Z496,Z496⟩,⟨Z1380,Z5224,Z1380,Z1380⟩,⟨(R u60 Z2259 60),Z6162,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨Z3417,Z7517,Z3417,Z3417⟩⟩,⟨⟨Z611,(R Z4830 u103 103),Z611,Z611⟩,⟨(R u93 Z1490 93),(R Z5357 u84 84),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2473,Z6542,Z2473,Z2473⟩,⟨Z3679,(R Z7831 u64 64),Z3679,Z3679⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3761,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z721 u80 80),Z4871,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1531 93),(R Z5403 u84 84),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2517 113),Z6662,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z165,Z4135,Z165,Z165⟩,⟨(R u24 Z1007 24),(R (R Z4995 u42 42) u106 106),(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1821,(R Z5561 u103 103),Z1821,Z1821⟩,⟨(R u62 (R u56 Z2748 56) 62),Z7028,(R u62 (R u56 Z2748 56) 62),(R u62 (R u56 Z2748 56) 62)⟩⟩,⟨⟨Z323,(R (R Z4342 u42 42) u106 106),Z323,Z323⟩,⟨(R u56 (R u24 Z1220 24) 56),Z5122,(R u56 (R u24 Z1220 24) 56),(R u56 (R u24 Z1220 24) 56)⟩,⟨(R u104 Z2074 104),(R (R Z5797 u42 42) u106 106),(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R Z7441 u16 16) u80 80),(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩⟩,⟨⟨Z539,Z4758,Z539,Z539⟩,⟨Z1410,(R Z5260 u103 103),Z1410,Z1410⟩,⟨(R u109 Z2314 109),(R (R Z6306 u16 16) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3495,(R Z7631 u64 64),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3859,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4922,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u127 (R u93 Z1592 93) 127),(R Z5446 u103 103),(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u113 Z2553 113),(R (R Z6784 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u1 Z195 1),Z4168,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1105,(R (R Z5036 u42 42) u106 106),Z1105,Z1105⟩,⟨(R u104 Z1851 104),Z5608,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R (R Z2836 u103 103) u120 120),(R (R Z7173 u16 16) u80 80),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R u24 Z356 24),Z4452,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨Z1327,(R (R Z5158 u42 42) u106 106),Z1327,Z1327⟩,⟨Z2210,Z6034,Z2210,Z2210⟩,⟨Z3317,(R (R (R Z7460 u16 16) u64 64) u80 80),Z3317,Z3317⟩⟩,⟨⟨Z559,(R Z4787 u84 84),Z559,Z559⟩,⟨Z1427,(R Z5313 u84 84),Z1427,Z1427⟩,⟨(R u62 (R u45 Z2339 45) 62),Z6350,(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,⟨Z3579,Z7735,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3975,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z933 u84 84),(R Z4943 u84 84),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5476,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2603 113),(R Z6817 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z267,(R Z4256 u84 84),Z267,Z267⟩,⟨(R u24 Z1154 24),(R Z5074 u84 84),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u45 Z1886 45),Z5657,(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R u62 (R u60 Z2957 60) 62),(R (R Z7301 u16 16) u80 80),(R u62 (R u60 Z2957 60) 62),(R u62 (R u60 Z2957 60) 62)⟩⟩,⟨⟨Z455,Z4568,Z455,Z455⟩,⟨Z1353,(R (R Z5200 u84 84) u103 103),Z1353,Z1353⟩,⟨Z2235,Z6106,Z2235,Z2235⟩,⟨Z3352,(R (R Z7484 u16 16) u80 80),Z3352,Z3352⟩⟩,⟨⟨Z585,Z4813,Z585,Z585⟩,⟨(R (R Z1465 u84 84) u124 124),(R (R (R Z5333 u42 42) u84 84) u106 106),(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R u109 Z2421 109),Z6434,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3641,(R Z7781 u64 64),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4062,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z991,Z4970,Z991,Z991⟩,⟨(R Z1762 u106 106),Z5526,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R (R (R Z2676 u84 84) u120 120) u124 124),Z6870,(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R (R Z2676 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z292,(R Z4296 u84 84),Z292,Z292⟩,⟨(R u24 Z1204 24),Z5102,(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨(R u104 Z1963 104),(R (R (R Z5725 u42 42) u103 103) u106 106),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u60 Z3055 60),(R (R Z7406 u16 16) u80 80),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨Z506,(R (R Z4656 u42 42) u106 106),Z506,Z506⟩,⟨Z1384,(R (R Z5228 u42 42) u106 106),Z1384,Z1384⟩,⟨Z2273,Z6182,Z2273,Z2273⟩,⟨Z3433,Z7546,Z3433,Z3433⟩⟩,⟨⟨(R Z616 u80 80),Z4839,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u93 Z1496 93),(R (R Z5365 u84 84) u103 103),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2490 49),Z6558,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3688,(R Z7841 u64 64),Z3688,Z3688⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3765,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z746 u16 16),Z4904,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1554 29),(R Z5423 u103 103),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2525 49),Z6690,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z174,Z4144,Z174,Z174⟩,⟨(R u29 Z1044 29),(R Z5004 u103 103),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1828,Z5588,Z1828,Z1828⟩,⟨Z2770,(R (R Z7071 u16 16) u80 80),Z2770,Z2770⟩⟩,⟨⟨Z332,Z4377,Z332,Z332⟩,⟨(R u29 Z1255 29),(R Z5130 u103 103),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R (R u104 (R Z2081 u103 103) 104) u120 120),(R (R Z5970 u16 16) u80 80),(R (R u104 (R Z2081 u103 103) 104) u120 120),(R (R u104 (R Z2081 u103 103) 104) u120 120)⟩,⟨(R u127 Z3244 127),(R (R Z7446 u16 16) u80 80),(R u127 Z3244 127),(R u127 Z3244 127)⟩⟩,⟨⟨Z544,Z4769,Z544,Z544⟩,⟨Z1414,(R Z5269 u103 103),Z1414,Z1414⟩,⟨(R u109 Z2319 109),(R (R Z6314 u16 16) u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3501,Z7702,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3864,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4926,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1606,Z5455,Z1606,Z1606⟩,⟨(R u113 Z2557 113),(R (R Z6789 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u65 Z226 65),Z4196,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u24 Z1111 24),Z5058,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u104 Z1855 104),Z5612,(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R u56 (R u24 Z2853 24) 56),(R (R Z7195 u16 16) u80 80),(R u56 (R u24 Z2853 24) 56),(R u56 (R u24 Z2853 24) 56)⟩⟩,⟨⟨(R u104 Z383 104),(R (R Z4487 u42 42) u106 106),(R u104 Z383 104),(R u104 Z383 104)⟩,⟨Z1333,(R Z5166 u103 103),Z1333,Z1333⟩,⟨Z2217,Z6050,Z2217,Z2217⟩,⟨Z3323,(R (R Z7471 u16 16) u80 80),Z3323,Z3323⟩⟩,⟨⟨Z563,(R (R (R Z4792 u42 42) u84 84) u106 106),Z563,Z563⟩,⟨(R u60 Z1431 60),(R Z5317 u84 84),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R (R Z2381 u106 106) u126 126),Z6374,(R (R Z2381 u106 106) u126 126),(R (R Z2381 u106 106) u126 126)⟩,⟨Z3596,Z7749,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z3988 u84 84),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z957,(R Z4947 u84 84),Z957,Z957⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5488 u42 42) u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2613 113),Z6841,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z277,(R Z4262 u84 84),Z277,Z277⟩,⟨Z1186,(R Z5078 u84 84),Z1186,Z1186⟩,⟨(R Z1920 u103 103),(R Z5672 u103 103),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R (R (R Z2995 u106 106) u124 124) u126 126),(R (R Z7305 u16 16) u80 80),(R (R (R Z2995 u106 106) u124 124) u126 126),(R (R (R Z2995 u106 106) u124 124) u126 126)⟩⟩,⟨⟨Z470,(R (R Z4596 u42 42) u106 106),Z470,Z470⟩,⟨Z1357,Z5208,Z1357,Z1357⟩,⟨Z2239,Z6126,Z2239,Z2239⟩,⟨Z3366,(R (R (R Z7488 u16 16) u64 64) u80 80),Z3366,Z3366⟩⟩,⟨⟨Z593,(R Z4818 u103 103),Z593,Z593⟩,⟨(R u29 Z1475 29),(R Z5342 u84 84),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R (R Z2457 u16 16) u40 40),Z6494,(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,⟨Z3649,(R Z7786 u64 64),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4089 u103 103),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u24 Z995 24),Z4974,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1788,(R (R Z5535 u42 42) u106 106),Z1788,Z1788⟩,⟨(R (R (R Z2680 u84 84) u120 120) u124 124),(R (R Z6932 u16 16) u80 80),(R (R (R Z2680 u84 84) u120 120) u124 124),(R (R (R Z2680 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z296,Z4318,Z296,Z296⟩,⟨(R u56 (R u24 Z1208 24) 56),Z5106,(R u56 (R u24 Z1208 24) 56),(R u56 (R u24 Z1208 24) 56)⟩,⟨Z1969,(R (R Z5733 u42 42) u106 106),Z1969,Z1969⟩,⟨(R u60 Z3062 60),(R (R Z7416 u16 16) u80 80),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨(R Z510 u106 106),Z4737,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1390,Z5238,Z1390,Z1390⟩,⟨(R (R Z2289 u106 106) u124 124),Z6218,(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨Z3454,Z7554,Z3454,Z3454⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4844,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1502 29),(R (R (R Z5375 u42 42) u84 84) u106 106),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2505 49),Z6578,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3735,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z694 u16 16),Z4854,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u62 (R u29 Z1507 29) 62),(R Z5384 u84 84),(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u113 Z2510 113),(R Z6598 u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z146,Z4123,Z146,Z146⟩,⟨(R u24 Z1000 24),(R Z4983 u103 103),(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨(R Z1812 u103 103),Z5546,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2720 113),(R (R Z6941 u16 16) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z308,Z4332,Z308,Z308⟩,⟨(R u24 Z1213 24),Z5115,(R u24 Z1213 24),(R u24 Z1213 24)⟩,⟨(R Z1999 u40 40),(R (R Z5768 u42 42) u106 106),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R (R u60 Z3073 60) u64 64),(R (R Z7421 u16 16) u80 80),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨Z519,(R (R Z4744 u42 42) u106 106),Z519,Z519⟩,⟨Z1396,Z5247,Z1396,Z1396⟩,⟨(R (R Z2294 u106 106) u124 124),Z6258,(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨Z3462,Z7598,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3826,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z771 u80 80),Z4910,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1567 29),Z5434,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2530 49),(R (R Z6733 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z185,Z4155,Z185,Z185⟩,⟨(R u93 Z1082 93),Z5016,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1839 u40 40),Z5593,(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨(R (R Z2784 u120 120) u126 126),(R (R Z7078 u16 16) u80 80),(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩,⟨⟨(R Z348 u103 103),(R (R Z4396 u42 42) u106 106),(R Z348 u103 103),(R Z348 u103 103)⟩,⟨(R u93 Z1293 93),(R Z5140 u103 103),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2122 109),Z6002,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u127 (R Z3258 u125 125) 127),(R (R Z7451 u16 16) u80 80),(R u127 (R Z3258 u125 125) 127),(R u127 (R Z3258 u125 125) 127)⟩⟩,⟨⟨Z550,Z4774,Z550,Z550⟩,⟨(R u60 Z1420 60),Z5279,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R (R u109 Z2328 109) u125 125),(R (R Z6330 u16 16) u80 80),(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,⟨Z3547,Z7718,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3875,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z907,Z4932,Z907,Z907⟩,⟨(R Z1654 u88 88),Z5464,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2579 49),Z6801,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z244,Z4220,Z244,Z244⟩,⟨(R Z1142 u88 88),Z5063,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1860,(R Z5626 u103 103),Z1860,Z1860⟩,⟨(R u113 Z2927 113),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4523 u103 103),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1344,(R Z5193 u84 84),Z1344,Z1344⟩,⟨Z2223,Z6078,Z2223,Z2223⟩,⟨Z3331,(R (R Z7476 u16 16) u80 80),Z3331,Z3331⟩⟩,⟨⟨Z569,Z4801,Z569,Z569⟩,⟨Z1445,(R Z5322 u84 84),Z1445,Z1445⟩,⟨(R u45 Z2393 45),Z6394,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3619,Z7759,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4015,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z981,Z4957,Z981,Z981⟩,⟨(R Z1736 u42 42),(R (R Z5514 u42 42) u106 106),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2628,Z6850,Z2628,Z2628⟩⟩,⟨⟨Z285,(R Z4274 u84 84),Z285,Z285⟩,⟨(R Z1196 u88 88),(R Z5083 u84 84),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R Z1948 u40 40),(R Z5709 u103 103),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u127 Z3037 127),Z7380,(R u127 Z3037 127),(R u127 Z3037 127)⟩⟩,⟨⟨Z486,(R Z4625 u103 103),Z486,Z486⟩,⟨Z1369,(R (R Z5215 u42 42) u106 106),Z1369,Z1369⟩,⟨Z2249,Z6150,Z2249,Z2249⟩,⟨Z3382,Z7498,Z3382,Z3382⟩⟩,⟨⟨Z605,Z4827,Z605,Z605⟩,⟨(R u93 Z1486 93),(R Z5347 u84 84),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u104 Z2466 104),Z6526,(R u104 Z2466 104),(R u104 Z2466 104)⟩,⟨Z3672,(R Z7822 u64 64),Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3758,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z718 u80 80),Z4863,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1527 93),(R (R Z5392 u84 84) u103 103),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2514 113),Z6646,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z162,(R Z4128 u84 84),Z162,Z162⟩,⟨Z1004,Z4991,Z1004,Z1004⟩,⟨(R Z1817 u103 103),Z5554,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u62 (R u56 Z2736 56) 62),Z6952,(R u62 (R u56 Z2736 56) 62),(R u62 (R u56 Z2736 56) 62)⟩⟩,⟨⟨Z318,(R Z4338 u103 103),Z318,Z318⟩,⟨(R u56 (R u24 Z1217 24) 56),(R Z5119 u103 103),(R u56 (R u24 Z1217 24) 56),(R u56 (R u24 Z1217 24) 56)⟩,⟨(R u104 Z2067 104),(R Z5790 u103 103),(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨(R (R u60 Z3078 60) u64 64),(R (R Z7437 u16 16) u80 80),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨Z528,(R Z4752 u84 84),Z528,Z528⟩,⟨Z1407,Z5253,Z1407,Z1407⟩,⟨(R u45 Z2306 45),(R Z6290 u64 64),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3488,Z7620,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3831,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z776,Z4915,Z776,Z776⟩,⟨(R u127 (R u93 Z1583 93) 127),Z5438,(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R u113 Z2550 113),(R (R Z6780 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z191 u84 84),(R (R Z4162 u42 42) u106 106),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1095,(R (R (R Z5029 u42 42) u103 103) u106 106),Z1095,Z1095⟩,⟨Z1848,(R (R Z5601 u42 42) u106 106),Z1848,Z1848⟩,⟨(R u56 Z2797 56),(R Z7106 u64 64),(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨(R Z352 u103 103),(R (R Z4442 u42 42) u106 106),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1321,Z5148,Z1321,Z1321⟩,⟨Z2198,Z6018,Z2198,Z2198⟩,⟨(R u127 (R Z3263 u125 125) 127),(R (R Z7456 u16 16) u80 80),(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩,⟨⟨Z556,(R Z4784 u84 84),Z556,Z556⟩,⟨Z1424,(R (R Z5292 u42 42) u106 106),Z1424,Z1424⟩,⟨(R u45 Z2333 45),(R (R Z6341 u16 16) u80 80),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3574,Z7730,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3879,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z930 u84 84),(R Z4940 u84 84),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R (R Z1658 u80 80) u88 88),(R Z5473 u103 103),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u49 Z2590 49),Z6812,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z262,(R (R Z4227 u42 42) u106 106),Z262,Z262⟩,⟨Z1146,Z5067,Z1146,Z1146⟩,⟨Z1864,Z5654,Z1864,Z1864⟩,⟨(R Z2942 u125 125),(R (R Z7296 u16 16) u80 80),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4560 u103 103),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1349,(R Z5197 u84 84),Z1349,Z1349⟩,⟨Z2230,Z6094,Z2230,Z2230⟩,⟨Z3339,(R (R Z7481 u16 16) u80 80),Z3339,Z3339⟩⟩,⟨⟨Z579,(R Z4805 u103 103),Z579,Z579⟩,⟨(R Z1462 u124 124),(R Z5330 u84 84),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u127 (R u109 Z2411 109) 127),Z6422,(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩,⟨Z3635,Z7778,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4028,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z986 u84 84),Z4961,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R Z1759 u106 106),Z5523,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u56 Z2647 56),Z6864,(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨Z289,(R Z4280 u84 84),Z289,Z289⟩,⟨Z1200,Z5093,Z1200,Z1200⟩,⟨Z1960,(R (R Z5718 u42 42) u106 106),Z1960,Z1960⟩,⟨(R u127 Z3044 127),(R (R Z7401 u16 16) u80 80),(R u127 Z3044 127),(R u127 Z3044 127)⟩⟩,⟨⟨Z497,(R (R Z4651 u42 42) u106 106),Z497,Z497⟩,⟨Z1381,Z5225,Z1381,Z1381⟩,⟨(R u60 Z2261 60),(R Z6166 u64 64),(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨Z3418,(R Z7521 u64 64),Z3418,Z3418⟩⟩,⟨⟨(R Z612 u80 80),(R (R Z4831 u42 42) u106 106),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1491 93),(R Z5358 u84 84),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u104 Z2475 104),Z6546,(R u104 Z2475 104),(R u104 Z2475 104)⟩,⟨Z3680,Z7834,Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3762,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z722,(R (R (R Z4876 u42 42) u103 103) u106 106),Z722,Z722⟩,⟨(R u93 Z1532 93),Z5419,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2518 113),Z6666,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z166,Z4136,Z166,Z166⟩,⟨(R u24 Z1008 24),Z4996,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1822,(R (R Z5566 u42 42) u106 106),Z1822,Z1822⟩,⟨(R u62 (R u56 Z2749 56) 62),(R Z7030 u64 64),(R u62 (R u56 Z2749 56) 62),(R u62 (R u56 Z2749 56) 62)⟩⟩,⟨⟨Z328,(R (R Z4343 u42 42) u106 106),Z328,Z328⟩,⟨(R u56 (R u24 Z1221 24) 56),Z5127,(R u56 (R u24 Z1221 24) 56),(R u56 (R u24 Z1221 24) 56)⟩,⟨(R (R u104 (R Z2077 u103 103) 104) u120 120),(R (R (R Z5817 u42 42) u103 103) u106 106),(R (R u104 (R Z2077 u103 103) 104) u120 120),(R (R u104 (R Z2077 u103 103) 104) u120 120)⟩,⟨(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R Z7442 u16 16) u80 80),(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩⟩,⟨⟨Z541,Z4759,Z541,Z541⟩,⟨Z1411,(R (R Z5261 u42 42) u106 106),Z1411,Z1411⟩,⟨(R u109 Z2315 109),(R (R Z6309 u16 16) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3496,Z7688,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3860,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4923,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1593 93),(R (R Z5447 u42 42) u106 106),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2554 113),(R (R Z6786 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u1 Z200 1),Z4171,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u24 Z1106 24),(R (R Z5037 u42 42) u106 106),(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨Z1852,(R Z5609 u103 103),Z1852,Z1852⟩,⟨(R u56 Z2841 56),(R (R Z7191 u16 16) u80 80),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R u24 Z359 24),Z4471,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1328,Z5159,Z1328,Z1328⟩,⟨Z2211,Z6038,Z2211,Z2211⟩,⟨Z3318,(R (R Z7468 u16 16) u80 80),Z3318,Z3318⟩⟩,⟨⟨Z560,(R Z4788 u84 84),Z560,Z560⟩,⟨(R u60 Z1428 60),(R Z5314 u84 84),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u109 Z2357 109),Z6358,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3589,Z7736,Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z87,Z3980,Z87,Z87⟩,⟨Z934,(R (R Z4944 u84 84) u103 103),Z934,Z934⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z5481 u42 42) u103 103) u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2604 113),Z6834,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z270,(R Z4258 u84 84),Z270,Z270⟩,⟨(R u24 Z1155 24),(R Z5075 u84 84),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R u109 Z1905 109),Z5658,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u62 (R u60 Z2959 60) 62),(R (R Z7302 u16 16) u80 80),(R u62 (R u60 Z2959 60) 62),(R u62 (R u60 Z2959 60) 62)⟩⟩,⟨⟨Z459,(R Z4591 u103 103),Z459,Z459⟩,⟨Z1354,(R (R (R Z5201 u42 42) u84 84) u106 106),Z1354,Z1354⟩,⟨Z2236,(R (R Z6110 u16 16) u80 80),Z2236,Z2236⟩,⟨Z3353,(R (R (R Z7485 u16 16) u64 64) u80 80),Z3353,Z3353⟩⟩,⟨⟨(R Z588 u16 16),Z4814,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u29 Z1468 29),(R Z5335 u84 84),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u127 (R u109 Z2424 109) 127),Z6438,(R u127 (R u109 Z2424 109) 127),(R u127 (R u109 Z2424 109) 127)⟩,⟨Z3642,Z7782,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4064,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z992,(R Z4971 u103 103),Z992,Z992⟩,⟨(R Z1763 u106 106),Z5532,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R (R Z2677 u84 84) u120 120),Z6871,(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨Z293,Z4313,Z293,Z293⟩,⟨(R u56 (R u24 Z1205 24) 56),Z5103,(R u56 (R u24 Z1205 24) 56),(R u56 (R u24 Z1205 24) 56)⟩,⟨(R u104 Z1964 104),(R Z5726 u103 103),(R u104 Z1964 104),(R u104 Z1964 104)⟩,⟨(R u60 Z3056 60),(R (R Z7409 u16 16) u80 80),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R Z507 u106 106),Z4734,(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1385,Z5229,Z1385,Z1385⟩,⟨Z2275,Z6194,Z2275,Z2275⟩,⟨Z3434,Z7547,Z3434,Z3434⟩⟩,⟨⟨(R Z617 u80 80),Z4840,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R (R u93 Z1499 93) u125 125),(R (R (R Z5366 u42 42) u84 84) u106 106),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u49 Z2493 49),Z6562,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3706,(R Z7845 u64 64),Z3706,Z3706⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3767,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z747 u16 16),Z4906,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1555 29),(R (R Z5424 u42 42) u106 106),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2526 49),Z6694,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z176,Z4147,Z176,Z176⟩,⟨Z1065,(R (R Z5005 u42 42) u106 106),Z1065,Z1065⟩,⟨Z1832,Z5589,Z1832,Z1832⟩,⟨Z2779,(R (R Z7072 u16 16) u80 80),Z2779,Z2779⟩⟩,⟨⟨Z334,Z4378,Z334,Z334⟩,⟨(R u93 Z1281 93),(R (R Z5131 u42 42) u106 106),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R (R u104 Z2082 104) u120 120),Z5974,(R (R u104 Z2082 104) u120 120),(R (R u104 Z2082 104) u120 120)⟩,⟨(R u127 Z3245 127),(R (R Z7447 u16 16) u80 80),(R u127 Z3245 127),(R u127 Z3245 127)⟩⟩,⟨⟨Z545,Z4770,Z545,Z545⟩,⟨Z1415,(R (R Z5270 u42 42) u106 106),Z1415,Z1415⟩,⟨(R u109 Z2321 109),(R (R Z6321 u16 16) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3505,Z7712,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3866,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4928,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z5456 u103 103),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2558 113),(R (R Z6790 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u65 Z227 65),Z4200,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1114,Z5059,Z1114,Z1114⟩,⟨(R u104 Z1856 104),(R Z5617 u103 103),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R (R u56 (R Z2861 u40 40) 56) u64 64),(R (R Z7196 u16 16) u80 80),(R (R u56 (R Z2861 u40 40) 56) u64 64),(R (R u56 (R Z2861 u40 40) 56) u64 64)⟩⟩,⟨⟨(R u104 Z386 104),Z4515,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1335,(R Z5167 u103 103),Z1335,Z1335⟩,⟨Z2218,Z6058,Z2218,Z2218⟩,⟨Z3325,(R (R Z7472 u16 16) u80 80),Z3325,Z3325⟩⟩,⟨⟨Z564,(R Z4793 u84 84),Z564,Z564⟩,⟨(R u60 Z1432 60),(R Z5318 u84 84),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨Z2382,Z6378,Z2382,Z2382⟩,⟨Z3613,(R Z7753 u64 64),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3992,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z959,Z4952,Z959,Z959⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5489 u42 42) u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2614 113),Z6842,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z281,(R Z4263 u84 84),Z281,Z281⟩,⟨Z1187,(R Z5079 u84 84),Z1187,Z1187⟩,⟨Z1924,Z5674,Z1924,Z1924⟩,⟨(R (R (R Z2998 u106 106) u124 124) u126 126),(R (R (R Z7306 u16 16) u64 64) u80 80),(R (R (R Z2998 u106 106) u124 124) u126 126),(R (R (R Z2998 u106 106) u124 124) u126 126)⟩⟩,⟨⟨Z471,Z4600,Z471,Z471⟩,⟨Z1358,Z5209,Z1358,Z1358⟩,⟨Z2240,Z6130,Z2240,Z2240⟩,⟨Z3372,Z7490,Z3372,Z3372⟩⟩,⟨⟨Z594,(R (R Z4819 u42 42) u106 106),Z594,Z594⟩,⟨(R u29 Z1478 29),(R Z5343 u84 84),(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6498,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3651,(R Z7793 u64 64),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4092 u103 103),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u24 Z996 24),Z4979,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1789,Z5536,Z1789,Z1789⟩,⟨(R u113 Z2708 113),(R (R Z6935 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z297,Z4322,Z297,Z297⟩,⟨(R u24 Z1209 24),(R Z5107 u103 103),(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨Z1975,(R (R Z5754 u42 42) u106 106),Z1975,Z1975⟩,⟨(R u60 Z3066 60),(R (R Z7417 u16 16) u80 80),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨(R Z511 u106 106),Z4738,(R Z511 u106 106),(R Z511 u106 106)⟩,⟨Z1391,(R Z5239 u103 103),Z1391,Z1391⟩,⟨(R Z2290 u106 106),(R (R Z6234 u16 16) u80 80),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨Z3455,(R Z7556 u64 64),Z3455,Z3455⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4849,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1503 29),(R Z5376 u84 84),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u113 Z2506 113),Z6582,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3721⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3738,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z695 u16 16),(R Z4860 u103 103),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1508 29),(R Z5385 u84 84),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2511 113),Z6630,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z158,Z4124,Z158,Z158⟩,⟨(R u24 Z1001 24),(R (R Z4984 u42 42) u106 106),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R Z1813 u103 103),(R Z5551 u103 103),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2726 113),(R (R Z6943 u16 16) u80 80),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z309,Z4334,Z309,Z309⟩,⟨(R u56 (R u24 Z1214 24) 56),Z5116,(R u56 (R u24 Z1214 24) 56),(R u56 (R u24 Z1214 24) 56)⟩,⟨(R Z2000 u40 40),(R (R Z5769 u42 42) u106 106),(R Z2000 u40 40),(R Z2000 u40 40)⟩,⟨(R (R u60 Z3074 60) u64 64),(R (R (R Z7422 u16 16) u64 64) u80 80),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨Z522,Z4745,Z522,Z522⟩,⟨Z1401,Z5249,Z1401,Z1401⟩,⟨(R u45 Z2297 45),Z6270,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3463,Z7612,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3827,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z772 u80 80),Z4912,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1580 93),(R Z5435 u103 103),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2531 49),(R (R Z6749 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z188 u84 84),Z4156,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u93 Z1083 93),(R Z5021 u103 103),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u104 Z1845 104),Z5598,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R (R Z2786 u120 120) u126 126),(R (R Z7079 u16 16) u80 80),(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩,⟨⟨(R Z349 u103 103),Z4425,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1304,(R (R Z5141 u42 42) u106 106),Z1304,Z1304⟩,⟨(R Z2133 u106 106),Z6006,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u127 (R Z3259 u125 125) 127),(R (R (R Z7452 u16 16) u64 64) u80 80),(R u127 (R Z3259 u125 125) 127),(R u127 (R Z3259 u125 125) 127)⟩⟩,⟨⟨Z551,Z4775,Z551,Z551⟩,⟨Z1421,Z5280,Z1421,Z1421⟩,⟨Z2329,(R (R Z6334 u16 16) u80 80),Z2329,Z2329⟩,⟨Z3563,Z7720,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3876,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z908,(R Z4937 u84 84),Z908,Z908⟩,⟨(R Z1655 u80 80),(R (R Z5466 u42 42) u106 106),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2587 49),Z6803,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z247,(R Z4223 u103 103),Z247,Z247⟩,⟨(R Z1143 u88 88),Z5064,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u104 Z1861 104),(R Z5627 u103 103),(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨(R u113 Z2933 113),Z7239,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4526 u42 42) u106 106),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1345,(R Z5194 u84 84),Z1345,Z1345⟩,⟨Z2224,Z6082,Z2224,Z2224⟩,⟨Z3333,(R (R Z7477 u16 16) u80 80),Z3333,Z3333⟩⟩,⟨⟨Z573,Z4802,Z573,Z573⟩,⟨Z1451,(R Z5327 u84 84),Z1451,Z1451⟩,⟨(R u45 Z2395 45),Z6406,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3620,(R Z7765 u64 64),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4020 u103 103),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z983 u84 84),(R Z4958 u103 103),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R Z1737 u42 42),Z5515,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u60 (R u56 Z2633 56) 60),Z6851,(R u60 (R u56 Z2633 56) 60),(R u60 (R u56 Z2633 56) 60)⟩⟩,⟨⟨Z286,(R Z4276 u84 84),Z286,Z286⟩,⟨(R Z1197 u88 88),Z5088,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u104 Z1951 104),(R (R Z5710 u42 42) u106 106),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u127 Z3038 127),(R Z7391 u64 64),(R u127 Z3038 127),(R u127 Z3038 127)⟩⟩,⟨⟨Z488,(R Z4628 u103 103),Z488,Z488⟩,⟨Z1374,Z5216,Z1374,Z1374⟩,⟨(R u60 Z2250 60),Z6154,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨Z3384,(R Z7500 u64 64),Z3384,Z3384⟩⟩,⟨⟨Z606,Z4828,Z606,Z606⟩,⟨(R u93 Z1487 93),(R Z5352 u84 84),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u104 Z2469 104),(R Z6530 u64 64),(R u104 Z2469 104),(R u104 Z2469 104)⟩,⟨Z3675,Z7824,Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3759,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z719 u80 80),(R Z4868 u103 103),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1528 93),(R (R (R Z5397 u42 42) u84 84) u106 106),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2515 113),Z6654,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z163,Z4131,Z163,Z163⟩,⟨Z1005,Z4993,Z1005,Z1005⟩,⟨Z1818,(R (R (R Z5559 u42 42) u103 103) u106 106),Z1818,Z1818⟩,⟨(R u56 Z2737 56),Z7003,(R u56 Z2737 56),(R u56 Z2737 56)⟩⟩,⟨⟨Z320,(R Z4340 u103 103),Z320,Z320⟩,⟨(R u24 Z1218 24),(R (R Z5120 u42 42) u106 106),(R u24 Z1218 24),(R u24 Z1218 24)⟩,⟨(R u104 Z2069 104),(R Z5791 u103 103),(R u104 Z2069 104),(R u104 Z2069 104)⟩,⟨(R (R u62 (R Z3179 u61 61) 62) u64 64),(R (R Z7438 u16 16) u80 80),(R (R u62 (R Z3179 u61 61) 62) u64 64),(R (R u62 (R Z3179 u61 61) 62) u64 64)⟩⟩,⟨⟨Z531,Z4754,Z531,Z531⟩,⟨Z1408,Z5258,Z1408,Z1408⟩,⟨(R (R u45 Z2312 45) u61 61),(R (R Z6294 u16 16) u80 80),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3489,(R Z7622 u64 64),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3854,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4916,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1590 93),Z5443,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2551 113),(R (R Z6782 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z192 u84 84),(R (R Z4163 u42 42) u106 106),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R u24 Z1096 24),(R Z5030 u103 103),(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨(R u104 Z1849 104),Z5602,(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R u127 Z2828 127),(R Z7166 u64 64),(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩,⟨⟨Z353,(R (R Z4443 u42 42) u106 106),Z353,Z353⟩,⟨Z1322,(R (R Z5150 u42 42) u106 106),Z1322,Z1322⟩,⟨Z2199,Z6022,Z2199,Z2199⟩,⟨(R u127 Z3300 127),(R (R Z7458 u16 16) u80 80),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨Z557,(R Z4785 u84 84),Z557,Z557⟩,⟨Z1425,(R (R Z5293 u42 42) u106 106),Z1425,Z1425⟩,⟨(R u62 (R u45 Z2337 45) 62),(R (R Z6342 u16 16) u80 80),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨Z3575,(R Z7731 u64 64),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3881,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z931 u84 84),(R Z4941 u84 84),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1659,(R (R Z5474 u42 42) u106 106),Z1659,Z1659⟩,⟨(R u49 Z2591 49),Z6813,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z263,(R (R Z4228 u42 42) u106 106),Z263,Z263⟩,⟨(R Z1147 u88 88),Z5068,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1868,(R Z5655 u103 103),Z1868,Z1868⟩,⟨Z2946,(R (R Z7298 u16 16) u80 80),Z2946,Z2946⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4563 u42 42) u106 106),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1350,(R Z5198 u84 84),Z1350,Z1350⟩,⟨Z2231,(R Z6098 u64 64),Z2231,Z2231⟩,⟨Z3341,(R (R (R Z7482 u16 16) u64 64) u80 80),Z3341,Z3341⟩⟩,⟨⟨Z580,(R (R Z4806 u42 42) u106 106),Z580,Z580⟩,⟨(R (R Z1463 u84 84) u124 124),(R Z5331 u84 84),(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨(R u109 Z2412 109),Z6426,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3637,Z7779,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4032,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z988,Z4967,Z988,Z988⟩,⟨(R Z1760 u106 106),(R Z5524 u103 103),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u60 Z2648 60),(R Z6868 u64 64),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z290,(R (R (R Z4288 u42 42) u84 84) u106 106),Z290,Z290⟩,⟨(R u24 Z1202 24),(R (R Z5095 u42 42) u106 106),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u104 Z1961 104),Z5719,(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R Z3049 u124 124),(R (R Z7404 u16 16) u80 80),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z499,(R (R Z4654 u42 42) u106 106),Z499,Z499⟩,⟨Z1382,Z5226,Z1382,Z1382⟩,⟨(R u60 Z2262 60),Z6170,(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨Z3420,Z7532,Z3420,Z3420⟩⟩,⟨⟨(R Z613 u80 80),Z4833,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u93 Z1493 93),(R Z5363 u84 84),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u104 Z2478 104),Z6550,(R u104 Z2478 104),(R u104 Z2478 104)⟩,⟨Z3682,(R Z7836 u64 64),Z3682,Z3682⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3763,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z724,(R (R Z4883 u42 42) u106 106),Z724,Z724⟩,⟨(R u93 Z1534 93),Z5420,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2519 113),(R Z6670 u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z167,Z4139,Z167,Z167⟩,⟨Z1009,Z4997,Z1009,Z1009⟩,⟨Z1826,(R (R Z5567 u42 42) u106 106),Z1826,Z1826⟩,⟨(R u56 Z2750 56),(R (R Z7038 u16 16) u80 80),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z329,(R (R Z4344 u42 42) u106 106),Z329,Z329⟩,⟨(R u24 Z1222 24),Z5128,(R u24 Z1222 24),(R u24 Z1222 24)⟩,⟨(R (R u104 (R Z2079 u103 103) 104) u120 120),(R (R Z5838 u42 42) u106 106),(R (R u104 (R Z2079 u103 103) 104) u120 120),(R (R u104 (R Z2079 u103 103) 104) u120 120)⟩,⟨(R u62 (R Z3183 u61 61) 62),(R (R (R Z7443 u16 16) u64 64) u80 80),(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩,⟨⟨Z542,(R (R Z4761 u42 42) u106 106),Z542,Z542⟩,⟨Z1412,Z5262,Z1412,Z1412⟩,⟨(R u109 Z2317 109),(R (R Z6310 u16 16) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3498,Z7698,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3861,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4924,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u127 (R u93 Z1594 93) 127),Z5448,(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u113 Z2555 113),(R (R Z6787 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z218,(R Z4190 u84 84),Z218,Z218⟩,⟨(R u24 Z1107 24),Z5042,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1853,(R (R Z5610 u42 42) u106 106),Z1853,Z1853⟩,⟨(R u56 (R u24 Z2844 24) 56),(R (R Z7192 u16 16) u80 80),(R u56 (R u24 Z2844 24) 56),(R u56 (R u24 Z2844 24) 56)⟩⟩,⟨⟨(R u24 Z365 24),(R Z4481 u103 103),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1329,Z5160,Z1329,Z1329⟩,⟨Z2212,(R (R Z6042 u16 16) u80 80),Z2212,Z2212⟩,⟨Z3319,(R (R Z7469 u16 16) u80 80),Z3319,Z3319⟩⟩,⟨⟨Z561,(R Z4789 u84 84),Z561,Z561⟩,⟨(R u60 Z1429 60),(R Z5315 u84 84),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u109 Z2359 109),Z6362,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3591,(R Z7740 u64 64),Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z88,Z3984,Z88,Z88⟩,⟨Z936,(R (R (R Z4945 u42 42) u84 84) u106 106),Z936,Z936⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5482 u103 103),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2605 113),(R Z6838 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z275,(R Z4260 u84 84),Z275,Z275⟩,⟨(R u24 Z1158 24),(R Z5076 u84 84),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u109 Z1906 109),(R (R Z5665 u42 42) u106 106),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R (R (R Z2993 u106 106) u124 124) u126 126),(R (R Z7303 u16 16) u80 80),(R (R (R Z2993 u106 106) u124 124) u126 126),(R (R (R Z2993 u106 106) u124 124) u126 126)⟩⟩,⟨⟨Z460,(R Z4592 u103 103),Z460,Z460⟩,⟨Z1355,(R Z5202 u84 84),Z1355,Z1355⟩,⟨Z2237,Z6114,Z2237,Z2237⟩,⟨Z3357,(R (R Z7486 u16 16) u80 80),Z3357,Z3357⟩⟩,⟨⟨(R Z590 u16 16),Z4815,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u29 Z1469 29),(R Z5340 u84 84),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2435,Z6442,Z2435,Z2435⟩,⟨Z3644,Z7783,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4079,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z993,(R (R Z4972 u42 42) u106 106),Z993,Z993⟩,⟨Z1765,Z5533,Z1765,Z1765⟩,⟨(R (R Z2678 u84 84) u124 124),(R Z6873 u64 64),(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨Z294,Z4314,Z294,Z294⟩,⟨(R u24 Z1206 24),Z5104,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R u104 Z1965 104),(R Z5727 u103 103),(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u60 Z3060 60),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨(R Z508 u106 106),(R Z4735 u84 84),(R Z508 u106 106),(R Z508 u106 106)⟩,⟨Z1388,Z5236,Z1388,Z1388⟩,⟨Z2277,Z6198,Z2277,Z2277⟩,⟨Z3451,Z7549,Z3451,Z3451⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4841 u103 103),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1500,(R Z5367 u84 84),Z1500,Z1500⟩,⟨(R u49 Z2497 49),(R Z6566 u64 64),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3716,(R Z7847 u64 64),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3771,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z748 u16 16),Z4907,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1556 29),Z5425,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2527 49),Z6702,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z178,Z4148,Z178,Z178⟩,⟨(R u93 Z1070 93),Z5006,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1833,(R Z5590 u103 103),Z1833,Z1833⟩,⟨(R (R Z2781 u120 120) u126 126),(R (R Z7075 u16 16) u80 80),(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨Z340,Z4379,Z340,Z340⟩,⟨(R u93 Z1286 93),Z5132,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2083,Z5978,Z2083,Z2083⟩,⟨(R u127 Z3246 127),(R (R Z7448 u16 16) u80 80),(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩,⟨⟨Z546,Z4771,Z546,Z546⟩,⟨(R u60 Z1417 60),Z5272,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u109 Z2322 109),(R (R Z6322 u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3517,Z7713,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3868,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z883,(R Z4929 u103 103),Z883,Z883⟩,⟨Z1639,(R (R Z5457 u42 42) u106 106),Z1639,Z1639⟩,⟨Z2574,(R (R Z6791 u16 16) u80 80),Z2574,Z2574⟩⟩,⟨⟨(R u65 Z232 65),Z4211,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1127,Z5060,Z1127,Z1127⟩,⟨(R u104 Z1857 104),(R (R Z5618 u42 42) u106 106),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u49 Z2895 49),(R (R Z7197 u16 16) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u104 Z392 104),Z4516,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1336,(R (R Z5172 u42 42) u106 106),Z1336,Z1336⟩,⟨Z2219,Z6062,Z2219,Z2219⟩,⟨Z3326,(R (R (R Z7473 u16 16) u64 64) u80 80),Z3326,Z3326⟩⟩,⟨⟨Z565,(R Z4794 u84 84),Z565,Z565⟩,⟨(R u60 Z1433 60),(R (R Z5319 u84 84) u103 103),(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u45 Z2383 45),Z6382,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3614,Z7754,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3996,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z960,Z4953,Z960,Z960⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5509,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2615 113),Z6843,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z282,(R Z4265 u84 84),Z282,Z282⟩,⟨Z1190,(R (R Z5080 u84 84) u103 103),Z1190,Z1190⟩,⟨Z1943,Z5675,Z1943,Z1943⟩,⟨Z2999,(R Z7331 u64 64),Z2999,Z2999⟩⟩,⟨⟨Z476,Z4603,Z476,Z476⟩,⟨Z1359,Z5210,Z1359,Z1359⟩,⟨Z2241,Z6134,Z2241,Z2241⟩,⟨Z3373,Z7494,Z3373,Z3373⟩⟩,⟨⟨Z599,Z4820,Z599,Z599⟩,⟨(R (R u29 Z1483 29) u61 61),(R (R Z5344 u84 84) u103 103),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),Z6510,(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,⟨Z3652,Z7818,Z3652,Z3652⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4094 u42 42) u106 106),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z997,Z4980,Z997,Z997⟩,⟨Z1799,Z5537,Z1799,Z1799⟩,⟨(R u113 Z2713 113),(R (R Z6937 u16 16) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z298,Z4324,Z298,Z298⟩,⟨(R u56 (R u24 Z1210 24) 56),(R (R Z5108 u42 42) u106 106),(R u56 (R u24 Z1210 24) 56),(R u56 (R u24 Z1210 24) 56)⟩,⟨Z1989,Z5756,Z1989,Z1989⟩,⟨(R u60 Z3067 60),(R (R Z7418 u16 16) u80 80),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z512,Z4739,Z512,Z512⟩,⟨Z1393,(R (R Z5240 u42 42) u106 106),Z1393,Z1393⟩,⟨(R (R Z2291 u106 106) u124 124),Z6238,(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨Z3456,(R Z7565 u64 64),Z3456,Z3456⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4850,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u62 (R u29 Z1504 29) 62),(R Z5377 u84 84),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u113 Z2507 113),Z6586,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3724⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32395 ok32395)
