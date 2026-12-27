import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s31240 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424553) (lf 57349) (lf 57349)) (node (lf 104464276209814) (lf 900803493189845008) (lf 104464276209814) (lf 104464276209814)) (node (lf 1400987) (lf 10403102742) (lf 1400987) (lf 1400987)) (node (lf 1810635) (lf 114361557975096) (lf 1810635) (lf 1810635))) (node (node (lf 22541129293831) (lf 3309923) (lf 22541129293831) (lf 22541129293831)) (node (lf 97318121824393) (lf 702645109854011416) (lf 97318121824393) (lf 97318121824393)) (node (lf 11953940561512599404548) (lf 127552476479496) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7852564517) (lf 8560262117887677497380) (lf 7852564517) (lf 7852564517))) (node (node (lf 11745222795) (lf 878288798956634136) (lf 11745222795) (lf 11745222795)) (node (lf 11142328850567594852366) (lf 783712102170083356) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 7969930299079227113608) (lf 9003083039456151584776) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 130307833233580) (lf 140753461706862) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 118209782161559) (lf 92364077555752) (lf 118209782161559) (lf 118209782161559)) (node (lf 65424633159703) (lf 8265105207707556298792) (lf 65424633159703) (lf 65424633159703)) (node (lf 16443482309) (lf 118757188632596) (lf 16443482309) (lf 16443482309)) (node (lf 16510730430) (lf 1153049062452035672) (lf 16510730430) (lf 16510730430)))) (node (node (node (lf 1597587) (lf 3391803) (lf 1597587) (lf 1597587)) (node (lf 10773348923200854310916) (lf 783713199668314128) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 4362592311) (lf 15973179502) (lf 4362592311) (lf 4362592311)) (node (lf 6510338135) (lf 114362497499206) (lf 6510338135) (lf 6510338135))) (node (node (lf 92919001325701) (lf 3539321) (lf 92919001325701) (lf 92919001325701)) (node (lf 8560118009301034123428) (lf 756688305382555672) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 15503777927) (lf 8560036922513145774088) (lf 15503777927) (lf 15503777927)) (node (lf 7449927751) (lf 8707691956389057855526) (lf 7449927751) (lf 7449927751))) (node (node (lf 14161191059) (lf 734173611149213724) (lf 14161191059) (lf 14161191059)) (node (lf 8781505959783715651750) (lf 8265105201110486532124) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 100344237589254090412032012) (lf 129751768203276) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 202317522337872) (lf 7969885260326791331908) (lf 202317522337872) (lf 202317522337872))) (node (node (lf 48929945346069) (lf 963864884029186092) (lf 48929945346069) (lf 48929945346069)) (node (lf 135801968320663) (lf 8265042159511796252716) (lf 135801968320663) (lf 135801968320663)) (node (lf 103367511432038939215151174) (lf 118757322850326) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3547567))) (node (node (node (lf 13221568645) (lf 3162439) (lf 13221568645) (lf 13221568645)) (node (lf 88859811120685952419553314) (lf 900814488306286608) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1581121) (lf 1098986071620747332) (lf 1581121) (lf 1581121)) (node (lf 1153045214430691536) (lf 129756868477016) (lf 1153045214430691536) (lf 1153045214430691536))) (node (node (lf 11476787339) (lf 89620666875920) (lf 11476787339) (lf 11476787339)) (node (lf 8633859947400709554314) (lf 8264961083723387158552) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 57730333745221) (lf 8560117987306438590472) (lf 57730333745221) (lf 57730333745221)) (node (lf 860263) (lf 972878686393663544) (lf 860263) (lf 860263))) (node (node (lf 86321931657349) (lf 900827138327379996) (lf 86321931657349) (lf 86321931657349)) (node (lf 3691405331) (lf 7379481342685233922078) (lf 3691405331) (lf 3691405331)) (node (lf 130855844003982) (lf 1153003977508569102) (lf 130855844003982) (lf 130855844003982)) (node (lf 16577880247) (lf 1153049061109858372) (lf 16577880247) (lf 16577880247))) (node (node (lf 119307280490633) (lf 864791188510081078) (lf 119307280490633) (lf 119307280490633)) (node (lf 4362543129) (lf 7379562420672666271798) (lf 4362543129) (lf 4362543129)) (node (lf 1108004270018969750) (lf 101166076067876) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 3178773))) (node (node (node (lf 2617434119) (lf 3539287) (lf 2617434119) (lf 2617434119)) (node (lf 57727112241189) (lf 105558217064464) (lf 57727112241189) (lf 57727112241189)) (node (lf 1153027620231151792) (lf 1152999579059339272) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1892515) (lf 135256305746036) (lf 1892515) (lf 1892515))) (node (node (lf 95118293049477) (lf 109955995164688) (lf 95118293049477) (lf 95118293049477)) (node (lf 130304007577765) (lf 6420223628153316507676) (lf 130304007577765) (lf 130304007577765)) (node (lf 128107132035271) (lf 8560226073697495678984) (lf 128107132035271) (lf 128107132035271)) (node (lf 15906726091) (lf 1107994371796418630) (lf 15906726091) (lf 15906726091))) (node (node (lf 47830836371475) (lf 864777994370547742) (lf 47830836371475) (lf 47830836371475)) (node (lf 16443187349) (lf 7379472340983537303592) (lf 16443187349) (lf 16443187349)) (node (lf 5839151123) (lf 140749300678670) (lf 5839151123) (lf 5839151123)) (node (lf 1693418338862694456) (lf 8707908146763358076998) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 10478164998020038606868) (lf 109964249628744) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 499739) (lf 10402988040) (lf 499739) (lf 499739)) (node (lf 123709622509721) (lf 134151559610406) (lf 123709622509721) (lf 123709622509721)) (lf 3440927)))) (node (node (node (node (lf 1138821) (lf 3391789) (lf 1138821) (lf 1138821)) (node (lf 319523) (lf 711654505045000208) (lf 319523) (lf 319523)) (node (lf 4362575901) (lf 11141341222) (lf 4362575901) (lf 4362575901)) (node (lf 1663131) (lf 130854232637496) (lf 1663131) (lf 1663131))) (node (node (lf 40133852274697) (lf 3342703) (lf 40133852274697) (lf 40133852274697)) (node (lf 128104447402121) (lf 6346391613663047041048) (lf 128104447402121) (lf 128104447402121)) (node (lf 15369543813) (lf 17180983304) (lf 15369543813) (lf 15369543813)) (node (lf 15638241477) (lf 1153049058962374692) (lf 15638241477) (lf 15638241477))) (node (node (lf 783713206178758790) (lf 819744752580083736) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 131403519221931) (lf 819740899189112860) (lf 131403519221931) (lf 131403519221931)) (node (lf 8560262142083443753096) (lf 78074720927756) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7449927727) (lf 1153029269094957112) (lf 7449927727) (lf 7449927727))) (node (node (lf 118208171532423) (lf 783720896249823267) (lf 118208171532423) (lf 118208171532423)) (node (lf 93696104703966975552176150) (lf 7895990184446622285868) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1098999269854691524) (lf 17181081620) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 3187075) (lf 1153056759033544792) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1409359877) (lf 3408193) (lf 1409359877) (lf 1409359877)) (node (lf 15369314469) (lf 86866519113744) (lf 15369314469) (lf 15369314469)) (node (lf 4228309023) (lf 828752501791981604) (lf 4228309023) (lf 4228309023)) (node (lf 53332690018385) (lf 130855172161606) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 756688309476966532) (lf 3391869) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 8560118009301034107016) (lf 7084324427007554584600) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 48933166964805) (lf 882802293115224072) (lf 48933166964805) (lf 48933166964805)) (node (lf 6912794663) (lf 7674737338654227218470) (lf 6912794663) (lf 6912794663))) (node (node (lf 1220629) (lf 756690503801831452) (lf 1220629) (lf 1220629)) (node (lf 8781505959233624260750) (lf 756691603917439006) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 100344827939109294114897932) (lf 891809492638416908) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16577880275) (lf 1153030369411907652) (lf 16577880275) (lf 16577880275))) (node (node (lf 31337759285257) (lf 1008913530458210348) (lf 31337759285257) (lf 31337759285257)) (node (lf 9076626847213796245654) (lf 7084369475098456277038) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 103367511432038939215052822) (lf 135249997512726) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 3326217))) (node (node (node (lf 11074183301) (lf 3293511) (lf 11074183301) (lf 11074183301)) (node (lf 100617059377319) (lf 819750793317302288) (lf 100617059377319) (lf 100617059377319)) (node (lf 175926223028284) (lf 1071984265065775208) (lf 175926223028284) (lf 175926223028284)) (node (lf 140752589619408) (lf 17181638744) (lf 140752589619408) (lf 140752589619408))) (node (node (lf 15944059559947) (lf 107212987154448) (lf 15944059559947) (lf 15944059559947)) (node (lf 11068316684945203691532) (lf 963853888912982040) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 48933703852041) (lf 8560172030501967134728) (lf 48933703852041) (lf 48933703852041)) (node (lf 7047028777) (lf 936856486444400708) (lf 7047028777) (lf 7047028777))) (node (node (lf 10268876933) (lf 963859940924637212) (lf 10268876933) (lf 10268876933)) (node (lf 1466515) (lf 7379517371482252951582) (lf 1466515) (lf 1466515)) (node (lf 5436448841) (lf 101164599672846) (lf 5436448841) (lf 5436448841)) (node (lf 1112522164304265398) (lf 1153056757691367492) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 972878684850667668) (lf 100060658950198) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 12416639129) (lf 8265042165009354391606) (lf 12416639129) (lf 12416639129)) (node (lf 53332287348761) (lf 130852890460196) (lf 53332287348761) (lf 53332287348761)) (lf 3162391))) (node (node (node (lf 10134560903) (lf 3391835) (lf 10134560903) (lf 10134560903)) (node (lf 31338833158153) (lf 963880277192015888) (lf 31338833158153) (lf 31338833158153)) (node (lf 565315) (lf 82472499068936) (lf 565315) (lf 565315)) (node (lf 1990851) (lf 6789149506826970382372) (lf 1990851) (lf 1990851))) (node (node (lf 94568470126730) (lf 5100822544) (lf 94568470126730) (lf 94568470126730)) (node (lf 130303739076749) (lf 7895963154052764991516) (lf 130303739076749) (lf 130303739076749)) (node (lf 128106595147913) (lf 1153035862943596552) (lf 128106595147913) (lf 128106595147913)) (node (lf 1941613) (lf 1107999869354557520) (lf 1941613) (lf 1941613))) (node (node (lf 47832447049751) (lf 89620801486878) (lf 47832447049751) (lf 47832447049751)) (node (lf 1098981675520901284) (lf 783718699239850024) (lf 1098981675520901284) (lf 1098981675520901284)) (node (lf 14430134419) (lf 1153035863346249742) (lf 14430134419) (lf 14430134419)) (node (lf 208914994790460) (lf 1153055658313941062) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 846763051944411276) (lf 117653516156995) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 417835) (lf 1044920334828765192) (lf 417835) (lf 417835)) (node (lf 14564270233) (lf 13154779204) (lf 14564270233) (lf 14564270233)) (lf 3178789)))) (node (node (node (node (lf 1138823) (lf 3408175) (lf 1138823) (lf 1138823)) (node (lf 1368227) (lf 819740897712504848) (lf 1368227) (lf 1368227)) (node (lf 499741) (lf 13153894427) (lf 499741) (lf 499741)) (node (lf 794717) (lf 108864805060676) (lf 794717) (lf 794717))) (node (node (lf 79791760533807327459983364) (lf 3482023) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 101716168319113) (lf 7379409281792660979736) (lf 101716168319113) (lf 101716168319113)) (node (lf 12027664485213765386246) (lf 7969732104954111623176) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 15906676901) (lf 936845490657034278) (lf 15906676901) (lf 15906676901))) (node (node (lf 44531361882121) (lf 878307490654584856) (lf 44531361882121) (lf 44531361882121)) (node (lf 105015240155279) (lf 864776895462899740) (lf 105015240155279) (lf 105015240155279)) (node (lf 1663115) (lf 91268860657676) (lf 1663115) (lf 1663115)) (node (lf 1958119) (lf 8707800052675719594040) (lf 1958119) (lf 1958119))) (node (node (lf 7895918115861830975622) (lf 864785690951942188) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 101717107957911) (lf 819749695282135084) (lf 101717107957911) (lf 101717107957911)) (node (lf 1098999269451923604) (lf 8707908119275567382548) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 3260675) (lf 1153055660595642472) (lf 3260675) (lf 3260675)))) (node (node (node (lf 2483134469) (lf 3522881) (lf 2483134469) (lf 2483134469)) (node (lf 8412490009117514285188) (lf 819747494782369808) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12953575583) (lf 17181311131) (lf 12953575583) (lf 12953575583)) (node (lf 1585320401457348696) (lf 118761215164496) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 900812294652502150) (lf 3506557) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 7181033515) (lf 6715398552731947221016) (lf 7181033515) (lf 7181033515)) (node (lf 57729796874311) (lf 1044931879700856840) (lf 57729796874311) (lf 57729796874311)) (node (lf 15638257831) (lf 1153035864956862502) (lf 15638257831) (lf 15638257831))) (node (node (lf 1243006692703223812) (lf 878296495806578716) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 106114751766697) (lf 6715389548831227346974) (lf 106114751766697) (lf 106114751766697)) (node (lf 16040730823) (lf 7674674273965792755724) (lf 16040730823) (lf 16040730823)) (node (lf 958579) (lf 9002947964452679057476) (lf 958579) (lf 958579))) (node (node (lf 10330573028832560988180) (lf 900827139535339566) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 35737953558569) (lf 8264961095818015064110) (lf 35737953558569) (lf 35737953558569)) (node (lf 135804250415255) (lf 7674674279463350894614) (lf 135804250415255) (lf 135804250415255)) (lf 3162383))) (node (node (node (lf 1105927) (lf 3244363) (lf 1105927) (lf 1105927)) (node (lf 6715398561535624495238) (lf 963865983540641808) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 141300197744825) (lf 792710509358055432) (lf 141300197744825) (lf 141300197744825)) (node (lf 106994141370981130044981282) (lf 135255500439656) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 15944059559941) (lf 94562496643088) (lf 15944059559941) (lf 15944059559941)) (node (lf 11068532865973856010252) (lf 6420178592157042720796) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 99135164195684672269221896) (lf 7674737322161552801800) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 128108541542568) (lf 1107993272284790852) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 1286293) (lf 1008892084880957468) (lf 1286293) (lf 1286293)) (node (lf 12416606357) (lf 864777994974527518) (lf 12416606357) (lf 12416606357)) (node (lf 6510223433) (lf 118756785979406) (lf 6510223433) (lf 6510223433)) (node (lf 7986815065) (lf 9002947965552190685254) (lf 7986815065) (lf 7986815065))) (node (node (lf 237595) (lf 105564055633984) (lf 237595) (lf 237595)) (node (lf 12953526441) (lf 900825483691229248) (lf 12953526441) (lf 12953526441)) (node (lf 6510288969) (lf 101166210285606) (lf 6510288969) (lf 6510288969)) (lf 3375389))) (node (node (node (lf 11208351879) (lf 3375457) (lf 11208351879) (lf 11208351879)) (node (lf 10920940896786378440740) (lf 1008923970718318608) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 1614019) (lf 90169080578056) (lf 1614019) (lf 1614019)) (node (lf 7315726437) (lf 1153012775078117412) (lf 7315726437) (lf 7315726437))) (node (node (lf 25839664226315) (lf 123151745048592) (lf 25839664226315) (lf 25839664226315)) (node (lf 8707709976289488486540) (lf 7084324429206577840156) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 128107668906181) (lf 9076770936559321677832) (lf 128107668906181) (lf 128107668906181)) (node (lf 7315693645) (lf 1071975470382039128) (lf 7315693645) (lf 7315693645))) (node (node (lf 87421443301523) (lf 963877533244899358) (lf 87421443301523) (lf 87421443301523)) (node (lf 1098981675520786580) (lf 8264961092519480180776) (lf 1098981675520786580) (lf 1098981675520786580)) (node (lf 16443400389) (lf 8707908115977032499214) (lf 16443400389) (lf 16443400389)) (node (lf 17249001711) (lf 1153040265822011472) (lf 17249001711) (lf 17249001711))) (node (node (lf 8117414155484147122316) (lf 123158389325900) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1548467) (lf 1044920335097200652) (lf 1548467) (lf 1548467)) (node (lf 761939) (lf 15570698344) (lf 761939) (lf 761939)) (lf 3326245)))) (node (node (node (node (lf 1204363) (lf 3359031) (lf 1204363) (lf 1204363)) (node (lf 10773096719422698307588) (lf 963856087935844368) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 1548461) (lf 14496235547) (lf 1548461) (lf 1548461)) (node (lf 761885) (lf 129755526299716) (lf 761885) (lf 761885))) (node (node (lf 79791760605869320014209028) (lf 3408249) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 128105521225897) (lf 6346436649659320827928) (lf 128105521225897) (lf 128105521225897)) (node (lf 14430052551) (lf 792724803009429512) (lf 14430052551) (lf 14430052551)) (node (lf 1892455) (lf 140749300875302) (lf 1892455) (lf 1892455))) (node (node (lf 1225023080250834952) (lf 107212584878104) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 131403384971431) (lf 7896107269240841109532) (lf 131403384971431) (lf 131403384971431)) (node (lf 44535388872717) (lf 108861046964236) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449976913) (lf 8707836081472738623544) (lf 7449976913) (lf 7449976913))) (node (node (lf 7896026205551422750854) (lf 94563100811308) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 135802102669479) (lf 864785691555921964) (lf 135802102669479) (lf 135802102669479)) (node (lf 48934106488855) (lf 101165136543766) (lf 48934106488855) (lf 48934106488855)) (node (lf 3416479) (lf 1153056760912593012) (lf 3416479) (lf 3416479)))) (node (node (node (lf 4630814725) (lf 3227973) (lf 4630814725) (lf 4630814725)) (node (lf 56628540153895) (lf 1008898681950502928) (lf 56628540153895) (lf 56628540153895)) (node (lf 1564855) (lf 1044936279022436408) (lf 1564855) (lf 1564855)) (node (lf 123709890961617) (lf 134154378182736) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 80396297311661228071944203) (lf 83565232717840) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 15772000427) (lf 7895990173451506008088) (lf 15772000427) (lf 15772000427)) (node (lf 57729259986953) (lf 1107982274484158472) (lf 57729259986953) (lf 57729259986953)) (node (lf 16577781959) (lf 8707908129171172032550) (lf 16577781959) (lf 16577781959))) (node (node (lf 10268876947) (lf 864780749122306076) (lf 10268876947) (lf 10268876947)) (node (lf 105564995961004) (lf 7895981169550786134046) (lf 105564995961004) (lf 105564995961004)) (node (lf 13624729743) (lf 1153035863212032012) (lf 13624729743) (lf 13624729743)) (node (lf 2023543) (lf 8707836088069808390212) (lf 2023543) (lf 2023543))) (node (node (lf 101715094462601) (lf 963877534318641198) (lf 101715094462601) (lf 101715094462601)) (node (lf 3825655849) (lf 900815588086579246) (lf 3825655849) (lf 3825655849)) (node (lf 135804116066455) (lf 1153035863883120662) (lf 135804116066455) (lf 135804116066455)) (lf 3408145))) (node (node (node (lf 4764803079) (lf 3490125) (lf 4764803079) (lf 4764803079)) (node (lf 8486322024707295297670) (lf 100060658843664) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 141300197695665) (lf 6789041405042750504968) (lf 141300197695665) (lf 141300197695665)) (node (lf 1876163) (lf 17181802604) (lf 1876163) (lf 1876163))) (node (node (lf 42334217707533) (lf 105564055535632) (lf 42334217707533) (lf 42334217707533)) (node (lf 95119232770189) (lf 711654508132024348) (lf 95119232770189) (lf 95119232770189)) (node (lf 119310502125765) (lf 9002902895471056437256) (lf 119310502125765) (lf 119310502125765)) (node (lf 128108407095464) (lf 1044943977013116998) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 47830836387863) (lf 878297595452440606) (lf 47830836387863) (lf 47830836387863)) (node (lf 12685090965) (lf 963857187447865374) (lf 12685090965) (lf 12685090965)) (node (lf 15101206729) (lf 17181032462) (lf 15101206729) (lf 15101206729)) (node (lf 7852466233) (lf 8707836089169320017990) (lf 7852466233) (lf 7852466233))) (node (node (lf 1302683) (lf 1008911880586788928) (lf 1302683) (lf 1302683)) (node (lf 864792845495894168) (lf 1008911876090331200) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 12691792317210438467608) (lf 118758396592166) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 3490077))) (node (node (node (lf 13356032135) (lf 3490145) (lf 13356032135) (lf 13356032135)) (node (lf 101716168335525) (lf 6420169582758764707864) (lf 101716168335525) (lf 101716168335525)) (node (lf 1613893) (lf 107761266884616) (lf 1613893) (lf 1613893)) (node (lf 7852630117) (lf 140749300858916) (lf 7852630117) (lf 7852630117))) (node (node (lf 25840603750411) (lf 702645109250031640) (lf 25840603750411) (lf 25840603750411)) (node (lf 61026049810471) (lf 8264916049926136627228) (lf 61026049810471) (lf 61026049810471)) (node (lf 119311039013001) (lf 1153049057083326472) (lf 119311039013001) (lf 119311039013001)) (node (lf 7315497005) (lf 1062977067220303976) (lf 7315497005) (lf 7315497005))) (node (node (lf 100615985504407) (lf 819747502097350696) (lf 100615985504407) (lf 100615985504407)) (node (lf 65424767508519) (lf 8265006128515753967656) (lf 65424767508519) (lf 65424767508519)) (node (lf 14832836757) (lf 1153003977911222292) (lf 14832836757) (lf 14832836757)) (node (lf 17181884654) (lf 1153051260938453072) (lf 17181884654) (lf 17181884654))) (node (node (lf 10551960982613777399830) (lf 774702701744422928) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1564843) (lf 1044920335231418382) (lf 1564843) (lf 1564843)) (node (lf 778267) (lf 16510222454) (lf 778267) (lf 778267)) (lf 3260711))))) (node (node (node (node (node (lf 155659) (lf 3457321) (lf 155659) (lf 155659)) (node (lf 104464276209806) (lf 83567984181264) (lf 104464276209806) (lf 104464276209806)) (node (lf 855787295240175770) (lf 738675561106538518) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 1810587) (lf 118759604551736) (lf 1810587) (lf 1810587))) (node (node (lf 40133315338247) (lf 3342691) (lf 40133315338247) (lf 40133315338247)) (node (lf 128104984289447) (lf 7895909108658213191704) (lf 128104984289447) (lf 128104984289447)) (node (lf 15369576645) (lf 129751499767816) (lf 15369576645) (lf 15369576645)) (node (lf 6778560549) (lf 8707836070477622345764) (lf 6778560549) (lf 6778560549))) (node (node (lf 10671480967) (lf 774708756306296856) (lf 10671480967) (lf 10671480967)) (node (lf 11142328850567594819598) (lf 7895990175650529263644) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 8560226109437932765320) (lf 1153052355618258952) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15906668716) (lf 140753864360052) (lf 15906668716) (lf 15906668716))) (node (node (lf 100615985488019) (lf 107213658619944) (lf 100615985488019) (lf 100615985488019)) (node (lf 93694038668630720082395158) (lf 6715398563727063498796) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 14832672917) (lf 127553281785876) (lf 14832672917) (lf 14832672917)) (node (lf 17248821441) (lf 8781713147352444665944) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 7158066364012550996100) (lf 3522875) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11611218085) (lf 819741997224149008) (lf 11611218085) (lf 11611218085)) (node (lf 4362592303) (lf 16510050422) (lf 4362592303) (lf 4362592303)) (node (lf 6510338079) (lf 118760544075846) (lf 6510338079) (lf 6510338079))) (node (node (lf 110511187370117) (lf 3187075) (lf 110511187370117) (lf 110511187370117)) (node (lf 8560081976655523119240) (lf 8264898033328603856920) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 8486466154191170060422) (lf 8707610875103090622472) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7449927719) (lf 1153022670817132582) (lf 7449927719) (lf 7449927719))) (node (node (lf 12013723795) (lf 711654507528044572) (lf 12013723795) (lf 12013723795)) (node (lf 8781442908838841073806) (lf 6346436652957855711262) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 100344827885064449117683724) (lf 134149814779916) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 202317388120144) (lf 8560181070686570725444) (lf 202317388120144) (lf 202317388120144))) (node (node (lf 31337759301641) (lf 1008900880973791267) (lf 31337759301641) (lf 31337759301641)) (node (lf 7010591510958326464662) (lf 963864884029259820) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 103366625961301253300994070) (lf 127553416003606) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 3178761))) (node (node (node (lf 10000375941) (lf 3211591) (lf 10000375941) (lf 10000375941)) (node (lf 88859811084653856798556166) (lf 94563100622864) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1441187619047702584) (lf 1044943975603830854) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 123709823844560) (lf 130856380121176) (lf 123709823844560) (lf 123709823844560))) (node (node (lf 13624270987) (lf 85766403489808) (lf 13624270987) (lf 13624270987)) (node (lf 1417261) (lf 864774696439644184) (lf 1417261) (lf 1417261)) (node (lf 48933166948361) (lf 1153022668803866632) (lf 48933166948361) (lf 48933166948361)) (node (lf 860261) (lf 1044936280431722552) (lf 860261) (lf 860261))) (node (node (lf 10537345173) (lf 89620667269148) (lf 10537345173) (lf 10537345173)) (node (lf 7717969971) (lf 783713201681711134) (lf 7717969971) (lf 7717969971)) (node (lf 130855843971214) (lf 90169483231246) (lf 130855843971214) (lf 130855843971214)) (node (lf 16577781975) (lf 1153051260133146692) (lf 16577781975) (lf 16577781975))) (node (node (lf 119309428007049) (lf 878307492667850806) (lf 119309428007049) (lf 119309428007049)) (node (lf 3825541145) (lf 864791189114060854) (lf 3825541145) (lf 3825541145)) (node (lf 1108003719927611542) (lf 114360215797796) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3195157))) (node (node (node (lf 4764917767) (lf 3211609) (lf 4764917767) (lf 4764917767)) (node (lf 31338833174537) (lf 963875879145439248) (lf 31338833174537) (lf 31338833174537)) (node (lf 1153027620231119024) (lf 81372987424776) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1990891) (lf 17181868148) (lf 1990891) (lf 1990891))) (node (node (lf 774704907278172292) (lf 109964249595920) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 103915728511117) (lf 6715371533333206204444) (lf 103915728511117) (lf 103915728511117)) (node (lf 114912455614601) (lf 8707800026287440527368) (lf 114912455614601) (lf 114912455614601)) (node (lf 15906726059) (lf 140750777352262) (lf 15906726059) (lf 15906726059))) (node (node (lf 47832446984211) (lf 878307491057238046) (lf 47832446984211) (lf 47832446984211)) (node (lf 16443220117) (lf 774711499985092648) (lf 16443220117) (lf 16443220117)) (node (lf 1761491) (lf 1153022669206519822) (lf 1761491) (lf 1761491)) (node (lf 1693418338057388088) (lf 9076843028238220197958) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 10478164998020038606860) (lf 963880284506996808) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 516147) (lf 738675560167014408) (lf 516147) (lf 516147)) (node (lf 119311441666201) (lf 135251071254566) (lf 119311441666201) (lf 119311441666201)) (lf 3473695)))) (node (node (node (node (lf 1204357) (lf 3457325) (lf 1204357) (lf 1204357)) (node (lf 352291) (lf 756690501989793808) (lf 352291) (lf 352291)) (node (lf 532541) (lf 1441819) (lf 532541) (lf 532541)) (node (lf 120960373571738) (lf 134152767569976) (lf 120960373571738) (lf 120960373571738))) (node (node (lf 40134926016521) (lf 3375473) (lf 40134926016521) (lf 40134926016521)) (node (lf 101716705222821) (lf 6420178589958019465240) (lf 101716705222821) (lf 101716705222821)) (node (lf 1026930679425286276) (lf 6125057697579801018376) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15638241445) (lf 1153051257985663012) (lf 15638241445) (lf 15638241445))) (node (node (lf 9346855575561) (lf 819738699561877528) (lf 9346855575561) (lf 9346855575561)) (node (lf 105015240155303) (lf 7896026204447548293148) (lf 105015240155303) (lf 105015240155303)) (node (lf 1663051) (lf 81373255860236) (lf 1663051) (lf 1663051)) (node (lf 1648378493627318318) (lf 7674737348549831868472) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 118209782210711) (lf 783720904101576748) (lf 118209782210711) (lf 118209782210711)) (node (lf 93696104730989123407757334) (lf 8264925065921484406828) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 990910679371776148) (lf 7674674278363839266836) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 3195139) (lf 8781713156148537688168) (lf 3195139) (lf 3195139)))) (node (node (node (lf 2483101701) (lf 3440961) (lf 2483101701) (lf 2483101701)) (node (lf 11611185285) (lf 963857187447488528) (lf 11611185285) (lf 11611185285)) (node (lf 4228243487) (lf 1044925283906158628) (lf 4228243487) (lf 4228243487)) (node (lf 53332555800657) (lf 134153707094086) (lf 53332555800657) (lf 53332555800657))) (node (node (lf 900803497552822404) (lf 3416479) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1400875) (lf 774702703892070424) (lf 1400875) (lf 1400875)) (node (lf 57729259987013) (lf 891809492369981448) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040927463) (lf 7969885243834116915238) (lf 16040927463) (lf 16040927463))) (node (node (lf 15944596496403) (lf 878294296783290396) (lf 15944596496403) (lf 15944596496403)) (node (lf 97318524526761) (lf 7895963155152276619294) (lf 97318524526761) (lf 97318524526761)) (node (lf 14027415751) (lf 972874285931233292) (lf 14027415751) (lf 14027415751)) (node (lf 16577880243) (lf 7969930296323065118788) (lf 16577880243) (lf 16577880243))) (node (node (lf 48929945329673) (lf 819750800632234030) (lf 48929945329673) (lf 48929945329673)) (node (lf 9076653869361651826838) (lf 7379517380278345973806) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 119311441748167) (lf 17181098006) (lf 119311441748167) (lf 119311441748167)) (lf 3522827))) (node (node (node (lf 13221666949) (lf 3342663) (lf 13221666949) (lf 13221666949)) (node (lf 96218610196615) (lf 864786790262095888) (lf 96218610196615) (lf 96218610196615)) (node (lf 175926223028280) (lf 1108013062084804712) (lf 175926223028280) (lf 175926223028280)) (node (lf 843877) (lf 129757942218856) (lf 843877) (lf 843877))) (node (node (lf 24740152582155) (lf 92369915805712) (lf 24740152582155) (lf 24740152582155)) (node (lf 11068532865973856059428) (lf 1008889885857775640) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 57729796874249) (lf 8707745983091911983112) (lf 57729796874249) (lf 57729796874249)) (node (lf 128108608430249) (lf 972885283463430212) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 1253525) (lf 963856087936163868) (lf 1253525) (lf 1253525)) (node (lf 1990835) (lf 819741998700740638) (lf 1990835) (lf 1990835)) (node (lf 6510223437) (lf 107761669537806) (lf 6510223437) (lf 6510223437)) (node (lf 7986913385) (lf 7969930297422576746566) (lf 7986913385) (lf 7986913385))) (node (node (lf 7969822186296669536392) (lf 1008906383028650038) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 106115288719529) (lf 963870381587398710) (lf 106115288719529) (lf 106115288719529)) (node (lf 5973401673) (lf 135250937036836) (lf 5973401673) (lf 5973401673)) (lf 3211543))) (node (node (node (lf 11208302727) (lf 3490139) (lf 11208302727) (lf 11208302727)) (node (lf 57728185999397) (lf 1008916274136809488) (lf 57728185999397) (lf 57728185999397)) (node (lf 581699) (lf 7674521149379438624776) (lf 581699) (lf 581699)) (node (lf 1990819) (lf 7969741127546529169444) (lf 1990819) (lf 1990819))) (node (node (lf 774704907278172292) (lf 13086851088) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 6936768500368374268044) (lf 8264898035527627112476) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 119311039013061) (lf 8560262102494514708488) (lf 119311039013061) (lf 119311039013061)) (node (lf 893035) (lf 140751448440912) (lf 893035) (lf 893035))) (node (node (lf 84022336846697872777953286) (lf 86866519416862) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1098981675520901268) (lf 8264925063722461151272) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 14564352197) (lf 8707836058382994440206) (lf 14564352197) (lf 14564352197)) (node (lf 208914994659388) (lf 1153056757825585222) (lf 208914994659388) (lf 208914994659388))) (node (node (lf 990878240020267148) (lf 117660831105100) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 417819) (lf 140747891343368) (lf 417819) (lf 417819)) (node (lf 123709622395033) (lf 13288996934) (lf 123709622395033) (lf 123709622395033)) (lf 3195173)))) (node (node (node (node (lf 1204359) (lf 3457327) (lf 1204359) (lf 1204359)) (node (lf 1400995) (lf 864776894657298448) (lf 1400995) (lf 1400995)) (node (lf 1581245) (lf 13154607172) (lf 1581245) (lf 1581245)) (node (lf 6510321693) (lf 114362363281476) (lf 6510321693) (lf 6510321693))) (node (node (lf 79791760605864921497911300) (lf 3539313) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 128105521160357) (lf 711652309108768792) (lf 128105521160357) (lf 128105521160357)) (node (lf 12027736542807803314182) (lf 8560027915313891016712) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16443547845) (lf 972874287676063782) (lf 16443547845) (lf 16443547845))) (node (node (lf 1224988445433233416) (lf 83567984271384) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 131404458762415) (lf 7896071240443822080028) (lf 131404458762415) (lf 131404458762415)) (node (lf 15772246155) (lf 11812306956) (lf 15772246155) (lf 15772246155)) (node (lf 16040911023) (lf 9002947957855609290808) (lf 16040911023) (lf 16040911023))) (node (node (lf 7896026205551489900690) (lf 900814494413422636) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 105015777091751) (lf 7896026213243641315372) (lf 105015777091751) (lf 105015777091751)) (node (lf 1098999269854576788) (lf 1153049057888632852) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 3293443) (lf 1153056760107286632) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4630618117) (lf 3547567) (lf 4630618117) (lf 4630618117)) (node (lf 1368103) (lf 900812289282998288) (lf 1368103) (lf 1368103)) (node (lf 1581247) (lf 882806692436803640) (lf 1581247) (lf 1581247)) (node (lf 1585320401457348688) (lf 127557308317776) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 900812294652502148) (lf 3539325) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 90068884478223274941366282) (lf 7084333434206809341976) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 44535120453641) (lf 1062946278210371592) (lf 44535120453641) (lf 44535120453641)) (node (lf 16577847527) (lf 8560262118987189125158) (lf 16577847527) (lf 16577847527))) (node (node (lf 1243008891726479364) (lf 783712101566103580) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 864788446912544936) (lf 7084324430306089467934) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 14027382927) (lf 7969876222341210996748) (lf 14027382927) (lf 14027382927)) (node (lf 958565) (lf 9076734940747651481668) (lf 958565) (lf 958565))) (node (node (lf 10330573028832560988168) (lf 95668450983982) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 35737953558553) (lf 864786791067549742) (lf 35737953558553) (lf 35737953558553)) (node (lf 135804116164807) (lf 7674728322658879438870) (lf 135804116164807) (lf 135804116164807)) (lf 3244303))) (node (node (node (lf 1006706695) (lf 3293515) (lf 1006706695) (lf 1006706695)) (node (lf 8486322024707362447522) (lf 1008901980485435408) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 141300197744817) (lf 5534662808028219293704) (lf 141300197744817) (lf 141300197744817)) (node (lf 1892581) (lf 17181769832) (lf 1892581) (lf 1892581))) (node (node (lf 24740152582149) (lf 95668450738192) (lf 24740152582149) (lf 24740152582149)) (node (lf 97318390292645) (lf 6715326497336932417564) (lf 97318390292645) (lf 97318390292645)) (node (lf 99135754527527676485877768) (lf 7969885227341442498568) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1049465172316979368) (lf 140750643134532) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 1220741) (lf 1008913529384468508) (lf 1220741) (lf 1220741)) (node (lf 12013838485) (lf 7896071241543333707806) (lf 12013838485) (lf 12013838485)) (node (lf 53331750363153) (lf 127552879132686) (lf 53331750363153) (lf 53331750363153)) (node (lf 7986815033) (lf 9076734941847163109446) (lf 7986815033) (lf 7986815033))) (node (node (lf 253979) (lf 105558217089088) (lf 253979) (lf 253979)) (node (lf 12953526425) (lf 7896107289032050409536) (lf 12953526425) (lf 12953526425)) (node (lf 53332287234073) (lf 107763280150566) (lf 53332287234073) (lf 53332287234073)) (lf 3391773))) (node (node (node (lf 13355835527) (lf 3408225) (lf 13355835527) (lf 13355835527)) (node (lf 10920940896786378440712) (lf 5829873772398985314328) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 1630403) (lf 91268592222216) (lf 1630403) (lf 1630403)) (node (lf 7852597349) (lf 891809494249029668) (lf 7852597349) (lf 7852597349))) (node (node (lf 17043571204103) (lf 123151745310736) (lf 17043571204103) (lf 17043571204103)) (node (lf 8707709974640019669132) (lf 7379472334386467536924) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 119310502109321) (lf 1153040260990173192) (lf 119310502109321) (lf 119310502109321)) (node (lf 893005) (lf 1098997068146311256) (lf 893005) (lf 893005))) (node (node (lf 100615582834835) (lf 1008893184392585246) (lf 100615582834835) (lf 100615582834835)) (node (lf 1499191) (lf 7379562412976084877352) (lf 1499191) (lf 1499191)) (node (lf 14161584277) (lf 1153051256509267982) (lf 14161584277) (lf 14161584277)) (node (lf 17249001663) (lf 8707908152260916215888) (lf 17249001663) (lf 17249001663))) (node (node (lf 1302559) (lf 702645106632753168) (lf 1302559) (lf 1302559)) (node (lf 1548459) (lf 10403037198) (lf 1548459) (lf 1548459)) (node (lf 761931) (lf 15839133804) (lf 761931) (lf 761931)) (lf 3162407)))) (node (node (node (node (lf 1335435) (lf 3424567) (lf 1335435) (lf 1335435)) (node (lf 10773348923201055662114) (lf 1008892084880637968) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 1548445) (lf 14496784472) (lf 1548445) (lf 1548445)) (node (lf 1843421) (lf 130855037943876) (lf 1843421) (lf 1843421))) (node (node (lf 92919001325703) (lf 3424633) (lf 92919001325703) (lf 92919001325703)) (node (lf 128104984289417) (lf 6420223625954293252120) (lf 128104984289417) (lf 128104984289417)) (node (lf 13490512007) (lf 6789149491433807593480) (lf 13490512007) (lf 13490512007)) (node (lf 7449944167) (lf 7231952430489609371686) (lf 7449944167) (lf 7449944167))) (node (node (lf 1204243) (lf 963853888912908312) (lf 1204243) (lf 1204243)) (node (lf 131403384971407) (lf 8265042150715703230492) (lf 131403384971407) (lf 131403384971407)) (node (lf 59928820162573) (lf 114358605185036) (lf 59928820162573) (lf 59928820162573)) (node (lf 7449944145) (lf 1153040264211398712) (lf 7449944145) (lf 7449944145))) (node (node (lf 1253401) (lf 107213927055404) (lf 1253401) (lf 1253401)) (node (lf 135802102669463) (lf 7896071249239915102252) (lf 135802102669463) (lf 135802102669463)) (node (lf 65426915254295) (lf 107762206408726) (lf 65426915254295) (lf 65426915254295)) (lf 3449251))) (node (node (node (lf 9463472261) (lf 3260741) (lf 9463472261) (lf 9463472261)) (node (lf 30239724199943) (lf 783720896249823248) (lf 30239724199943) (lf 30239724199943)) (node (lf 12819226783) (lf 1071957876786708536) (lf 12819226783) (lf 12819226783)) (node (lf 141302345474265) (lf 135253889826896) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 9597722763) (lf 89620398407696) (lf 9597722763) (lf 9597722763)) (node (lf 11745452171) (lf 8264925054926368129048) (lf 11745452171) (lf 11745452171)) (node (lf 48933703852101) (lf 140749300629512) (lf 48933703852101) (lf 48933703852101)) (node (lf 16577781927) (lf 1153049059096592422) (lf 16577781927) (lf 16577781927))) (node (node (lf 10537312403) (lf 864776894858919964) (lf 10537312403) (lf 10537312403)) (node (lf 105564995961000) (lf 8264916051025648255006) (lf 105564995961000) (lf 105564995961000)) (node (lf 16040648847) (lf 8707836057283482812428) (lf 16040648847) (lf 16040648847)) (node (lf 7986896951) (lf 9002983993249698086980) (lf 7986896951) (lf 7986896951))) (node (node (lf 119307280507017) (lf 1008901984982138926) (lf 119307280507017) (lf 119307280507017)) (node (lf 3825655833) (lf 963865983540887598) (lf 3825655833) (lf 3825655833)) (node (lf 1108004270019068102) (lf 1153040261929697302) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 3457297))) (node (node (node (lf 1543626759) (lf 3359063) (lf 1543626759) (lf 1543626759)) (node (lf 1384489) (lf 963870381587218448) (lf 1384489) (lf 1384489)) (node (lf 869299194305118384) (lf 8707502788712033533960) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1876131) (lf 134156391448686) (lf 1876131) (lf 1876131))) (node (node (lf 42334217805837) (lf 105557613084688) (lf 42334217805837) (lf 42334217805837)) (node (lf 130303739125925) (lf 7895918118056491204636) (lf 130303739125925) (lf 130303739125925)) (node (lf 128106595147973) (lf 9076689871766028861448) (lf 128106595147973) (lf 128106595147973)) (node (lf 7449976939) (lf 1062958375522631750) (lf 7449976939) (lf 7449976939))) (node (node (lf 47830433718279) (lf 819741997224189982) (lf 47830433718279) (lf 47830433718279)) (node (lf 16443220153) (lf 1008893184392658974) (lf 16443220153) (lf 16443220153)) (node (lf 15034097864) (lf 1153011674090078222) (lf 15034097864) (lf 15034097864)) (node (lf 7047159865) (lf 9002983994349209714758) (lf 7047159865) (lf 7047159865))) (node (node (lf 1269907) (lf 1008911876090257472) (lf 1269907) (lf 1269907)) (node (lf 516157) (lf 8265105220901695832128) (lf 516157) (lf 516157)) (node (lf 15101272279) (lf 127554489745446) (lf 15101272279) (lf 15101272279)) (lf 3522845))) (node (node (node (lf 7305658333200028598407) (lf 3514795) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 92919941079177) (lf 6715317487938654404632) (lf 92919941079177) (lf 92919941079177)) (node (lf 11953832472922519257092) (lf 108860778528776) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 7315693637) (lf 8560118002699601379364) (lf 7315693637) (lf 7315693637))) (node (node (lf 9961448974183116652550) (lf 878287699444989976) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 61026049777679) (lf 6715398554930970476572) (lf 61026049777679) (lf 61026049777679)) (node (lf 128107132035209) (lf 8781713103371979554824) (lf 128107132035209) (lf 128107132035209)) (node (lf 15906717924) (lf 140753059053672) (lf 15906717924) (lf 15906717924))) (node (node (lf 118208171548823) (lf 864783498371137576) (lf 118208171548823) (lf 118208171548823)) (node (lf 65424767508503) (lf 8265042157312772997160) (lf 65424767508503) (lf 65424767508503)) (node (lf 16443449541) (lf 11812372500) (lf 16443449541) (lf 16443449541)) (node (lf 140753999085758) (lf 1153056758496673872) (lf 140753999085758) (lf 140753999085758))) (node (node (lf 10551960982613777399822) (lf 783709901133381648) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1564827) (lf 9932333076) (lf 1564827) (lf 1564827)) (node (lf 680011) (lf 2097328) (lf 680011) (lf 680011)) (lf 3309863))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3309867) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1335331) (lf 963853888912556048) (lf 1335331) (lf 1335331)) (node (lf 1548349) (lf 1044920335768289302) (lf 1548349) (lf 1548349)) (node (lf 1728715) (lf 127555697705016) (lf 1728715) (lf 1728715))) (node (node (lf 13745036271621) (lf 3244399) (lf 13745036271621) (lf 13745036271621)) (node (lf 101716168335497) (lf 8264843990133075312664) (lf 101716168335497) (lf 101716168335497)) (node (lf 13490495621) (lf 130851011411976) (lf 13490495621) (lf 13490495621)) (node (lf 15906709733) (lf 1153040262869221412) (lf 15906709733) (lf 15906709733))) (node (node (lf 11745222791) (lf 878297595049787416) (lf 11745222791) (lf 11745222791)) (node (lf 97318524510375) (lf 8264925057125391384604) (lf 97318524510375) (lf 97318524510375)) (node (lf 8560262138234951729288) (lf 1153055654153191432) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1957999) (lf 140753998577782) (lf 1957999) (lf 1957999))) (node (node (lf 118208171532435) (lf 1008898686447255592) (lf 118208171532435) (lf 118208171532435)) (node (lf 93696104730989123407855654) (lf 7084333445201925619756) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 16443482261) (lf 129752305074196) (lf 16443482261) (lf 16443482261)) (node (lf 17248813248) (lf 1153052360986968152) (lf 17248813248) (lf 17248813248)))) (node (node (node (lf 1089541) (lf 3350935) (lf 1089541) (lf 1089541)) (node (lf 95119098552453) (lf 864777994168942608) (lf 95119098552453) (lf 95119098552453)) (node (lf 4362592287) (lf 2097307) (lf 4362592287) (lf 4362592287)) (node (lf 6376054815) (lf 127556637229126) (lf 6376054815) (lf 6376054815))) (node (node (lf 110512261111941) (lf 3219847) (lf 110512261111941) (lf 110512261111941)) (node (lf 8560118005452542083208) (lf 6420241640352802766872) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1646665) (lf 9002758780282980319240) (lf 1646665) (lf 1646665)) (node (lf 7986798663) (lf 7674728331454972461094) (lf 7986798663) (lf 7986798663))) (node (node (lf 14161207443) (lf 878288799225069596) (lf 14161207443) (lf 14161207443)) (node (lf 8781505959783715651726) (lf 6420223629252828135454) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 100344827939109294114947084) (lf 135249326424076) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7718199347) (lf 8707755023276515573828) (lf 7718199347) (lf 7718199347))) (node (node (lf 48929945346057) (lf 1008900885470511148) (lf 48929945346057) (lf 48929945346057)) (node (lf 9076653869361651925158) (lf 1008900880974053420) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 103367511432038939215151126) (lf 129752439291926) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3211529))) (node (node (node (lf 11074117765) (lf 3227975) (lf 11074117765) (lf 11074117765)) (node (lf 88859811120682653817520134) (lf 963864884028997648) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1441187619047702584) (lf 1044953871208480856) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 140752589652184) (lf 134154915053656) (lf 140752589652184) (lf 140752589652184))) (node (node (lf 7453250302387237781643) (lf 107212852920336) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 59926403964965) (lf 7896071238244798824472) (lf 59926403964965) (lf 59926403964965)) (node (lf 57729259970569) (lf 7674728314962298044424) (lf 57729259970569) (lf 57729259970569)) (node (lf 860233) (lf 140749837828152) (lf 860233) (lf 860233))) (node (node (lf 10537345173) (lf 85767007789084) (lf 10537345173) (lf 10537345173)) (node (lf 11289920813158002606098) (lf 7895990176750040891422) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 130855441318030) (lf 91268994875406) (lf 130855441318030) (lf 130855441318030)) (node (lf 16577781943) (lf 1153052359644790852) (lf 16577781943) (lf 16577781943))) (node (node (lf 828746454143238280) (lf 900827140072210486) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12953526455) (lf 8265006136212335362102) (lf 12953526455) (lf 12953526455)) (node (lf 1777753) (lf 118758262374436) (lf 1777753) (lf 1777753)) (lf 3277077))) (node (node (node (lf 4765048839) (lf 3277145) (lf 4765048839) (lf 4765048839)) (node (lf 57728185999399) (lf 1008911876090232848) (lf 57728185999399) (lf 57728185999399)) (node (lf 1153027620096901296) (lf 8707529810309797806088) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 1925315) (lf 17181884534) (lf 1925315) (lf 1925315))) (node (node (lf 85771370446980) (lf 5100560400) (lf 85771370446980) (lf 85771370446980)) (node (lf 130304812916909) (lf 7379454319987958022172) (lf 130304812916909) (lf 130304812916909)) (node (lf 128107668906183) (lf 9002947931467330224136) (lf 128107668906183) (lf 128107668906183)) (node (lf 16040943787) (lf 972891880533196880) (lf 16040943787) (lf 16040943787))) (node (node (lf 30238650327047) (lf 900806791725080606) (lf 30238650327047) (lf 30238650327047)) (node (lf 16443023509) (lf 7895981175048344272936) (lf 16443023509) (lf 16443023509)) (node (lf 1990867) (lf 9002893891570336563214) (lf 1990867) (lf 1990867)) (node (lf 1693417238545760312) (lf 1153049061244076102) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 85837127663780156267462668) (lf 117653516156963) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 516139) (lf 747682759421771784) (lf 516139) (lf 516139)) (node (lf 15101272265) (lf 17181229094) (lf 15101272265) (lf 15101272265)) (lf 3490079)))) (node (node (node (node (lf 1335429) (lf 3506477) (lf 1335429) (lf 1335429)) (node (lf 417827) (lf 774704900767711248) (lf 417827) (lf 417827)) (node (lf 4094009373) (lf 1441947) (lf 4094009373) (lf 4094009373)) (node (lf 1810525) (lf 135252279214136) (lf 1810525) (lf 1810525))) (node (node (lf 40134926082057) (lf 3408241) (lf 40134926082057) (lf 40134926082057)) (node (lf 97318121808009) (lf 6715326495137909162008) (lf 97318121808009) (lf 97318121808009)) (node (lf 1630279) (lf 792723703497785352) (lf 1630279) (lf 1630279)) (node (lf 16443613413) (lf 828759099599945766) (lf 16443613413) (lf 16443613413))) (node (node (lf 44531361898509) (lf 864780748853870616) (lf 44531361898509) (lf 44531361898509)) (node (lf 97318524477583) (lf 8264961085922410414108) (lf 97318524477583) (lf 97318524477583)) (node (lf 12175328511995280900106) (lf 7231790286609372577804) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 1958123) (lf 1153030368606601272) (lf 1958123) (lf 1958123))) (node (node (lf 118209782145159) (lf 819749701120606252) (lf 118209782145159) (lf 118209782145159)) (node (lf 93696104730988573316399126) (lf 7084369473998944649260) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1098999269854691476) (lf 8707800032884510294036) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 3219847) (lf 9003074085033454960744) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4630585349) (lf 3473729) (lf 4630585349) (lf 4630585349)) (node (lf 15369347237) (lf 1008893184392282128) (lf 15369347237) (lf 15369347237)) (node (lf 12953575607) (lf 828753601303609382) (lf 12953575607) (lf 12953575607)) (node (lf 12986944728738600517712) (lf 135253218738246) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 900812293645844612) (lf 3441021) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 3154485291) (lf 7895981166252251250712) (lf 3154485291) (lf 3154485291)) (node (lf 40136939708425) (lf 936845488643768328) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577798375) (lf 1153030367398641702) (lf 16577798375) (lf 16577798375))) (node (node (lf 15944596496389) (lf 774708756574732316) (lf 15944596496389) (lf 15944596496389)) (node (lf 106114751783085) (lf 8264898036627138740254) (lf 106114751783085) (lf 106114751783085)) (node (lf 16040730827) (lf 1044931879969292300) (lf 16040730827) (lf 16040730827)) (node (lf 1108019665060905138) (lf 8560226106682844512324) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 48932092846101) (lf 878301994572759086) (lf 48932092846101) (lf 48932092846101)) (node (lf 9076653868811560468630) (lf 819750794793762862) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 135804250415303) (lf 936845489583292438) (lf 135804250415303) (lf 135804250415303)) (lf 3178765))) (node (node (node (lf 13221798021) (lf 3424585) (lf 13221798021) (lf 13221798021)) (node (lf 100616656707719) (lf 900815587817930768) (lf 100616656707719) (lf 100616656707719)) (node (lf 175926223011896) (lf 140753058881640) (lf 175926223011896) (lf 175926223011896)) (node (lf 827427) (lf 130857453863016) (lf 827427) (lf 827427))) (node (node (lf 42332338626571) (lf 94560953065488) (lf 42332338626571) (lf 42332338626571)) (node (lf 11068532857727317475340) (lf 6198817663272125448220) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 57730333745161) (lf 9002893888271801679880) (lf 57730333745161) (lf 57730333745161)) (node (lf 128108474212521) (lf 1044942877501489220) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 10537312389) (lf 963877533110681628) (lf 10537312389) (lf 10537312389)) (node (lf 12282388627) (lf 7896026205547059920926) (lf 12282388627) (lf 12282388627)) (node (lf 53331750395921) (lf 108861181181966) (lf 53331750395921) (lf 53331750395921)) (node (lf 7986913369) (lf 8560226107782356140102) (lf 7986913369) (lf 7986913369))) (node (node (lf 972878684850667656) (lf 1008913531129298998) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 106115288719513) (lf 1008906378532192310) (lf 106115288719513) (lf 106115288719513)) (node (lf 48934106505241) (lf 17181212708) (lf 48934106505241) (lf 48934106505241)) (lf 3277079))) (node (node (node (lf 13355786375) (lf 3539291) (lf 13355786375) (lf 13355786375)) (node (lf 57727112224777) (lf 117653516156944) (lf 57727112224777) (lf 57727112224777)) (node (lf 614467) (lf 8707538817509052563464) (lf 614467) (lf 614467)) (node (lf 8929278100447367282850) (lf 8560036937906308562980) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 94568470126724) (lf 117653516083216) (lf 94568470126724) (lf 94568470126724)) (node (lf 8707709976289488486564) (lf 6420241642551826022428) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 128107132035269) (lf 8707836055084459556872) (lf 128107132035269) (lf 128107132035269)) (node (lf 7315742797) (lf 1044953872617767000) (lf 7315742797) (lf 7315742797))) (node (node (lf 84023517438318590189256710) (lf 107212987531294) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1098979476094877844) (lf 819747496258879528) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 16443449555) (lf 9002983963562884136974) (lf 16443449555) (lf 16443449555)) (node (lf 208914457788476) (lf 8560262142076933308496) (lf 208914457788476) (lf 208914457788476))) (node (node (lf 990895282651873428) (lf 123156241842252) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 11584834534455200006170) (lf 10403020812) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 1008925627905540248) (lf 13960085584) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 3260709)))) (node (node (node (node (lf 1335431) (lf 3506479) (lf 1335431) (lf 1335431)) (node (lf 1466531) (lf 900805692213133328) (lf 1466531) (lf 1466531)) (node (lf 12953559213) (lf 13288824902) (lf 12953559213) (lf 12953559213)) (node (lf 761933) (lf 118760409858116) (lf 761933) (lf 761933))) (node (node (lf 79791760605869319544422404) (lf 3252619) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 128104447385737) (lf 7895918115857467949080) (lf 128104447385737) (lf 128104447385737)) (node (lf 98531217821732469624815622) (lf 8707601867903835865096) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16443547813) (lf 1044931881714122790) (lf 16443547813) (lf 16443547813))) (node (node (lf 1225023080250851340) (lf 89620398833688) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 131403519221903) (lf 8265006121918684200988) (lf 131403519221903) (lf 131403519221903)) (node (lf 59928551710789) (lf 101164465455116) (lf 59928551710789) (lf 59928551710789)) (node (lf 1958063) (lf 9076734934150581715000) (lf 1958063) (lf 1958063))) (node (node (lf 7896026202252887867526) (lf 94563100622883) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 105015777091735) (lf 8264961094718503436332) (lf 105015777091735) (lf 105015777091735)) (node (lf 1761367) (lf 91269531746326) (lf 1761367) (lf 1761367)) (node (lf 3326211) (lf 1153052362329145452) (lf 3326211) (lf 3326211)))) (node (node (node (lf 2483200005) (lf 3178821) (lf 2483200005) (lf 2483200005)) (node (lf 30239724216359) (lf 92364077334544) (lf 30239724216359) (lf 30239724216359)) (node (lf 12819292335) (lf 936849887965347896) (lf 12819292335) (lf 12819292335)) (node (lf 1585320401457315920) (lf 129756331606096) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 1138699) (lf 3383707) (lf 1138699) (lf 1138699)) (node (lf 11745468587) (lf 7379481339386699038744) (lf 11745468587) (lf 11745468587)) (node (lf 57730333745223) (lf 1071953477465128968) (lf 57730333745223) (lf 57730333745223)) (node (lf 16040911047) (lf 8707836071577133973542) (lf 16040911047) (lf 16040911047))) (node (node (lf 86321931657363) (lf 819744752848519196) (lf 86321931657363) (lf 86321931657363)) (node (lf 864788446912544936) (lf 7379472335485979164702) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 16040730767) (lf 7969930265536739541004) (lf 16040730767) (lf 16040730767)) (node (lf 2007283) (lf 1153035866970128452) (lf 2007283) (lf 2007283))) (node (node (lf 84122774184073) (lf 95662612439086) (lf 84122774184073) (lf 84122774184073)) (node (lf 4362543159) (lf 7896071250339426730030) (lf 4362543159) (lf 4362543159)) (node (lf 118211661586583) (lf 1153030366324899862) (lf 118211661586583) (lf 118211661586583)) (lf 3293455))) (node (node (node (lf 1543577607) (lf 3391821) (lf 1543577607) (lf 1543577607)) (node (lf 8486285992611741450374) (lf 864791188308672528) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 106115557171377) (lf 78074452492296) (lf 106115557171377) (lf 106115557171377)) (node (lf 1925349) (lf 134156257230956) (lf 1925349) (lf 1925349))) (node (node (lf 24740957921293) (lf 100059182293008) (lf 24740957921293) (lf 24740957921293)) (node (lf 97318390292621) (lf 7084261378811794538524) (lf 97318390292621) (lf 97318390292621)) (node (lf 99135754527527676485861384) (lf 8560181037701221892104) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1049465172316979368) (lf 936857585956028486) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 1237015) (lf 756694358199435294) (lf 1237015) (lf 1237015)) (node (lf 16443138197) (lf 8265006123018195828766) (lf 16443138197) (lf 16443138197)) (node (lf 5436416017) (lf 129751902421006) (lf 5436416017) (lf 5436416017)) (node (lf 7852597337) (lf 1153035867104346182) (lf 7852597337) (lf 7852597337))) (node (node (lf 221195) (lf 963875879145463872) (lf 221195) (lf 221195)) (node (lf 12416524441) (lf 8265042170506912530496) (lf 12416524441) (lf 12416524441)) (node (lf 6510288921) (lf 108862791794726) (lf 6510288921) (lf 6510288921)) (lf 3440925))) (node (node (node (lf 11208417415) (lf 3440993) (lf 11208417415) (lf 11208417415)) (node (lf 10920940896786378424328) (lf 6198808653873847435288) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 1663171) (lf 11812274184) (lf 1663171) (lf 1663171)) (node (lf 7047258181) (lf 972874287541846052) (lf 7047258181) (lf 7047258181))) (node (node (lf 25839664226311) (lf 123158389325840) (lf 25839664226311) (lf 25839664226311)) (node (lf 8707709976289488437388) (lf 774704902915325980) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 128106595131529) (lf 8707908112678497615880) (lf 128106595131529) (lf 128106595131529)) (node (lf 892973) (lf 1108004267401068632) (lf 892973) (lf 892973))) (node (node (lf 118207768879251) (lf 774711505823563816) (lf 118207768879251) (lf 118207768879251)) (node (lf 31339772796967) (lf 864783492532666408) (lf 31339772796967) (lf 31339772796967)) (node (lf 14832836805) (lf 1153056754067488782) (lf 14832836805) (lf 14832836805)) (node (lf 17248936127) (lf 8781713142954398154832) (lf 17248936127) (lf 17248936127))) (node (node (lf 10551816850382935736334) (lf 711652306021711888) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1548443) (lf 738675560569667598) (lf 1548443) (lf 1548443)) (node (lf 778323) (lf 15973351534) (lf 778323) (lf 778323)) (lf 3211559)))) (node (node (node (node (lf 1597579) (lf 3522871) (lf 1597579) (lf 1597579)) (node (lf 88255274378863047984037892) (lf 756691601501437968) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12684992669) (lf 15570526312) (lf 12684992669) (lf 12684992669)) (node (lf 15101304989) (lf 135253084520516) (lf 15101304989) (lf 15101304989))) (node (node (lf 110511187370119) (lf 3449251) (lf 110511187370119) (lf 110511187370119)) (node (lf 128105521160329) (lf 7084306412609045069848) (lf 128105521160329) (lf 128105521160329)) (node (lf 15503909063) (lf 7674593206973476683784) (lf 15503909063) (lf 15503909063)) (node (lf 7047274567) (lf 7674674288259443916838) (lf 7047274567) (lf 7047274567))) (node (node (lf 1543675923) (lf 963877532842246168) (lf 1543675923) (lf 1543675923)) (node (lf 131403384938639) (lf 963856087936237596) (lf 131403384938639) (lf 131403384938639)) (node (lf 59928551661581) (lf 118756651761676) (lf 59928551661581) (lf 59928551661581)) (node (lf 7315726417) (lf 1153052358839484472) (lf 7315726417) (lf 7315726417))) (node (node (lf 13745439023113) (lf 963864884028997667) (lf 13745439023113) (lf 13745439023113)) (node (lf 135801968418983) (lf 8265006130714777223212) (lf 135801968418983) (lf 135801968418983)) (node (lf 65426781003847) (lf 108861718052886) (lf 65426781003847) (lf 65426781003847)) (lf 3482023))) (node (node (node (lf 10000343173) (lf 3293509) (lf 10000343173) (lf 10000343173)) (node (lf 56628540203047) (lf 819749693805658128) (lf 56628540203047) (lf 56628540203047)) (node (lf 1564847) (lf 972885282054144068) (lf 1564847) (lf 1564847)) (node (lf 141302345474257) (lf 17181573200) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 11476770955) (lf 83567380201488) (lf 11476770955) (lf 11476770955)) (node (lf 15772016811) (lf 7084369463003828371480) (lf 15772016811) (lf 15772016811)) (node (lf 57729796874309) (lf 7674674271766769500168) (lf 57729796874309) (lf 57729796874309)) (node (lf 15503777959) (lf 1153051258119880742) (lf 15503777959) (lf 15503777959))) (node (node (lf 10537312403) (lf 878307490923020316) (lf 10537312403) (lf 10537312403)) (node (lf 105564995944616) (lf 6715398556030482104350) (lf 105564995944616) (lf 105564995944616)) (node (lf 130855844004038) (lf 1153040261258608652) (lf 130855844004038) (lf 130855844004038)) (node (lf 7986667575) (lf 1153040265016705092) (lf 7986667575) (lf 7986667575))) (node (node (lf 119309428007063) (lf 1008913530592428078) (lf 119309428007063) (lf 119309428007063)) (node (lf 35737953443865) (lf 1008901980485681198) (lf 35737953443865) (lf 35737953443865)) (node (lf 972895731106496662) (lf 91270471270436) (lf 972895731106496662) (lf 972895731106496662)) (lf 3490065))) (node (node (node (lf 2617368583) (lf 3408215) (lf 2617368583) (lf 2617368583)) (node (lf 31338833174565) (lf 1008906378532012048) (lf 31338833174565) (lf 31338833174565)) (node (lf 9445602264933595545776) (lf 9002650693891923230728) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1925351) (lf 135255903092846) (lf 1925351) (lf 1925351))) (node (node (lf 81000834017446539126980612) (lf 107215269134352) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 130303739125901) (lf 8264852999531353325596) (lf 130303739125901) (lf 130303739125901)) (node (lf 110514274869385) (lf 1153030365385375752) (lf 110514274869385) (lf 110514274869385)) (node (lf 7449960491) (lf 1071965574777389126) (lf 7449960491) (lf 7449960491))) (node (node (lf 47832447000599) (lf 819744752982736926) (lf 47832447000599) (lf 47832447000599)) (node (lf 12416491669) (lf 6420241649148895789096) (lf 12416491669) (lf 12416491669)) (node (lf 1728595) (lf 972874286065451022) (lf 1728595) (lf 1728595)) (node (lf 1693418338862825560) (lf 9076770970644182138950) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 1269899) (lf 1008913531800387648) (lf 1269899) (lf 1269899)) (node (lf 499763) (lf 963880277192048712) (lf 499763) (lf 499763)) (node (lf 14564384969) (lf 129753513033766) (lf 14564384969) (lf 14564384969)) (lf 3359007))) (node (node (node (lf 1122313) (lf 3539297) (lf 1122313) (lf 1122313)) (node (lf 128104447402149) (lf 7084252369413516525592) (lf 128104447402149) (lf 128104447402149)) (node (lf 97926681079912863791333380) (lf 114358336749576) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7315693605) (lf 1153022670682914852) (lf 7315693605) (lf 7315693605))) (node (node (lf 96217938911371) (lf 734173610880778264) (lf 96217938911371) (lf 96217938911371)) (node (lf 11142112669538808283150) (lf 7084333436405832597532) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 128107668906121) (lf 9003074032256896827400) (lf 128107668906121) (lf 128107668906121)) (node (lf 130307833233580) (lf 1099008063262589036) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 100615582834823) (lf 92364077334563) (lf 100615582834823) (lf 100615582834823)) (node (lf 30239992635415) (lf 963862685006004264) (lf 30239992635415) (lf 30239992635415)) (node (lf 14564237461) (lf 101165002326036) (lf 14564237461) (lf 14564237461)) (node (lf 17181884606) (lf 8707908156658962727000) (lf 17181884606) (lf 17181884606))) (node (node (lf 855771350710796430) (lf 819738698689216528) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1466539) (lf 10403086356) (lf 1466539) (lf 1466539)) (node (lf 12765570287955020955674) (lf 107764488110136) (lf 12765570287955020955674) (lf 12765570287955020955674)) (lf 3326247))))) (node (node (node (node (node (lf 1106053) (lf 3375405) (lf 1106053) (lf 1106053)) (node (lf 303139) (lf 1008889885857349648) (lf 303139) (lf 303139)) (node (lf 4362575917) (lf 11007123492) (lf 4362575917) (lf 4362575917)) (node (lf 1728667) (lf 129754720993336) (lf 1728667) (lf 1728667))) (node (node (lf 22541666230281) (lf 3285391) (lf 22541666230281) (lf 22541666230281)) (node (lf 128105521160359) (lf 6198817661073102192664) (lf 128105521160359) (lf 128105521160359)) (node (lf 125907571875973) (lf 135249057988616) (lf 125907571875973) (lf 125907571875973)) (node (lf 16443580645) (lf 8707908128071660404772) (lf 16443580645) (lf 16443580645))) (node (node (lf 11745353871) (lf 819738698689306648) (lf 11745353871) (lf 11745353871)) (node (lf 97318524510351) (lf 7379517370382741323804) (lf 97318524510351) (lf 97318524510351)) (node (lf 8560262142083443769480) (lf 1153056753664835592) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7449960495) (lf 7674728341350577111096) (lf 7449960495) (lf 7449960495))) (node (node (lf 100615985488007) (lf 1008913530189774888) (lf 100615985488007) (lf 100615985488007)) (node (lf 93696104730989123407855638) (lf 783720898263105580) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16443285653) (lf 135249863294996) (lf 16443285653) (lf 16443285653)) (node (lf 3162371) (lf 1153055659521900632) (lf 3162371) (lf 3162371)))) (node (node (node (lf 872488965) (lf 3375425) (lf 872488965) (lf 872488965)) (node (lf 11342749829) (lf 900806791724777488) (lf 11342749829) (lf 11342749829)) (node (lf 4228309039) (lf 747687708499165220) (lf 4228309039) (lf 4228309039)) (node (lf 1843297) (lf 129755660517446) (lf 1843297) (lf 1843297))) (node (node (lf 110512261243017) (lf 3375485) (lf 110512261243017) (lf 110512261243017)) (node (lf 8560118009301034123400) (lf 6715389545532692463640) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 44535120453701) (lf 1153012773199069192) (lf 44535120453701) (lf 44535120453701)) (node (lf 7986798631) (lf 1153029267886997542) (lf 7986798631) (lf 7986798631))) (node (node (lf 7748434236364146507923) (lf 756694358065217564) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8781505959783715618958) (lf 7379454321087469649950) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 100344827939107644646129676) (lf 17181016076) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16577896691) (lf 9002902928456405270596) (lf 16577896691) (lf 16577896691))) (node (node (lf 48932092846103) (lf 1008900880973979692) (lf 48932092846103) (lf 48932092846103)) (node (lf 9076653869361651925142) (lf 8265105209906579554348) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 103367511405016791359471638) (lf 130851950936086) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3293449))) (node (node (node (lf 13221601413) (lf 3260743) (lf 13221601413) (lf 13221601413)) (node (lf 88859811120685952352403462) (lf 1008900880973791248) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1441187619047702584) (lf 140751985139800) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 140752589652176) (lf 135254426697816) (lf 140752589652176) (lf 140752589652176))) (node (node (lf 1155085) (lf 89620801110032) (lf 1155085) (lf 1155085)) (node (lf 59926403915789) (lf 8265006119719660945432) (lf 59926403915789) (lf 59926403915789)) (node (lf 57730333810761) (lf 7969876220142187741192) (lf 57730333810761) (lf 57730333810761)) (node (lf 860201) (lf 891820490170613828) (lf 860201) (lf 860201))) (node (node (lf 10268876933) (lf 107212853313564) (lf 10268876933) (lf 10268876933)) (node (lf 1499315) (lf 8264925058224903012382) (lf 1499315) (lf 1499315)) (node (lf 1712209) (lf 11812323342) (lf 1712209) (lf 1712209)) (node (lf 16577650871) (lf 1153055658179723332) (lf 16577650871) (lf 16577650871))) (node (node (lf 972861642219094152) (lf 100066497495094) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 12416639145) (lf 900819986133090358) (lf 12416639145) (lf 12416639145)) (node (lf 6510288983) (lf 127554355527716) (lf 6510288983) (lf 6510288983)) (lf 3326229))) (node (node (node (lf 9597689991) (lf 3359067) (lf 9597689991) (lf 9597689991)) (node (lf 57727112241161) (lf 109956263641104) (lf 57727112241161) (lf 57727112241161)) (node (lf 1597507) (lf 1153002877594271752) (lf 1597507) (lf 1597507)) (node (lf 1925283) (lf 792724804888477732) (lf 1925283) (lf 1925283))) (node (node (lf 94567463469188) (lf 10939367440) (lf 94567463469188) (lf 94567463469188)) (node (lf 130304007577741) (lf 756690504405811228) (lf 130304007577741) (lf 130304007577741)) (node (lf 119310502125705) (lf 9076734907762302648328) (lf 119310502125705) (lf 119310502125705)) (node (lf 1071986469458493610) (lf 1098992670099800144) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 47830836371463) (lf 900827138461597726) (lf 47830836371463) (lf 47830836371463)) (node (lf 846777896962130068) (lf 8264916056523206393896) (lf 846777896962130068) (lf 846777896962130068)) (node (lf 1728659) (lf 8707800029585975410702) (lf 1728659) (lf 1728659)) (node (lf 208914994790492) (lf 1153051260267364422) (lf 208914994790492) (lf 208914994790492))) (node (node (lf 103914386137229) (lf 117658683621452) (lf 103914386137229) (lf 103914386137229)) (node (lf 516123) (lf 828747552714588168) (lf 516123) (lf 516123)) (node (lf 15101272217) (lf 12349472824) (lf 15101272217) (lf 15101272217)) (lf 3522847)))) (node (node (node (node (lf 1597573) (lf 3359023) (lf 1597573) (lf 1597573)) (node (lf 1351843) (lf 783712100156669968) (lf 1351843) (lf 1351843)) (node (lf 499757) (lf 12349300792) (lf 499757) (lf 499757)) (node (lf 6510321741) (lf 17181376568) (lf 6510321741) (lf 6510321741))) (node (node (lf 79790579942186610048679940) (lf 3457393) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 128104984289445) (lf 7084261376612771282968) (lf 128104984289445) (lf 128104984289445)) (node (lf 12027736550504451858498) (lf 6789140484234552836104) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 15906676933) (lf 891809494383247398) (lf 15906676933) (lf 15906676933))) (node (node (lf 44531361898505) (lf 864774695835664408) (lf 44531361898505) (lf 44531361898505)) (node (lf 131403519221927) (lf 7379562406379015110684) (lf 131403519221927) (lf 131403519221927)) (node (lf 1925323) (lf 90169349013516) (lf 1925323) (lf 1925323)) (node (lf 16040943791) (lf 7969930289725995352120) (lf 16040943791) (lf 16040943791))) (node (node (lf 6715326495144419672198) (lf 864785697394393132) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 101717107957927) (lf 7379517379178834346028) (lf 101717107957927) (lf 101717107957927)) (node (lf 1098997070428668052) (lf 1153040261795479572) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 3227907) (lf 1153051262549065832) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1409392645) (lf 3506497) (lf 1409392645) (lf 1409392645)) (node (lf 15369281669) (lf 774711497837576208) (lf 15369281669) (lf 15369281669)) (node (lf 12953575599) (lf 1044926383417786406) (lf 12953575599) (lf 12953575599)) (node (lf 12986944728738600517712) (lf 17181491270) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 7379454317793297612932) (lf 3473789) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 3154468875) (lf 8264916047727113371672) (lf 3154468875) (lf 3154468875)) (node (lf 48933703852103) (lf 972874285662797832) (lf 48933703852103) (lf 48933703852103)) (node (lf 15638257863) (lf 8707800042780114944038) (lf 15638257863) (lf 15638257863))) (node (node (lf 10182728842672787832836) (lf 774704902311346204) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 106114751783081) (lf 6420241643651337650206) (lf 106114751783081) (lf 106114751783081)) (node (lf 14027415695) (lf 140749300662284) (lf 14027415695) (lf 14027415695)) (node (lf 2007157) (lf 8707800059272789360708) (lf 2007157) (lf 2007157))) (node (node (lf 48932092846089) (lf 864786796906020910) (lf 48932092846089) (lf 48932092846089)) (node (lf 1515577) (lf 7896026214343152943150) (lf 1515577) (lf 1515577)) (node (lf 119311441649815) (lf 140749300744214) (lf 119311441649815) (lf 119311441649815)) (lf 3244301))) (node (node (node (lf 7231862348606289805445) (lf 3457353) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 100617059360903) (lf 95662612267024) (lf 100617059360903) (lf 100617059360903)) (node (lf 106115691389105) (lf 76974940848136) (lf 106115691389105) (lf 106115691389105)) (node (lf 843843) (lf 134155988795496) (lf 843843) (lf 843843))) (node (node (lf 24740957888523) (lf 94568939094032) (lf 24740957888523) (lf 24740957888523)) (node (lf 11068532865973856059404) (lf 6346391615862070296604) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 99135754527527676485877828) (lf 1153029265873731592) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 128108541542600) (lf 1098986073030033476) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 10537312389) (lf 1008895937198424092) (lf 10537312389) (lf 10537312389)) (node (lf 12416606373) (lf 8264961087021922041886) (lf 12416606373) (lf 12416606373)) (node (lf 5436448785) (lf 114358739402766) (lf 5436448785) (lf 5436448785)) (node (lf 7986913337) (lf 8707800060372300988486) (lf 7986913337) (lf 7986913337))) (node (node (lf 972878684850651272) (lf 105558217064483) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 101717107875993) (lf 8265105215404137693238) (lf 101717107875993) (lf 101717107875993)) (node (lf 5973401625) (lf 11812519974) (lf 5973401625) (lf 5973401625)) (lf 3424537))) (node (node (node (lf 10134610055) (lf 3318163) (lf 10134610055) (lf 10134610055)) (node (lf 57728185999369) (lf 123151745384464) (lf 57728185999369) (lf 57728185999369)) (node (lf 680003) (lf 1153003977105915912) (lf 680003) (lf 680003)) (node (lf 1876069) (lf 8707610890496253411364) (lf 1876069) (lf 1876069))) (node (node (lf 1171471) (lf 117660831105040) (lf 1171471) (lf 1171471)) (node (lf 8707655931444491223180) (lf 6715389547731715719196) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 114912455598217) (lf 9002983960264349253640) (lf 114912455598217) (lf 114912455598217)) (node (lf 893029) (lf 1062968271127281752) (lf 893029) (lf 893029))) (node (node (lf 84023517546404981246148614) (lf 963857187447791646) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1098981675118133396) (lf 7896026211044618059816) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 14564352149) (lf 1153040261392826382) (lf 14564352149) (lf 14564352149)) (node (lf 1711431637323710524) (lf 8707836094666878156880) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 990895282651873420) (lf 123151745384515) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1564861) (lf 828747552983023628) (lf 1564861) (lf 1564861)) (node (lf 778333) (lf 14496956504) (lf 778333) (lf 778333)) (lf 3309861)))) (node (node (node (node (lf 1597575) (lf 3277107) (lf 1597575) (lf 1597575)) (node (lf 1351717) (lf 85767007469584) (lf 1351717) (lf 1351717)) (node (lf 12953559197) (lf 13959913552) (lf 12953559197) (lf 12953559197)) (node (lf 6241755165) (lf 127556503011396) (lf 6241755165) (lf 6241755165))) (node (node (lf 79791760605869320014209030) (lf 3375481) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 101716705222793) (lf 8264852997332330070040) (lf 101716705222793) (lf 101716705222793)) (node (lf 12027736550504384708614) (lf 1153011673687425032) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15369543845) (lf 1107982276497424422) (lf 15369543845) (lf 15369543845))) (node (node (lf 1225023080250851336) (lf 83567984533528) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 96218744414351) (lf 900805692481929244) (lf 96218744414351) (lf 96218744414351)) (node (lf 59928820162629) (lf 107761535320076) (lf 59928820162629) (lf 59928820162629)) (node (lf 7449976937) (lf 8560262128882793775160) (lf 7449976937) (lf 7449976937))) (node (node (lf 7896026205551489900678) (lf 94568939356204) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 101717107859607) (lf 7379562415175108132908) (lf 101717107859607) (lf 101717107859607)) (node (lf 65426915254343) (lf 11812388886) (lf 65426915254343) (lf 65426915254343)) (node (lf 3350935) (lf 1153055660864077932) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630683653) (lf 3195205) (lf 4630683653) (lf 4630683653)) (node (lf 30239321546759) (lf 963862685005709328) (lf 30239321546759) (lf 30239321546759)) (node (lf 12819292319) (lf 972878684984377400) (lf 12819292319) (lf 12819292319)) (node (lf 1585320401323098192) (lf 130855843250256) (lf 1585320401323098192) (lf 1585320401323098192))) (node (node (lf 1006739467) (lf 13086851107) (lf 1006739467) (lf 1006739467)) (node (lf 11611234443) (lf 783709903146827800) (lf 11611234443) (lf 11611234443)) (node (lf 48933166964745) (lf 1098975075229401096) (lf 48933166964745) (lf 48933166964745)) (node (lf 16040911015) (lf 1153040263003439142) (lf 16040911015) (lf 16040911015))) (node (node (lf 10268876947) (lf 819740898585133084) (lf 10268876947) (lf 10268876947)) (node (lf 97318457409704) (lf 774706002426953758) (lf 97318457409704) (lf 97318457409704)) (node (lf 16040681671) (lf 9002947933666353479692) (lf 16040681671) (lf 16040681671)) (node (lf 2007269) (lf 8560262135479863541828) (lf 2007269) (lf 2007269))) (node (node (lf 101715094462613) (lf 963865983540813870) (lf 101715094462613) (lf 101715094462613)) (node (lf 31339772715033) (lf 8265006131814288850990) (lf 31339772715033) (lf 31339772715033)) (node (lf 135804116164759) (lf 8707800033984021921814) (lf 135804116164759) (lf 135804116164759)) (lf 3375377))) (node (node (node (lf 2617319431) (lf 3457357) (lf 2617319431) (lf 2617319431)) (node (lf 8486322021408760414342) (lf 900819985864507408) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 141300197728433) (lf 792711608869699592) (lf 141300197728433) (lf 141300197728433)) (node (lf 1990885) (lf 135255768875116) (lf 1990885) (lf 1990885))) (node (node (lf 42333143965709) (lf 100066497314832) (lf 42333143965709) (lf 42333143965709)) (node (lf 130304007577771) (lf 7379409283991684235292) (lf 130304007577771) (lf 130304007577771)) (node (lf 114912455614661) (lf 8707754990291166740488) (lf 114912455614661) (lf 114912455614661)) (node (lf 128108541313192) (lf 972886382975057990) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 30238650343447) (lf 774708756708950046) (lf 30238650343447) (lf 30238650343447)) (node (lf 12685090981) (lf 900806791993557022) (lf 12685090981) (lf 12685090981)) (node (lf 6510223377) (lf 135249460641806) (lf 6510223377) (lf 6510223377)) (node (lf 7852597305) (lf 8560262136579375169606) (lf 7852597305) (lf 7852597305))) (node (node (lf 1286299) (lf 1008911876090232867) (lf 1286299) (lf 1286299)) (node (lf 106115288604825) (lf 963875879145537600) (lf 106115288604825) (lf 106115288604825)) (node (lf 5973286937) (lf 114360350015526) (lf 5973286937) (lf 5973286937)) (lf 3473693))) (node (node (node (lf 13355901063) (lf 3473761) (lf 13355901063) (lf 13355901063)) (node (lf 97318121824421) (lf 6346382606463792283672) (lf 97318121824421) (lf 97318121824421)) (node (lf 1728707) (lf 101164197019656) (lf 1728707) (lf 1728707)) (node (lf 7047258149) (lf 1044931881579905060) (lf 7047258149) (lf 7047258149))) (node (node (lf 25840603766799) (lf 734172511369134104) (lf 25840603766799) (lf 25840603766799)) (node (lf 1433647) (lf 7895981168451274506268) (lf 1433647) (lf 1433647)) (node (lf 128107668971721) (lf 9076842994153359736840) (lf 128107668971721) (lf 128107668971721)) (node (lf 7315497005) (lf 140751985311832) (lf 7315497005) (lf 7315497005))) (node (node (lf 87421443301511) (lf 783718705078321192) (lf 87421443301511) (lf 87421443301511)) (node (lf 31339772698647) (lf 7896071247040891846696) (lf 31339772698647) (lf 31339772698647)) (node (lf 16443482329) (lf 82473304375316) (lf 16443482329) (lf 16443482329)) (node (lf 16577847487) (lf 9003074071839315427408) (lf 16577847487) (lf 16577847487))) (node (node (lf 10551960965571011592206) (lf 756688302966505488) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1564851) (lf 828747553117241358) (lf 1564851) (lf 1564851)) (node (lf 778315) (lf 16376004724) (lf 778315) (lf 778315)) (lf 3227943)))) (node (node (node (node (lf 1335443) (lf 3359035) (lf 1335443) (lf 1335443)) (node (lf 10773348921001831055364) (lf 774706000279355408) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1564735) (lf 15838961772) (lf 1564735) (lf 1564735)) (node (lf 1810589) (lf 17181474884) (lf 1810589) (lf 1810589))) (node (node (lf 110512261111943) (lf 3506553) (lf 110512261111943) (lf 110512261111943)) (node (lf 6789194545579406164104) (lf 7379454317788934766616) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 14430036103) (lf 7969741112153366380552) (lf 14430036103) (lf 14430036103)) (node (lf 7047274535) (lf 8560118003799113007142) (lf 7047274535) (lf 7047274535))) (node (node (lf 10134659219) (lf 1008889885857701912) (lf 10134659219) (lf 10134659219)) (node (lf 7010555477762724118670) (lf 1008892084881031196) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 100344827939109294114947140) (lf 127552744914956) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 202317522370640) (lf 7674737355146901635140) (lf 202317522370640) (lf 202317522370640))) (node (node (lf 31337759301653) (lf 963864889196724268) (lf 31337759301653) (lf 31337759301653)) (node (lf 135802505322663) (lf 900814488574951468) (lf 135802505322663) (lf 135802505322663)) (node (lf 65426780905495) (lf 114359276273686) (lf 65426780905495) (lf 65426780905495)) (lf 3514795))) (node (node (node (lf 11074084997) (lf 3342661) (lf 11074084997) (lf 11074084997)) (node (lf 88858040197222780681601030) (lf 864785690750451728) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1564831) (lf 1044942876092203076) (lf 1564831) (lf 1564831)) (node (lf 141302345441489) (lf 127557845188696) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 13624254603) (lf 107212584452112) (lf 13624254603) (lf 13624254603)) (node (lf 15771984011) (lf 819738700165857304) (lf 15771984011) (lf 15771984011)) (node (lf 44535120437257) (lf 7969822176946659196936) (lf 44535120437257) (lf 44535120437257)) (node (lf 1908841) (lf 936849889374634040) (lf 1908841) (lf 1908841))) (node (node (lf 1220755) (lf 900805692213452828) (lf 1220755) (lf 1220755)) (node (lf 1466419) (lf 7084333437505344225310) (lf 1466419) (lf 1466419)) (node (lf 114362766901390) (lf 82472901722126) (lf 114362766901390) (lf 114362766901390)) (node (lf 16577880279) (lf 8707908145663846449220) (lf 16577880279) (lf 16577880279))) (node (node (lf 101715094446217) (lf 864791194952532022) (lf 101715094446217) (lf 101715094446217)) (node (lf 4362543145) (lf 8265105211006091182126) (lf 4362543145) (lf 4362543145)) (node (lf 1108004270019068054) (lf 11812503588) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 3522833))) (node (node (node (lf 4764852231) (lf 3424599) (lf 4764852231) (lf 4764852231)) (node (lf 22542605918217) (lf 900825483422728208) (lf 22542605918217) (lf 22542605918217)) (node (lf 1153027620231151800) (lf 9076437670186895654920) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1892547) (lf 17181818990) (lf 1892547) (lf 1892547))) (node (node (lf 95118293049483) (lf 109955994902544) (lf 95118293049483) (lf 95118293049483)) (node (lf 97318390243469) (lf 6346436651858344083484) (lf 97318390243469) (lf 97318390243469)) (node (lf 119311039013063) (lf 7969930263337716285448) (lf 119311039013063) (lf 119311039013063)) (node (lf 16040960235) (lf 1098987172541661254) (lf 16040960235) (lf 16040960235))) (node (node (lf 30238650327059) (lf 864780749256523806) (lf 30238650327059) (lf 30238650327059)) (node (lf 16443187365) (lf 6715389554328785485864) (lf 16443187365) (lf 16443187365)) (node (lf 7718232147) (lf 1098975075632054286) (lf 7718232147) (lf 7718232147)) (node (lf 1693418338862825528) (lf 1153040265150922822) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 1286173) (lf 109956263641155) (lf 1286173) (lf 1286173)) (node (lf 499755) (lf 1008923970718318668) (lf 499755) (lf 499755)) (node (lf 14564384921) (lf 130853024677926) (lf 14564384921) (lf 14564384921)) (lf 3408159))) (node (node (node (lf 13745036271623) (lf 3162467) (lf 13745036271623) (lf 13745036271623)) (node (lf 101716705222823) (lf 7379400274593406222360) (lf 101716705222823) (lf 101716705222823)) (node (lf 11953940559313576148996) (lf 118756383326216) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7852564549) (lf 1153029267752779812) (lf 7852564549) (lf 7852564549))) (node (node (lf 10671480971) (lf 711652308504789016) (lf 10671480971) (lf 10671480971)) (node (lf 11142328850567594852390) (lf 7379481341585722294300) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 8560262142083443769540) (lf 1153051256106614792) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15906717868) (lf 140753327489132) (lf 15906717868) (lf 15906717868))) (node (node (lf 118207768879239) (lf 92369916100648) (lf 118207768879239) (lf 118207768879239)) (node (lf 65424633258023) (lf 1008898681950797864) (lf 65424633258023) (lf 65424633258023)) (node (lf 16443449493) (lf 114359142055956) (lf 16443449493) (lf 16443449493)) (node (lf 17181819070) (lf 9076843038133824847960) (lf 17181819070) (lf 17181819070))) (node (node (lf 87421510402190) (lf 864774695634010128) (lf 87421510402190) (lf 87421510402190)) (node (lf 1466523) (lf 828747553519894548) (lf 1466523) (lf 1466523)) (node (lf 1810643) (lf 108863999754296) (lf 1810643) (lf 1810643)) (lf 3375401))))))
set_option maxRecDepth 524288 in
private def p31240 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x437e21c877ca1bb00ec054801101cd436e0cb8d7d0356380a0cbc1a9035e36020c9c1970026064a86cd0d921b6371c1348e04a1b709b41378dc0a1b3320463b826b18e11c0e30d85e50c851bfe38186550dfd435e30a80d920be1be416790d5915e202e448880a9153150c29e80c3021107ae30f81ea8ae715cc3054811860222a44558810a1a702ec07150d181fe008a12cc43708760962867c4350745433608f8190a1971a3c38141ef83ae07ba864c0d9163d431e347900c843b081c01882c7043907be30f81eea18b05441b550c381760422860c0bb01cd3fb60ec8fed0c1542fe10890bd8d760962294c42f0a5142ee32190b98c0214f285bc61b0c8542d61f983f906621182411c3ed1066208a40dc89d103542ce30f844ca1630bb417a82b701c9080e21d8202a15f075c0f750ad81760392855c213056e008a84ac059212942a61bc824490831e8c3c4c7891082124a853c5650e59429600a866ca1471aa4249c46b0925428623580650929427e1a38402a13b1fcc3d1509b80ce4192148c29105d51fae3f59099914a1e9284bc56b0c15425623584930126424e42088a30f45424638a81090a7d423e33687290c1542363138784a1171a3437d5089840e00c433b8220a10f1aac3685085800a1fa44518786a107081c8078220a10317943c2507f884611123ccc8a90f3221cc318507d8e7a226e45687610f371e6c44d507b8c221d9a23ec46908f9343601880391a19123e235848ea0f31fa483bc8a3108141d66df8df104c2373a839c207043941c603480aa8adb15b4305506f80f214fa836c3610b1541ae6118c1b0ea23072834c4690cea12f423e50678cee00d410f5065856a030408440ed887e1dfa074c0e9001203b27e5c4371f95416e82d8630a0c71d1c3be506183a610a40ab81f8a08b108c822505f881e1be43b6505d8c66416e224905990f221ec41745f383b20802294c2b5065a0c92291c5230be614a2824c6150de63eea821c783208310cc3bf478d8c4a074c0ac81f708cb1694231c85f0fc102ce23283ef08c502c6059800701611e2e002878d0f1502fe05f80e6a0070cb480147cf913a1f3a6eac43d0f0102061088397050e095a028c05500ae01640298051010235346ce8deb1baa0c3410890511c4a410435d8e2d0ea637fc13f839704a141068288e250422412412c8dff07421d4c71640838cee0872040c11100aa014c0408d9f0a6634fa040c11100ae014c02880811bda353c6eb830d0d7a414481090491c660e8470087531c750206088808100fe020c02b805900a6014481290410d7a1fc482490430a66414482c8d52a0871af482487f1061a410c82ccd510eb63522824c21120b11fc623987f0a087084435e830d1aa6138414190432091416613f839704ad410e8218256a0af158c2df50558b5a128a829c5710b02182a828c2110d620a0c12a504f81820c5c084504d8d0e1b42825c39b0e91412623984e10d5e128a823c347074941162058448a087060454f50418a66351281fc5630c151f0e45287c28b6b14ac2da860aa07b1a5c026848a907b21bc41e4865914a1faa3f8c5af09be128a3cbc7970fe11f1e3cb87c6818b0774062430586160c1420147dd910e21923d0c7e70c661e8443e414f829e1f7281dc2590d6e1aec3c050398d76095a81bc21104b140d6091818ea067047c0c74fa78c3a3e9a818c2b506560c92817c41d03d9053e45a8870827b053c09e8022a05b04e40a48022a0570ad419241ed8c3e07b2814c5350a763882813d0150c6540966f68d470a6637aa101c1d9020e080a811c7150efd408610886bd04b1407e2b185908f5f22543d7501383ae404a80ec13110761f1644387c4a037229441b50198d7a095a42dc8b510b5405e3e98872901322ac40450159f6e21ca42fc79b10bd404e20b81eea0230cbc22e500f907a21bc3f74863906e2294431500d8dbe1bf2805c32f2001402615a83209c9f1ab436746d98db21d543ab8e028db338143ac8e3e8daf1b5c32986d89c8b382c722875b1c9d401e3ec88b0a00b031c3748ff8911f021c63a479d8f3a223a7f2c40d1fc9400e20a845aa0030f5c22d4fff87a63eaa7fec3fd06513fee109821508053fe615a82f09fef1b1c3904ff584c2372a7f9c8290fa722ac3e947bd9fb611123cfc79f0f793fc61118fef88320baa7f6c12504013fae23a84770c153ee67dc87229fd304a4397858c9fcf1bd41674fe58c321bd43b64fe3868e3f8615a841908053f7e0e8861903c13f763b48fdb9f6e20a27ecc41b03d93f5e1788fd584460cea5d5c42308422eaa7e9c30107d20e1a7e8c2351b9d3f3e30c876a9f9b052c0e74fcb83b205e41004fc985320cea7e3c7e90fe7228c3f94fc581ee351a418c7a1106121fe3c4887f0ca1204e44888129f870c04445880f916a203a7e0c11f00453efe0ec82029f7b158c2c64fbb8e3e1db47dcc88d1f6f22ac4544fb583a6109422481fb1f67209c7d8c8b50fb91f9643d87e49f5f031c1784fad87a23eae209845a9f5310641764fa7883a07ba7d2c4230812074422480d5105e078c3ecc79f0fb13e8e0e880d503c604547d0c7d311561ee20f6c1d7028a07b27cfc6630cba0764100817b02f21d22226c1d703d9112e22683db08953e760e98623084a07e231bc0a7039d18d631b85ef0c693e6e1d984210895) (ReplayFast.packedGroup 6 0x219c2a1519f8f261fea8ced01b08f5463e28c847ca31b406c23f51539f6207e28a3c6b5094543f687e9112a22b14648344fe79fce428a888c68f0915435e08f88948e5b1cb4336508b8c0a14fa81dcfb71fc93f9e42587fd04853e8e1878e458d6e095245ac03708fd22ae30d8646914710fc7df489d8f8a001244ac191032a10dc7df48918d7a128a443c6af09451e2e07c878a9107019488848818342451a12bc27f04ad21ee2068fa290f3103c86b486f8dbe422a436c211207521ae2078fe68db31b64722486980ce463a433c6ab22c11936030864c90b31a1488a485780ca454a041c207010507860e881e083eb074c0fa41fb83a607ea10dc2070435088610382208433081c10c421f840e087a0f1c1d103c507960e881e488f711a423d448188d212020fcc1d303f107de0e981f6848f0824123423f841208fa24ac46b0929090e104824284830824120449788d6125a419c4c1231902e641980b8903b20cc40e47e790661f9a3edc8330fb51efe41987be900b21ec402485590f621e2412c87b10b11e5641287948f5320943d4479190de1e423c9c86f0f25212643788488f6b21bc3da48539122215a427c891109d200e44888028f7722443dd484d913a2132400c89d10011eae45587aa87db22ac1f648519156215240bc8b5102d206645a8818868b221c1a2450d912a14323c3c8a30f0d194644186509043220432845fd90da17f240bc8670bf9201643585fc8f5721a42fe450d90a214323c8c8530a190fb641083ec868b205c1a242b3900a0aca05cc7ab017100163c880048f1f1e3c00247878f0e00123c9c79300091e563ca800483d7075c0f5513380be44ca8cdc61d0c8546662ed90b6a1cf070c873511380ca444a1d5c473075544c625b913084b3084412c421d8cfa0872851c0652145343601a8d0ca0cf09ac8335003885e400a3f8c0770fe1413e038904e9f4f075c7d3412783b6049a160c21305810956108825484a7084412941e983ae07a20f8c1d703e108c6107823084a3084412844a388e6128a0ffc1d903fd07f60ec81fc9f9f10447e7448b88e2122a81cc0752071458e35c9162810301d4040430784260c1a828c07120a1418e21c9062a04301e4810503d88e240f28cbc3fd07f20e928cac0230cbe09528c9c5630b7546460b8802285eb01ac1088281061a0952177c2ef07e60bd28c7c297015145ae260916aa31b00dc8b5518b8dbe1bea8c4c6010a7d461e3479140a30b0cec7f0833c9fc710d47f147fd904a1ff2371c2650dc50e3e1c78402a07308441d09038a3071e2c42151818c0a170a8bfc2f701f545f610883990d76094a12bc21104ae09541c78304a2430844890517b84fe40628b6cff30885160e235916c8ae7160c2b9514584120bec121447f88d211fa122c20904891b8e104869f22890c1e3718306a2f309fc1cb83d8a2ef0c3c85e48418d3a21028bac10b012542f603a8211074242f28b9c69d092540661089018a2e300a40d58094a2df0404011516d8b3212528b5c4690cea11fa80cc3972031448635d9120a2d31b8430551678e2a37528b2d099012943b603b90ec8adf15bc305516388e601dc2dc84a28f9b01843e6516185361b4a001c00301f51ec645187b0910b2254442513f837a44fa8afc1c1007a02ba8aec0b501f5207e45a881f07d9448e3579122a2b710641b74845908a44ca8acd1550121455e342900ca2ab1ea4412884b092311ac248515386ee444a8a8c1c1007a02aa885c0652216444a8a7c2112031164e0da80ae8b1f163c2ff8592a277019489d510ba2161ff28a6d0ff21f5452e249884581f61ecc42251258d0e229635686d0906f20dc45280652249452621683a307e2116a894c6b1051213d48945147806e047423f816f106a1f2645187c88c9b1934325914586ee09128a1c6050b7545062388047091544fe2d8839b032544f61ac8351080544ee35290fd012d443602c910d0129025e1048096a2731a2436842018402430a89bc11d02dd43b6357847309ca43b2828c30d20a143f687e8848a2471a2489151358b66182a82ac4730d5a139482a51338d42124a183c30705ae0304160513180b21a921cfc39d073e100a897c395080544b61088256a2571abc26d91298d121b52893d0990121449642190a2a153443404840998412015c04bc6a72151000604b80010131448e26d86cea2430e6412b511b88d2446a88fc2bd0805426684c8836a23b00b487d511b805a11fa88cc2090d4e0e0412251178d62445614186d0a2270824354824481031ac4040511188d608243548245092a443e1b985950e9144363d4910b904a212c85146a588d61a942cb8494a2130c3c82851078386441614b80b0a20710fc2f951018ac6170a171c2e305aa100a87fd01b108543f643787fa8f131e2441a50d385ce039a0f3c2e303ce434a87dc4690cfe11fa87cc5df20ad1fe61c087f8a1ef02543d3c86f0f4d0eae35c806d09450ea61d483f7075543d601d90c0a1e71a1c36a5067840e419a3fcc2090ff143c62198ffea1df1fdc3d9c8950f6543b62d784a2a1d7002c003818ea1d3001c0c847f98d3e018412247cd841204740cf8377048a05bc3fc88870f99439e14e84fd01610dc6113815306db0dc41f8836ca1cb12642dd501980f24062871c1450c3e1632811c43d2045438627686890d9d)) (q (ReplayFast.packedGroup 6 0x4d9602c826926c94d9e1319365835e02529b1c5c50b151e5e3cb8650a6b34d6410e5361808200f42c5535f9f8e08729aecc15095630729adc6030c0e162a9acc7ef0f4e49e29abc6ab21c14d563119330a26f16541b98055033a44da9a9c6b104a94d462d683a6a69f11cc2a2534d884a111a9a5c15903ed481e35e8079240d4d2606d81e28397052c1ea81caa68f1a3c3468588a5b3184496c40c38186182a9a2c1850312008a9a1c5630bba162a9a0c437031617ca99fc17b0be54cf621b818703f94cee309932b202e18c299cc61326564cde80b8632a66b18d408a93338f7e21f2998c1fb05a3053c31842cd85a20f7c166532f8bbe4c7a996c0ef0a8946068c08544a657103406a81e2a65316ac29f532782860db2992c40725d539be64a8e8704ce39ba193c71506470c9c1fc8322a647031c990c41b25f5417e30792ad20bd0ea612483a8a6071d1c981531f828a162a98ec17f03994c6e30e8fd8a63310cc3c1930aa62f1aec1295315818e07a2989c2ad10f14c46219845aa01710bc805530f807a02b2986c41703d94c2e20983d308bd4c260388250a60f0ab437b80db059d4c168b1889107494c0e0c083a6a6031b1c77d52ff8f3a1c8a97ec51101894bee0a181e8a5f31a4411852b782524ada97bc6150ed94bd6209845e9137226c7e752f38f06191a94ac61b25294bc620b90b2a5db1b1c97652ef8e721e02406c41708bd079640687d903c94bb60438cf8a5d70ab4167476f8df218543b752e980fa0a92973c61520bd093e12790cea5cb1e4c41052e38e5e3f3a8f5c42d23d54b8642a889ea5bf088c1b352dd868e0daa96dc7bd0ed54b6622292d79fb61db296ac8250a3d4b4e3638762826b18747d3844d0086037c09a8022a5a31a4c24552cf84a640843888542a59b1adc12952cb84be3a52964c83111414b1e7db876aa58b1b1c39152c39f721d9a960c4110c321ba43b652bf82860daa95ec22306d14aee20a832d253d4ae62b185bc893b127433652b78e5e0daa95ac23507094ace0a5836aa56301c401152af8de61d9a943c657250d4ab645888550c594aae2e38634a5530dbc1fe82eca54f0fe417652a588661e0c23052a38bee1492950c15108994a7e2178460a53b18748da529b82ba0e1a94cc5e7252f186c32252958bb61912949c79b1159209641288b0a52322bc4298524a51f1a3c946c2eb25170ae437d528980964442943c6630df53eae21683c51f550c7e124831ea50b187480952838c3a42ba940c7bb0fc549fe02b84b70d5202548498494a3531fac2748181015d1fae27491a8800306a491687eb00013f060378fc0a4fb1aa4121431d80e20c7293dc677005647d293cc09500a20002938c54f24e149de01681af22cb459487d52758d161b428b5c02922e242648b55273805a4632722c0711c8949ae34590868f1700a4935464f808a08c20b5c7a30f921fcc3d2820924560ddc08e864f047e1e2c0b55271906e11f2937c4eb0ab549b634191f8a4d7130c23f52078d2e0134903526990ba1682372c6e50581499e0168094a4cb0c3419b5175804e014c8ba45ab8b56182a907d20f043d498e17d91f6a4c315d42b5925f8a5e182a92ec68909da450292dc04d241309f4904523d8d1248f292cc5390c15495e34386cea4ab1a0c23e509d8d46009c085909ca4a71a0410f518f8d06463a928c4ed0da5493e1a383a6a49b129436b524b823e17ca924c6a30485491e8df87a28dab1a2427886d4a48b1a8c02b810f213b0bec049909d048546368c68094a48713dc36b52418d5e139436a523f816e0bec07d518da31a1e9212bc35704ae194c118834f05a60c14201839304a148f626d848aa4771af412a523985a6100a91bc311089e3f2291ac027021648ce029913321260242918c06b015d1eb63c387ad01b948be0dd9070a45b00dc10f522b80c20ddc12252298ca608c27fcc4191ff1489e34584e9244b1abc36a522382ea049a910c1732155487e14a803f00d6482290ec68b0461486e01c868308fe486641f8797043d485e01c8683231948568df87e8a427159c09352118d561b3a907c7ed0f8a04c2906c03f05dd482e3419073201e11fa904c6b10d16481e89682551fc608c2902c04109de02b2901c6970461480616f8230a3ff01a40dc80a8a30711ac8c18582a3fb01b427480aca3f7010427a80aca3f300e423f51f78d3e099c12151f58f4a47ce432821ea3e3015c1339170a3df1e14228878088f700dc23d431d863a1adc81b4e45863a39128f6c023030604222b7c5790add05ae08e819f02d5160e0318582a3d70f3422d51e9885a11728f3c6310f5621ca8f2c34706cd478e15e866ca22f1a1c88b51e18c1214fa8efc65d0df5477637280bd0581476e2188fbea3b31aac8eb50698a2e41a28ebc6850da1475621c8402a3a7116419d51d188b20cf28e7c7fb048d47361c881948dc7018437151cb86c216228e4c03b0151471e40b87d0a38b186c2c551c38ee2150a8e0c5d50b8e28128dfd077214546f609f8126a22b00cc88a47b38f6603ea8ddc34706d146e6020848aa36f1ab436a51b5882e11328d9c43103f9211e01b90fa8fbb211c3ee85d8a3630d2409351af851201ac05647b38f661e3a87fd0ff092946b6140806b1f4546ae24586930b1946a60368886a34f1aac2a151a58082468e344848aa343) (ReplayFast.packedGroup 6 0x15c9b352b7896e4d92958c03126b145ae260916a908b017c422509d80ba4272950c05927294a0621c9302a4fb158c99752798c4a4d2a932c41b257d498e0139278a4ab106495e51f1899a47c2928c0350431482e3449250a39b015c931518f8062463a869c0392415048e09191cc83ab011c86940b983aa02e21a2c20d06890ace10582b28a1b11b4286479188da1e42916c40d224d30f62088c3c985301b46145203807249528a5c283229547de032927ca23b130c88e476f881e1dba8dbc61f2541079e02181e6a34b0134901518d89ea4692448c079112145fe218933ea263183c2a58632a24f185c9a450ff889a42bc05d813ca1f7104430c87d31f6e078495b8fcea1ef092486750a5880e110a619c617186541e621d810703f904d620e8134a0df1e14811506b8f0a03b2813c6210c2618c280cc3c108953f561a384191fc63f541b3446588ca07e27f3c1fb2502045a0f6c41b03d9227605b802f1139312e312815903f10c7e21a831e989310fc3be4c4582f210dc1d14c4387fa0fc411182ec987f0c8419280bb256130f630c81e29877153c08a4c3980e242fa61bc7a103f530ce06b81e2985f183c3194c2d80d60a0405643e3807e0a3497c438b805a19d48c6869d005a19d42e790ff08fd0e261c583e30711096612c85f29857015c8fb4c2989c64e42613c4e9234930166098c1b095230525fbc68317ed300e341803918052fbe0328bee97ef00e45fb4c03a43243ea5ffc0390d0641ca13ec27d05d12fe600b90a497ef11f4807907297eb13b48884bf197d206a487b87ee97df1aa47f340018d0600025f4c6832459124e83c849297cf1d1c2e1485989ae44421fdd0270ed9000e0018c0c85d301141744003983e000c342825b07f622948ec878089df012497c4003983e000c12d8be706be30a497c804d0092163a001c00326d50c36038906a800713bc6028be90006001c0388bf5061a042c42c8bf0861b096c6148be709de30145f78c0317d2311400180791886166425b8c2b0056069402a91588007096c6148be709de30145f78c0317d230ac0158c45034a01543039121189616fc5fb80030f46024425284b71122310a001c59b034a015412d90770f621f248988c432476453c17b830d06e62fd4001816e97ef13bc6028be903ae41ac5fa810b17e20b9c0744bef83b6181c0ec807520720e5c80c85bb03312fa61368c0697cf13bc5f78be7236e4dfa5f3cbe726b62fa25f7c4ef17ca30a412d92f905c201240228007004a01347d1926517c213bc5f2825b17ee2fe40298bef188a30e45f88c3f098606bc05b810b012248cc3d18c430f6245fc91d4bef80a630f41378bff17de30cc61b81ab1066042c8934be5985a2fa45f2826517cd2fe661d826f18912fde5fc826f17ed2f8e6138be317ca09745f34c29985213bc12d860926ee41bc3428c2ea6ef0b8437f506f84b618246029389271e18248378c0490b3075c0ee8858985f49049bb4c05985e4de45f44bf597f209b45fa4c03980a09b4601536b89de2f82614c4ef17c2096c61482e1067a4dac9bec45918494dae12d9243181e09bc60e4c2da6d64df2614c25b27064e4c27b914b184f30a41348263184d30a6616825f18514e0e603826d18394dfe61c826d185146de13791b6985f4dfc617825f18554dfe133826d184d4df661c826718594de65f2826117c54dae1378263185d4d6e135826f17c546de5f482691855452e3589382a0d707740ec830d021130060da80a890b30b9c07142e98d220ba411846558d622162277cc0109de30243588859181913be2778c0f04b6097432a4c0189de096c6078c1d04d61956603914b181913be12d84ef03861954600912120d61a149ba4c0189de06e40e1825b0c0e4d6c600868509d246dc3f5535b9802096c36b825b09f64de232ac25b00ce01ac03686551803096c606936b2296301a32ac6090ca913be2778c0c8cab47642a244ef84b6452c27781db03b230040348191031e0e6c1cb8c070caa4daa8a5c03f25f1195636b860709d213f42dd44ef84b613bc0128041007e00ec01e914b0caa197437f82c317da301c609868326fa305c28c82210fde20f492a9115094a1b4c60e514ba2961bfa912c6852449452e2778007181a00f401f804104b64dfc8a584592576095412d80b1180e4d6c27e936aa29702c425280070076303401e804106760bdc5f6935b09ce13f427c8c15183a4e3460b80630d3a2fcc086914aa6ff194c37d44ef84b613bc05451e183b607749bf44ef80da303443484ef23c14dae6048261183913be277825b0c06181c05884f926d54be617092f8a73b42648b8539b906a0bdc9cd520f8d02483a9cdc7f304854e66345828f0da54e5e7e39072a72b12b424953938532490a9c8c03b01594e3e7d18540a71b18240ee81d902120c5429e5389861a01c47d19388a717097c04953898c1248ec29e53878c3210443b653859f66111a61ec4c5099a30f291dc0792475227644e8130a7071a143695381834a166493f537f8cb2196c01144ef8d1e0104277848aa6fb180c30380b109f2162a9aed35d18254dee239853ca6f318249bbd1d90a794dd635886d0a36f46dc2df53738d620a1c368537183ba0764084514b816e452a9b7c27d0da14db623884730a094dae2c586030c0e472a3c4c0330f1211fa9b4c4eb0915))) (q (q (ReplayFast.packedGroup 6 0x505e3c28c24a77f0d1c9408bdb0c4a2edc07b842b03f61f7c1a38419282e43ec58a47e5a0de1f928b7c10522dd3a5e0ed83491fc11f96a008b5508322edc07b94390e1a1c449df87e504461e143be83f724aa0d9c397812902862c5440ac619082250cc0f047e58e0a2edc5e2842916f20cec96682351d1a3a5c181837b102a1f940fa53bf8e0a2edc5aa8bc508524efc11992cd217a0c0c05388150fca07ec3128bdb0bc60732a1cd40108321e143bf83f7287250fe111942ca8732d545db80f728710e3617e83e9071950067e594010e2a41aaa00cbc5087e41aca00870d0e224efca1ec78518914efe4ec89dd0ee24efc0538223054a1b34336834b0e4e49529dfcbb716f20cec9df543b8456051c1b6543986764f629f6d3ed173950de07b842b2729501e6228179280e0952967d309259d50d66a493091ba150ce8038fcea64b03549b393252863202c3eb542f876a2ec407b8b4ea85b052c1b3542ba6ce2c32a07c3bf281d50a695a83e905f9509e5868c331799509611590aca8470b4c1b4542186961c9c959541fa186001c860541d81c2008aa0dc72f0ed5506630f8feaa82f106421c834703ae050c201836705b207a2a0ac07504a9504e7d981f4a8230f041da8ac0a81f0ed45b8540d87fa0c82a05cff308914fd67d98448a75310941e0938518954e8e1b691a50b1d431620d90c4a1bf3ecc0fd41cb881612548378785039603b41aa84490efe20a41fb83ef1f6e37ec9d4833886ab108c2128b4683971e1486f81cb06aa0ce437f93f486ab1ddc359840b27a211244148fb7184a10647fd8dfb06760d54201925505721c9ca0543558676088c359834b0e924e8c05385e306aa4fde0a5836c86ab0d540e753a388164f4422488291f6e4e8a3a0d3450be5072e86f87770f0a1d04a0683391d8a1bfc77f93f70dea2e2c2119045077e209c5b38fb1014e17a40e5815502f22cec07b81f4a81b0d1c3598c25081610647fd8403057237ec19d8fd524aa502c4598831208a112422589bd084a0f045a38abb188a04dc0a3824d2155502e397876b0c1a3fac39b866ca7670f0455d50df8f0a437c3be83f72766102c9e8844910523edc20c8dfb27530cec111836702964e8e20593a32751502685e886d280f01c40ff540590da01c47df540388721e02a00c31d10da01d40fe53fd979a2ef49fe8b7ea7ff05740d853fd846a0ec47464fd79fae0db2200c3fd07e610048f153fb87fa0fcc1b453f98cb619641fe83f305760dac1b48049026e008a9a7c475269d3fb62f98fed03294fde77f8ec50dea0f0455753f59dfe3b1437a83b517294fce1b4836b009208c2818c43d275a0ad40839079206240e419453f18a1e1b9a9f7c34900454fb65db931317b10df617e837d03e94fa6207861926ce401c3b653e588164f94223882710523ec47db876d0bde18649f48b0ca7c31cbc1b753a58e8a4e923cfc79f105d0c9619093e106491ca66ea860b0d721ca42d98748a7d70aec19451e39ff6478c20153e9950a418456e53e7867e0ff41c2823306514f962128421169d4f8e022921ca7a3108c9e8512180e244829f0c07122594f7e857844d008643029eed36727b73fcc22553d99a8e2de45db8bc526123f426f0cddb1bc61d2c6f053d79a2637b40868d46a7ab41948618ff0a7a722cc418844aa7a310845d8502b887a40aa9e7c0bb1fe14f361a584028e5b083c1af822d0e594f2e32b86530e914f263b5860d03e14f1e9ac836ea78b17bc30a81fb16b54ef62018ffb057219b29bdc47526f54ed65bf8c3315d548e620c834f24713bee00c8194892b12543c293b4892b125425293bd0f0a408c5ec854f1df6088c1618dfb1c7a3734173829704fe0a646938c891bca394c844810b0fd2356483b85332787428c7174efb96f20cec3638efb0d0a47644528778a783019c0ff53bd892a1e149de53bf846a3a629decbd927771bcc72c53b998ea373c9dbc06b04a14d0e13a80c7042e0bca24ac4950f0a4d0c9dad02327654d0e374840b075e112c4148fb70ed21db4397860d0bde185430c8c2b078e0f5411193a9163e0ebc22588271f6210644f689f1179a41840a88b5b06de3124076834b0d661b7c3a4866d0d1e4d0a615d023271d0bfe1f482fe892b1e1424a8c2b27670ce46fd4c2ba766096c17b8dfb052e09fc14c828b1bca39646448dcd1ca630ac37a86ef1f8e086a9d9c49527630cf46fd42c181820b0224ac40b075e1294161844b10523edc811938f04b60f541118dfb052e09fc14c92f72752379472c8c891b9a394c02b86ef04362fdc38e869f0fd2387c71e907709d6135c7248e2f0b9e12529d7c34f08054eb621f8780a7571bd46f953a9a5ee2b2a9d3c7130cd94e963a0866ca1ff187c87f53a38782383a9a4c6f926914e8621087bca73f04a4397858ea63f17a498f53958c4a07ea9c7c33b1bf54e360778fbea71303dc0ab81f4a707102c973887911660f944188448a6ff10dc201537982aa06ca900c045240146de20d91b6a6ef05a49b5c62503f13ee6379854f1f724bde37992f6a6cf186499553659fca1864803932a877b0ef4225535b8dea39629acc3fd05e54d2e17782f3056a0cea9a4c0d9059d4cbe4078826a607106c226527184460aa20b5c06102d509e62aa927084af09e412b438b89560e2a96cc03502614afe20592d8a57b) (ReplayFast.packedGroup 6 0xc342018785209e3562186c30d17e52c565db80f7178a055c43689d780e201d469f4741819a0d4419889dd0e82076419893e51faa0d1c126813728a51d06066835106622b1c0ec828127ca0d1c7ea92550f0a3124076906322ee2f6c2bf85cf1e3636ec0d18cf2819b0d441988bb7044610643a08b5501ee03345e28347074a0e8c9df83670e8e43343c2806f1ab103361a88bb716aa10ac07b822325d21f945ea8555019a2c547eb87b9111a045c03e82a50d7e1c843c287050efd03361a88bd50aaa276c4eb82c3264e1cbc5ec855b0c2a1bcc6e18767114e22bc7d887bb0f3a07d408a872302be05940669084a5d30d445db8b5501ee10ac1118ac727121f8c3dd879d17b21bcc2a792e90e451d061a88331044610643a08347074649541b38c450f0a062c5638bdb0afe173c72454a780d206527ebc4111fad1d06198878506a227644ee8c4901da529c359822308320ff415b82b927f60d9c39387490cda1a1c152803d0e81529e198878506a203b462486b3178a076420c840306961d24707933f07762b1a449c71520111efe08b87210f7e224a5f2cbe5045a1b42a52c43308bd514e20c840328a6051c85554a3981e3524201806f20c952860058194a93f01ac896549d87723742a4dc3311f59507606f941ca9330cc4059549785520a8485fc06b217d0d462208350a11343ac8ff5085a11200c4842549582ae0e1aa49c1550be5524606381eea91f3fc41fe836685c70b8c0f7548d8c2a146c3b6518180ea4602a45d3172042094403a85c086a346dc1a85489992e098467c548782ae365a9f0cfdf1f9e04a49f054859032203c7df85f301de05541c1c2fd07d20e0aa41c03d06cd50469d9819486a341bc1a854058f0a383a9f2c43f28094f464149044a7670d2408f8366a64b0ff41b7435198560b0c3c28c251bf60cec12d82231b9a4f441aa9325075e09fc14c83c7052e112c6f28e531912209c33b869f0056015c407881904361fa43f687f320ee1f14121824506a24ecc3bb8e650ff236ac0c98595092e38bc29d85311ab2043c71e53b39cbe1c5c9f243519bf610643bf877d0e0a1ce41a8840305c60aac693810b06010d461d7833f06a20e1c6c4811d033a04c2992ce0f28224ecc1a392550e5e41148319324a7a31e146158dfb0676088c6e6825b0586520c1d7827f05320f1c14b844b1bca394c9e88c89104e19dc34f8057101e206410d87e90fe6090c122843f1fa703b462485f31f7e1c1439c815501de3f4aa41c785184a1064707941127660d1c21b842308060aac8228827101e03b47df870501de0c02a40c40b0ed551fe3a38780a64b20a47db88271f623f3c992532b98664cac5d246098c121b9aa3ec41926b20d9aa3dc43f264217cc7df80e128f305c486854778a9e2f7a15ec2bd27e151d638c8114a8e71d0c3c054718a1e1c34373546f81da10fc7df946d8a6a38f2a35c4990a0151a6a058c32a8cf18947da546581aa344aa31c22706d9518639c9166a8bf1b1c6f85409a59a50249d6545d85621c1c180545b84923112a2cc14706cd41ae2048c32985741ac1ea87851855515e11a8272a8ab2dac07b8b2c95bb2b7459d54518f0a37ea56ed36515b941ae837906aa8974d94586544582960d24a2554418592085c1b6542f877e112aa15c21527dd501e97b8b7ea7fb401c61e4ff99f6e1f4c30c8c3d0eda031c3748ff8a0631c5481853c9981a3f8a7ebcfb70fa6106430c90fb1fbe30f47e7876d07fa04a4063872f1fad4b3e15c840286fb074c7d8880f06fa207a3cfc79f022d46460bb9190a4cb019c056506ba0d64b3c1a392810872102c7e583550892209c4148fb110123edc9e481d70836050c932840306ce1cbc15582170ed618342f781f1018e4ff416481fb01ee2e2a9fec86b16754f2641487d328a25132967d1b7259d4f165c5936516094b3e20593d1089220a483587d3259e50aa165c6f5055a0b2a997d0d11f7d4b3e19c8785076a3b12835d06b068e10e4967932f06aa1064205844910523edc87d940f03ae050c932840306ce1cbc16c93c8a65f4b3c1a3928106aa10642058449104e20a47d88fb721f64c9493293c528354c96a228b04a59f10e41a3841903b231140bc93251ff6100c11986b703fe1c1415b940701de040c1118367265e04dc0a389bd004541ae83593fd259d3f5e3748fd6a81f2b7407b8b04a7fb1e14a178e0ea59f41ac9e881cb0816112441388291f623edca0793c50ed61cbc99382230676156c96793fca81f4f44205844910523edc83588271f6251043b5872f0f0a383ca07822327ed5086a058fdea0d741ac388843f08321e14624933f28414ff697b93fca5d3045c35f92e8a65f108c181932f20894e3621f938ca8a710642018367045642aaa10d4210e91514641388291f621f4ca28543f8e5e4952992c419068e4eb43a2943f280d2d6e07b8b3b15ba2d6c37c9324a8a3513ca22943726ce2e9aa27cb3b26ce2b72a26cb8b26ce2c12a15d42b1729512e0b89212a89307fc868c10321a1511e0b486250887110ca14cfb303f10ec640c880f046a0ec4a14544595ba50dc5905443839e072403480aca1c7177c2b190e2a88317bc30c81fb15b950e630c876c870b0cfc40f42f987d20be41c247e5839612543f25401885607ea9f6cfb70ed91f9683793ed28022d543f293bf1fc6)) (q (ReplayFast.packedGroup 6 0x4b3c230840321560b6c092872d0ee21b446f88df50e2e37ca1a7c0cd04020f441e28987083208541fe8349069e0bb4175941d0925261e4de89cd1fa2261a249c4931397194c8ef4493a3ae41d424941fda1a207f23bdd0870da21826356878085c70cfc1f64255893214f2126c235076e3a32100c351019a095420c82e30402093422d8bb70c12088c20c834706ce49541a8845b26822f6c7e58ac70afe173c6f742e384aa088c100841908b62edc17182a90d6240dc038807503fa2c52171c41908b62f1412a822304022edc4ec89dd00d60b8c563877b16aa4f5407b81571a7e4ecc0c7477b8be6272c11184192766529c3bd8fbe9397088c20c803d0076523a3bdd34521564f3a171c20100d642fc12a82892042106422d8bc5176e02840538bd505c62d549ea80f71a9a355c6a98d4906f612d469f81bb1aa10956100841908b62edc4ee8b791bce30343bd83470806272c1d386bb04aa01c499e8b159a8e03dc5aa49cb9bce1dec1a3807504aa1ac46f8826b04de36fc63a822b24422c523bdc23304a64ee4358826f1be1080620c845b176e27644ee820104460a7c150877b178a0d1c1d283a324aa0d9c35693b300d21c9c343803d004619b40ee92ce8ef7106422d877b158e0eec6f3481b807602aa3bdc41908b62edc1008223053e028404d82e30c132d549ea8fc485c727644ee8fd48403106422d89dd16f23f446f38c0d1b9e2f141318347074631d40348b1502e6514a066c0cd040209fc19d827f22fa0f1422c92cd0ef509e6a448ca684030b8c10080cd04f20cea186c0f71a8909e622c8c2508b2379491c8dcd04c2097c7298c890dae13ec27a84e91c7a387c7178683007209e2171c0cd06a20cc414c82398f0a394c362849517a90806066835108320b0c5bc83d308b22a8c6f28c25247237341008c890112021410c87e920ee0b8ca2a8d59214608e43bf42e39f7e03b429d93c2847314ec71742018162129410091ff10d217cca2a8d58840300f401d80411a4e07a45fb8e1e819b03348bb820104720b8c1a382110832117c18683a70d761dc412a801700d618241b4911721b118261a38419045a0b4c17093a50c12100a186c07507423e8c3c042e3868e0b8ca2a8419061a100c16b904f1aaa1bcc5bf47e39c8a07fa171c5f31f7e0e8472293ac847303341008237a59a4c5c3c04201a2ee033420c8239040208dc22f834707460e943b887450fc605f40b982e3137626f4a2986c703ba307401186d10d0e50ea3f1c347074a1d1c3a283a3162a272c5f28be285c70d1c1d1841902fa05cc171945308063fac16993fb0b0a0d9a171c1dd1812308408482fb17e508de10083470746055411c80cd08322daca2a8b2d085607d43ef90fb15d6075c17142018472033410082370fc62ec45a78ac101ee021c1e18d4918ee204e033881301511f8e1dc881b1ba208d455d808702ae31dc6cc8069206a2c523eec6d1210e1ab43bd4237840208e406682370fc605543638b4f176203dc0a581c5210a01f45e787dd286d42160e490850bc61b5c6a95085839207142f18bcd80ce02b4409c00902111f8e3638b4f176203dc21581f50fc6204c5e682fd07be50d25e6cb4f176210ac07b81f50d8e10643ee826304be35247028d991b8201bca51822d06921b44843947303311f763f187bb022e153c5e64237833642141dc86c71ba2381411b86d7094a4bbc2ca84990bc637fc70187dd09214bbe5df873d264e38327d0c70525dd206e8428b46840308e4066841928aa2dc459682011546055c1dd8d991a9201bc81a94a28403033411c8b2d16e251545b582011ba2206c0aa81691702052c61dc5df0391206e21381f50fbe1f8c3f08fb70f76204c40d8c3b071a2bac3a78fce84032cb45b88b6b084e51547d081f502aa0ddc6078d49276a2bac0a19321038a019c1004fa18fc61eec2498c3ba6422dfc0638c3a9b7b43ac03480a8822730f47d0811298e331c413482631b7931c6639825d18e12c36586826504c63202586cddb04de31ca11cd177019a076411c8347074631140c58b15139710641a392cf074a117c3a287711ff6100c16982d706ce0da42bf89cb209a43624e5caa3130e2e049d285cf0d0e26167208e430e2e38fa11cd177019a08e44c29407139a272ca3d8b0d0d8e1044a1acfb91799501e8bf9085177e0ee4363873d1c1a3814993c6ad0e92195c3684985819a08e44c2898728f6124e9da8aea84730334161932715762dac5d88087076e31dc6e880b10be608e411b84a5162a01a41a480a9294e009411580411b8237f424c86830442124c6ff5327a64e501c8428ac1010e0f0c63b5407819a4ed48db8aeaa76b10440ef93b5200e501aa13c50b0a494c9e0668419264e17cc03480a9239208ac01e81e906da1cbc8428b0d08223f3c45887d9284d4c9e066932716e14efe115836ca64f2a8c05884a508320b0c1dd85f300d202a48e4822b007a01040f48d151b8237f45fbcaeb01ae2fda8bbc0cd0675421611a949c97b32de45e283b728692c5620c8069162a02a20bcc34702f22f646224fd58be651e47df4f1b84d636f25ecc3a70d76095403881fc962b08aca414741883208ac0a68366819b0d441988bb7019a0a0c3a08b5501ee2c543f293bf17aa21b403886c51aa52c561988351176e1d045aa80cd01ee10645638b15068e) (ReplayFast.packedGroup 6 0x2d5619c9450822746dc045811307a22d5419b86e51a252d568db808b01d11b965aa8b5b15f1030606086e496ab03548644b3b88365242582c9bd015527b639e929a93473fac9974807880e11220d8c7cf036112762a085430a1e12723cbc9ed13e2008a327c6950c9e0d9a34ac3670d2a0daa3b7c43707490b261a3937e822746dc08942b186d21a449f942a985420aa40359036849b1a4480641138116044c5828af9055a2de211ec14728c5044e30c823d049a3e9411e824d088230ac0458b550225093604593c4847b022c11e8bb717162e7211ec80717161044209876f011608f41a38ba0847b022c1648aaf1346269c30c8411100e07443b78b1507762f1419f83f706922cec9f2823d1fbe30f4096812b019209344538fcf0eda1ccc39886eb17a90936213881f0562382ca4287330e6208ea11ed3e507ee0cfc0458aaf0776109c4d189a7082207443e887db103e22cc15782b11f9e1ccc3988bd906a6093412d94851b8208f43cb821a97b335f4096812b17ab374411dc23d04764b9259dcaaf167603dc0ab8d491b322f3e037818e978b1044209876f01162e861b581291fbe1f6c45992f717492e2e15680d526ce1f5c405886a849b10c45ca8aaf066e50241268b669353019c054480781162e2a164c76f01160b245db8b9d081e4d9c06a82ad0fae202c5d042c983a21dbc045841317160b2420682ad2566201c19f8347055a512c213881e8593022c219841308b60cdc5c5876f135226940a5836d06d6085c113828d068e07147ea8b95084e0554208861915ba0b240fa87df0fa64caa5c5d3651715201e06a840d100e2e860a5944083973f6c224411381162e7455781cb174202240898b5b81ae2e925aac0ef01ee228c5ad8b54969f3f6c7e74b0d8a2e480a3b7c72f01162c345a78af9055a1dbc58f4b4f8c32022c208872f169d2e06362872296ff0f0c0d9476f881e1dbc86a934896f748ec2a14b7990f22c7a5a7cfcf11621f649954b47a8664d9a586c72f01162c32596c4311ffd2c56a258b94961b2c14a19944c84d7326c645826b19410b26a0780f7289e2cec20887d701aa0ab440582c895832c3463b8dd104ce3812304c6ab0c112a5e42887bb0a4a0454285932c93af156c71e44658c4a11924e6d0c3000e42b23ffd14f0a8905de0bb81fe892b125473b92cb1961125624a826704da399a3f2c4990b791b261308dd0849f05f41274495991a098464c43518862117a066c77f0efa1c349d2408b819a10f4045430381be031217cc4111865022e066841f06a210cc21f8439176e2d545e287e5075e12545ea808b07aa2b1c9c481571399022e06684330fca12541a88bb7087e2d5407b8439178a2de4045823505f202c4639930918a90be61a880cd08662edc21c8bc5046a022c3f2849517aa0ebc21f8b5501ee107c36482730ffe3ec4407881903ea50dc18182fd02aa2f6c17c873921f11f961a880cd08662edc21f8b5501ee10e45e283f708321f9454b822306ce052c563815713ae40cc551c3bb1b312a5e5e28b79262e4c2412893b70116317c62c807506f6314a3f2c351019a10cc21f8439178a0fdc20c87e504460d9c0a592e88fcb0d440668433176e10fc5aa80f708722f145bc82350fca2f6456347e586a203342198bb708722f145bc8235011610fc5aa80f70fca31cc5e68d4493bb10447ef4201a7e219b2066c20120de03324ecc7150651224e6f283791c1d022e045808717aa1f9456347e386ba07a2100c0cd065a08041e283d10fc60ad4447c71522ce1aec19247e3819a0cb444980cc847310447fc4201a006033208dc347074503361a880cd0402046c4ec87e3111e0a1c11c47e38402046c3f183c727c91f8e8be9409072e1f8c9d649d984660f4c1e883c5276e0944984807528122a8c9dc8d4728aa03dc0438a96939b1f8404485d70f9e06ca447cbb716f22d5407b841927b230346a383470792100c563909b111d046e066811b1bf526f603493c08237046c3c2449388224f8216dc1a118cd046e10083c507a20f4c066811b05b6124c56089bd00ce351ca2a80f71fa22d3a249c06900de276216dc419078a0f441e989dd05b6273417582ef20ca124c560cbb11576521c5a344938926351c8ec907528a9273686191c9139a2a8e5b58bb115762d1c043815718d10b6e1e983d1078a277411580a905b626f64de8aa316e2521c59649dda1d6063c05480190212276616d89cd937a51546a3411b930e046a4decfd1111e2b024c3c5f300de3efa08dd1b702351cb620c814d01c207a21a7c0a9239200f40f4411b8be6046c1a781d9019a08041e883c5130e10641e983af05861cb47fd8403137a002c01281951b9e31d46df825f04322a8c3f48089237e2dec24c8dea937b0adc20c90ab268a047c1b7872f1b9e31d46bd8dbf04be2a8c5b88aeb170206ac83e8fce8e5b0b0c05880a9094a002c0128041032a12646e78dbf1bd237ac851868310862194110411b8be6033410083d107a608ac05482db02363efa249cdcf1a8e0bec6fa42db96d6223c55d411b84020f441e9822b01520d741af834f03b203341e289870832124c34c840321560b6416d811b01de373c63a8d7b1bee344c6f9820900ae00a408886791bda409429a846b1bea1b6c3968fd1010e2b02396caeb0e620324972449387a208ac116841903b2)))) (q (q (q (ReplayFast.packedGroup 6 0x159c8de54998baa2802a48cc751be2099c6e750a78696429aa47c4c51e550b260ec82c8a91343ec43954878812078aa42c21305d9520e2e88940a8ff060408d547ba5ce287aa3cc6870d160da2a39cfb3100d50ce0269432a857106ca15836b06d2083c09e546988164d329d7c43f275e17caa31c9970d7703544a1463787aa052c31b45818ace160212cc6bb217a0962759c20f1d65518681e836ca8b7035c56753b98c461e840fb53af887e4eb499f8fcb275e4ee2a2ccb51166648b456a5455868e514e21c83a2a37b0d248de54518cb6199c3805223a5ae112a2c0c349244515c62c0857124b14e162059384a89f102c62f544d9492308452853f986ba4fe2a25c73706d1429e39a90a68d931b246e054419b86486c70954398012001c084456d8aee15b29ded3ad087e458c2f953af8cd619843a452a988324ef2759c211053d3a067a58f6d0972337a1d8c423076139ee20c92a89cdb0fdc1f7836e9a1334247368d1b021631f2736c10d021e313a735c06d007e02b20a7c14f03f134266a78d0902223152168c62305a207e2660c0d901aa2b62649c357275d323e1a391d484d7324c6608c8f04c209b41354cc1992609bc132826a991f323c1338e689927324c660825d04d209aa660ce9f04be3302649ce7b1cda098c6494c9f828e04dc8684c919d023244130826d193d324664882671cd53a067408ceb04be3acaa1ac5d50ba22a7aa19c419008e012c9e3541d87fa0fcc1b753258d161a1c85882ef05da010c99245b38b664962a07c17b0bc616f2a06c06f00e2046aa04c0d715e1501e3089480a7ff158c81f852b0b794fe681e93f386be163a9f7c41b03ae4fb67fd93ef08054f8631186328397102c0e594809ceb3edc9734d2b9a560b1c73a5385884a4e140fd53d988564d529eac6a30f994ad621392b4a663188c21293308a8b18142a253cf90aa18d29e2c5d50ec51f8e1da89fc8ba7106c3f144d18ba602242a984d08f3f1e7c22545a18c4216829e1c3bb14a93bee0088efaa77305ec7ea86690cbe1d225c0c54917014ed69168ff3100d0c7e06d86f7063d4e9e2158c4a859b1bdc06d82cca11310443e98fb7187a50e40639088860b0e74182529b88664a6a9c4c40b1f694dfe219877ca4fb187c93e4bf1805a2fc2827d04f073d2fe620b94a4979f43245fc866c8027004c5e753778d0a0a829a4c61f0b154cbe6898c750216351a6bec4331af92f6e5ed94a6a65b00fc05440138032004c084508f9fd6423a995c25d1b852fe65fc801d02114bbe2989040a5d70a8414f80a70d9d4ba60828322a5cb0f5ca4c42ff846a0ee417f92b4863705cc18d52cb9fb641fa408c2ad10214a6e1e892f4a44305fc03381cca407080c19b51d9886217ca7f3c0f71fcd467e17d8e98a32f03bc5ad517785ce0ce2893c40b0ed9447e30f903e82ef43440bb80228d2313e48a842a98ca61a441544b5b96b6150288bc42d0796117a87cc715200118de2f48636a1ab03dca3350c98036005408447098e121b0439050bf8bd2182492b50898dd20bba842c5cf27fd41f633693a50e221e02802c411185540061958249086a40227fcc4e301553f7e65d8d2f02223baa7e8c01901c93e9620484489d1b1024a344e77841e08441504e6780760392705c431200136661a683a69afb10542304d4588d6323269fc74722cd328621c947e993710b41e5845c863f4baca1891268633092418f832307fa0c62646c065233e47da645d0451f6a20a42f793ec875307dc0aa83a921ee1dc4a0647d5884a201a0d8c1b10fa90c6e1a690f681830c6c0604c5f884a112262cc1810e8e43e2629c68b05dd30b6210844697ef104430c87d31f6e2fda615c2f9200e4bda610c42926ed2fde61e90050ed92f6e005801301512e5627185bc8d931b247024b7188ee11c42c44045808a010c1b34b67955e52840734b5b8a8a12642ad4b15880e0b3a370c6e10a892bae1ea8b5a95bb0dac0248368955f004400380e6950b089ca2c4113807630b2045c1130406022a327c41b0c9d1b965ce803f06cd022e0458b9485631294901408ba36e2b741e2811305623eac197808b155e2bac3728a84955f022c5578b670dcb0f0c37242b188262b741e28113086a3eac19783470116193c5ed8b1515d61b1c9b286f512a6000c88f8403060a0ac48cb811b1c964e940be868727f12c56045864f02262be45b3814b21f61b1c1b58b9d06ce2264397803f039e1714a30875c8c9f050c327932095bb2e548db808b162a022c5b88add07a20f4c0898c2115d6408c22c8bf71509308604583d107a6044c5578b6717ee11648114bf782ae021c6cb908918e92dc65b88b958f0a408c08948258a4620949734b718826044c21e845b065e2fdc0458b9516e2103c363943497ef46dc0458413022610f422d8bf7065e2bac1dc86e581d21b9468a4bf78116104c089843d08b60cbc57c8b6708221b1c7dc8ba48fff1ffc1944bdb934a4d944a742b197b60ac2575d36515d52a169b28a8497cb1a2c343836c913b10447ef889d1879198e331865d0e912f6e34686fc914320744504bd9845e0db25eac6bb0e910c663b88318978b0aec97e4bb7842608441904ba1883607bc0a8864e973b0d9c34a823086330c641d24b8b8e1e4e9a5bcc6850da2197437e4187830e060c0114b5b868e516a089c08b0226) (ReplayFast.packedGroup 6 0x11cc238898311ea12047088e17097212d463c8e150fae18d44398fb71f9e15b40e187571bf915b600b800f015512060ad89830ada12a424080c7187a1f4c43986352a3112060ad856d0956260c47a84a5095238fc2568c810042005c007801d1a3e00cc4f09151245e02ac6c18da30336047424088730c6a1e5a240d01d1f6e3f3c33f848093c3199432c851d0df6392a2b6c15b11ea12942398017001e389426284c118f6388c2b68dff038602aa2b6c15b08e623d471284c11c4611c49ae84750ada056c23988f51c5638924cdcfc724a5260e0ad898308e611c44cd8e110962385a4cdc4a7097a38924c1c8f502b5246623984711c3e129c71748f5894a197c32c86ce91d7401c4ee48e3868e106496f48bfa95648b245bc20b041a0fb2314c42b29bd162e30c92d5270d15dea898c172a4238f20adc8e302b617942c5446788260d1c1e290fa82b71f5c0ad857708ce21cc3e98fb7187a14749c344678c52238c30c86350c66188c310847308ee119c45b940f200a232245bd0050baa22fa233d00511dd056e31488e30c322dc42bb88e308e221cc43a87d31f6e1f3c4ee8c3d1f9e4e1c01b94f10e5e1ba49cf88350b8a17a42ee891913d623ac4ee812b187a031c09488b708ce4d9c064899b0f0e4f1c028815b16fe260a3ebc021002e003c00e88f50f2d15de31484711c2615dc31489f12a32238c30c8c3d0fae1f4c42988730c6617dc2908b708aef18a44f895190aee23ac208861929d24bdc37985f725a915de063857901ae03542bb45798cca196437d45778c5227c4a8c89e111c61864238899b16e221cc9cf84f90bd215e448c93630aee4f1c4c15363810e31e25b8c47308ee18d431992ab0baa188c4f58919281e25b24f0c9e1025227743e987db10e622cc31a8fcf0b8a1cbc5b849e188e211dc4f088b110aa4d8c31a49e188e211dc4f08fce93e327c4a8884710c7a304c7f554cb825227724f8c4711c2518a647194cb2a3a18a4a8d89f0aa4318ec7f5551ba91a22c43ec8c3d0a36199432c84710df63862a46c41125ed18a631485c50c32547ca4688732a35532e47194cb2a3a27c4a8fc55711d5546e2ee951aaa3b1794314551baa3a18c2314c6290b16546247ad00511e9546604588f48c5311c431495192a3518a6a8e86290a8e11dc23985bb08ea09543b88e48aa3b1884a8e551baa36186431885c72a3b27ac2a688eeaa371864a8d8630a91b10443e98fb7291a30f2a8dc5470a96199432f865908e611d433484770baa095448c853f281e1c545e7551990e64e7e3e98fb7273d532e28c851727f9401e80393868b1711c423b861b2996162ca8bc72f02522052a65c47108ee532a4f0c72f0b21238e4f0900511c5544e31f8c252a255456208863510e63edc97b55138c723faa9fed3fd270d54462388e1ea73f3f3c9cf89dcaa1f13ec36b438f87260e3aa86c6851c9d542e085808eaa13014c08784cb0125541e02a802b034609a404a5505881e1bd4308876caa07105c87f54f18cf653c2a80d5011c7e38c42588e229b3b540c6ce859b1c59540e2cc85971b5146ae8d5858a9c571d5c7155501aa0238cc25a8e20aa03131c2578e24906f129c41b8b0c90cf13d43448866a9ff10443de9386a9fb070c0574c0180d23002271c4e31cd553c601994f0a5274a4c7e754fb80b200a40d480948133098c04c46d38d561b4a6a2c2091a89091e3fe8246a6a3453c9a88890a9f301540d194eea0d300b483454f78f4a446e80d8675098a446aa7ad24722e148fe02b810b247d43f687e90a0a9e7009c0888092a9e3147423e54ef898a499a13dc06b007e09ec05654ed8c7216aaa75c6931f7953a62a586f307f507a620b81e8a9cf2244a72c52b207d538e211844929c30f7c18054df8aae03dc61b505d884a188c82e54dd881e1bd41fd4c378c46184461b54db876a30b2841c6832105164e034803d0b25536603380aaa7c70a3c9f1538b80564e2a9f1c2df27c5535e2ca90a0a2c313ec8b050a18d524282174c29505d1535601c9252a9a71a8443f54d1a0ee125aa67cdc11ba2097c63b54cd807208827f9cff313b9532e30d8588a107420c24054c98aa2155c53354c78baa18d2a62c15708520b427dec61b0bb63ef29e3c41904464f1aa61c6190c5a4d1e80a8fcea2d34d1c8b486faa983156432152b3868e0f2495954bf866210548f554bd88161bd496b8806a9771c7c3ce8876905f4f3c41754b98c42171c31854b780e24d4a98fc61f263d0e2e02c838aa56f00ac95b431b879e0c6a11ec3d504794dce01a9252978b1a1c9b9470f82022f1215ec70f057952d60158dc2a4f700d48fa4c3f84ce49ea5dbcbb7187d460e0319182a3db01bc8f6488188d222021fdc61107f54c1603b93048b0310242c054b390e6409aa58c5af294d331e66384bd19d552be2ea8a88a95b103c3b55195a5ce2bc28b6c211232916068b681e2826f04dc2c053d981ee4f62a55d00725cd52a62128c4a9f5f43ec61e83fd1f5d5136a268a20a80303dca0054a780ee128a0a7c14f0c65080610a8200a94716342c58737228108061fe834b0401528681c85ba857f0afc373549d8c0a1804a30d4610b21521630286010b19509631a90590895006600c800b01cd2e76107948485e31064176942505e10d260058349027e2e720f7c41b03dd52662e89498a37b)) (q (ReplayFast.packedGroup 6 0x3ce2007c475001e46249a440178c26102482d400f802e1204a8c800f02b61844998415b81de407200bc4812a32005c23a847102b6171c4b8927d2691056e2e2801708e6056c23b8145210511de24095190b8e2532239c4812a32188c2e28017001e11cc23b8be70b7a05547ce8fb1104e21c441787d709fe151c30886328faf17143eb84812a32003c4e28033290520be00b847124f915e62cf8e2288eb259c00b40338812536a007d189001d005e00b8474801f003c49e401782b6005c01985d511f500ce00b85c502a2420a00bc00f0af223742ab863510e23ec4313801712c6188c4889061138610e401987850efd197e2ab94248cb3155c41745798c4e005c848863510fa20c480c93cf120114f62ab863488eb1204a8c40178066005c076432584d22fc200ec4390efd005e3c2800f801e0c944a9861f1189003e0078905001e1964019892512da0ad4294832d085e075c20a865f002e459c201904f0af2310c896400f864a228c240951900660074a5585d508e611d4077853d0a8e18d443b87bb0af2003c08b808711dd003e4928415001e0cc411190b0864b249401986590a5225b48019167064a44823cbc739004119a621689b88ccb0f148234325885e2494196841507a2116a010c4330f0100763328925082a00cc32f801d085e0cb415a900b0f2e0c9200ec9250cbe008400b800f003a40dca5f916c8ccb259c019892512da1966332865f0cb219a45e7901d80664d3a804cd61233e3c024b6c42f065a4022498cde31cba0bec6ab4925a31225b4492854709025464a55815b1261404643994c6926324c47f5d4c713d721cc4f1cfb72a0926e61e2924e936309e412f826d1d7526b64f58dcc92db24942a384812a32259c98693490c46056ca0c49678066003c9d748c582b623121c2c8a7070a100a4acc611255a54124a3c347078a43124a0c41723d524ae2179010924b00cc9bd491d886e17ca3cbc3cd200515de209901c806700cca8c94df0aed00ce2bb80330f2e056c4a385490bca25022bbd1890aed241630f895291df056c4954577806615dc382803302b654642e285150de6251a464c33124e1183620a92a48b3b310c1e892548a2b52ec31a4501848e212a18fc40d063d13fe239847109fd053e20b845a806700cc24094df2a3100ce019814f0a6a1204a8c87d708e611c42e38e3d0ee2183448e89e309ff13fc280414f80661204a8c87d708e6003c2388477003a228c0a7896d12ce171c2ea8971120223242dd931f0ee2039449280d71a4d053e38a84812a32184401988a30a2a188c215814f0c6621c47d881fb01ee171c477414f8e2a228c28a842b09025464311847308ee16f40aa814e8a2b1204a8c847308ee25642e385d5137224145f385bd135a05542b640338902546430887150fae1c142398471183638c460c8e231c2a3fac29a88a31aa239243b8860d1c8e145401989b08a2b1204a8c863510ee1e744388fb12a0225b44b886210b3a479c28a871eaa031204a8c8623085603dc0fc859f11dd13fe32f865908e611c427f80a70da13e962128fa4a9bf152ca8f54c988164bda7d9d4a91f664d32a55c15b11f55066a6e8930a123151c848539f8c264e7a9e7c611081641729cfc40920b94246239801708ea0074848853ca6db152ca64536390a621da82cd059088d2f9e239847717cd4d7630894b897cf06045f3534982b6249249ec15b12794b7e9e788b0a5b7184c43d51e9878a117a7f3c42b1fcd24762ea85c71239377611a8ddca313075ca0c514d87a202ca841c47108ee4d2280ec3c523d130162098c04a00f10fc99f4e73a5ee1bcc45788530a45392e2568c809c57102c96d4c05868e0f141b54b71868e0f1421683a293e31b1c9e249eb9912097c6f249e198e2533a4a9c47508ee254a3cbc1d70f2d260e06c8d2092a7076430549199b3a368247acedb1ce60b1c69447d78fae246425a88f5094a197c32c84710d9e385a48cc47111ea11cc70848f58fae12a4260847311ea3892446c61d0c891f5e3eb88f51c7d1f5e3eb84ab08e2385218cc43906311f5e2398e228f1300e4841460d88e611dc2dd456d8c4610a40a740338c3e1f5c3c4815b0902254c2b6860d02b623149b686bf094a199432c8473001e11c400e86fb128e03943798e191c4e34846418033021635546f9872320a222346ee8fb7214645343b3478982b61294332865f0cb211cc007847109f61e2437d8947215a1bcc70c8e271c96348433a803308fe37cc41a82f520ee428c6ee478982b61294332865908e6003c238801d0df6251c07286f31c32389c6aa8e4b1a42017c33a869d0f111f5e0ad848112a615b423984710a0213fc35f807d08e642e48c4870501de1efc462456d8a96251a240c15b0cca19643eb84810c3a1bec4a386f31c6a153c462448182b615b43eb8919090217943eb8642890312044a0861d2a42190a48cc4810ada11d423b86490bca250430e860a8faf1564240815b0ada25043cbc61d1fd515b63328659001e11c400e81d7182603944a386fb17da147460f448188e611c42b6415b88e611c40ad84810adb15b43cb8c05182a129c2bb47978f2e11d423b87d7123218ec305491988e623d4a8047d788ea11dc31e860a8f2f15b42398e2f123212a42bb8e488adb27c423984711c3e384460984af2a423852240c15b094a) (ReplayFast.packedGroup 6 0x17cc32d820f07960e6c9d68339201a5062069c10b1911032e21a805101b207dc1a7821104261c5469f8329064203bc065832f12fd032e8b387390406035406c80c70196034c102830d26422482186d3850c4a279a102d3211271034e10188fd13ce243431284071f69032e10182f701a6032c06c8211040a005400f819b0322279c186927902b21f846ca885f0b9e0564312878d08de158464685a8861b080c4b44051869e25d41e381f700a2262c186843712ae432407b8d48861b01440fb8c0f1ff6379c19c84571c1d014610781f71b8208446e8834f12ea199c32d821506e60bdc21a90f7074a01443fa8865043a2452028d113048208fc6ff869f00a2458c70284e918ed07de333865b0dfa0ebc108821503ee10e41d241f7a6460ebc10882150b0a31144ab819b069e25d4063820f102a267c31281f7094a029c14f843907460554186832f131e10940fc8fb12642209c7d2892c861b255c107898b219203dc6aa8d43256231520fbd323075e084410a8585188a255c40a899f0c4a0d3c0fb8405131643241864405842230241d78215188a255c4ba86610cb619ac21a90f7203a42bc0aa840513b310944c9d3f503f107de00a8661075e4c8c2c288150946084410a8c45069e084c1b98d4d086a07dc07789d883ef0ebc10a834f264625d41b982110b0a311400a8661102a128c6a690f702aa264c4ab899f0c4a1ce40fb87e11f62217c4138bff2226172c2d44bff886a1fd443290af180e00c410e8bff24a2494c70c8d850b0e3952857c975075e196c1088213131e0cbc73b92110641301e1078c07086a3fec2028c5e9a9b255c107898b219203dc6aa8d4d1a864d7c8894815842a4a022c2d323075e031c10a820f27ae104c1b383690b0a04a439790af102a24b29ebc9030782263a991c3af26464f5ca288213042a083c9f693dd080550666f993ef858e36fa9f6cc07058e307a9eec0d501b2106c4a153d781b20d3c0638211001a0054107842d086e10d4864897f06720a7c73b93d709f602aa6a3c3391a8d4c8e1d782112646515406a8211042a3114490820f02aa06044a48625285a03542098939084a51cc0fc4c7184220854a2946bb87de0e8a1a7c0c70422003400a820f04b60d3c63893ed0d75365e21684171ff50d3e6cb86670cb6083c1a793cf9b820b1c48ac6fd1c0d0d3e06a80d9018e0d3c9908942869f03540638915078a4f3c1a789389b2f096c00680151b2e4f749f780a91206021c5f0940b279e263aa05c42d08aa3fea9f7c3cd06794f7612d80c70422003400a820f299e4f749f6d3210151365e1b98de71af708446e7820f1b7e084483a825b001a005412f8c7523fe439c05680a923fa47ec6cb8def094a06fc6f58de900c216646bd868311011aee35d892d01ae265a35dc0d90d754f7612d8211001a005410786c9299e47ec0568dfd09f6380428c9462a79f110448a825b001a005405493ce869f096c00a841b26420d3c9e749158422083c03e808718e2533c1e4890301b224529e7c33d18e94ebe4ba80d5124d4e9600d8015001a084c84880e30422083c68a8d0f1a220f1c1e480a9189e097c4ba93dd124d4e7637a86f314854cce208862329d1045e08b93330c6529ae0458a6aa72f022c51c538b8022001c07241b1836227729bfc14b1f794dee1a383c906d5185e30b80d70b014d3e21293f528014d260ac85c905a130be2a68c2e887710ec8f545298e2a14a29a2c42f065e3eb273ace7510e54cc69998116a63f172431852fd882e1874941927108994b5e7df89871a654aa63a1873f0cd9409e2e49026a4e347648b691daa4ab188ca00520988164b5c2244101856a037c08092fca40f228c29a80eca3f31e0c9bf502b8e2a40aa8f6c1290fa627727d4c6e91f5147ae7df800f0be5478e1e0840b1f653fa63e98fb713ba3fa43b5519f8e221c343365191897e23128c4c02b04be015c9cb8244a2df0a6c32d9086813b028c04e8022a2db02ec021800e91f7067447d50998d0623ec84c91f8804f014c013950aa24338ec6ab810f190d43fe61b83db07f50e3e35b830f071e094a7e0cc8f0e91003e0078fc0a1d3003ca1550d1801e4aa2100c00f0401327e0078c9ea157003c9f65091801e4fba0c3c00f030d05de0078176a107003c8c8507d801e41f2827c00f28912e2e0078b8a893b003c24e41fd801e07f27eac00f1fa9033600780cca06f003c8b7502d801e434280ec00f23c5100600784009a6b003c9d24d33801e43fa5dbc00f176d04d600781349887003c9a24c3f801e40b209ec00f02792fc600791ec97cf003c855466d801e19b2011c00f0045271625f8b0c938701540d1808e937311aca6949718d3e015c134802b12e209144dc83bb012926e633b91f492e319dc134802b12cf47cc3fa496385ce43024a9cc3f1089253602084dd091524f60879094924b0124904427784ee481a271c28d09c524469ce878a920b003ca81490180d60a048af48fb8056015404a48ef8d3e1f3246ec06b0512457a462d18f213253ca422c05727150a1614294fc905f53443f447d78d7a52c22c4c03d00d206d405544ff83fe16e42a14481884a1024309940b03c511de2b185db0b1111d61fe83f306cd11ce05b884488e3002c8744391839e0e440e3415b82b611c469a85171a6511c628d851d1e55056e7b78d3b0a32))) (q (q (ReplayFast.packedGroup 6 0xd6439c861b0ac6464c85b833320da11da1acc34f0322111c20f894d06b2308c7fd4447875e10242238b4f10521cbc48149698e5e301a4a6c191069e0ebc2048215041e1d1c1ac8bed191a111c5a788290e5e1f4ca65836e86b30d641ad8fbc91fb06441a788fd075e0f244a6937f0e5e253e2048b4e929b107c99f8c8c92071f4c60448fd8422064447b83ef28fe4cfc646834f041e1fb630c8409089225240e5447f8bce42da0c8c19108fe0d3a24ac9b312d203dc473447f892a11fc3f68425084223f49e9938691fb1bd468a8fcb12ad1fb630c94ff297a23f223fc4950c32084c107847f0b0253fc06386e908320bca23fc4950c3210243f68c8d089620a47db847f0ed51fb620f86610cb619ac10a81d921a112561d78619076a0efc24a87ed0586240c4bb84232979240e22086610cb60844107833925d51fb624a82111176262c4cf898d08464114a2a8fcb104e05544ab8fb126d5125624a87ed117710644a147ed8422267c4c6897528aa2bac0aa8957084a1894a148fa4892b1864a5e9365084a231c7e588d683230d3c0c88bed092a10644819365117512561a7819117da10641a781910782186420484410cc2005400f866b041e112c41487d31f6e277461e876b02521cbc1b68495067a0ce41e38749032a4eb418a81fe892b198432d8211001a005410787ed0da202a424a93af119506464cb89dd0252253c3978fcf116620c4225801f002a064430c8211075e51544a18c8d08320f044a64997803e00540c8844104221f6c459938727b60ebca2a89430832265a4a7c20f06da253c1d789d9084a255c68bd3d31fc9276630c8409129a111c4148fb713b23ecca5e895693b33f944cf494f842a083c8ad494da97a240a4a4c72f105247b41b64943842a083c490c3692a2e0d9a47bc215041e50b223fc72f041e052c1e4836c869f0d3c47b83c10816112c4148fb708fd224e4498e64869f24841a789d9126a083c0a5836d0e5e345c4a789431a3d24864ec8935076a0d3c330866b0e92252439e8e0c869f276449a840b0cc219ac4a689490e921cf4a6d88271f6230844908bed083251441a78e56929b276449a83b50842102c4a6815502f6248468c85ef0885346620589d9126a10841da894d02aa05ec4908d19129e06dc68fc40b29b620a47de8fb7283534663118442929b276468c894f126a345c397814b0bbe196c95c858f129a071a68bc40b1a2e501a68cc94313b224d41da842126fe1cbc7154d17916620c4a6d49d993b225240c08211042a083c1e4811b07de50b24ecc9d91f9624824ecc3c913b1250e30a89429a271844a039015297131c62e382d093b318942058c7102aa2762496c7ed1a260ebc22588291f6e345c49692e71285345e7f9844a8fdb37ec3f08785041e04a468983d5078e0ebc12d8dbf1bee112c01a9373104e20a43f688190fa63edc3e28d171a3224d421081331f7a0d044f689489a33083c6df81290cce196c68c8d1f0dfa37ca68fc2c718793466330866b131a3ef43a4899f0e7a37e268bc20f120623dc61e93ef270d345637a898c9a27344c7598e770fc2003400a80ab09f613f46fd90b70f09344e10793f69a23003400d80e3126a235ca32898c932f1bd44cb4d0fa83234849f78d12969f2d3c2234d0d8b9e1cf43b04bed83b22fb2685ccf31b7606746c74c8d884a10844ae4c4f8c461754622c6110c6130264ee8c0782523ef25ffc61103952fb621f8ffa93cf111c9648762932f263c48183b31319245620794e88fc310cc3f040cb8bca032a486c6f511fb1bcc4cb48158cc2196c36847e1981a104c7fd478d8df60bca3b7c211002a007c10a81910ede0652320d2f712d11616330865b0422083c6e68de504c2097c7298dfb22c2322223fd2f712851016333865b083a1bec5ce434f8dea24b2199c65b001a135c24541f78a621702065c5590c81014600680150036014406581f706661cbc1a790e901c63454689829b0eae347a1b1c4371ff50d3e0fb8211042a514c10780cb042207dc152833304b6014400a8373040a343c6888d15189e1a04015821f0fd21fbc3f987a72226026468c8d2520aa458c68e84a525790cce21c833303ee032c12d80510422003410a820f00360dcc1d283a3069e038c6878d1106c615fc2bd8d0b1a2e34343418be90fd21fbc3f9883d222611fc68c84a522c50d8e028800d00360ccc1a780e317da084c06581f7042a100c68a8d1d06c6342c0d68405039e1d6c68f829b1a25101647b8b4712050d3e0068213002a006c8484333803600340fb801500a2348c87480e2861b209c2f7915283ef0f1c065c0510426085406581f717da0c344bd842d0643104c201430d80a207dc220833d1a2507de006801b01c6032c109801503ee0c84186843521210c860068213002a006c21b9090861b25dc8648fc512a907de006801b01c607dc19981d7083610d47fd40cb819601441028211041e343c688825d1a29032e0288373040a2fb40658d7b28160cf2065c0cb12ee10d402883af078a4e944bd4205801a006c07341f783ae365a065c00d0036014417b80cb01c6075c109821508364752065cbed1a26502c1994051869e014406c897f0196014406c89b303ee032c02880d9040a228c19083cb061a351a190c8a31a920c3607b8968840b199c32d820f279e10e400a801b0212) (ReplayFast.packedGroup 6 0x14c04887a320ee428c9198de32212397203dcd871c8e06ac01485711aae014c03e800700f636a403b80751c5a378c25b86a917ea323489090a8991b1a2492e84ed0da6349491a8e5c97eb12dc014805304b60a3c8b8893d1b961e9471d886524ba2fd49288d25058e395a03dcd871c8e06ac01485711aae014c03e8155038e01ec12d8299050638346f1816b004e023c692925d224101ee03e8e47191a372c68c8de300f6097c35784db153e482c2648e3a9a33355c029807d0d6201e49058e2d1b3a448425b9158991b001c7238d5727c63494085923d0b82367450245719b0e15c4003806700e601c46438e2d1bc600a46468dcb1bf20a3c90e8d8f1c8e346425b8fb5212642826c7c28f09e21b5a2b8c5711b96363c72384f12079363e61185711b963acc716925b1bc601346c38d8f190e00a425b8df9051e48749238fb598464af4706923724713ace026923c9b1f21a46fc45719b0e15c46f187cda0a237e22b8cdf910d2321c12f8eb31c5a136c443853b0a66165472e8e3b0d461c6472b9225053238342b887cd0992363c6d44eb39bf221a464380351846075471d8eb31f6a12dc9308e469f6b097c8864eb3835206ac70693931c8d32366fc8869190e097c015806f00e636a471693811c8e15f42bd8d871cc206740f3c11d241d07566fc81d51ca221a4643825f03ce0a647068c8d094a12cc2648e2d1c8e221c29d857d0b5e165472e8d8727aa36a2646c1d51ca237e40f382991c1a21a4643802b00ae097c1b180950f46448c4a9d1bf1c5915c66fc8869190e00ac12f805706c602543d2886524a639843d190771846165485085711c590d8e0d781a91c8e15f46c341e783aa394475984db09e2464c6fc81d51ca221a4643825f00563acc26d8e2d09e2391c9c08da912a63ed46c3811f00ae308c7e287a329e60254692819b191a079c866836303293f166fc81d51ca221a46438eb309b638b44a991be9f6b37e40ea8e5110d2321c12f8e4700ae53d2759c1d51ca237e44348c8704be254c3448a33022245046924e558af6361c9b98e6092a71a2425984c91c5a4904723486980ce0a6c8fd41d59bf221a469280bb03aa1c7472b486990d2321c265811112a521a66fc806700821c6c72e83151caa13cc7238eb310d2350a759ce471bf2029c3ad8e0d1cef474c7324e55808237e405682971c1a1d6c7238e2b8af61d5c7304e058a6638b26ffcda71cb9370629d8d569b4f14c471d4d978a6239726cad26d1c3920f63f7883d24d9363e2d78e469af71c5c72b4d4d8eb6391a6a4cd470eb61d547328e0d1cc211641af833d1b960b0c8694d47852e350e3ad8e0c9a4723141928d251a3f45b46c34d1980de01cc6ce4c8d835606946c3916d1b51209637c8824981300b42619164980f130c93b4c018016001c0ca4b678c7e13dc2f64b4f8d564e62575c2fb247e43bc8fb4a85881e488a186c425100e0c34a5e49ed84de53e2065c61b0195276601e8c00938f176c8c94665885a199223bc61b08ed237627e88dc937f0a6ca8744018d0653321fcc3f9080108ee104823a9357261c7f642ff884e0bfa4d1c1d91345267e1fb93e6871b109c1c64997806e46724c6cefb16cd223e21e888e92bb10e483e42a98d0a0aa249ac3bb13d922ee1dd90848597103c165400184d20002449c3d51509033621c80cc8ff34aa43be47ed8ac617743f24777a0b218c23b9c34d02e6433a1d2c213042a10cc20143138426083c61e80c71fdd05ee205904510523edc97b82f702f607cc18984951ab10c4e0f990c882f741144148fb7184a108c1098215062605ec21c8403074a0e6c107841b0fda0d3a1d2c439081617cc32043138efa0c4c3bc417ba08a20a47db88271032203c6fd82111bca108c22082f70cc219ac3a483a5087e228c2f980ed02f614d429d85b1067622ec71e8e2f1c92096c7e984af22150e9620586408643084c612821506410e0621e8439135e26ac20594db10523edc97b89b2866b05a46d5401f8626397c189801f08a637d200fc3130422377c1f78015003e10fc21c87731cba0cd41d28379070238246d3818f036e113430e8784874b107c4df840b089220a47db92f7138d0cd618983ef0ee6397421c843f087a08446ef83351c120de44a18934866b1e141088ddf002a007c0c889af137e08d41c0897b1b4e0f540c743138eea199c32d82110ff2394c6fd8313086610e43bb83a50dfa0cd472c8299112634521d2c2111bca0c4c3bb8e650d4e10cc3fc8e53041e373416183a51cb219f419d916f0532322444991888ff337ec1078dcd042237941308313086610fc21c87771cca2574644802b131a1fe419c90c905863564041810f0fd238f48df85311c5d2576108833b21920a5c6ac889311ae26ac07b895c8ff3083c6e686a7002a007c02b802b131a024c84a87a31c5e1fcc3fc87511b5639242d78198931b12e42658e2f0a6238f24a6cc251ff525267fa8de2921310242128623273e112408690de9207188c92a85570f4123f621e840291ef181429b85ba888f21cc89843a58cce196c37d435988b23792199c3d311ed06460c885db11fa06441a7833306b2084410a844712860e941078903131a22fc4e34903881210846168949169d111e22388bb87820ed44844447842208544a183a587de1d1c1d24359866622ec1a743338322)) (q (ReplayFast.packedGroup 6 0x5054706892505ee08c46e582471c5a43b472381af016a00a470e84bf005a014c0879191012a34943d180430f6245740114247984601d44928dcb010238343589415046200a470e82331c7612fc016807d0422016469191210126485c3d24233809a1ac40148e1d0466321c36b84f709c2391c7168d9d00b20204a0a8e0d0462301c8268e60846701342ca88dd09f61fac72385931b3901360268df91cca11648b38fc883ab00a470e9243178a391c88e8e6080f70c3c72e87190caa395a026c04d0dad01e69cc8df8809b01346438e0d1846129403d8e2d09ca01e491d8e47124a08c46e587cd005238743418c87035e355c029927280f712940148e1d009a321c0168e0d0d62123402c807b296e4d4ca0a82531aae36a499e81a303aa44848ac41d589ee07342e08ab9152a03dc502407b8f9a38340268c87046212940ea807a8463308c1348dcb1bf2012490e830b06a63f820eac04d190e01642528e0d0052387427b8e470922210c425901b0f52447495b8e6106ca372a03dcc8700b200a470e802d22424554049404d93b2308c90f8dcb1b52013425284fb09d238ec716806300f502d63e68d5680f700a470e84911086406c5868e570caa37e2026c03d235d00a603d8c87009a394401491291bc500a6014804d1ca215f4723807b190e13d405a8e2d0466019435481d50b2636a46ce8df910d2219c49880b1037e125c706884b06ee091a0eac04d1ca201ec05fcc87053637e205ac07b190e309c0268e5080f700a42be807b1b960d747238e0d0b0e023e3ac8e6080f700ac014804d1ca215f47238689009648f42458e2d09da38ec03d8de304be4e043548da9127a355c03781d480f700a40268e510afa391c025923d1c5a161c730807b1c1a00ac14380811b5206946fc90511a32323203dc68100564adc13491f4809b00a42c38e61009a1d54723404d8afa00a604780291c1a01ec7158e50805337e403d8e5100521a742c18e2c8053023c6fc807b1ca2361c61180b51bc609fc1458c87017e00a46e5804d0d2e0d5c13b8257240208c4716807100ea349416984b91aae36a41c7810b033a0d8a05fc08f016a378c6fc827f0516321c03d8e5109ae3e8c72e80bf09d6192a05fcdf9016a378c13f808f0516321c26b8fa31cba01ec728826d017e34948c38d7a89af01ec728826d1b0e023c03c80751c5a36a425c88fb0f4a21942ba428b808213cc0e19230817f02fc36a8e60817f37e405a8de304fe023c03d8e511b0e4dcc3f487c9017e135c1458c8689af129413f84b91c5a45ec8a78891226e36a205fcd8726e61fbc3d380b51bc637e43698c8711f6498c7328da9033611648bc40b580f639446c380b51b96098426b86d3190e015c05f80471a4a1b5473093730fd21fbc3d394f322ea38ec6ab91bf1c0902fe05a8dcb09ae1b4c643808f0eea34942b8805700f639441308d87011e4dcc3f487ef0f4e53cc71d84eb017e254a3bac0b51b9601ec72882610da6321c02b808f1bf2361c36a8e6126e61fa43f9824305ee399422c91771cae1c7471d863f24dd1b562bd808e8da7023c6fc84f3220d135e05a8dcb011e37e426b8c87052e0a2a26bc07b1ca2098411980570972132c7168e3b0a621b4c3f487f309ae090a369ce55011d15d69b985718af6398205fc08f1846216472b857105860b1c69291410ca62abc05f85750b56128a2b8c07b1ca209846c380350466020c3f487f3048614c426bc53312610a2e25281c3016102d66fc804d0d2e0a2c1188c2324724be472b807b016a3942097c71d1c7502d673287170eea3972047c07b1ca2391c2b88e0d011e01ec7288e47016a321c6c3867704da04bc6f1927b23e104be03d8e51016a321c1368df9025e38b42b88e0d1b0e391c0d584cd22f601e413f81c71f462a7c72e84d70c971c6c71d45838d3e1a6c6f18e5d00f209fc7d1457180f63534728412f9b0e391c05a8c8700f639442668059025e3834137884129f504be03d8e511b0e391c05a8c87025e023e0478dca825f01640d584cd005219dc13691f5012902d67238df900f639446c380410ae2372c33b864b0da638b434e875b1c1a399414b858308b2210c42587c310ca1ff405a8da9037245e41ec8de306e6098488940b5806a081c08e81a1230602d4110812f0586033c0ef80e31a49160e03d8e510d3a01042c191ff1b511b4e723807b1ca2010426e875525a23982325c0411bf201ec72884a5096a38b40368d47015915c603d8e511c8e350c047c35f011d087e8518de2811f1d54730407b9bf215c43448d8700f613c4369808f190e309c8d0408f9b0e15c403d86d31c76355c047821f234e1b521b1d2331cb9087e3449240811f043c014805304b60a6414782831c1a372c6f18363011e1e940b588651b52087c876864b1c5a24f6259893c8da713c46ab925d27263494706802f137e321c1b186d304b60a3c1418d8f1b951b4e92e8d250d12482c369912b0d6239747168de304c62baa03dc07b231a321a03dce470ae2355c6c3807d005206ac03d8c8d04b60a641478283039e372c6c78e3b224213245fa8e2d09b628026c7cde31aae014c92e8d252a161e943d188650fe6086410f821d0586192c72b8243218e24c2646cd570d12323492e84ed0da644ac6928e5d1c5a12dc91a4c8d9aae01f471d912109922fd48958e2c97eb) (q (ReplayFast.packedGroup 6 0x3834732845916e6112c2058fdc810301e46fc80371c5a01b403dd15f1b0e01ec8838e0c80f7000472880291c3a20f48334079800239441308df9006e38b405a80631cc21a343fa82971a8e383472386e31b52477ca5840638052300c70e404d80523874024d217108500de0148e1d0072000472882610cea00dc8f98842806f0004728806522e500060008de300c6372c0268037190e00a470e926d106a41dc02484e901b9018e01b8c8700c6391c27e804980921b5a031c0791b0e0d740314079806e321c03c807b1c7501e601b8c870092489c716804d0002378c0148e1d2146210c80d847b0a2e146472b82e91a49018e7068365011d01369268049817e00de0148e1d006e383402484c3097e391c71d93931bf1012601b8e0d0002378c0148e1d009201340318d8700f2372c3458293210d01e602b868304be2442031c04d009200dc70680011bc60d746e58df900c60a64343908680c7097c0148e1d0d0600b4040404d9bf2013472b80291c3a19ec0008de3009200dc706802d00c60d746e5825f00f202067309219223901e601b8e0d06c2018e0008de3009200a470e804d1cae19ec6c3878b106a41dc02b891104be372c9f18d25005a06ac41f87a90122042c6ab8111021a38ea026c0490b8a00dc70680011bc600a4026825f1b960d749f9404d809200dc70680011bc6015c0148e1d009a372c1ae8d87122219fc1af8e60809b00046f18e5d0d46012401b8e0d00ae00a470e802d18461a0c6fc89110532361c0268e3b00c6349484e8d570a660c1c71693811b5206dc03c82c3242a41ca03cc06f066e0cf417b831108aa090c20187fb02462124a6b406385ce010c19e8337218210bc9f580e6809b01240008de300ae00a470e86831222361c6fc80371c1a0a6435188c51a4a0b9c040939b066d012601b8e0d0002378c02b80291c3a391c0248dcb04be37e414c93931c762314692804d248238b45f7883705ee395c1738336809b00046f1825f00523874341802d0d0a395c90c89c48093391c6fc80371c1a0a4c36b8e6508b2420201bc0011bc6015c0148e1d005a098c02480370ff61e9c42492bd012a391c0d18da921da0372024c04d1b9600a470e84a5095a38b43578078806f00046f1826300ae00a470e802d006e20d441f87a9257a025472381a31b5243b44a94037806e38b40268dcb0002378c131805700523874016807d0092355c05785311c76448404980631b5219340b5847d1bf2361c28b828f09de395a031c0011bc6015c13180291c3a012401b8e2d015e01346e590ed1c8e447473083651b0e244433d8e571bf20b848ab4049806e38b40268dcb005238742998e3b1bf20a3c9f18d250a3253c423d8e5709de361a01bc04d1b96083c0008de304c6015c0148e1d005a215c8fb91131b520bdc1b9806310961ea495e8037012a024c7238d870336012408f810f205a004a087c04d1b9600046f1826300ae01f489080af09ee2d3c6fc40638002087a026c04d00c61e9405ad01b0169043629980dda14638b205ac0291b2902be6f18e5d12624922040c0291c3a00046f18df900ae00b446289c51a4a395c021915712c639749228d5680c700046f180570052387402683251b0e098c01692bd2a0e391c6d490ed1c5a00046f1921524a615fc730404d8002378c13180570052387401684a5095a130c25f8e2d1c8e38ec35790ed0a6636a492b83771cc2494c3f487f3047e14c4498400180020a0c6fc4037895a53ea000c0291c3a01346c38063190e00dc6e58df920a2355c02980011c1a49341924001800200dc6e580af00c6321c0268d87010207546d4883b023a1f1496c40379bf200dc0318c8720a24f8c6ab810b1a4900de00080af00c6321c0148e1d009a361c01b86b11bf241446ab8053016a1e9480d886503aa383406e92751b9503761348be8816b493404840019bf201346c380291c3a018c6438e3b097e037405a8e0d0002372c057803720a24f8c6ab8d2500a6146404889970f4903763e69120816b018c64380811b5201540148e1d097e02bc0268d87006e02443d2901b108e39841af926d1b9502be0318c87009a361c0d4819d1c1a02046d44063805238740268d87006e308c90f806b1b964d4c17b80631a4a1f346ab80b700f638ec28c810d1bf246b472e80af01ba0b1c72b914b094a13a42398e2c815f1ebc41c8719231e395c252914a80f726fc6fc406380523874611921f1b961a0c03593530d62527c21a8373009a361c01d80af00f641447228317176e47f48d780a91c5a129427e81731c8e36a4031810e815f13ec9c8407b9aae00ec71d807b015e38b427486d6815f36a402d80291c3a308c90f8dcb0d061ac4a4f837300d601346c3848d094e043c72384fd050a02d4057410f9b3a220205ac04d1b0e1ac40e480b509fa43cc730407b807600a470e8c23243e372c34186b1293e01ac0268d87235238b4253807b116902d60148e1d094e211c03dc83520ee37e489991ad1cb90136026859500f6321c46e87eb1c8e27646ce407b846638ec0148e1d184601f401684bf016a36a402a807b1b960d7449283651c1a01c473081a3224219fc04887a5203611f428b85191cae09f4692407b816a36a41198e3b021e38346fc807b1ced043e0148e1d097e068c1349098816b08cc71d86b10422308c08f808100ea) (ReplayFast.packedGroup 6 0x2fe00a86670cb60034107801b119e038c37e8d0e8127005420f86610cb619ac10a8c0d21a1024600a81b712f637ec04881b712f6232c049841f084202fc1024093836e25ec0498975023e0752049c1b712f6102c2248827002a083c6df8c0b0586024c40f82c528a237ca049c8cb00a225e400a8211036e373c1ba8de701260f62102c05112f107562058015041e482422486e910522e74844841d124d06de00a87e0834f175482d41919cde064475c825f19e906461368261194505ee37c89d082df0d3c49c416b9ca609846f2412f931e24e406d89d0824726c413c8e7104ce3a2208fc61512fd044e7cd8157282502fe0eb841d1ff502d6311934e815f155ca6e401f8832323a00ac015022602d400f809183221e1200fc015016a048c0574015802a02d405786670cc2196c33581d7083a1bec00f89d10de63fec5f6843d12be2f3c4d780f71aa9007e00a865b0cce1bec04880c7083a075c05780bf08162fb47fd841f003e1124414882d1f6e1eec97b864113661254a3a8c8a817f005420e81d7017d044e00a80b5015e044c08f8191024724e480289d0823f022c2ab8e3d0b0a047c4bd832b135e18a4903895e823f3094330865b0cd608540bd838121a1044e05a80150cce196c0eb841d0df6044c0bd83811ff5044e9dd89d0802b044c05a8339001a084c00a801b087a4242089c0b5067202bc0898191023d044e089811f931e4d9449c4113869e4d944d28557273e044a06ec61b25e502d620983a501ba199c32d81d9016a307c00186fd0662255205ac1d901ba1bd44ab833126fa076405a89548227080c4ab40dd8cb6199c06e832d0dfa0cbc21980af00a23fec6128c1f08b21bd468a8c0f077225d2087c5590e0503760f98433015e199c330865b0cd62f3c06e80f717e63fea086c5eb29810376333865b0422084c107832108b203744dd86110aae188c31994dd10ee262c3dd833112ee278403e8119018e1e3206ec783064102be05780dd11b2113c22a84591299037605783af01ba1084211842511ae234c46388a322060c541cd8dd481bb102c22288291f6e4bdc47340af815e085410783671286054446040af8426006c1f78015001a02bc20c9091119e1bd432d86670dfa23640c880d38f0a396205fc6610cb619ac10a843d203902be05784570cce196c05f86fd119e1bd460f83a4817f115c19888cb016b08440068015041e0e9419980a917c502be20994a48127081499040918426083c20e82f2811f184490440818ac6176c2df407b834e068c63f40799ab2034c69340638ae612248f0405784964ba2026cb4715ad00de8a794a08053016c05b87b2800300a470e80011ca200dc25284ab097a13142608e2d1c76321c723804d1bf2018c2718948809b000472880291c3a00dc2628c87097a38ec2558e2d009a372c2718df8809b01347068037094a00a470e80011ca212f471d84ab1c5a01ec2608e47098a321c02b81bb038236a46c390670fd21fcc9158de300c637e202bc04d1c1a00dc25280291c3a000472884bd1c7612ac716807b098a321c03684c11c8e37e40318de322a202ac6c3800b20ce1fa43f9922b1b5216bc2998894809b000472880291c3a00dc2628c870982391c25281c3220a37e201bc0291c3a0004728804d190e37e40478e3b006e1e9480d9069222a395c69282e70dfd00de0008029009a00dc04785031c76321c728805701021c6c72e4057800200dc014804d011e140c2848c8700ae383470e8e5113da36a42d7802d00f238eca848d57012a53cc0cd81a91a4a1dbc68f4057809a321c00080370052023c2818df900ae38ec70e8e510e363974a7b8001006e00a4026808f0a063874643802d00f2024c29d9120811f013464380291c3a000472894f7009a321c03c8037000239440148e1d011e137c29984990936391c6ab805322d653bc6c3819b034a435c6d4408f805238740268c8700023944716805922e6446c421408180a63702026cdf9000239440268e57025e01e401b80011ca200a40408e1c809b0f8c6e5808f1cba46b46f1804d0002394401b886f1cc21d5472384e701b9023e0008e510052387403c80370e3638ec040c4f91a92391a03cc0010d8e394201bc037190e00a470e80011ca2446c03c407b8002394434d8d9680f3000472886c71bf200dc64380291c3a0004728867500f2391c1c587550eb638b47308e0d00ae24441b08d8680af015c02a8de322f636a203cc7a50052387401b8c87005a399403c819b012a015c02a80591bc636a43eb8e2c80f31e940148e1d006e321c0008e510d8201e4716807b1cba1c6c71d863f0bda16bc6d489ed23de383203dc0291c3a00dc643802d0002394429d8d572a12369a03cc8430052387401b92a1190d00de6fc80011ca200dc6f18281235a01e4723875b1c1a1e046ea8393276d01e601b8de304f6372c140806b00f5018e089828124761c3c185914f06e61af417a8d571122165403582110002394448085af1b0e36a408e805b220e38349a8819f069a05bc01187cb007e21948338dca806f00dc6e580631cae0f8c6fc4063806e372c01f80011ca200a470e871d1bf238ec14684e31c5a02b4031901b29e2349416f8aae80c701944219172806f000472880371c5a018c72b871d0e2e37fa031c0011ca209846fc80630dd201e40408e470eb6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5168db814487cf17742c64215842a043c3c2421588d6085488143e38e5a04d21f0c7850ef90f3608784da871711bc23681d30c46479a1bdc54b07150c46188896f0a7a21cc43e8fb71062541482289a1206226da1b2d2cb25cd04ee2b48185027646c2190c635109a21d20a2c10f12a2051449183118c4612720a2c10f12a205142a58944828b0c4449d81451296043c4a8863510e221f44078831114603bc08389330896538c3828ca1076a24da188d1db220605144a5810f12a211ac4618557205200842d885b91c45085662485b10b723d7a0a2c10f08de11ac10a814512a218841b2893b0622248c21891031f96055449b85a30642217443083e707d63edc40e873d070e0ee4494810f12a23ffc1989505125d0c460a28365127610cc0e98311021e25443108215064205540b48937079a0dec1f14321828a0c4408789510c420c821b2c145021e25443108365087624dc1888439084a11bc23582d10c620f840aa8871075e216c2d0837b8e72493a1b2c14512460514188810f12a210fc310846f08d60f8431883af10e2216c2d085a30e7205541bd924f126d0c461888145842a138c0a2930d06ca188427488e90a9611a4236862d20be21cc27588d089d31884271846908da13a44e9854d0c5a417c439899109d7214420e93150a4113a6310846f08d631141f0887110e6216c7db85a10e9e501a1b2d30d028a138c08788f313de043c4ed861f09d20d9437c902f134d0d96234846d06ca449a274c10f018e03640f8841d134d138e08786110c2a27ba24ec1d308da11bc30891e6891310c40bd443b88de11ac21d4215842a043c48f8611021e247c31084e3093a122447f44e3821e247c310846f08d6168c42f88750c5a155c45e448988de11b40e991e6842b138c0ac82151246057449b843729250f86237846d0c6213a443883e1102d0856271815d02b21224310821509d611a4237846d0c22102c8f384e9182230640cf857d17f513ae0aa8961123a2702274c46f08da1ddc1f391e6842b105c85981590c4211a4236821512d6187c3079013018e135c274421582aa08548d944e98c624d8c2904215842a01cc234846b1c2215f471144e389c61222273c8312031138e235846f0c42168c42f887518891226087895109c625cc0e9862502b2043c24489ee89c7043c21f8231083a269c26f89db09c623ca272c0bf03d5138e087938313dd137e20b84310461136e04588f289b3137c26c84dd09b633aa26fc4df19a613c466a44df89e613d47ab44d7821e152c4b9449d82aa440a1b1c2350711043e087849d06c646dc49d4363821e12741b188da893b1e0c30d86470c8a410c977852d08d211ac7088c15212d0f8e237846b07c5126e295856e892b18748da81d720861e0c979888d0a5a15ba244c615064111f63c1929488f7277430c91c686ef25ac8bf8916864311bc2358376821f46dc1908945021e3e94019844b12d627241e08fcb122d043e19088e9021e1554362894508d211ac414882d109e133c2e5844f13d111ce41494da88c718243674455914614ec9de410f821e0c844ef444f9f6e1f4c4ee89691f9d10ee0b48c2108c6168a202c43f02f50fee2458476848f10747d380df089a038412343e3851e49a21d2c04100da02aa1c5c46908da0e2a1ccc425066508fe30e841d1f4e037c22680e1087e08fa190c10f08d211b4379861508164bdc19088af10a6147c2a488e0861f11a4236830e87273edca64438b881618541c54321881618541c9418b83160c821c9c46908da153c1c5c6f325aa4bda1c0c6c7010e085c13a4377851e21742d14365915e214c293436393a60d86234846d0a9e0c3a1afc61d0c8d0d760e9846f08da17f43f381f886af15648cc435382a23ef21a7c5630e8e4392199c615064b1bcc90443218e8e415a18bc40b03a611bc2368817104e229c9a687592901095612a877121c90c4e24c8e22862318544a2430f8de6162a185c7830c890c1e2f294c085eb104c84f42e98d06130c93942c587320c3c3c0429783de054420d8ba105b20d9a149c5d5284906de8de81b6851f11b423787aa851710441fd4285937e31fa13fc40b2742520213ec25d012d012603284a900921a9213dc1870be509e609a91da84ef0fdc7fe426d80ca140485142698dbe1b82049c03b00ce42b4049881a801b00343fc4257801a45b204ec00d0139094e006919e849700349544247801a10ea11fc00d23d508ce00692708463003496b421f801a4bf2007c00d001d08560068904842700348474211801a327a0c3c00d030d05de0068176841f00348414205801a25720fec00d209d079e0068b8a83ab003424e41b7801a07f20bdc00d1fa905be00689a2819b0034066413d801a40da09ac00d205904be0068d34823f003469940eb801a310a071c00d187d02fe006813c8127003409a4091801a2fc2028c00d0cd9008e0068022802b018488c400d801a096c40a8015001a08441079074803700d40f3400d801a0054333865b080a1bf44868df2801b00543f0816f001a02440288409002a083c22488292112102422488291f6e0054971892c801b24e400a8213041e003418987db11663ea49c3400d8cce196c006801b131e03ac097870102f63482028c093002a014405f84211a2102fe00a87e1001a006c4c78939017e038ca32405180a2) (ReplayFast.packedGroup 6 0x18cc4388fb120c23eac5c94319809e0a3c54a83190aae4d9459c8415065a2fdc808428f809e1844147862306420ddc0eb841706f6155c1ae863310e221cc5dd8fb11f6e1bcc830907b175e1cbc7d583c5068e508c647437b8c52013a1bbc3210c4618443148b030aae1044319887110e63ec43e98fb720c207847e78baf02520faa147c28f063346dc56d428f968a155c54a93651672105418c83311656021c1478b4d076e08d4a6386c710ee200c139428f851e531a1b0c34721f50c6654a843308c2116c6f685d51bde0f445b3945f16550926124831901de0ea21aec6230c5202bc5c443218c522ae218bc1570aae15b2187c0f7085617549aa42d5815e2ab213dc0af1671087e1e88b6e841f3a7c30486d10d0a1a243458ea11d3639a4379878883174c241288075236505de7f28fdb2149040e30e9283089a010c081412788364a0c30e9303029a040c9ef898d03fd040e21b827b01763efa06fc72d1fb24c840a185ff01be083c2f983f7024e05da027c04f14c646dc0c58a18819b4ed437b80db245a0f94a188b14817f106411183471241013e0668a2b009e087c50c83210206013e0668a2b009e137c50c404f819a28ac02790310641013e20880bf14e2033451584310bf2294416a8a051f9605ec52d8fbf084e03bc0278a451fca0ab4453881f101e0cfc17e82350826224c51b404f819a28ac05f843102f6002c00484110bee29b437992f70a964ff4458858b018e1f6442a847913ba18d409485d114d20274115804e85ab066c2088a7123820b5216ec415191e0f14097822d27f50b5653692f70a964b7a05fc0bf236e286205fc0bf14c6062e16a8a45019a28ac818818b062d0b5630c80cd14560c3c50283c1093902fe19080bf14e2040e0668a2b082a080c528878306ba183205fc361019a28ac21f838303b2228c20b810301fe29b4a7486f32262103c4398a451f6e1cb405f90ab20f607a416c872f05aa0b7473d435d86620dda147c347078a5222066c35d019a188c538837b051e28621bdc37b08d2298a1bdc0cd0c4629c41ae841508661e0c8fc90230e7229441e68a05019629a42eb86c5031622643b183af078611741988a36831710440c540cd86ba0dec53880cd051f075c1478a6308664a1494e8783101a183416a913c819b286430c80cd14c6109421d4469884a186421dd2090de629b2066c35d0f06033495d8a50819b286420880cd03161f7a066c3cd140a1e0c06643cd8f060d7420a92e506ed03361ae841520c2296c0668737068e0f14116836886f70dec50c836103ae0f34528861106ba4c3450291c1298a3f8c52d43cd86c20dec50c842b0c224c3450291c1189e0b4443881551f620d7420e81d720c2296c6478669068e0f1415c812f02a21a521c5c05b01f303e4188c7d31f6e0c421b0ca6308160d821c1ca1906f710441b0437788661df451b82f708be45f46f28235078a296a1aed1b706b90d86a748a6c86bb2864190ca45117e29b218bd3d114a10c4e3c190228623043c208861913ba078c97b811d005e1eb2147d31b140a102c1e0828f26990c3e1018a511f96296c1da840b20fe0a3e414818b9f6e4bdc53641459032203c21082350705043e18788a303160f3408785c711da0a3c4ea830f028a041c4db84db13d1062e187843f267e0c3c08785c503160f342ea828f028a243c4858917076a108430b88bc842b23dc81f410f879a0c4c310828f021e275410a830e821f0f341898621021e0c44476410f828a0f34087828f061e10fc1f08747062e18d443e883100660dec4e44317879a0dec087828f061e10fc1f08747028a0f3439c840913920ed421092bf0e3a279a189c145079a184c0e8846f08da479a149c3c105250c3e18b8360851f0a3c0a283cd0c260744237846d06ba479c310831322fe0c3a189c3cd028a184c237846d03a20d748f38621051e0c5c235896f064225942f1831286430f34234846b0d8a154419084ce86bb0d7418b828f22fe0d86268814486bb0d74187c3cd028a27a421d830e851f05141e6861303a20ddc1b0828f10e60e2c319436188f60f342ea836088f70f340a2861308de11b40e891e7062e0d8423d84d192d6135c187447b879a0514309846f08da07448f3862106ee27a423d83cd028a184c1bb841108d211ac1c5863526ca21cc43b89990fa63edc4279031187a27747e7876d09a226d406381290e5e1ba44ef93c7180a177424c89812916272411a8eaa88f723a41bbc3cd028a152c1874361879a188418b8145123622f41b0837687170f342ab88e8862f05141e68613062e0e2a1aec5c707990c5e0a281d108da11bc1e686130c462014458835d25c60c5a1aec3cd0c4604a423d4317828a10440a283cd0c26188c236846f03a220144589387028a0f34309862308da11bc0e885fd0fb6078c14788730c66146c18b89d306ba10a460289c886bb05141e686130c4611b423781d10bfa1f6c0f085c506ba05540d0891707a6072218bc145079a184c3118316801b1c34006447b828a0744237846d08f513ae204944689b7108c7464145821e136c30891b709de155c27581450b8a17442e3893f129612642b192b9281e05540c089230ada24da277d1b7118513ae8db81450baa23e2274d36d0c65138e24f85bc893b1bd454243e78c3e158c1f3443b8a9a23b21f5c72f1809)) (q (ReplayFast.packedGroup 6 0x3a345ef4147a05e0f320a0c0e1009e051c2268140828f038402781470701057e2118360828f10640ec8127087e440c45181710f0a37ec62480ed06761acc09a83d50446053c0a3847482831844205855720ba0ccc5ac40e181c20c94093804f02be4c340a0415f809e0b540f48557024e066c027820302be188c59c936515b5057e308827b0c660d74439841126721f4c7db876b133a27743978129180a2e4c214856d02be05942798c3685ab013c28b8203065a1054308855705aa2fdc237887327c10b562ab8adb163a188c16a4517865a0ad420a81271282402c280c715111e25b2236c79109ad0f7e24e84d686bb02bc57b4325a0de038218cc6111cea18ca187c7d31f5d0b664f08319158107a69868126837b06f406c80d715ed06f65d180d5163905ee31187a124a90386093804f05b20384986830f02832f7c8028b2081c310c4093804f03d23f2c9f281bd1bda38f46eb84591c02050419880e102f609741328dc31c660c66345877a82f72df48028ae882831bfc0a08e3481c310c4070817a837b049c45180ef1f964f948818431009e07a42ad817b0a6a00940519041275a3e7c9e586fb261a06f418c81410a2e11b20dec19b07ae06f422c88a51bde373c8128c75292249fa18cc41508b60cc418c900516fa1dec560431996062c745748b0b0de63772187c30f06f618a4237430f960618a456d41e98aae51da0a0c6f30dea2e8a070c14101c207a216ccbb517ae4c4c8028b9b205e2c4a089c4250225049e09380b507be013c56482d907322a5216cd383155a0b6455c8247200a2a0a16cc61508460c92155c1d7083607bc1a38403018e0aac43541278a020b641ef80b5009e102c21e812722ce0c3c3a2901910521f4c4048fb725ee2e8c18c835d16390c660eb841b029e0aac18c430f88160c3c22488291f6e4bdc5d18bcb16b2055c1864127809e049c234c4690a2f4d948028ba28a074224414450187be140c16c804f236e0ad420585010c3211bc21282391d1a1124904832b105a1ba45be83c10832200c04386c726861602187c425061d08e62058449047220a2281c20305b114062058b1d25ee0f049e942478c3a091a087d3c7067500a6087802889e7043c44e423b821e08ea278c10f0f1d0016087800489df043c3ca44db821e1e1a26bc10f104113460878650899f043c43f449d821e1e4a234cb1d27062bda16cc3df009e110405a82d907031bfc19c83810c2a1bcc9c1920908462e221c0d3ab17450b660278381046211342058449104e20a47d88fb725ee2c745dd8b5903ae107407b934f03ea17bc0ab81cb17961cbc00f834702a207bc16c836e889b10942118b4487031864027844106f640148228423105220b40e5920907821f4c40184190e5e1ba42c089dd018e04a49e38b7d07024d2a118c44d081611244148fb725ee08c458e444d884610845818baf07cb107408143df816a11345628313089a02d45628ab9009e2b2424a8a830c321bcc2a783e5152a476c07783df0e0a410a1f2c0d707c911368db83a9016a0c4c027846906f602d4240846f009e03dc82187050f06401422680cb17b9120682191db0a6a037223dd005179511be8028b5888d311a405a444d8aaa1132234c04f08d22c72236cb1d009e2bdc37f80e9130511a62348adb20861e0c8118705160611ae07b83de88d3476c07790430f061c141ef902316050f7e379854f20921c7c1ef83db1f850ea68db83a91625113604486c50f7d10ee2ac8508886f1cbc3b344179c3e0fde31f8e1487d72cec1f2c0f7022a1edc3dc8fb110a24a8ca0040b5809e02d404543cd974e4e0c5ef436188422eba118c41d087e08c2190c41d04610c6659d886a816b46dc05a43038a220c0a10fc0c708f2148205ac04f016a0d8454140b5816a080c19083190752087c02743a9809e40145eb431996262c0c2118319011d0e0e211880686430c84045804e86430c8410180b4864302d4190838309be2a0a1c1c04f06c34014564432189be013c1b0832086f740145dd4361809e155c1b0837b0e0a4eb439c85d50c6a21cc43a87d31f6e1e6c61e89dd1f9e4e1c06381290e5e1ba460293c70e2e4f141e183bb16dd0dee02783610baa18d443988770fa63edc3ce8c3d13ba0be47e79387018e04a439786e9278e3fdc5be43618baa155c31a88730fa60d769b382f917450c8621881d90baa155ca63887310ea3edc3cd950515ee0d8439c835d06ee1cbc1bd832115d10dee20983d104460cc49fd8c8f029e1824a4b43778eba1c5c83d4361a75a1c141aec51506331bcc58e431787a223220a7d3cd1f8102d6027808b029e41bc05a430f88422d3210fc557052502d618b804f016a0c3c20591b7051e087a187c611061e2ed218bc04f16a62a545ac854d052502d65628ab9081602d2147c9090901087e58980b51605053e027808b009e0a3c18c8623029e400c10f8ac90aae0b5637990ff01de14a210fc6110c460c5c2ab83c50c66087c5e588770d8e1bcc97f414f8c46013c16a804f0c22188c0a7832f0aae02bc3198b6522ce21d439c879b06430f0c4f8414f8c220c84311842f029e0c5c05783c517250c863118321082a0cb430885570c6621cc5fb8a831f560c5c58543218c460b543088623064202bc57b85570c66408c439845708b20c5c1b08b928643184431180af0aae) (ReplayFast.packedGroup 6 0x47c01a85f9038201c42a3825123b60f8c1a783e3070219021f1c4f909ee52421c0cdbd265e46dc0c74251a3b6184412885dd1bdd06363a38664823f01c401a845308b207042fc811f031a14d40108ca118720b64033828589f64cb4132426389f213dc56041f79c0637642d182630509063608f81c100e200d422984590bf207dc2c18ca11f4606343f641f785b213e427d8265265a01a4320411f838201c401a84590a8e17e40fb811f032f01c429a81c11942004c3f6411f8bf200d422985f3130e0704038854708b207dc2fe853501de105401085b1023e0b9c2ea83e31c06054c0cb42e794ea401455041f7893212942ca91db0c22094428d85630bba1fb42dd8e031c4642f41dd8380830306040fb42df8c221fb40aa93b9159a4014594426f8d0a314a128c5d50a3501c601a807121e201c4137825100ce17e401a84150c4e4724054932d287200f417782eb08620ff415c845b06de1a34125886f23dd01c6137825100ce17e403881c1093200d422c82df0b4245fc45485570b7a49ac17345a180ce01c4996855705cf375c9958e0085bf00d422c826f04a2019c03e85f900e203bc0e08499094a0b7c8bf88a90aae38846eb83e31c0244ec3b8800085bf019c25280a9265a01042ab944084a309442ab8dec80e34c249a0807084a300d422981c10bf21774128426f8ca20702128c4990a0e51ac3049138838309440e04071a476391403888a88383155c0e08dec84a3189c2ad41c18c4e156c2fc80350dae11640e0936d1c0238cc3ad85df1c6107062fc81c1006a11642298251179a03bc36b936d1c0238cc63e826f0c22146c0d1808927722c9a128c6d7006a45fc4c385f3268202c41288ac10aae50d47008e331c6216c43a98000838317e401a86d708b216548ed82df01624db417381bb0382367c6bf85a1235a2dea2d0ce331c02375c2de88ee85cf38cc700875b1c610b7e22c86d71a120b7c86c85571c660b9c71a86711b860b0c63e94b520e61fbc3d38d4f00a616840cd86c50129168636b8d0905be436430885571b8631f41738e351c6638042d0851b0e2e06a40d180891c6e35fc6cf89710ee21c442bf94151bc1194624c85dd0a7d17e601a8331082a17e4988464d8ac64d8432580aa818b0adc062464b80d201b495c46478076001c112886d05de4ddc2c941f799421d1c0fb4641893217043f286178ee215122a1c5432116170e3b885c28a7f150c29f8771228517fe154918a831f43ac9c5818e8bfb17cc0c281348bf30f4401a418f9fa2063a132c6c90bf2099478d45f99b8e09746ed45eba24a163a2dfcc891a4e044471e45bd9c6638041328dd6835b436c6318c77035a31fa023c047090e164a2d9ce0118fa098c6eb45a39c7e09946ec45a19a120b7c86c85570c22146c7008e31035e31f22c9d28d05dd162e11193fb1fe116169c5881a8b07408498492cd04a24c5c8c045758b664ae228dca9b02f62a1a248c4cd09823312179d08d28dd09b62488e5284371c148cb4035a11a408c01a908d0bba149a10cd0c305e500d62b180350b2a189c3c28527094a1264872826d0fca38bc24790bd1086212c6f288650f524e3c161825b04463734200821b108a387c33b8c89231a394a01ac5690c4e46dc2b88563058616543c28527094a177424c87e504da38bc28d848f108621949c7825b044618dc6e69033043200d46c445718c4e1e1407688a30aae51b22b4c62720dd14ee35785c08a530b0c88185b101d6388c11591bf1b8a1fa410c4491895638ba1d0c041222109b624c8e2f094a0dcc87287e507423794354826d22160bdc12d938e891f1244851848f00be37943508d59063a397a293c62726da275a290c5210a4e12ac72545279c4a131463d45219c22385c25c8c788a3f010402581c68a374e2c037806900f1146615a88fc8a2f1f8c4ff450187824f0a23dd021054a0cea1d6ce45075911be379871e88d317544fa444d8baa280a21dc6e700a10eb61a383ac87c74cc431a43cd84560dba1d4cce91ad2042c69c439f80da3fe21c0d0fd1bb10dee055922f27810d86966931700410d7630491d6864b031ca1343038bc6008c04e931c83fb0bac1778685251504ee09d872d03fa04d40c480eb17ce0c0a16ac13b07c509ee198914c828f0eec043814682df492c0b74239893a1fea118c0d7266907a636186f10e4505c638386ed0e3d059615a850082bf0e7c3958bd4828f1b1ca2b4145a4aa3ec44388623185d050699393ac827b01a40cc4127882a0cc470540e181c2049c98c80e1024e0504027820302e2051c30c81df087a11bc2348425056a072c38a85e70e5e3a5c20c814b04724acca42832b028a04f43ff4147a6362b6c1cc8b1c828b18640ef814708d210840e592090bce052439786e92866163a0a0c14101c2049c1d4804f081611a40b28fcb2206228c118815f028e0554077861906f6401422492090396209c374872f076a16040a2814b018e4f1c5be416588d2102c0cd844d08920ccc4138829163a2eec4f28b591f621f4c7db8619083203dc0fa948703c21dac08e80c901a21cbc09892b30f82051c0b284da82e305045898bd70822035c7dc854f1ce61afc36286c708f22f4c5bb85eb014e10ea0a0c0e12636049a070c141088203820a0d06f0281051e23d8b0a828305040708127177e108c02781471642))) (q (q (ReplayFast.packedGroup 6 0x153469f829317191456311860f064a153431988770f3a1eec43988510c4e086c0068035064a34fc311860f0a9a18cc4388fb120c221dc3ce88731f6e1bcc962848329d21d9c28a8b5f07b61cbc1e881f902aa142e2b1861f02a21fb4a3043258a96188c18c80350dfe4e7460f83248437036437b8525022a1c7c285821a8b4710d484f45a19412036c50f45838a960a4a2a1c319166114a669f800c8a2b245457744838baa152ca8a41c1878a400a0cbc0c7032d00360e08035001a2e1c5278ab7028f155c7f5400d8c2200d40e0818d001a280c555855702f62a4c9b284df150100360e0818d001a17540a393d9006a135c26f8b36828f0e5ca8288b110aa313c26f8a28801b17540e0818d001a00d49ec8483028e135e4f1849990e614f20a3caf50aae4d04a638b9127ca21cc43b83bb0fa63edc4018c3d13ba4e1c7e781470192034409586ef0dd61cc45b1823b07a23742241cad926ca2cda006ca17072e3f9445887d910aa158c4ee8c4f298e04a4514854726da4d0400685dd21ca296439787390776226a1f3c8130b7d095642484d6801b17742b194850b1e0954241800c8383152c0e083e7050b036414244698baa531c99a88730a2a03bc42887050a4a142c5ad42858c1e0a121f3c1c108d206320e0c1c1006a063451d8aa5200a1bcc57694c710e621dc7db879d20f64b143978b5d07a2158c30f815107ce51820e0c18d0a524c4c29480350dfe183c0bd85430382137ca5741c18a86137c31a88770f3a183c0bd86f30a2a2e043828b3509322cec0e045438a8640142ea8a768a8718d443988770fa63edc3ce82f90de61c8c5c0907b258a2bcc3ab8adf07a2177478c453fa00a2b3a294c0350dfe4e7460f832508d322fc97383191162188c42a863508d2137ca6389f2864b00d430789f9298e21cc4288fb7291a28342b1861f03de0c94305452781b2516a28dce010ea638ca289c73702a62f6227fd48d14ed13ee1dd8b3089f31c44a0a44eb84b64c246f684590b650596196816489bb10a42754093812643d2162c43d058900360069040852f0ff414b42f5885a0bd224bc03501c10e9626e83a4832f400c15a842f065a303420a819688871094221448f87763432229c4ff27591146309862e87c7108c2128b42872f00d45214381876608621b2c54b15850c3e37991268607184c3078b00857f21f44189044854f1064844811f04460f62150c36f0dd24d6214fc34104750a1618c92e70df217dc948426595860c64554426381b628fa12ec419023d0946a468a788467101ca6d4219881230b2075c0eb0be508062058364838321cc54b8876831b00d40bac339211a37ea038c513057d011e15082a7007e02aa01ac03500e2011a08fcfb7061d028e35785ba80cf047ca484047806a028c20a843308be17e40e0877f00ce45fc023800d261a063429387ed037208b44d640a3806a019c8bf85f9008e105431384330ac6177c9868381031a08cc22d82d90c96080424c87ed21ca028c10c81750ee21d0c39f830317ce0994128851105c208b43738bce84031b5c100423387a600d210cc6090da226fc34586850a7e426c10c42018c4e4db42ad85bc831b287450593331469019e03380350866418c3bf800d0cde309429391b7031a1cdc2ee87ed090608042c78233031d07de21691e8831b10542198d7d2472117a033c5f900ce48ec01a836119421d1c35b9415220102a6325839680cf17e403380a9031a177436b80b1292106360548035082a019c2b185f9008e37bca4c90e50e8646dc0c6949120ea192c996418da3ae4c9445240a980ce17e4023862713ee17546f785dd0dae28cc2a886c50ab638ca033c563006a10cc2fc804708b2063403382d90b8a526432590e5093202a4142877121724d820c6c047006a27dc14f8c0f0776063451840678866116416c80b1093207dc13184fd04ca4cb403380690a8507de05884991c0607dc6ec853f04ba26a401f8dc4872f4d8405443818b0648ec65086b7282a170a187d2c1061d0a7e02389f7146a17542a586f30c6a21cc7db938720f6282c397911f02a20f9ca4e4221844a4f94323829e808f00d41108047208109866ec82611b890d3e35484968443088429a80470aae38f2006c43300190b7e31182de85ab105416a42dfa4aa41845d642d5a16a0bb2110c221008e00d4219930a8443011c83191b7044200d402391db031e1fb42934221808e1c3401a84330efa092c831822d0cde080616185951a4e37342938031094a12641108e2f0fd241dc24741c1a0c6160a0c0c06f2069011e01a804700e30cb469f816507a2400a023c035008e43c401a804722fe0b54038853501de07042f185f9082a1164229922126e24194861840308a611642f1917f0a8e060401085830e864c8416f82d909f60994170822d04010b56023803521e200d422c81c1008e178c313864102fe05d4128c5e30ac643943b88b5b0a22027407181ce832f324c175411fa65a41d2023c0710bf2094429a804719424c22023c07104a214d4650811f006a105498885f9006a114403882510a6a070408f819707c61fb40108415002617f41159075008e054c2f5419780e2094429a80350042070424c84a50bf2065c2fe85f301fe0b5401285b105ce17542948dd884a3070408f85f9006a1054219845b04a2160c1cb87ec84a3) (ReplayFast.packedGroup 6 0x65c12a83d11545065e5848b4b267630f416f81971721051e2e48147056e3e747cd8b4a84ab1724a62817114522ca412a8874856f05740ac8b4a828f051c5a8415ba36e056a0d3c249052d056e033800d0c220adc070817110e221cc43e8fb11f6e20c40ad8b1129522b640ec9505208a2bd47f18b0082b718440068067056e03840b88621034e21cc7db824b02b654145cc424b868e0eb420c8468834f18440068067056e0384208862720de05c44388fb10c42092c5a883e3034d092ea54824b1765056e2ea815a856f184421c8067001a03840b888731f6e0aec0ec8413068e0b24233950515ea0c9c22992cf056e054c39b8187025e19a215dc611001a019c070817110e63edc15d8ad92a0a092c57a81c116010aee1a383c5082652240b842af88521cf4232427994b203545c842658662326a12ac7cf031107c61d9838882e3188498f40678b06019a0adc63109ce21f209fc4190591019e15780670c4e1bfc3c2902306721bcc77f406783e2137c03382af0576188430785c90a9a18bc07486ff04ca21dc3ce813f0e0a11ba09fc06703e20abc15d86210c1e17242a6862f0dfe03a443b884f001a189c09f84a501121b1426a855b0bda11e40ad413fa75a1ce4310860f0b92153431788750f361f3c43b879d10e2216c40c813f064a05740c483bb091e16942d493c50712157c34e867304122fbc851817104a904fe310860f0b92153431788731f6e1bcc21b83c5068e104c6028add027e09e20a6c14d277d0abe15780670a9a0bcc0f842af83e2137c03381f1001a121c249860f092e17242a686210c5e21dc3ce88731f6e21c440c843f0de653a43b3871f07b60f743978705275a198c9e586fb055e24d457183310b39124e20a82c9064e0ae439b87350409121e3078067092e17242a686210c5e120e43987d305f1114e20a83ad076f0f148f24327882a0eb41e291ba83e3019c0f882bb08a61724310860f0a9a18bc43987d305f20b768db8ad48577003407041f18c1e003407085c90a9a188431788731f6e0aec22981f10de6183c2e4854d0c4218bc4398fb710e220643b6876707b60f743978935128e150a169c08716fd0aee8db84970866526c30785c90a9a188431788770f3a21cc3e982f929d21bcc1ed92c526922b32154c54b2559019e03391b705761724310860f0c6221cc7db854b20be5234506424988660cbc124892a83e3120c9738ace80cf183c00682dd0832019c15480e114aa18842e4863110e221cc43a885b10a21f3c3cd854b02ba123c39e88bb0e5e169409485fb0aba07c2154c2dd00ce0034193427b85a611d2033d1b700cd088680183d102c9019e006848720620034243860f009e1724310863110ea1e6c3e788731f6e21c440c84fb02ba019c13d8c490a161ce41db8389092606ca033d3e50866019c19884590a16440c5ed82d880cf4f94219841900ce0f44111822121620aa437d85ff0cc64eb2033c50b086613fc4c380668a17523450544ff883218248eb93250da113eea468a108927099c9e244878c1e013c2e486210c6221cc7db8453291a282216ec00d05ba07047f181d7064f0384509902710e63edca4642dda36e0b741a384190c1e003419386210b9218c44398a131496092c51283ad08d33edc3e98492875b088c20c82c9056e10e41a381d9259e08b4115812f030e4eb41d681fe864f120c58942dd85760c9c16e872f0c1e1724310863110e63edc95742dd887210641a381d708060adc96783c50e820b74874866900ea411a193c2bb08320f1430785c90c4218c44398fb7068e114c23482c9064e0b4c1b4872f255d0abe1e182ae864f0f141a3860f0b92188431888731f6e00342bb84870a961bcc1938767287e282a243c60f0b921884318825d10e511a687d8a0888a71884307934907b653a215dc00d009d0abe43a879b10ee1e743638ff71f424f120a7c6b3029d087e15d85a283e3187c0f8821f0b2103c61fe83f306d502e615780f10171113651f922d142506260ae8188864f0f0c3638ebf1d822d9c761424b88564d220a3c611298a2f0a01bc40708122bd2006c21b028e0034313803514062aac0578623006e2a4a0c4c087076e06ca0a3c00d040600d410d8189166e051c51441898496155c31180350436531c4388fb10a520622125c21b001a184422694c51a7e29620c4c0af031108ce514906114b1062659b90611721061611989fc820f10841994037a0f234fc8b38715020e114c5ad8185031216e42d885b70ab6143c2888023049611a401b832723b60cf2234c487014a1b342824325a00a2bba132c0d90df2348210dc00d0406099410d89f5200a0c668db8a7284cb086c2a5803504ca086c307854b0c4618cc4398fb7006a003419286f31a7e0c64311863310ee1e744398fb7006a2a9c962907b0ada2a64397815507a2142a132c60f0c4618cc4398fb7061e0992192c31909fd0a162a683188437086c19282850a9a00d4307862709f6036437b846889f70a4c5994285864a15341428627006a086c192800d0a9a183ca5794c710e621dc7db879d1a7e13ec37f86f3258a14fc3b38b230e5e0f447888f190c3e0544937901e864b086c01a854b298e21cc7db947a843700d4307800d0c460c942a6863310e23ec483085150a4a183c311854d0c6621dc3ce87bb10e62144313821a8a4b)) (q (ReplayFast.packedGroup 6 0x3842e388a301de46dc00789ff14fa2b0c2ab8230862f54144fc42f3aa0a2832171c42705c50b262ea85c7157109361d691e4811f023c164824d006a0384310840b29d2293a126c2c9011e102c2208a3b0c22189c3c2833901da1bd477f870522ae09348638fbb260239e4769855124350b16308801720b6101c50641e387c21e1433181e2811f0b24211808f058a125a047c423273a023a16fc59f1c5d0b4e21182c58c22188420582c4859311042b842c58b8e416a15dc56102610ae60b98d98856f1094822882710523ec40fd838b03f10aae21286192979092e149824a854f002c003819885270a4c2488084852712ec26384c919910a467208c8303563612133cd811aee0694631425599c23a0425a8cd08497331c66f42438096122a11fcced1efa099c75a423387e21aea09cc34d0272484a10ace99262e3c12106c3c5068e51e436893750d5a1992105c40d260d078e0ec88a3087e312407682c1029d065e15c9470830b0d1c32741718872411c92784f90f0105ae2ef919282b7082c106881e829b076430d91990a5e40fa0a3c411081e29da099c22b0045043e2088fe8820b088c7f8858b2a2e11d2081cb8124e6148a079c34706dd02167968f6d09863382029c0530116281a029c053010a1bfc079878326b62aaa079c053010a1bfc3c193ba810b1e0c04280f315261054218846106624aec55b845f23b2476c550904323f239141cd8de5046a2afa079c783092a07cc501904308664aec55b80f701e60cc46ac89cd0a6a0f9a079c41508ba35844e685351fbe426c1488812810b125437987831cb2309420a90430866183436f845f06620b8416b86fb071e3734342816b05ce27da033cca10e8e085202bc1930669014e02980571596019c4598831208a41bc55d405780ae014a03fc11d09e5015e02b8a0300fe021455b90450846209c4148fb101e62a4c08284390642092c54040f381ee50dc0fa8ac9010305543a38080810b015c03f8439140603cc55593651502040c0428a9282071f544148809055503ce0798a9303b23f8a079c2b50872244c20584250892209c414882b1f621f4c3cd871522ce34fc800873915922a8431286c7077e4e240fc875f01de03cc0b0872f20560ca427982c5073a4314540407f80ae280c081807f020b2aac37f8339275501fe501810300fe2a4c21f840b157e108422488291f6e1f4c1908a810c3207840f193871f9e04a406386e90e5e043c153410382062aac9b291b71501040e03f9031152501fe2058abf08421124414882710323ec40f98c21159201fc55b934f0bde072c3978fbd02a2113c540407f9f6e2afc210840b0e2a459c1da861b0bb6113c54081d700fe02e455586f50ed2040639783528173075c20e851880ff1ce44cf81810ae9015e20592f7116222cc3ec8831208a0e6402b80b900fe2a2c4fd906b07ca29e205cc40b25ee22c43ec80b913ea27e4916808513e502e620592f711621f64835938314ee2a24042c41b020501fe1cc807f206227d203fc2b508164bdc45887d920d6007c20c82c903ae29ca02bc40b25ee22cc418904500ae021405c807f020e2ac205cc107154d02169c1818480ff102c97b88b10fb21bcc30a8247241210844fe906b14f5015e0838a8c80a72b1c561805314fa40144ff405395861bcc30a89ff0a9e014c554841d00ae040c547807f083a075c15a85a280a72b0c4ff854f0de6185406c840f25ce4c4c41288791f723eec45786dd0d821b1c362870b0f76222408a81190f52014c933405780ae08fc547405793fe153c379861500ae01fe1f58ab280af2af4214841d03ae10f428c807f10321c548b38739010a040415a841d03ae015a042c101056a107455e854f03ae1bcc30a8a9d07b20ee4363899f25860414397814d215501fe2a786f311160ad421e841d03ae1c5408092c5153a015e396832b00ae42aa033d4c9158d003e033815b0c4e003405a807f001e051c308817110fa20c47cd8a610b9218440b888750f9e062443e88311f36273c3cd887110b620640ae81df0c421cf41dd88bb0b4a16a49e28389036617ec2b080590d3e02140f78133018e1f043f984db0172090a0a3ca590aae0a4c5e1400f80ce01fc313800d016a056c308817110e221cc43a887d1f621f4c7db87cf1062051c45191031df6300400780e5032e17243108f9b14c22c440c4933b270e3f3c5ba8b990dd21cbc9e341978c222f0c5849127280e0ef461e86e90e5e2db49e3827880ff46dc313800d016a019c0ad819704660574308817110ea1e6c3e785c90c4201fc50b81890e7a0eec9e28ae703661afc03e8317015e2bd203fc06702b6189c00680b5032e08cc1dd861102e221cc7db8fcf0e5e4e1c33c86e90fa627740958129187a00bc063815d10ea1e6c3e788711032172431081b304aa4f1c9ce873d0e624f1499d80c900fe1bac1c4869f132a0f7a12ac5c90c2205c443a87cf02ba06cc4398fb71f9e4e1c33c87d313ba04ac61e802f0f3621c440c82550312032403f897d09de1bac39e8731278a134434f838884ab28d439e89f0846718440b888750f9e21cc7db87d30b9218845848a59267630f44ee93871f9e2e4406381290dd21cbc9e38b6d010e155c08b80ef03fe05541694197a36e019c0ad8627001a02d415b81930b921884308817110e221cc7d887d30466) (q (ReplayFast.packedGroup 6 0x1d8c44b8899113e203c40c8fb710aa0bfc95a862d0e320f743b64045849a003c113807f002e00c41e2834708261884132887110e63ec402280bd085609aca1b81f9272a0b0c45c89f302ce03e205ed0fb14e501161e283470826075c64781ef02a20a5c02280bd23ca088c07342658c4216546228265255509ae43888731f623edca1b831684cb155c8e0424d801e01fc00b80310c22099421591b7049a05a463842658c422a4ca7484110631094661081691f6221c495594b90be218ac157424d920e29ec2e38611028d07de20981f6845b5414598422780fe005c00782d30c4246dc53e841129d22b0a10dcaa906ca53720c5c28d23c901fe07080170316183c10d811f0c4601fc01a8447273a3edc9c382f28437062c00b803100fe00d411390050435089e5049313159d086e18f8a1e80ff01fc0c5821b092e4c847ec860100620f4ca0f862716b64774557814303ae104c2198c5917f221b47ff83370ee200049e6825304522f9415280a704234db42ad851a83c708d41dc81e18d8e083a0c5c00d031601fc00b930d006a066c215862318b21844481939d072e239452c8a17270e0ab420688a711623ec41be87d9031b016c0fc418b80fe00c4006803514522cdc986936515b105ee26b8a0882f300d450988bf147d051e208862326aa0b44318901700b5047e2a6817a81bf003c54a40cfaa0a2b3a05ac2ab056d023e0cd800e80ff063407040178062084400b807f011e4c3424b8611297221c47d88c2110e60f4c20980b521f60d1c5249005175902d60a584970c2252e44388fb1184221d43cd88731f6e171c57d92b323ca1cbc111907b15c21ba436380ce811f00c4108801700fe188c1e984130c22066c986808f15da262451d84110aae18cc43888731f621f4c87d8347170610a42b6805b03f5023e04788bf015e293a047c0af141d01fe51083d30826184403f8b2f092e171ca5c887310ea1e6c9868ad1023e43ec1988347164a02d459e407fa6ca4c34568405b80b601fc0f04017806208440a38627011e005c2e3849716a9005e31186110c6221c47d88873002e106424b80df07924acc7eb872f1a262bf206fc497184200d457d944d051e2ea200bc623002e037a047c147011e171c07084970672189c3c290e324fa1cbc8658eff0dea2e142128bfe811f188c308863110e63edc0a1841b011e0f2496e872f280e41ec3798bb2811f188c308863110e63edca8288711f62023c24b8c2117520c3c5d6408f8c46037c0478a3a828f2cfc0a385c7168a31640bc8b3c828f07b45688147165e10640bc8b3d068e31641e48b4521f652ca0bcc3b508424afc3798b42828f1844a5e80cd07c5033e1a381710e721d743978369032e08b4097408f8cbe14f41da887d1062023a00bc4250c46005c1628659019d037e30887992a0a2e12047c08f1751033e3ea8aec811f1f545c140318062023c0678226816b1cf405a40cf819e10c48bf80e107a6051c09380df02f2062c181824d0c4210c445180ef03c6293c2e382a92919078e2ab8633022e21dc03e87bb05b2045406b8b68828f051c2188fff22fe038445180ef066e094451d9005170d051e8bf80e1236e078a067ca4b019e2bf45d9854d028e125c31085c7090611420a3c1471709033e313900701be033a126c621141e2b8457d85570b8e1cf430886c707720932128c6130c420d342e38fe51162215431b862d0aa229320f1c621141e078c57641479496155c57e8613028d093631692e10ec508f620a8264844f00c4108c00f13f6155c0068ab715720b2430786210c5a21cc7db91b704a1078e2e3855712b1051e9c6887a81db0a6c0594091914610fc16080c11f3e4eb2018c031087e07648038147083203b41e98fcb1ffe526c451910301be03840aa862103c61224108943b04f61cbc39b93cd04a64eb439c85c70122089c36392930eb9089ea61854b1469024650880911415078e21f80e1114603bc7ff8fcb27ca0f4c06f949b083207642448211287609ec39793cd0e6e1dec12993ad0e72078c30993472971078e2e3822b0c42155c0f186c704d600eca3e86110dd24b0a0f1c61115c618b4213887110e621d44078fb70f361dac1bb94e082eb1ba483d40ed828e00c48038627029605d420c9445087e0f843c293cb01da228c129813506961cd41e6417588320f241264147806210fc0a383d31f963ffc45193e5066e12241088227014208f415290bf039d051e0189007067203842e386270f0a051c77b85e926d9051e3c28ef71dd617a42ad40cf887e106c7e581e281231b1c0a04031887e05d42098031006a440c4c3949b02aa003c048804f238227dc3638141019e27f20a0c73d07720d8c4508762819f0f141d68453064e05c4106857f13b209646484091914603fc88180cf08a6054c04840cf801e46dc21f949b220600d45ed855727ca228c21f82e728de0b6427584590a6a0504a4840b587724b4a018c1751146440c07780ff236e0cd405a800f13e627e44fe9505028e07441568427114e22b4457880f103e1e6c405945d05fa0d0c1a08375059621ac1bf8031019e08ec36187330ebd02d68db800f01690d362ab92da866b104c1e28fab01220cdc194c22702a6479205ac627028e00342ab80b50c425374a748aaa864b08a4a25432189ae29da118c4d715dd05d60478175006a) (ReplayFast.packedGroup 6 0x1f4c7db8c3d13ba3f3c06880c902521cbc0a986210c2218cc43b879d10e21c24398814682a722dc602842712b5051e23684d1102e1f1c15d41378c2204da010c00d00422824215803501c2184412885c714224d5407781388043003401a80e100420f4c3088415297221cc87d825d068e0cc451180bd14390086006803501c210ac010413982960f4c20a843323ca014409c822b17ce008c0ee82f482730d1c0be83a7074604be1a383670d2a088c097923b04d2065a09bc5c727b1045ea048b988043184c0104075879201d2078c5c50525037e39b815281a70ff40af40cf8a9a4cdc17c40af9a563bba02dc6210c462d4a028c173027101360bf84e280331bcc5cc400d80a2016c00c8031009a184403f8017297221cc43e87d310620e0ca2c801900fe00c40268611297221cc7db800d029602bc0bd8c04815f006403f8031009a1844a5c88731f6e033c02d840d03a200341e98413003201fc018804d0c2252e44398fb7002e0ab487d82e30459016e00c8031009a1844567804d003200c4069807e809b006403f85c7009901460f6800c809b184400681ed003201fc310863110fa20c44398fb70fa6005c21582d110e20134006819b00b60e0c02891951621016e215800d033601448228af080a3104402d404d803201fc2e38611003201fc310863110e63edc00b842b27b20034209930d03360134959872f295a28344668146809b10ac168816927b2013446a8146809b10ac16893d902d22842010c5c7009900660c280510406006406f80e10c4200340108569261a02bc50440df8032038406f8613297240ec43940df8032038430980510406034e50f94b910e61f4c17c8b3680432b3c9868b328033003400c80210ad1027645388b11f621f640fc805b9f62074c0fd815b00b501460068051261a15a2028c00d0032188c02886370c2213a2010c6ff004101460c289eb10e61f4c4388fb1001a00641ea862300a2104c12488730fa6014437f88711f620064006802101c230845778a3d05f22e42028caf1042228fa010c5df07aa052c2098021013a01449fb836b290a08a41a581e70875014639b8735057a014204ec2270e6a03c2026c6230c6221cc0e98411116e051a00cd1b7003200340a5818501a6013408b80e102f20f4c2e293a30e5e080c06f81a70c4604dc30894ad11622154319809d26d905e60bc8a60834f069c50441178b8e034a06fc00d009a034c0c28019147e104c1e985d106920274520404da36e00340a580d30b8a006406f804d0c4615a420983d306924e8c397800d0c220a14a568b47116221543198553013a2c5a026c0df001a052c06985c5030a006410181c508260f4c1a493a30e5e174404e804c81bf00340a580d30b8a061400c807d041a037c20983d3085e07041a493a30dca0ff40f785c701c2158c04e80e90c961c3c01193610c021ffc07785d10c22188c5cf854d022d037e00685c70ba2038406f8b96841b034c0c2801904060034599841307a617441a4809d1669070600681c10031037e09b809d813a03a438740d3a36e034c0c280190406083406f800d0296104c1e986e5068e1844311863110e63edc0cd95050c22283451e88cd0852051a06fc6110c4618c443987d301bd08365048a1f034f22fc514417b8e5e069a069d1b7030a0064101820d02f6188c006814b08260f4c37283470c2218c443888731f623edc069933b295a1cbc9d185df01c2308411840d38c461844318887310e23ec4006814b08260f4c372834701a610a461082d101c2055461d40d38fa62bbc0698c3c82f7080c006814b030a08341e9821b043e188407085df27461cbc5a3817a843f4cec0bd421b84062b3c24c87d302a230f2106c611041a188c10d828526762c4210dc6230c6221cc3e98af104230be45cc420d9666071656a88bf16a107061e98413068e01d437241a79f9e52b45674185888215a20a8c52719822cda00cc00d00320f4c2b44075868e093c07c80e2803300347e6815104060034313807502864c845578019038a06642d885e300021b5c108407582a21714101800d0296177c2f481c501c21b5c03a86210c2218c443888731f623edc1178c2116be3f945714151801a0d1c12784350b8a06140d38413041a03e462c80e301c207149bd91e50d2a18848d285e90e6a4c140f385210c2218c44398fb702a22b0481c8dd4834f189c3c293b081f3077410f4075a1b22b0403a8199225a002c91440df889a2982069c0d704f1003e0008d9f0b3e3882006c00d008a189c0078fe30382505a007c0450c4e41bc00682210089003607c800f0c22003431094b910e621f47db883101be034c10d87d5061e2aaa069c00f0c2203e400694b910e63edc4388fb101be308415283c501a6106c0eb8621008a069c64740d3801e184407c800d297221cc7db86ff0c4e0a3c37980d3001e184407c800d297221cc7db80df10e2171c7d88c21054a0d1c20983c504c90a9655f92e7154d037e54992e715110036007800d01be2b24556862312290a5e21e81e706124f32010c7130e860082117d5051645054e0a9822f28390a3e5558fe5150109ee2598f5684d70ff41f98adc84cb099487d89f284cb43ec190424d9b1206a4644422787fa0c941fc41ef8e6e1cd40f3415195ca3f945b040f98406011205ec6110d8e171c310873d0772))))) (q (q (q (ReplayFast.packedGroup 6 0x3f4114816881b3080c0af8103012203e4881815501b20f141e8816901fa1b1c0a0821e81b3228c88184130206024407c81d9024e4eb439c80d902d24d046478183009e173c09a826b0e5e226c1e1832901f903661138103012203e409393ad04b2104c218845b02be18641dd817102660ab437a80d903c905c616181e0824f104c218845b114603bc0af81d90e0a049c0b493e50776109c0b8813303c30cc407e823503c105c64088fe4824f104c22f8771191e05c4a4d80c081233f2c0b4843108260f4c596800305ee109c9f280910586049c0f180fc81230bdc20881d903a204cc04882ad070a3f92125c15302ea53fa124c4110a061112118c0d90265089e881806f1145088602e87f30455087e018804e84370e6ca1e41158436088410f822719a5036e37a8df116f237ca06cc0d9028e036c08140d981b2035408a422f841e0fea115c6a32289045e06b811701aa2c42107c47700963ef2100d005161d04ee1e88366823f206c90640df8c3640fa06bc0d701b2046a018c0350062137c06f810302663f94457880b028e082c075c20302bd00c606f9341200e00c4837803501f205a4099815f076608040a340df806a083c09d811f114603fc9a0903127ca10fc0b4815f1f5a03ac07e82350d8e3a543bd835d01be0bc2107c13b023e228c07f9341087e401c018803501f205a408180eb070208ac281411f82764d0481893e5087e401c01a80f902d2057c081820f006205d408f420f85860cc407e83bb046a1b1c1ac820e828740f49fb411f8c32102c3b688eb116604a4418904507020ef40a1811f078e238a116d0391c8a1e020e5c1290832072c904872f054108a636381418b9e0502113c221096233aa110c21b043e131c2578cd4843f132c264827a8437095474084cd096e3d320d7ce431c1206bc64240f3883203ca108cda5190606746c2420d872620a20fdc36f068e0f620d0c267034206740d58da0834331fc0d08c6883df102ca1041e98c02190a0f3c1d70ac6187430585db087e466c0edc52f1f7d07164489454832f4c6c029413f875a507409f418d8f06418a0c2c40b28d2110c0cb882880b7106c941805b1146095c8814173a72a4ea4312818c829b05348ed411b823605cc3c180cb03b605ce578818514ee0f040b9844a830b06145678fcb15de0ed4210840b02e611120c2c11b030a1e0c578842506662bd20c2c18514ee4a6408d4185830a2bc40e281db95e61b1408d878315ea1bfc3798f8f25361b5a0e2c18515e2046c3c180ca830b0f04a34817390523edca648af4821b186c0864003806a000a03ac1db0ee60c1415c4003838a079c00180fd03de05cc0c2845703d20f0c03a80f883d303f41dc8168830b07bc21792f48007061420980fd03d2000c196813303de05cc1b6872f0d8e103c3b488ad0e6e1e6c14b87970ebd06160f48129236e06120f4c32d03d101d603a91e483df0cb401a81330dea07ba0f2c40d03ca0b3a0f7c459006a03f421786c71ca61f743428e5883d31bd40994173806a05cc01a832d0266085c37a9387115e202c1668146838b0cbc0e281e7806a057a0e2c7832535070637a8af4834f1bcc37a8b36832f17bc96341879c0e320c0d48d8482eb1bcc0a3400d830e065c006803502e746dc081400d8062069c0e0800d0e8e038401a8173026e0efc3128175038a02d40af41c58636005c1558132801b459c0e080310812069c21c83af001a316401a924f01c204dc0aa8625132507067e581a780620ed401a8168832f00d407c4187806a0f040a94185806a23ac08140f58de603d20bfc52b0c150516260883310c605120bece3f0b3238920bdcdcf18ea524412f877b0d1636fa006c00d06a9014e006805282f300345354175801a4e5a0b9c00d11e105a60068a5c82bf00345294153801a29920a3c00d14dd051600685d8828700345d84139801a2f2209bc00d145904ce0068a46825f00345d2411f801a2daa08dc00d15f104660068b1a822b003458f4103801a286a07ec00d147103e60068a0681eb00345de40f1889e20a2069c5e50b1d033e07e8186817b093470740bb991206746c4408f8176399a031c0110a22018a045c68b26dd021603684a280ff14e42d5405b8c3a4c0a028cd9d0af20002022c24b01e2011404284bf1e6d0116265948e806b003404540198dea0062018c00d01162992010c8290701005e20c83c901f201d41a391e5049e04ca006c00d004215a2006c031001a125c9ae82bf002d00c6047807f006a184c00b8031004252e44398fb7291a2d444818a60806b005c0188021001a00d424b805b00a210740228611297221c443988771f6221443dd879d25f6031c05e8a2516a2155c08a81190de607a407a92c5020502f624b85c7083a125c00b8021085618a4610935503f229540778155028610e41e4811b025e493a028cad5142605145884045811e18445618a8f13fe047c5594035806a0032010c00d004200d4196841522ce1c544b68c0d01a61462010c08f006201149868017001a00840678611006a038409b94b910e63edc1e984150296014456980bd159a0cc411193f708ea1cbc0ba82ec80a3052c1e9841508660d1c959813900a21a5439787352872503483d8253040a2f9c37493f0819f0084006803501c2188430880cf0822074409b85570c660a2c43986eb0dde) (ReplayFast.packedGroup 6 0x6e4881417d82fa368a0d3c8911cd6098200bc4d3002d065e26180168307131400b417b8982005a0bcc5d7002d05d62aa801682e712fc00b4171897a005a0b4c4c9002d05962e6801682bf172c00b415b8972005a0a9c4b7002d054625a8016829b12cc00b41478962005a0a0c4af002d04fe2568016827712ac00b41398952005a09bc4a7002d04d626680168267132c00b4121898e005a087c6c5002d017602e822a812b017411587f7110a0bec35186db0e15022e30c810e80b3016464284b7098638a48918e1a80b3321412d801709ee138427686cb1c8606bc7148e1b00b230240168e5b012a1e8c3f990770d4a000439388831bbe022c1748dc8822b1a2412141138976005a028c0511231041e15a8415085e100a044c089002d041637f8107034e348203fc6af00fe128a081c3c114c103e60e781ad00a503de090812501e3071c08240eb8b9e0f040d94045808a142400b40db8a92005a06cc2950dad0346036852b01be128a066c01704da387a05ac5010a2d02360468016813b141c08a801680eb00d4001d1b70005015e2d485f50b4d005e00b805700ea46dc1008a5e80eb015c00b8bd080af05e4240805703ee1e0c0bc405782f21e0c04e8075001a4a5402b80e080eb02d48db80750822289c6198b56816b05e43c180d1016a1f6c45991b700ea52345ab40b5819a02d43ed88b30fa23ec48db8075204603849d3948d177103462408178819b4a540bc40b580a6003698c800c8103158c8b44017819a108c00b8081081611244148fb700ea4e1c3748fcf0e5e1f4c4ee8129187a031c7f280b5066605e42208053173e0f0422793c701c20cec081825d027e0f6205ac0cd0846020403a840b089220a43e983331f6e209c40c880f016a10fc7e5933f0be63efc04e80e114ce055407783b50e7a30f47e793870e6251741c3838d0192034433c829e816b0334211808100ea102c224882901b202d4070844f02f10366066842301f102d6040840b00ea033431290d511be02d2040c17900b605e498d80cd0846014c07c83c10896209c7d880cd084652a407081350782112c4138fb1084605e407b811303ea020404e40cd802e03340998b40819b005c5268179019a2ad498d80751f962eac7468bb8819b005c80c88291f6e53245dc40b98bce014a019c449104e07440ad861910521f4c7d88172802f05e400b80330172186403a931b061a036402981571a7e027205cc033084a52f400b4033802e080c0198075019a2d5a019c179006622cc418844b0782065a019d2e716ad005e101801701d62cd200bc203002e01d4019842501720cfc0bc931b081611244138fb11032014c8b394a90e7203841e08d3f292a0272019c1792636036a00bc1370406005c8028b56802f05e4101803301c23e944138fb11842005a019c1791a7e02740788032826f080c5138425026b102c2248135105103ae075944e826b3edca648a66817f0f1c05f413387322ee2093c47f00a504660938f9102323e62093c1270e961d547c441279f261d347c041198ea23e1a083c1510b4228a2082c1a100a5040e2058fb301f30ccc5ab407580ea2c3c08c80f909022b5a07cc075161e046498c8075161e04640f980f91632040c04e878300ad040e03a8b0f023203f63c181f681f301d458780f90232410c3828a1515ae2c5c189846b15fd03e603a8b0f029a046203ac07514fe0f0407e844a80eb01d456b8fcb01f2027207ec8291f6e532458b40f9820e2c5a075c8291f6e53245cf4017813a03ac81782c3002e038403a80058c32189421281d30816519c199844903de482441388290dd63ec40ad87d303f230f40b38161016e00bc0028311093a13c486a82b30a1a0fb43d58725068901d62128333162d005e8db80f901d62b5c20583c9068e106487d8829208a11245a0841f279201d400b40f9966a03ac513931b26ca2b5a075c0d901b72a4480c88291f6e53245ab40d981c2478c029409d813a2f0409c80d9092a2c1a06cc41114ae30ac5e3409d94ae2f1c9c18b8f02720ccc802842517562c1c1238b48806353ac245400da61a00d4001c00d013a000c018929b02be10cc3be873902d203f411b83b9046a3a8c1ac8214813b0034209800305ee0362018c00d000607da006c153020600c409b8425001a092a001c785013a000c06d8fab02d1027606d8169020610440188137020610ac04e812902ea23aa04ec347078a104c87d87df0c32301434a872f0e6a3f3c1298ca1009e1894625809c81b7040c06d87db116603aa06dc103006204dc06d89dd025230f40638413082210a40e880eb115a22bc4598801101603e40828133055a0b2c4118217067e04ea082c3d10662041207cc43305ee0dcc07e836107721b1c11a827104e6085c03e80f906da3a7c39b877a81f310cc22c817a81d752340a340db81d603f4363800301f2036c09940f982be0dcc0b240eba68a057a06cc15f00064a7a018c03101b20034a0240d98062036407c83d901fa05a400681530206049c4139007009e1cf445180ef076203aa093c153043205a207cc03102a603640b48103001a00cc41487d30842253ca7f8c3d13ba1cbc37480c702524f1c11840d98062086c881409188260eda018c103012203e406c81290062080c027815f024e04cc7f288af1016082c0a34127a2060554218949b08a6)) (q (ReplayFast.packedGroup 6 0x1b34337825b00920f5c064823700a618fc16a8df3273a022463a40c98d9a156a024c299050e0a7434486850d9a01243c281bf0a620322024c049053203746f6404980920a6431f8dfa80931a2c14c8dbf050e0a7434486cd0cde096c0248237806e3a4c6578ecb005a04fc76b82319aba019c2988ef0845732b409f8ed4845331f409f8e20839731e40a68e10824f05cc64140ff805e2e6206ec6cd02ea151c34586890d0e000c06e80db02ea151c5308003024e11fc85b80530b8a0f041148a290406089c4519103149e03fc0aa842309ca285c30c8d170362072c01741278006031c093840b078208a45148203149e41fc41487d3236e30f450b42298006478c10fc47701c1086e0de863f03c5086663c81711901085e0b98e16842b306c6098197030904ae0958f5119ca04fc7984213886a224498290ce8417082c109815102b633b2109ccd7026a3d62105ccf51efa054c7b042079912387c100c13f1c5d07e667f8f67027e3d0a0fbc1f519da332c0bd8cf483eb07d479c81351e7d07d60c181971ef907c60f88cd719da04e466541f183e23ce40a98f2483e3065c09f8f5883df370ca5a8039198904ae0958f27029a3332095c173025507b60ad8c7c8383046c37b81c0828b05143be4111822231f20f4cf6f1e9e52c46db41e198fe054463d41d783ae3cf47b8817319e5075e0eb8f3502d2333a0ebc113032e33a20c2cc81030a31fa0e8ce1f1c7a04dc71741cf9c3e394c0b88e3c809301247658ee502e632ba0e1cb7122c619920dec1bd0386385c09b8e24838705c40a38e10836702240d941bf9da63b8c09f8cba837b3884709813b1c6506e6674813f1ea901fe039807e815f02bc0a988f4836f32bc09f8eca835f07440e7813b02f63b5a0d3c6911729062667c817b199d06160bd8c7882db33cc67c815119b904be63d813918f104b67998f53027e339a088ce330306384a07ac0f5022104ae66c813719c9044663c8c81027631ea07ac0f51c2e04fc71240f582b6060c70840c986463bfc80480f4809301240b481131951012665681971d9100de6df8207006e1b5c12d829d050e0444095804902a6065c77080c91d1e3b1c34386a724ba4d5c6948edd24ae197437d8edb11ea19f410e86db23121fa439d84ce8093044464c8cab197201243a68ca9196e1a2492e935724ae314465a865d025a1bec659412d8d520194103867d043a1b6c3f487f313721cec122412b8222057c6df950d025632646558cb300ca1aa409c8ca924ba3144417821c82571ab40a9819721c23b1a088c111195a054c76a4111828205a465540c99dbe1d3477040378dae36fc12d829d050e00dc64c91231952044c01c8683195a14cc62b80670a6232d2033c96700b900de01b819722461abc92b8ecf0e9a3b440bc86af0d9e195c92b805307ae0f3c3a484770f0900de0cb91231da500be017812f02da20a401b8b3700ce2e4408080e10e7a173c064410183ce113c08d40c980ce2e44210812f148605b44148fb7005e0f04415879b0f9e1f4c413885b1032203c3b087330e6246dc08d89dd187a4e1c227812d02560324070893502ba06241f480eb03e2015c0858d4506021b6c11d4067825e290c0b68037166e00bc1e0882b0f9e4d0407085cf00ce04043638b63078e380a080c12f148605b441487d310561e6c01783c1006e2cdc9a080e10b9e10fc3e7882d0f3a1d943b1872f0e721e048db870502361c844ee8c3d022205d40948101090a034a080c43f036605540db40678bca440c0449378806f04bc0b688271f6200bca548ba3078220a430d844f0bb6046c0eb80671722055c0808184805f04bc029931b006e046c01783b517223f2c62c8b3701c204c62128032805f014c0178b37084a290c097931b023600dc0b688290fa6253c61e80330e5e4dfc0de402f80a604bc98d811b02da20a43e98827103226540ec843f1f96401c8818b9101c20554210873d00020e1c7cf93cb06860d04a7f894f13ba30f43978733025200bc30d85e7290a04c410987c10d321bac267416d825e112c1e083b500a62e4498d8fcb006e317c59b41678dee058606d810f0e45053e28281e2823b018403a87830386023e94b807480c306bc0868167011e01d40dc81c3037e0ebc0cd807d021e30746c18e3f1b4604740af8b2b00c22d4a08ec61b27fe4662030c11d285e20b4401827504e601840b6811d0f961f0c96c4145829e1dfa082c0e90209023e0868145011e058402080750372070c0df861b03a6191407092650c2e01420b0c04100da02b2047c145021a07b403a81c302ce078c0b0806d228e30a40f4808f0a81059e08686d682c3051408681b90386078c1d5800101c207840fb853302c2166c0bd8d9a82c301b40568025075600044488da11aa237640d38d1d02c2059c05b8209047200520f1c1e31c4a38fc09c8e16828b043436b8075038606fc0f781f5037e01d408681c303de1b5c0fc8e3f1c2e044c0a28e3283f306fc03a810d038607bc36b814503ef07dc0b8817b1c6107de70a81211c2505160cd81bf038616540a28075037218f49ff414597fa304c60e8145183507d67248e1f02f6394a0f7c0410061079600e93ca83c7078c0a8817b1c21078e711813b1c29078671f859b1b450436086807483a7186c8d541d19d9a3b6409c8eec839f3b2c0a88ec6835f) (ReplayFast.packedGroup 6 0x7648ed80c1028901260198a3f00064c644fc861b0826287c0ac80368073118c00886d6806f47e43c1830b006e44fc6d540338006102c01c8a1f23c610944fc931b0066046a01cc0590816000c02d811b13f2012445191030006016c08d861b0782173c45688b30f3620c401c838120fe50bc3978a3d147628bc06783c706e101662058fcb147a10841da87bd0006016c08d8049a73a4e1a021cfb725ee290a01cc0030eca0c1c087401580d2005201bc783294900d630d85e50afa15ac2bd9460805b03f4001401d9122070a00ac61b015630042ed864c8023016400a801125de00dc34486850d9a007407681f8803b410429a8075092a02cc14d833101d201e49ce40158d9a004402c868b0d121a14343825b002a3d0c7cb8e8b0072494c3f487f3003a35cc29981f905363bfa00eceff04b60a6c14181f91d7a14c402e8f94802b005400880590d161a2434386cd0ca6096c016801d006a01946df80491dc606fc3f4805f05121fcc83b8e9904fa010c7824065806a004402c801500ea194c36686870d121a2c016801d0d161a246df8d61037e024c137825d1a5d00d602c8689005a3b4a00ec25b0a6614c400e828911223b4c2958dbf1862012465d80390fde065c3d38ef70fe253b46d780351385007612d90091da63a640328f010d46017400e824122c60de46ba40658fea2194024cdbf29aa3c0a016c0150022016434586890d0e1b3412d829b050600b46678f471d4e39fc01592530fd21fcc83b80991e92010c79485330a62458c00e8f448087194c32b9113221e08e2016c6870d161a240168257049e012464b8cdd0072494c03280428093080403a40438fd21fcc83b827d222608e468383730b2a4f2a016c6870d161a24299853100ce00b40cb8e5f0a661a1c34586530092010c6f240499ade356c3f88048808701740218dcc80cf31841268ca68093010c00e8de480871fd443292531cc50076351805d2456350200ac6cd0022016401b868b0d1219bc12d8e7d1e1200e4762829b0506330c751813f1e1a14cc2988d6300ce3c72008c0dd00b21a147bc80750d120164343868b01ba370c01b86cd0cde096c0088c351e263c1c0db8ebf00720a6c1418237197a3a748768db10092362c02187e90fe6005478a85ad2796032400e4043986a08748398d310586010c0748aaf2182039c30e88870a224ca2008c68900b21a1c34580dd1b8619bc12d8eeb05360a0c0f78011043a494c8398d3705860d7c07440118d16037434481ef00b21b3412d87e90fde1fcc3d38ce903ae06e475890ed013236e47bd89c3034641540298011000e01cc98d80e50751016634580dd00ea016431f86cd0d121a1c12d807b091a01fc04a812b0fd21fcc04b812d050608aa04ac6870d12037403a80590c7e1a2c6e1825b053602d43f487f3012902d612f8ec8812b0a2414d807b091a01d402c863f006e037434486cd04b6098203fc07b091a1b3434480dd006e01d402c863f036d01ee06e803700ea016431f8e010d1201d402c863f0d1603746e1863b0d9a00dc343825b1c2638e460b8e21007243b403f92531b3e353c3f787a7012a014c0d1807b18f902560cd85e126361fac4438c7d2716009c68d407b80da45441b6405980ea1a1c34286cd006e0374344825b04ca016414d828900f602d40e28de91b9e04e46f590250a6202546fa41c58eb23bf205ac6cd0d0e1a24345803700ea099402c807b05120a6c337825b1b7e3bcc7658e930072494c3f487f320ee02d476b8533046102d6329865700ca444c11c827d06e616543a48ef480f70a6c760815f043d016636680370d12091c03a82650c7a1e0c36680370d121a143298059183e07c42988213039a014c03d8c6d011202d465081c4842716d4a5340598d9a1a1c34286890d1600dc03a8265042618f412a85330a6214ac125825b00b2091412c809504a1092e14188910496303489a878084b3352c0cb8c5484a30964639424584b637bc6a88283012a3762109c63d0f06091412a85330a6214ac6f782830672459c13b8c1b226a084c394424584ce065c3ac825b048a37dc29985310506094468080951949099e31e817902be1d6402980e1048a31042da81cc84cb42dc03a425d8a3a0b1c07f42379e0e3c3c0cb8cbc845308a470941b79d7e3c1c785829b04b904b60db8c9c812f08dc03288572226025c1b9812d279616c4635813f1b65098675f8ec91d223b5409c806510ae444c77280971b5a0dcc77485b1279508ae1158ec8837306e479a425f8072494c773412b9b8607bc929812a84bb04fc65e424b87de4a9a100c24b0402105a127c24f1a0909660cb8dd284af3ab409f8ca684ab04bc63f8417027e388a097c12f032e054c70842519abe35b46b2829b032e3172123ce0318ee065c6fe405980b2390a122c2470489093e7a3813f1ed109366818d05199e325c02e8039133506ee0dd8471245d092e1258153032e3ca2125ccdd0272333a123c247199a04e466c424782a6065c79342459e763d6c09f8cee847714c47c2423980ca0d3a11bc2371e5633140a98f1e846f08dc0cb813f1e9508de668813919bd06de752813f1d5100de14c80dd006e37b2064c5370add01260ce801a806f1b342ad86cd0d121a2c14e8299009214cc01b863f037d00de01b81b71dad012634582991b7e0a1c14e86890d0a))) (q (q (ReplayFast.packedGroup 6 0x3dd43f991cc81a3009c2d7857d0421020e04d8027026604d47b78c1f0a5615cc1484027826604d435f80b91ede0344448823f1d6a14cc2988d6b207a3e0c8db8e83239a1fd43fd886500561e9c0418027058603a469d40d1826a04cc05c8f6f183e02d607294e481371afc0fa81331e5e02fc7a14085810a336c0a88cf6810b054c09a8f6280b301640e6408181ca425a02fc6ab0021016602c815300bd016665581511961013e02780591f02060c79e406380c63d94794818319b9018e031813b02b6333a031ccf9027e3d02002c9cb00220014022c0bf00f200960878e32800b03740738004801304940d3400580c60114029800904ca001412d85330a621bfc16180e3004a02d40df8215007a0e7a012c0e50c0e158ca7380e102ca06246ec8e431c7e060c02e81850fea0e7c4328025007e020c6e240638012078a022c009008a065c004804500c6128424f808480c7018c00480450a6214cc00286ff139604742518ca106560b841ea847a80c70024022800501a2026c0404045808a018c081806d0103272c251400987424a24078868f2222099400286ff13964a1c37d918b01024444003800907424a2407881b7294e09a407b81ab021103de078820321f203da0e6ceed195e056c76b414199e23dfc0ad8f5c8103020465081d907fe0fd444990ea810b00440e28085028106de94483a101f106ae82593ac82f711c4838414182f605040c2417b817e05ec0c24197817e039c0f1411d981a04742a280b5816a02fc8b4411d823a00440028197010a22441514197816a303410980bf27fd04761118005823a02fc00286d7029f06140878140800b053c0cb811d017e40f400286ff0832461c9474005a51203e436b91d105ae0b940d5800517c106ae8888007251203c407c81ab010203da0d5c391225d053e08e80bf0406053c94480f923a604740a791870d1e40f437f84190b25053e36b80bf08aa053a0d3c5330b6a22520cbc053023a1b5c05f810f190238fc0d581412512360a08ec0b5032e047430381a71396084a0d3c3a10dae02fc0f1411d832e162405f80b1023a510c05a9360832f02c408e83a10dae02fc0e4930f00da078a0bdc135030606220a0ce3f032e385a09cc12f1c7e165c712412f83c204d40ad8e228227393472181351909039e4e5801080eb0394326406380c601d2053c6ab036e26fc033918d022a013202dc6ad0001013607c82990dad00c6068805b014e02840188587036a0132071cd4b1aa205ec6a940d18206016c08980a70136039c2b181bf036a038c82b81dd0d720342089c0e70ac606fc0da92b880b7044c02d412b8d5e004202dc0e701ca040c2b1864b26c206fc02d80ac8227039c081864b2409018e089812100c5044e095814102263c8a095cf2d02723d32031c07502a205ec78f404d825604bc2b180e7009a1f940718063034d028e008802d014505c6008802d0a750206072808081ef0a9c0cc80f7038501d603a8f2b1e42051c79b407580ea3d2c09d8f6c80eb04dc0b88f56802b005403a41c5843601d201ac03500e9070e0e98074837f471403a41b9861601d205cc0b900e903460688074836f42ec03a41b1841e01d2018c03100e9069e117807481bf037c03a418d831a01d2069c0d300e906961ab80748347105c03a418987ee01d20bbc44f00e905d645580748197032c03a415da3f201d20abc9c700e904be23b8074825b183403a412b9f7a01d208dd4c100e9040e8cc807482031c0c03a40fda08601d2076c5e700e9039e2f0807481cb186c03a40dd8f0601d206dc55900e9033e32480748193191403a40c18c8601d205fc63f00e902d631e8074813318e403a409788fe01d204ac1691ef9024e2f2807480ff342c03f82db18dd01fe0d581a51af101ee2ed807480f305d406d800280231b5c00886ce80e7104c1b74067825e31fc711813f1c29019644380072345017e09a8ed880b706d40d34059826a065c7a0404f831233ca01bc3cf023900b636b80111c9d001660e81351835000e02c8a29000a2984001931900a6104c0168a5902ae186c01b400580be0dcc8db8a1700b228a41558a43017e28d41df805b000a013a02fd1b7142e01645148a59076a1374027805ba36e285c204805914524d34414844f00050166001805914c210c48ed802d082629648218783254a0c7418a929b149e28d436382351d76032c01c40598006016452c8fcb00a6016c0328a1680b3017c02c805280bf000c03383811052113c02f80e080cf46dc50b405f80ce29641d9805e80cf478c5148065868e076422081030872345c5218fe3075a02fc52791850846092202fc5cf1a2e290c30c841102ba108439e827f036253fc2c089e70e5e04a437480c70d8e4f1c51a4059800646dc50b8619087e076499f8fbf1f96016402f85e70296440c113847f01c229645218a610832108439e83b529fe253c2c080010dd21cbc06393cb278e163c4528a35045a4d2c90286d92472524202fd3190005016600180592632298202cd1b7142e3f2c52c8421076a05da021cdb50b363daa010c033009e012451f802113f2000c98d811b0816000c62c8a3d089e11ca010c049147e00cc02783c10816008450f9469008620a2010c00303ce4d04080811b004228f2024c033009e11f40014033806628fc2098595000610cc3c190430092) (ReplayFast.packedGroup 6 0x14c0158e530256081a015c00702ea006c2e286bf0056018c5f5849a8057060c0d140298afa014c00dc0bb1b55001e0ba8dab0086013c0038cf31f02006c7c0815b1ebe311c0738118803733cc0ad8f5f188e14cc35c80b51ade40f444884a30a623a1475b8f8500561a7c17d8028800f001c0218dab003605b409a81531ec9006e025804f016a039c81e889101a2048c0288135192e341400d8c6680a33e44744801b1b25012e5f581351899001e021804f00fe012c0bc804f19e63e040ad8f5f10b2001c38b823a8087010c02a817101c201440168f8880ab010c6d5859902e20382021c12b02e2038401680428053082402a91b701c24e2c69e810b016e03ec01487b502c6473a028c59f0b2e36ea007c0411609000604780ed0002026c070803503760104a6c80791c7a470c007400181ca026c2b580bf01c23094028860b0376010404693690a5a0794000409b83c606f405f80cc80df104c8ec91db00de5042042c459019101ce0bc81b2804f16bc0c9401f84b6066c1ec801f010e009c0398c7508721dec34580ff0dfe066c86e8d0e80e703fc37f825b0336007c043807321ba1b1c6968ef901aa0b1c0e085d31b7d01ce3638cb080e34a3c177402784b6066c1ec945f058610e436b877b0d161a246df80271bd1007e043825b033601c41ec833b067a10d415a8085016201cc8c684fd0c121dec00f904d0d16181c30191cb01e5021615a8be1003d01ce12d833d0676096c0cd82b507b2007c3638c1c80e3096c22c807100e6002406740738336096c97680db016101c6043825b0dae036c22c80cf21ce3222034c41503f9019e198812c80cb06d401b405180a23222030c0db0139008606d80370042071a028ce5302b638ba010c0e502920324002802100a2019c09792b9234605f4070405181b614ac298812b029e044c2b98717183900de0868037006203b4030800500da451c44389850062057c0704037806e00b40768050806f03b401b80518b820144070403780c203b40e2851f091603b495c8693279600dc36c404380863d7a030c0ed011d0176016805f0ef1016602e812b00c900fe06d810080170394076811b001500ee0978c811c7e054c712400b81da026c00583d500c21b5c0a780e501da052c04b809b00160f5403083c9038e00ec0e1856301c2181c36b848b0ca64f2c1098139010900ee9fc80e501921b5c002803b0b1a528c0df835b26960cf460680e700b100ee2b182a70406115419d80588017039407680c9000a026c0a58fcd039201a400580a100824d8401f851300761b5c039856528fa11d4129833d27e206bc1028455027901a60768fcd0296072403480e5019200140e185630aca159c01180ad0b1e1cdc1298071040a101409e40ad8c0e18148298142813703b407280c9000a052c20983d31f9a0724034809b015a070c24485630ace06640c58faa81370f4c209814b0016028401f803b00e651f48f2813d24062cb203ac07b00e902661318a12810b02140a04035806a026202ec05d045100d601a814d02663892032c11100ca086204cce2103da38ca04ac29b0161023616f8daa810701041bd4047816201b43f58891008d02061408233222d01ce2b1807b01ca4d8432580ac804f0ac48078400804b009c63e40098106020403d80e1004a03b404980b101ea11540878c8100e630740048da300a602340ac8a1c8107024c36b408181261b5c0768093016202e40448077821e3202039c217022101960888133042d00ce05f8c88804b024c01980bf00f21b5c01240359902051c63d4033812640f403d80330afa15ec20980731cda50741ff8144806715f42bd80ed012601ec0708053207a00d41ec81fb236e39b41a380f300660fd4058918518e900ce0468089000600cc45f8a0a80bb072c09b817318f501365ba8b7d23c62ca2013cd7f03523802010c021000e320c0a68e348043009c7134007804e0174003820b017e3e3c0ad8f66800f001c01381f1017e07e2003c689000e0084121829100a50086003802700ba01dc92e903d022a01940f5804d0dae02bc17783d70042035c07f400781da15f43448c1f26d2002c00380b90422061c040807b032a11c41ca81da80ef4974690405d804e01741058ced19ae00b472b81570b2e0382032c11501f1017605f8cfe804f009c095847903ee017460f80090a5615bc04d4009813201dc05c817f0336002202ec02700ba049c671405d804e05cc71a4027804e307c041852b012a037c60f80e7207a14cc298889100ca0644068805c812b009c0958f3e810738640418027183e025406f8c1f00ca03947b9860b02d215ac7be4095a07a020c01385390a6e025444880651ee606440b48f7d0af615f402ece871ae23e2c75c8f8d1b2201747e39372812b14dc29c8083004e01ec07180951ee5038e34491a303aa06c439390a68107009c60f8ccb19ea1a2424580e5000e221c81f807b0a560302013cc1f004e332c0418ced0242338c0718cfd01cf14ac82940e381061d5467640d18a5615ca041c0830b5e15f404dc2110171020e35f88911946307c81e857d192a064463280e50af615ac92c8cfd0c16316c9b985370fd2088467d4027983e04cc04d8027011a020c0688891207a15f4072857b0ad605fc6c6819d026604d42468c1f1d5e370c7bb81e924b24dcc35a8d670fd2)) (q (ReplayFast.packedGroup 5 0xfc0bc800d00be00b49d6400783be001c0318018800f104400340178782112c415879b0f9e20b4427810f011201cc00180170ec6167c07040078782112c41487d300fe01940174001a36e0002002cc7d017e31fa000c001000a004401f80e102f20034016805f011201e431291e3011a03f40034011834a000c002400d821e394c08780451c7d002e070815f00a6043c0768e3f025600440538dee800b002c0294001800200fc00280dd021e01747294005800a10942048449011620a481d80fe800b077c02880e91a4e00140318030800b01e40148d1a800300fc010800102f20012000c02100020016029806300a900060008021033602240878005001a0cac36b80b119010036087808900f210440338bb30006023431280e0800b01e46f78ded017e37ea000c00d00a602240008005004e0cc436b8076804f0004002800d00a6022463a4005801a10540ef80b10b0a0cc4013802b000a08941cf809a800b00340ef858501620cc420a82ef05d6001485a402ba07a01c2000c00d00a610540ef8001207a00ac0588585066201c2015c08900f231f2000c059001a014c0bc807903be02c42c28331004e06f4036802b000a08f40008ee4804f0034058833101b201a2000c1f3004e0002014c053011205e405f8d1d0b0a31fa010c02101020382010c09500f6158c05180290042014a04ac081034a0382040c409026100a620493a90006038200ccb991622006404040038052000a039c0730005007e00f800281130224001408f8f3e000a046cfe70005022e7468002810f41ac0014083a65e000a040d3e9000501fe619800280cf3ee40014065a6ca000a024c0870007019406e80670092000c97388af0f3a032c0b3406780ca03940338009037101960328003236e284c031d48d115e1e74379806280cb002c02983c1000608342254063807e058202dc0e50115009e076802680ab00340184051822e0264001404f8756026a025c3cb010100ee216816e8063039407680c101b60084016801100be04aca01816b1786038439e805a8043043c07280ed012e307471f815f004203842da80310075010e07681930126000201bc0e50ac602a2015c11f0155008e052809f004500a62b1807b033602240bc810f00ea028c6754007a2ce2bf2000c037000e066c00091051bf500060cd8043005600040038029007a0e7c0664029805236aa021c0071b56010c01b819b01620a740144037800e00dc0294043800e019404a8dfa8057001c01b8053000e00046d580cf03a2073c03690e722a200a6707819f1b1100060478007008203b41d2808300ea468c0004007800e03b4014800701da) (q (ReplayFast.packedGroup 4 0x2cc049800f817e01e4012400d82f2022463f4007800e03740014007801a032c003857d00ba000c209800907a20d4404d801d00850036065807b000f02240bc8cf3000b001406d8101000b000c006819b0162001c00280dd031a05ec025400d8006001c0cd80b1053600340cd8074801b00340ae40078336000c03a800701ba057402e800da79646e402740078336001403a817b0162000c1e580472292066c058806b051202ac020809a800b000c21891d923b607640cd80e5082600147d683d1051a4ecc003806f002a158c0618022800f0394048803d007500160018431130e47640cd8009006e2764996809117b5000e01f819b000e000c0448179000a10fc01c800f137a026c8a383ab2759001603c8004800f0004006800705b9003601f8016800b00146444007801a0f0422588290fa627740948019012600341e0844b10523edc4138619290205dc39780e101a6173c003807d033a007c71f84ed0201007e42d86bf0e96015c2468060800f00341e0844b10521f4c0438019012618647db94810e5e034c0bb80e10b9e007c02d85670c0a30f406384090eda20ac3cd87cf000e03ac0aa80210e3a023c07781ff018a013401181a080431d8c2cf84d8803f0124363801f197e13d478b4019801a005e03c8179002d0036000806316a2) (ReplayFast.packedGroup 3 0x44001800101b6002a001c2650172000600080930006001c8ed81d90002001404480e5001a49640048033006900260018007086200e2003c00100f6002400380050006066c0c980dd0035000600080e500290006001800725e200240cd800f000a06840c78c0d0002020c0098181020d00060008003000e4bc4082800f8006476c0ec80e504ca497c006c0e5000610c4004819b0c0a158c4d5400981ca001c0028003001a00540498009079602f40038005001d00560038005000602140d6400d81ca000c00a83cb0012030406d800500060f2c004800c802b001c0028003035a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31240 : (runProg 6 (evenMask 217) (s31240,get4 s31240 0) p31240).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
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
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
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
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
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
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2913 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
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
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4279 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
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
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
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
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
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
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h16 h24 h56 h60 h62 h64 h72 h80 h90 h102 h103 h106 h120 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u26 := (R u90 Z1307 90)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u103 Z2422 103) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s31240 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3510,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z773 u80 80) u111 111),(R Z4741 u72 72),(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨(R u93 Z1496 93),(R (R Z6234 u16 16) u80 80),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2315 109),(R (R Z7436 u16 16) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z147,Z3773,Z147,Z147⟩,⟨Z1021,(R Z4912 u102 102),Z1021,Z1021⟩,⟨(R Z1737 u42 42),(R (R Z6787 u16 16) u80 80),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u49 Z2531 49),Z7546,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u103 Z342 103),Z4056,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R Z1172 u24 24),(R Z5106 u102 102),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1866,Z6878,Z1866,Z1866⟩,⟨(R (R Z2785 u102 102) u126 126),(R (R Z7684 u24 24) u64 64),(R (R Z2785 u102 102) u126 126),(R (R Z2785 u102 102) u126 126)⟩⟩,⟨⟨Z548,(R Z4279 u102 102),Z548,Z548⟩,⟨Z1380,Z5403,Z1380,Z1380⟩,⟨(R u106 Z2179 106),(R (R Z7195 u16 16) u80 80),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u127 (R (R Z3263 u111 111) u125 125) 127),(R Z7822 u64 64),(R u127 (R (R Z3263 u111 111) u125 125) 127),(R u127 (R (R Z3263 u111 111) u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3591,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z908 u26 26),(R Z4770 u72 72),(R Z908 u26 26),(R Z908 u26 26)⟩,⟨(R u29 Z1554 29),(R (R Z6334 u16 16) u80 80),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2383 45),(R (R Z7453 u16 16) u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z181,Z3864,Z181,Z181⟩,⟨Z1037,(R Z4943 u102 102),Z1037,Z1037⟩,⟨(R u103 Z1810 103),Z6812,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u49 Z2587 49),Z7583,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u65 Z441 65),Z4122,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1196,Z5178,Z1196,Z1196⟩,⟨Z1946,(R (R Z6941 u16 16) u80 80),Z1946,Z1946⟩,⟨(R (R u56 (R Z2865 u24 24) 56) u64 64),Z7734,(R (R u56 (R Z2865 u24 24) 56) u64 64),(R (R u56 (R Z2865 u24 24) 56) u64 64)⟩⟩,⟨⟨Z569,Z4347,Z569,Z569⟩,⟨Z1406,Z5468,Z1406,Z1406⟩,⟨Z2210,(R (R Z7300 u16 16) u80 80),Z2210,Z2210⟩,Z3339⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3642,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z958,(R Z4803 u72 72),Z958,Z958⟩,⟨Z1606,Z6558,Z1606,Z1606⟩,⟨(R Z2482 u111 111),(R (R Z7469 u16 16) u80 80),(R Z2482 u111 111),(R Z2482 u111 111)⟩⟩,⟨⟨(R u65 Z232 65),(R Z3978 u72 72),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1091,Z4997,Z1091,Z1091⟩,⟨Z1832,Z6833,Z1832,Z1832⟩,⟨(R u60 (R u56 Z2633 56) 60),(R Z7636 u24 24),(R u60 (R u56 Z2633 56) 60),(R u60 (R u56 Z2633 56) 60)⟩⟩,⟨⟨Z496,Z4152,Z496,Z496⟩,⟨(R u29 Z1266 29),Z5225,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R (R u103 Z2027 103) u111 111),(R Z7067 u64 64),(R (R u103 Z2027 103) u111 111),(R (R u103 Z2027 103) u111 111)⟩,⟨(R u127 Z3038 127),(R Z7758 u64 64),(R u127 Z3038 127),(R u127 Z3038 127)⟩⟩,⟨⟨Z606,Z4471,Z606,Z606⟩,⟨(R u60 Z1432 60),Z5653,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R Z2240 u111 111),(R (R Z7400 u16 16) u80 80),(R Z2240 u111 111),(R Z2240 u111 111)⟩,Z3412⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3724,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z993,(R (R Z4850 u72 72) u102 102),Z993,Z993⟩,⟨(R Z1656 u80 80),(R Z6747 u64 64),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u113 Z2514 113),(R (R Z7486 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z290,(R Z4011 u72 72),Z290,Z290⟩,⟨Z1134,Z5074,Z1134,Z1134⟩,⟨Z1850,Z6857,Z1850,Z1850⟩,⟨(R u113 Z2713 113),(R Z7658 u24 24),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z525,Z4211,Z525,Z525⟩,⟨(R u90 Z1349 90),Z5317,(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨(R u45 Z2096 45),(R (R Z7117 u24 24) u64 64),(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R (R u60 Z3075 60) u64 64),Z7782,(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨(R Z694 u16 16),(R Z4556 u102 102),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1471 29),(R (R Z5970 u16 16) u80 80),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2275,(R (R Z7420 u16 16) u80 80),Z2275,Z2275⟩,Z3463⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3528,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4751 u72 72),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1503 29),(R (R Z6298 u16 16) u80 80),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2326 109),(R (R Z7440 u16 16) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z159,Z3825,Z159,Z159⟩,⟨Z1025,Z4922,Z1025,Z1025⟩,⟨(R u106 Z1758 106),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u113 Z2551 113),(R Z7556 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z347 u72 72),Z4074,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1178,(R Z5129 u102 102),Z1178,Z1178⟩,⟨Z1870,(R (R Z6886 u16 16) u80 80),Z1870,Z1870⟩,⟨(R u56 Z2794 56),(R Z7696 u64 64),(R u56 Z2794 56),(R u56 Z2794 56)⟩⟩,⟨⟨Z556,Z4313,Z556,Z556⟩,⟨Z1384,Z5425,Z1384,Z1384⟩,⟨(R u106 Z2183 106),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨Z3318,(R Z7832 u64 64),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3615,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u90 Z924 90),(R (R Z4775 u72 72) u102 102),(R u90 Z924 90),(R u90 Z924 90)⟩,⟨(R u29 Z1565 29),Z6358,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2440,(R (R Z7457 u16 16) u80 80),Z2440,Z2440⟩⟩,⟨⟨(R Z188 u72 72),Z3874,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1041,Z4955,Z1041,Z1041⟩,⟨Z1820,(R Z6819 u24 24),Z1820,Z1820⟩,⟨(R u49 Z2591 49),Z7597,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z459,Z4127,Z459,Z459⟩,⟨Z1200,(R Z5199 u102 102),Z1200,Z1200⟩,⟨Z1950,(R Z6973 u24 24),Z1950,Z1950⟩,⟨(R u113 Z2933 113),(R Z7740 u64 64),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z579,Z4352,Z579,Z579⟩,⟨Z1410,Z5521,Z1410,Z1410⟩,⟨Z2214,(R (R Z7305 u16 16) u80 80),Z2214,Z2214⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3649,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z967,(R Z4814 u72 72),Z967,Z967⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z6658,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R (R Z2486 u80 80) u111 111),(R (R (R Z7473 u16 16) u64 64) u80 80),(R (R Z2486 u80 80) u111 111),(R (R Z2486 u80 80) u111 111)⟩⟩,⟨⟨Z249,(R Z3984 u72 72),Z249,Z249⟩,⟨(R Z1116 u24 24),(R Z5023 u102 102),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1836,Z6842,Z1836,Z1836⟩,⟨(R u60 Z2648 60),(R Z7644 u24 24),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨(R u106 Z500 106),Z4166,(R u106 Z500 106),(R u106 Z500 106)⟩,⟨(R u93 (R u90 Z1286 90) 93),Z5248,(R u93 (R u90 Z1286 90) 93),(R u93 (R u90 Z1286 90) 93)⟩,⟨(R u56 Z2042 56),(R (R Z7071 u16 16) u80 80),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R Z3049 u124 124),(R Z7768 u64 64),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R Z614 u80 80),(R Z4479 u102 102),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u90 Z1442 90),Z5667,(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨Z2249,(R (R Z7407 u16 16) u80 80),Z2249,Z2249⟩,Z3422⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3735,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1003,(R Z4862 u72 72),Z1003,Z1003⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z6764 u16 16) u80 80),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2518 113),Z7490,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R (R Z297 u72 72) u102 102),(R (R Z4015 u72 72) u102 102),(R (R Z297 u72 72) u102 102),(R (R Z297 u72 72) u102 102)⟩,⟨Z1140,Z5082,Z1140,Z1140⟩,⟨Z1854,(R Z6862 u64 64),Z1854,Z1854⟩,⟨Z2734,(R Z7665 u24 24),Z2734,Z2734⟩⟩,⟨⟨Z531,(R Z4218 u102 102),Z531,Z531⟩,⟨(R u90 Z1355 90),(R Z5331 u102 102),(R u90 Z1355 90),(R u90 Z1355 90)⟩,⟨(R u109 Z2122 109),(R Z7151 u64 64),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),(R Z7795 u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩,⟨⟨(R Z718 u80 80),(R Z4599 u102 102),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1477 29),Z6006,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u106 Z2283 106),(R (R (R Z7424 u16 16) u24 24) u80 80),(R u106 Z2283 106),(R u106 Z2283 106)⟩,Z3488⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3538,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4756 u72 72),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u62 (R u29 Z1510 29) 62),(R (R Z6309 u16 16) u80 80),(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u62 (R u45 Z2332 45) 62),(R (R Z7444 u16 16) u80 80),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩⟩,⟨⟨Z163,Z3830,Z163,Z163⟩,⟨Z1029,Z4927,Z1029,Z1029⟩,⟨(R Z1787 u39 39),Z6799,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2555 113),(R Z7570 u24 24),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z366,Z4080,Z366,Z366⟩,⟨Z1182,(R Z5139 u102 102),Z1182,Z1182⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z6933 u16 16) u80 80),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u127 (R u103 Z2830 103) 127),Z7707,(R u127 (R u103 Z2830 103) 127),(R u127 (R u103 Z2830 103) 127)⟩⟩,⟨⟨Z560,Z4327,Z560,Z560⟩,⟨Z1389,(R Z5445 u102 102),Z1389,Z1389⟩,⟨(R u106 Z2187 106),Z7278,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨Z3323,(R Z7841 u64 64),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3619,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z932,(R Z4787 u72 72),Z932,Z932⟩,⟨(R u93 Z1582 93),(R (R Z6490 u24 24) u64 64),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z7461 u16 16) u80 80),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨(R Z192 u72 72),Z3878,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R u29 Z1057 29),Z4967,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1824,(R Z6823 u24 24),Z1824,Z1824⟩,⟨(R u113 Z2605 113),(R Z7611 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R (R Z483 u26 26) u42 42),Z4132,(R (R Z483 u26 26) u42 42),(R (R Z483 u26 26) u42 42)⟩,⟨Z1238,Z5210,Z1238,Z1238⟩,⟨(R u103 Z2009 103),Z6984,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u62 (R u60 Z2947 60) 62),Z7745,(R u62 (R u60 Z2947 60) 62),(R u62 (R u60 Z2947 60) 62)⟩⟩,⟨⟨(R Z588 u16 16),Z4384,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1418,Z5527,Z1418,Z1418⟩,⟨Z2225,Z7345,Z2225,Z2225⟩,Z3382⟩⟩,⟨⟨⟨Z88,Z3665,Z88,Z88⟩,⟨Z983,(R Z4820 u72 72),Z983,Z983⟩,⟨Z1639,(R Z6719 u24 24),Z1639,Z1639⟩,⟨(R u49 Z2505 49),(R (R Z7477 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z258,(R Z3991 u72 72),Z258,Z258⟩,⟨(R Z1121 u24 24),Z5059,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1840,Z6848,Z1840,Z1840⟩,⟨(R (R Z2676 u120 120) u124 124),(R Z7650 u24 24),(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨(R u106 (R u90 Z504 90) 106),Z4171,(R u106 (R u90 Z504 90) 106),(R u106 (R u90 Z504 90) 106)⟩,⟨(R u90 Z1336 90),(R Z5259 u102 102),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨(R u56 Z2047 56),(R (R Z7075 u16 16) u80 80),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u60 Z3060 60),Z7773,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4518 u102 102),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u90 Z1450 90),(R Z5708 u102 102),(R u90 Z1450 90),(R u90 Z1450 90)⟩,⟨(R u60 Z2259 60),(R (R Z7412 u16 16) u80 80),(R u60 Z2259 60),(R u60 Z2259 60)⟩,Z3451⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3758,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1011 u24 24),(R Z4889 u72 72),(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z6779 u16 16) u80 80),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2523 49),(R Z7500 u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z303,(R Z4029 u72 72),Z303,Z303⟩,⟨Z1145,Z5091,Z1145,Z1145⟩,⟨Z1858,Z6867,Z1858,Z1858⟩,⟨(R u56 Z2746 56),(R Z7669 u24 24),(R u56 Z2746 56),(R u56 Z2746 56)⟩⟩,⟨⟨Z539,Z4232,Z539,Z539⟩,⟨(R u90 Z1359 90),Z5358,(R u90 Z1359 90),(R u90 Z1359 90)⟩,⟨(R u106 Z2170 106),Z7158,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u127 Z3242 127),(R Z7802 u64 64),(R u127 Z3242 127),(R u127 Z3242 127)⟩⟩,⟨⟨Z722,(R Z4604 u102 102),Z722,Z722⟩,⟨(R u93 Z1485 93),Z6078,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2298 45),(R (R (R Z7428 u16 16) u24 24) u80 80),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3496⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3572,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z904 u26 26),(R Z4762 u72 72),(R Z904 u26 26),(R Z904 u26 26)⟩,⟨(R u93 (R u90 Z1531 90) 93),(R (R Z6321 u16 16) u80 80),(R u93 (R u90 Z1531 90) 93),(R u93 (R u90 Z1531 90) 93)⟩,⟨(R u62 (R u45 Z2339 45) 62),(R (R Z7448 u16 16) u80 80),(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩⟩,⟨⟨Z167,Z3859,Z167,Z167⟩,⟨Z1033,Z4937,Z1033,Z1033⟩,⟨(R u103 Z1796 103),(R Z6806 u24 24),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2575,(R (R Z7577 u24 24) u64 64),Z2575,Z2575⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R Z4088 u102 102),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1187,Z5151,Z1187,Z1187⟩,⟨Z1937,(R (R Z6937 u16 16) u80 80),Z1937,Z1937⟩,⟨(R u56 Z2843 56),Z7713,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z564,(R Z4335 u102 102),Z564,Z564⟩,⟨Z1395,(R Z5455 u102 102),Z1395,Z1395⟩,⟨Z2198,(R (R Z7296 u16 16) u80 80),Z2198,Z2198⟩,⟨Z3331,(R Z7852 u64 64),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3635,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z945,(R Z4794 u72 72),Z945,Z945⟩,⟨(R u127 (R u93 Z1592 93) 127),Z6510,(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨Z2472,(R (R Z7465 u16 16) u80 80),Z2472,Z2472⟩⟩,⟨⟨Z218,(R Z3973 u72 72),Z218,Z218⟩,⟨(R u93 Z1077 93),Z4973,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1828,(R Z6827 u24 24),Z1828,Z1828⟩,⟨(R u113 Z2615 113),Z7618,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u106 Z489 106),Z4146,(R u106 Z489 106),(R u106 Z489 106)⟩,⟨(R (R Z1251 u72 72) u120 120),Z5216,(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨(R u103 Z2016 103),(R Z7015 u64 64),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2999,Z7749,Z2999,Z2999⟩⟩,⟨⟨Z599,Z4400,Z599,Z599⟩,⟨(R u60 Z1422 60),(R Z5542 u102 102),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨Z2235,(R Z7376 u64 64),Z2235,Z2235⟩,Z3393⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3677,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z988,(R (R Z4840 u72 72) u102 102),Z988,Z988⟩,⟨Z1650,Z6737,Z1650,Z1650⟩,⟨(R u113 Z2509 113),(R (R (R Z7482 u16 16) u64 64) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z263,(R Z4006 u72 72),Z263,Z263⟩,⟨Z1127,(R Z5064 u102 102),Z1127,Z1127⟩,⟨Z1846,Z6853,Z1846,Z1846⟩,⟨(R (R Z2680 u120 120) u124 124),(R Z7654 u24 24),(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩,⟨⟨Z519,Z4200,Z519,Z519⟩,⟨(R u90 Z1345 90),(R Z5279 u102 102),(R u90 Z1345 90),(R u90 Z1345 90)⟩,⟨(R u103 Z2061 103),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u60 Z3068 60),Z7777,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4534,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R Z1464 u124 124),(R Z5720 u102 102),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R Z2264 u42 42),(R (R Z7416 u16 16) u80 80),(R Z2264 u42 42),(R Z2264 u42 42)⟩,Z3456⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3762,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1017,Z4907,Z1017,Z1017⟩,⟨Z1712,(R (R Z6783 u16 16) u80 80),Z1712,Z1712⟩,⟨(R u49 Z2527 49),(R (R Z7511 u24 24) u64 64),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z314,Z4051,Z314,Z314⟩,⟨Z1161,Z5097,Z1161,Z1161⟩,⟨Z1862,(R Z6873 u64 64),Z1862,Z1862⟩,⟨(R u62 Z2754 62),(R Z7673 u24 24),(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨Z544,Z4266,Z544,Z544⟩,⟨Z1369,Z5368,Z1369,Z1369⟩,⟨(R u106 Z2175 106),(R Z7187 u64 64),(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u127 (R (R Z3258 u111 111) u125 125) 127),(R Z7811 u64 64),(R u127 (R (R Z3258 u111 111) u125 125) 127),(R u127 (R (R Z3258 u111 111) u125 125) 127)⟩⟩,⟨⟨(R Z747 u16 16),(R Z4736 u72 72),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1490 93),Z6146,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2305 45),(R (R (R Z7432 u16 16) u24 24) u80 80),(R u45 Z2305 45),(R u45 Z2305 45)⟩,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3512,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z774 u80 80) u111 111),(R (R Z4742 u72 72) u102 102),(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨(R (R u93 Z1499 93) u125 125),Z6238,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u109 Z2317 109),(R (R Z7437 u16 16) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z148,Z3774,Z148,Z148⟩,⟨Z1022,Z4915,Z1022,Z1022⟩,⟨(R u106 Z1752 106),(R (R Z6788 u16 16) u80 80),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u49 Z2532 49),Z7547,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u103 Z344 103),Z4062,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R Z1173 u24 24),Z5109,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1867,(R Z6880 u64 64),Z1867,Z1867⟩,⟨(R (R (R Z2786 u102 102) u120 120) u126 126),(R (R Z7686 u24 24) u64 64),(R (R (R Z2786 u102 102) u120 120) u126 126),(R (R (R Z2786 u102 102) u120 120) u126 126)⟩⟩,⟨⟨Z550,(R Z4280 u102 102),Z550,Z550⟩,⟨Z1381,Z5419,Z1381,Z1381⟩,⟨(R u106 Z2180 106),(R (R Z7196 u16 16) u80 80),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u127 Z3300 127),Z7823,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3596,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u90 Z920 90),(R Z4772 u72 72),(R u90 Z920 90),(R u90 Z920 90)⟩,⟨(R u29 Z1555 29),(R (R Z6342 u16 16) u80 80),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2386 45),(R (R Z7454 u16 16) u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z182,Z3866,Z182,Z182⟩,⟨Z1038,Z4947,Z1038,Z1038⟩,⟨Z1815,Z6813,Z1815,Z1815⟩,⟨(R u49 Z2588 49),(R Z7587 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u65 Z446 65),Z4123,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1197,Z5193,Z1197,Z1197⟩,⟨Z1947,(R (R Z6943 u16 16) u80 80),Z1947,Z1947⟩,⟨(R (R u56 (R Z2866 u24 24) 56) u64 64),Z7735,(R (R u56 (R Z2866 u24 24) 56) u64 64),(R (R u56 (R Z2866 u24 24) 56) u64 64)⟩⟩,⟨⟨Z573,Z4349,Z573,Z573⟩,⟨Z1407,(R Z5475 u102 102),Z1407,Z1407⟩,⟨Z2211,(R (R Z7301 u16 16) u80 80),Z2211,Z2211⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3644,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z959,(R (R Z4804 u72 72) u102 102),Z959,Z959⟩,⟨(R (R Z1627 u16 16) u24 24),Z6578,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R (R Z2483 u80 80) u111 111),(R (R Z7470 u16 16) u80 80),(R (R Z2483 u80 80) u111 111),(R (R Z2483 u80 80) u111 111)⟩⟩,⟨⟨(R u65 Z233 65),(R Z3979 u72 72),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1095,(R Z5003 u102 102),Z1095,Z1095⟩,⟨Z1833,(R Z6838 u64 64),Z1833,Z1833⟩,⟨(R u60 (R u56 Z2639 56) 60),(R Z7637 u24 24),(R u60 (R u56 Z2639 56) 60),(R u60 (R u56 Z2639 56) 60)⟩⟩,⟨⟨(R u90 Z497 90),(R Z4154 u102 102),(R u90 Z497 90),(R u90 Z497 90)⟩,⟨(R u29 Z1267 29),(R Z5226 u102 102),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R (R u103 Z2028 103) u111 111),(R (R Z7068 u16 16) u80 80),(R (R u103 Z2028 103) u111 111),(R (R u103 Z2028 103) u111 111)⟩,⟨(R u127 Z3042 127),(R Z7762 u64 64),(R u127 Z3042 127),(R u127 Z3042 127)⟩⟩,⟨⟨Z611,Z4472,Z611,Z611⟩,⟨(R u60 Z1433 60),(R Z5654 u102 102),(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R Z2241 u111 111),(R (R Z7403 u16 16) u80 80),(R Z2241 u111 111),(R Z2241 u111 111)⟩,Z3413⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3726,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z997,(R Z4853 u72 72),Z997,Z997⟩,⟨(R Z1657 u80 80),(R (R Z6749 u16 16) u80 80),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u113 Z2515 113),(R (R (R Z7487 u16 16) u64 64) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R Z294 u72 72),(R Z4012 u72 72),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1135,Z5076,Z1135,Z1135⟩,⟨Z1851,Z6858,Z1851,Z1851⟩,⟨(R u113 Z2714 113),(R (R Z7659 u24 24) u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z528,Z4212,Z528,Z528⟩,⟨(R u90 Z1352 90),(R Z5318 u102 102),(R u90 Z1352 90),(R u90 Z1352 90)⟩,⟨(R u109 (R u106 Z2110 106) 109),(R Z7127 u64 64),(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨(R (R u60 Z3077 60) u64 64),Z7785,(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨(R Z695 u16 16),Z4568,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1473 29),Z5974,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2277,(R (R Z7421 u16 16) u80 80),Z2277,Z2277⟩,Z3464⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3531,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z4752 u72 72),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u62 (R u29 Z1504 29) 62),(R (R (R Z6301 u16 16) u24 24) u80 80),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R (R (R u109 Z2328 109) u111 111) u125 125),(R (R Z7441 u16 16) u80 80),(R (R (R u109 Z2328 109) u111 111) u125 125),(R (R (R u109 Z2328 109) u111 111) u125 125)⟩⟩,⟨⟨Z160,Z3826,Z160,Z160⟩,⟨Z1026,Z4923,Z1026,Z1026⟩,⟨(R Z1761 u102 102),Z6793,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u113 Z2552 113),(R Z7560 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z354,Z4075,Z354,Z354⟩,⟨Z1179,Z5132,Z1179,Z1179⟩,⟨Z1871,(R (R Z6902 u16 16) u80 80),Z1871,Z1871⟩,⟨(R (R Z2813 u39 39) u63 63),Z7697,(R (R Z2813 u39 39) u63 63),(R (R Z2813 u39 39) u63 63)⟩⟩,⟨⟨Z557,Z4314,Z557,Z557⟩,⟨Z1385,Z5426,Z1385,Z1385⟩,⟨(R u106 Z2184 106),Z7240,(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨Z3319,Z7833,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3616,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u90 Z926 90),(R Z4778 u72 72),(R u90 Z926 90),(R u90 Z926 90)⟩,⟨(R u29 Z1567 29),Z6378,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2446,(R (R Z7458 u16 16) u80 80),Z2446,Z2446⟩⟩,⟨⟨(R Z189 u72 72),Z3875,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1042,(R Z4957 u102 102),Z1042,Z1042⟩,⟨Z1821,(R Z6820 u24 24),Z1821,Z1821⟩,⟨(R u113 Z2602 113),Z7598,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z460,Z4128,Z460,Z460⟩,⟨Z1228,Z5202,Z1228,Z1228⟩,⟨(R u103 Z2004 103),(R Z6975 u24 24),(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u113 Z2934 113),Z7741,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z580,Z4374,Z580,Z580⟩,⟨Z1411,Z5522,Z1411,Z1411⟩,⟨Z2217,(R (R (R Z7306 u16 16) u64 64) u80 80),Z2217,Z2217⟩,Z3370⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3651,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z968,(R Z4815 u72 72),Z968,Z968⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z6666,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2490 49),(R (R Z7474 u16 16) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z250,(R Z3986 u72 72),Z250,Z250⟩,⟨(R Z1117 u24 24),(R Z5024 u102 102),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1837,Z6843,Z1837,Z1837⟩,⟨Z2664,(R Z7645 u24 24),Z2664,Z2664⟩⟩,⟨⟨(R u106 (R u90 Z501 90) 106),Z4167,(R u106 (R u90 Z501 90) 106),(R u106 (R u90 Z501 90) 106)⟩,⟨(R u93 (R u90 Z1287 90) 93),(R Z5249 u102 102),(R u93 (R u90 Z1287 90) 93),(R u93 (R u90 Z1287 90) 93)⟩,⟨(R u56 Z2044 56),(R (R Z7072 u16 16) u80 80),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u60 Z3054 60),Z7769,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z615,Z4494,Z615,Z615⟩,⟨Z1444,(R Z5674 u102 102),Z1444,Z1444⟩,⟨(R u60 Z2250 60),(R (R Z7409 u16 16) u80 80),(R u60 Z2250 60),(R u60 Z2250 60)⟩,Z3424⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3739,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1004,(R Z4863 u72 72),Z1004,Z1004⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6771,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2519 113),Z7494,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R Z298 u102 102),(R (R Z4016 u72 72) u102 102),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1142,Z5083,Z1142,Z1142⟩,⟨Z1855,Z6863,Z1855,Z1855⟩,⟨(R u62 (R u56 Z2736 56) 62),(R (R Z7666 u24 24) u64 64),(R u62 (R u56 Z2736 56) 62),(R u62 (R u56 Z2736 56) 62)⟩⟩,⟨⟨Z533,(R Z4219 u102 102),Z533,Z533⟩,⟨(R u90 Z1356 90),Z5335,(R u90 Z1356 90),(R u90 Z1356 90)⟩,⟨(R u106 Z2164 106),Z7153,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R (R u62 (R Z3181 u61 61) 62) u64 64),(R Z7796 u64 64),(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩⟩,⟨⟨(R Z719 u80 80),(R Z4600 u102 102),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1478 29),(R Z6026 u64 64),(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨Z2286,(R (R (R Z7425 u16 16) u24 24) u80 80),Z2286,Z2286⟩,Z3489⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3540,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4757 u72 72),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 (R u90 Z1527 90) 93),(R (R Z6310 u16 16) u80 80),(R u93 (R u90 Z1527 90) 93),(R u93 (R u90 Z1527 90) 93)⟩,⟨(R u45 Z2333 45),(R (R Z7445 u16 16) u80 80),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z164,Z3832,Z164,Z164⟩,⟨Z1030,(R Z4928 u102 102),Z1030,Z1030⟩,⟨(R Z1788 u39 39),Z6800,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2556 113),(R Z7571 u24 24),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R Z4085 u102 102),(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1183,Z5142,Z1183,Z1183⟩,⟨(R u109 Z1917 109),(R (R (R Z6934 u16 16) u24 24) u80 80),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u127 Z2831 127),Z7709,(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩,⟨⟨Z561,Z4330,Z561,Z561⟩,⟨Z1391,Z5448,Z1391,Z1391⟩,⟨(R u106 Z2188 106),(R Z7282 u64 64),(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨Z3325,(R Z7842 u64 64),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3620,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z936,(R Z4789 u72 72),Z936,Z936⟩,⟨(R u127 (R u93 Z1583 93) 127),Z6494,(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z7462 u16 16) u80 80),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨(R Z193 u72 72),Z3879,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1065,Z4968,Z1065,Z1065⟩,⟨Z1825,(R Z6824 u24 24),Z1825,Z1825⟩,⟨(R u113 Z2612 113),Z7612,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R (R Z484 u26 26) u42 42),Z4135,(R (R Z484 u26 26) u42 42),(R (R Z484 u26 26) u42 42)⟩,⟨(R Z1248 u72 72),Z5211,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u103 Z2010 103),Z6994,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u62 (R u60 Z2957 60) 62),Z7746,(R u62 (R u60 Z2957 60) 62),(R u62 (R u60 Z2957 60) 62)⟩⟩,⟨⟨(R Z590 u16 16),(R Z4386 u102 102),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1419,(R Z5533 u102 102),Z1419,Z1419⟩,⟨Z2229,Z7354,Z2229,Z2229⟩,Z3385⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3668,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z984,(R Z4821 u72 72),Z984,Z984⟩,⟨Z1641,Z6732,Z1641,Z1641⟩,⟨(R u113 Z2506 113),(R (R (R Z7478 u16 16) u64 64) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z259,(R Z3994 u72 72),Z259,Z259⟩,⟨Z1122,Z5061,Z1122,Z1122⟩,⟨Z1843,Z6849,Z1843,Z1843⟩,⟨(R Z2677 u120 120),(R (R Z7651 u24 24) u64 64),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨(R u106 (R u90 Z505 90) 106),Z4172,(R u106 (R u90 Z505 90) 106),(R u106 (R u90 Z505 90) 106)⟩,⟨(R u90 Z1341 90),Z5262,(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨Z2048,(R (R Z7076 u16 16) u80 80),Z2048,Z2048⟩,⟨(R u60 Z3061 60),Z7774,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4519 u102 102),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u90 Z1451 90),Z5711,(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨Z2260,(R (R Z7413 u16 16) u80 80),Z2260,Z2260⟩,Z3452⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3759,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1014 u24 24),Z4904,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z6780 u16 16) u80 80),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2524 49),(R Z7503 u24 24),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z305,(R Z4031 u72 72),Z305,Z305⟩,⟨Z1146,Z5092,Z1146,Z1146⟩,⟨Z1859,(R Z6868 u64 64),Z1859,Z1859⟩,⟨(R u62 (R u56 Z2748 56) 62),(R Z7670 u24 24),(R u62 (R u56 Z2748 56) 62),(R u62 (R u56 Z2748 56) 62)⟩⟩,⟨⟨Z541,Z4235,Z541,Z541⟩,⟨Z1360,Z5363,Z1360,Z1360⟩,⟨(R u106 Z2171 106),(R Z7166 u64 64),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u127 Z3244 127),Z7803,(R u127 Z3244 127),(R u127 Z3244 127)⟩⟩,⟨⟨Z724,(R Z4733 u72 72),Z724,Z724⟩,⟨(R u93 Z1486 93),(R (R Z6110 u16 16) u80 80),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2299 45),(R (R (R Z7429 u16 16) u24 24) u80 80),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3498⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3575,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z905 u26 26),(R Z4763 u72 72),(R Z905 u26 26),(R Z905 u26 26)⟩,⟨(R u93 (R u90 Z1532 90) 93),(R (R Z6322 u16 16) u80 80),(R u93 (R u90 Z1532 90) 93),(R u93 (R u90 Z1532 90) 93)⟩,⟨(R u109 (R u106 Z2356 106) 109),(R (R Z7449 u16 16) u80 80),(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩⟩,⟨⟨Z175,Z3860,Z175,Z175⟩,⟨Z1034,Z4938,Z1034,Z1034⟩,⟨(R u103 Z1798 103),Z6807,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u49 Z2576 49),Z7578,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z406,Z4099,Z406,Z406⟩,⟨Z1190,Z5152,Z1190,Z1190⟩,⟨Z1940,(R (R Z6938 u16 16) u80 80),Z1940,Z1940⟩,⟨(R u56 Z2846 56),(R Z7717 u64 64),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z565,(R Z4336 u102 102),Z565,Z565⟩,⟨Z1396,Z5458,Z1396,Z1396⟩,⟨Z2199,(R (R Z7297 u16 16) u80 80),Z2199,Z2199⟩,Z3333⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3637,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z953,(R Z4799 u72 72),Z953,Z953⟩,⟨(R u93 Z1593 93),Z6518,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2473,(R (R Z7466 u16 16) u80 80),Z2473,Z2473⟩⟩,⟨⟨(R u65 Z221 65),(R Z3974 u72 72),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1082 93),Z4974,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1829,(R (R Z6828 u24 24) u64 64),Z1829,Z1829⟩,⟨(R u113 Z2616 113),(R Z7622 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u90 Z491 90),Z4147,(R u90 Z491 90),(R u90 Z491 90)⟩,⟨(R (R Z1252 u72 72) u120 120),Z5217,(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨(R u103 Z2022 103),Z7017,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u60 Z3003 60),Z7751,(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩,⟨⟨Z600,Z4402,Z600,Z600⟩,⟨(R u60 Z1423 60),(R Z5553 u102 102),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R Z2236 u111 111),(R Z7382 u64 64),(R Z2236 u111 111),(R Z2236 u111 111)⟩,Z3395⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3716,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z989,(R Z4843 u72 72),Z989,Z989⟩,⟨(R Z1653 u80 80),Z6743,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u113 Z2510 113),(R (R Z7483 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z267,(R Z4007 u72 72),Z267,Z267⟩,⟨Z1128,Z5067,Z1128,Z1128⟩,⟨Z1847,Z6854,Z1847,Z1847⟩,⟨(R u49 Z2682 49),(R Z7655 u24 24),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z521,Z4205,Z521,Z521⟩,⟨(R u90 Z1346 90),(R Z5280 u102 102),(R u90 Z1346 90),(R u90 Z1346 90)⟩,⟨(R (R (R Z2082 u72 72) u102 102) u120 120),(R Z7094 u64 64),(R (R (R Z2082 u72 72) u102 102) u120 120),(R (R (R Z2082 u72 72) u102 102) u120 120)⟩,⟨(R u60 Z3072 60),Z7779,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4535,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1468 29),Z5738,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u106 Z2269 106),(R (R Z7417 u16 16) u80 80),(R u106 Z2269 106),(R u106 Z2269 106)⟩,Z3458⟩⟩,⟨⟨⟨Z139,Z3763,Z139,Z139⟩,⟨Z1018,Z4909,Z1018,Z1018⟩,⟨(R Z1734 u42 42),(R (R Z6784 u16 16) u80 80),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u49 Z2528 49),Z7516,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R Z323 u39 39),Z4052,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1167,Z5103,Z1167,Z1167⟩,⟨Z1863,Z6874,Z1863,Z1863⟩,⟨(R (R (R Z2781 u102 102) u120 120) u126 126),(R (R Z7677 u24 24) u64 64),(R (R (R Z2781 u102 102) u120 120) u126 126),(R (R (R Z2781 u102 102) u120 120) u126 126)⟩⟩,⟨⟨Z545,Z4270,Z545,Z545⟩,⟨Z1370,Z5377,Z1370,Z1370⟩,⟨(R u106 Z2176 106),(R (R (R Z7190 u16 16) u24 24) u80 80),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u127 (R Z3259 u125 125) 127),(R Z7817 u64 64),(R u127 (R Z3259 u125 125) 127),(R u127 (R Z3259 u125 125) 127)⟩⟩,⟨⟨(R Z748 u16 16),(R Z4737 u72 72),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1491 93),(R (R Z6173 u16 16) u80 80),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2306 45),(R (R (R (R Z7433 u16 16) u24 24) u64 64) u80 80),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3524,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z830,(R Z4745 u72 72),Z830,Z830⟩,⟨Z1500,Z6270,Z1500,Z1500⟩,⟨(R u109 Z2322 109),(R (R Z7438 u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z152,Z3821,Z152,Z152⟩,⟨Z1023,Z4916,Z1023,Z1023⟩,⟨(R u106 Z1753 106),(R (R Z6789 u16 16) u80 80),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u113 Z2549 113),(R Z7551 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u103 Z345 103),Z4068,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1175,Z5110,Z1175,Z1175⟩,⟨Z1868,(R Z6882 u64 64),Z1868,Z1868⟩,⟨Z2787,(R (R Z7687 u24 24) u64 64),Z2787,Z2787⟩⟩,⟨⟨Z551,Z4294,Z551,Z551⟩,⟨Z1382,Z5420,Z1382,Z1382⟩,⟨(R u106 Z2181 106),(R (R Z7197 u16 16) u80 80),(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R (R (R Z3316 u120 120) u124 124) u126 126),(R Z7829 u64 64),(R (R (R Z3316 u120 120) u124 124) u126 126),(R (R (R Z3316 u120 120) u124 124) u126 126)⟩⟩⟩,⟨⟨⟨Z35,Z3613,Z35,Z35⟩,⟨Z921,(R Z4773 u72 72),Z921,Z921⟩,⟨(R u29 Z1556 29),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2395 45),(R (R Z7455 u16 16) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z183,Z3868,Z183,Z183⟩,⟨Z1039,Z4952,Z1039,Z1039⟩,⟨Z1818,Z6815,Z1818,Z1818⟩,⟨(R u49 Z2589 49),Z7589,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u65 Z447 65),Z4124,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1198,Z5194,Z1198,Z1198⟩,⟨Z1948,(R (R Z6944 u16 16) u80 80),Z1948,Z1948⟩,⟨(R u49 Z2913 49),Z7736,(R u49 Z2913 49),(R u49 Z2913 49)⟩⟩,⟨⟨Z574,Z4350,Z574,Z574⟩,⟨Z1408,(R Z5476 u102 102),Z1408,Z1408⟩,⟨Z2212,(R (R Z7302 u16 16) u80 80),Z2212,Z2212⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3645,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z960,(R Z4807 u72 72),Z960,Z960⟩,⟨(R (R Z1628 u24 24) u64 64),Z6630,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R (R Z2484 u80 80) u111 111),(R (R Z7471 u16 16) u80 80),(R (R Z2484 u80 80) u111 111),(R (R Z2484 u80 80) u111 111)⟩⟩,⟨⟨Z244,(R Z3980 u72 72),Z244,Z244⟩,⟨Z1102,Z5006,Z1102,Z1102⟩,⟨Z1834,Z6840,Z1834,Z1834⟩,⟨(R u60 (R u56 Z2645 56) 60),(R (R Z7642 u24 24) u64 64),(R u60 (R u56 Z2645 56) 60),(R u60 (R u56 Z2645 56) 60)⟩⟩,⟨⟨(R u106 Z498 106),(R Z4155 u102 102),(R u106 Z498 106),(R u106 Z498 106)⟩,⟨(R Z1278 u26 26),Z5229,(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R (R u103 Z2029 103) u111 111),(R (R Z7069 u16 16) u80 80),(R (R u103 Z2029 103) u111 111),(R (R u103 Z2029 103) u111 111)⟩,⟨(R u127 Z3043 127),(R Z7765 u64 64),(R u127 Z3043 127),(R u127 Z3043 127)⟩⟩,⟨⟨(R Z612 u80 80),Z4476,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u90 Z1440 90),Z5658,(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨Z2242,(R (R Z7404 u16 16) u80 80),Z2242,Z2242⟩,Z3417⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3729,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z998,(R Z4854 u72 72),Z998,Z998⟩,⟨(R Z1658 u80 80),Z6759,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u113 Z2516 113),(R (R (R Z7488 u16 16) u64 64) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),(R (R Z4013 u72 72) u102 102),(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨Z1136,Z5078,Z1136,Z1136⟩,⟨Z1852,Z6860,Z1852,Z1852⟩,⟨(R u113 Z2720 113),(R Z7660 u24 24),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z529,Z4215,Z529,Z529⟩,⟨(R u90 Z1353 90),Z5321,(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R u109 (R u106 Z2115 106) 109),Z7134,(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨(R (R u60 Z3078 60) u64 64),(R Z7786 u64 64),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨Z696,(R Z4597 u102 102),Z696,Z696⟩,⟨(R u29 Z1474 29),Z5978,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u106 Z2279 106),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u106 Z2279 106),(R u106 Z2279 106)⟩,Z3465⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3533,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4753 u72 72),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1508 29),(R (R (R Z6302 u16 16) u24 24) u80 80),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2329,(R (R Z7442 u16 16) u80 80),Z2329,Z2329⟩⟩,⟨⟨Z161,Z3827,Z161,Z161⟩,⟨Z1027,Z4925,Z1027,Z1027⟩,⟨Z1765,(R Z6794 u24 24),Z1765,Z1765⟩,⟨(R u113 Z2553 113),(R Z7567 u24 24),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z357,Z4078,Z357,Z357⟩,⟨Z1180,Z5133,Z1180,Z1180⟩,⟨(R Z1894 u39 39),Z6907,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R u127 (R u103 Z2827 103) 127),(R Z7704 u64 64),(R u127 (R u103 Z2827 103) 127),(R u127 (R u103 Z2827 103) 127)⟩⟩,⟨⟨Z558,Z4322,Z558,Z558⟩,⟨Z1386,Z5443,Z1386,Z1386⟩,⟨(R u106 Z2185 106),Z7267,(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨Z3320,Z7834,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3617,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u90 Z927 90),(R Z4779 u72 72),(R u90 Z927 90),(R u90 Z927 90)⟩,⟨(R u93 Z1580 93),Z6406,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R Z2456 u64 64),(R (R Z7459 u16 16) u80 80),(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨(R Z190 u72 72),Z3876,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u29 Z1044 29),Z4960,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1822,(R Z6821 u24 24),Z1822,Z1822⟩,⟨(R u113 Z2603 113),(R Z7604 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z470,Z4130,Z470,Z470⟩,⟨Z1229,Z5203,Z1229,Z1229⟩,⟨(R u103 Z2006 103),(R Z6976 u24 24),(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨(R Z2942 u125 125),Z7742,(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨Z581,Z4376,Z581,Z581⟩,⟨Z1412,(R Z5523 u102 102),Z1412,Z1412⟩,⟨Z2223,(R Z7335 u24 24),Z2223,Z2223⟩,Z3372⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3654,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z970,(R Z4816 u72 72),Z970,Z970⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R Z6670 u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2494 49),(R (R Z7475 u16 16) u80 80),(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z251,(R Z3989 u72 72),Z251,Z251⟩,⟨(R Z1118 u24 24),Z5057,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1838,Z6845,Z1838,Z1838⟩,⟨Z2670,(R Z7646 u24 24),Z2670,Z2670⟩⟩,⟨⟨(R u90 Z502 90),Z4168,(R u90 Z502 90),(R u90 Z502 90)⟩,⟨(R u93 Z1292 93),Z5252,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2045,(R (R Z7073 u16 16) u80 80),Z2045,Z2045⟩,⟨(R u60 Z3055 60),Z7770,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨(R Z616 u80 80),Z4496,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1445,(R Z5675 u102 102),Z1445,Z1445⟩,⟨Z2251,(R (R (R Z7410 u16 16) u64 64) u80 80),Z2251,Z2251⟩,Z3427⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3741,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1005,(R (R Z4870 u72 72) u102 102),Z1005,Z1005⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6774,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2521 113),Z7495,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R (R Z299 u72 72) u102 102),(R Z4027 u72 72),(R (R Z299 u72 72) u102 102),(R (R Z299 u72 72) u102 102)⟩,⟨Z1143,Z5088,Z1143,Z1143⟩,⟨Z1856,Z6864,Z1856,Z1856⟩,⟨(R u56 Z2737 56),(R Z7667 u24 24),(R u56 Z2737 56),(R u56 Z2737 56)⟩⟩,⟨⟨Z534,(R Z4220 u102 102),Z534,Z534⟩,⟨(R u90 Z1357 90),(R Z5354 u102 102),(R u90 Z1357 90),(R u90 Z1357 90)⟩,⟨(R u106 Z2165 106),Z7155,(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨(R (R u62 (R Z3182 u61 61) 62) u64 64),Z7797,(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩⟩,⟨⟨(R Z720 u80 80),(R Z4602 u102 102),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R (R u29 Z1483 29) u61 61),(R (R Z6042 u16 16) u80 80),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R Z2293 u124 124),(R (R (R Z7426 u16 16) u24 24) u80 80),(R Z2293 u124 124),(R Z2293 u124 124)⟩,Z3493⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3542,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4758 u72 72),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1528 93),(R (R Z6314 u16 16) u80 80),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u62 (R u45 Z2337 45) 62),(R (R Z7446 u16 16) u80 80),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩⟩,⟨⟨Z165,Z3854,Z165,Z165⟩,⟨Z1031,Z4931,Z1031,Z1031⟩,⟨Z1789,Z6801,Z1789,Z1789⟩,⟨(R u113 Z2557 113),(R Z7572 u24 24),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R Z4086 u102 102),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1184,Z5143,Z1184,Z1184⟩,⟨Z1930,(R (R Z6935 u16 16) u80 80),Z1930,Z1930⟩,⟨(R u127 (R u103 Z2833 103) 127),Z7710,(R u127 (R u103 Z2833 103) 127),(R u127 (R u103 Z2833 103) 127)⟩⟩,⟨⟨Z562,(R Z4333 u102 102),Z562,Z562⟩,⟨Z1392,Z5449,Z1392,Z1392⟩,⟨Z2189,(R (R Z7294 u16 16) u80 80),Z2189,Z2189⟩,⟨Z3327,(R Z7845 u64 64),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3632,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z941,(R (R Z4790 u72 72) u102 102),Z941,Z941⟩,⟨(R u93 Z1590 93),Z6502,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z7463 u16 16) u80 80),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨Z194,Z3881,Z194,Z194⟩,⟨(R u93 Z1070 93),Z4969,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1826,(R Z6825 u24 24),Z1826,Z1826⟩,⟨(R u113 Z2613 113),Z7613,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z486,Z4142,Z486,Z486⟩,⟨(R Z1249 u120 120),Z5212,(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R u103 Z2013 103),Z7009,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u106 (R u90 Z2982 90) 106),(R Z7747 u64 64),(R u106 (R u90 Z2982 90) 106),(R u106 (R u90 Z2982 90) 106)⟩⟩,⟨⟨Z593,(R Z4387 u102 102),Z593,Z593⟩,⟨(R u60 Z1420 60),Z5536,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2230,(R Z7369 u64 64),Z2230,Z2230⟩,Z3388⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3672,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z985,(R Z4838 u72 72),Z985,Z985⟩,⟨Z1643,(R (R Z6733 u16 16) u80 80),Z1643,Z1643⟩,⟨(R u113 Z2507 113),(R (R Z7480 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z261,(R Z4001 u72 72),Z261,Z261⟩,⟨Z1124,Z5062,Z1124,Z1124⟩,⟨Z1844,Z6850,Z1844,Z1844⟩,⟨(R Z2678 u124 124),(R Z7652 u24 24),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z512,Z4190,Z512,Z512⟩,⟨(R u90 Z1343 90),Z5263,(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨(R u56 Z2049 56),(R (R Z7077 u16 16) u80 80),(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R u60 Z3066 60),(R Z7775 u64 64),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4531,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u90 Z1453 90),Z5712,(R u90 Z1453 90),(R u90 Z1453 90)⟩,⟨(R u60 Z2261 60),(R (R Z7414 u16 16) u80 80),(R u60 Z2261 60),(R u60 Z2261 60)⟩,Z3454⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3760,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1015 u24 24),Z4905,(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z6781 u16 16) u24 24) u80 80),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2525 49),(R Z7505 u24 24),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z306,(R Z4032 u72 72),Z306,Z306⟩,⟨Z1147,(R Z5093 u102 102),Z1147,Z1147⟩,⟨Z1860,Z6869,Z1860,Z1860⟩,⟨(R u62 (R u56 Z2749 56) 62),(R Z7671 u24 24),(R u62 (R u56 Z2749 56) 62),(R u62 (R u56 Z2749 56) 62)⟩⟩,⟨⟨Z542,Z4254,Z542,Z542⟩,⟨Z1362,(R Z5364 u102 102),Z1362,Z1362⟩,⟨(R u106 Z2173 106),(R Z7172 u64 64),(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u127 Z3246 127),Z7808,(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩,⟨⟨(R Z745 u16 16),(R Z4734 u72 72),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1487 93),Z6114,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2302 45),(R (R (R Z7430 u16 16) u24 24) u80 80),(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3500⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3579,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z906,(R Z4768 u72 72),Z906,Z906⟩,⟨(R u93 Z1534 93),(R (R Z6326 u16 16) u80 80),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2359 109),(R (R Z7451 u16 16) u80 80),(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z176,Z3861,Z176,Z176⟩,⟨Z1035,Z4941,Z1035,Z1035⟩,⟨(R u103 Z1808 103),Z6810,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u49 Z2578 49),Z7580,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u1 Z408 1),Z4100,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1193,(R Z5159 u102 102),Z1193,Z1193⟩,⟨Z1943,(R (R Z6939 u16 16) u80 80),Z1943,Z1943⟩,⟨(R u56 Z2852 56),(R Z7729 u64 64),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z567,Z4345,Z567,Z567⟩,⟨Z1401,Z5459,Z1401,Z1401⟩,⟨Z2203,(R (R Z7298 u16 16) u80 80),Z2203,Z2203⟩,Z3335⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3639,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z954,(R Z4801 u72 72),Z954,Z954⟩,⟨(R u127 (R u93 Z1594 93) 127),Z6542,(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨Z2475,(R (R (R Z7467 u16 16) u64 64) u80 80),Z2475,Z2475⟩⟩,⟨⟨(R u65 Z226 65),(R Z3975 u72 72),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u93 Z1083 93),Z4991,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1830,Z6831,Z1830,Z1830⟩,⟨(R u113 Z2617 113),(R Z7626 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u106 Z492 106),Z4148,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R (R Z1253 u72 72) u120 120),Z5223,(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨(R (R u103 Z2024 103) u111 111),(R Z7021 u64 64),(R (R u103 Z2024 103) u111 111),(R (R u103 Z2024 103) u111 111)⟩,⟨(R u60 Z3009 60),(R Z7753 u64 64),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z601,Z4404,Z601,Z601⟩,⟨Z1430,(R Z5554 u102 102),Z1430,Z1430⟩,⟨(R Z2237 u111 111),(R (R Z7398 u16 16) u80 80),(R Z2237 u111 111),(R Z2237 u111 111)⟩,Z3397⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3718,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z991,(R Z4844 u72 72),Z991,Z991⟩,⟨Z1654,Z6745,Z1654,Z1654⟩,⟨(R u113 Z2511 113),(R (R Z7484 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z270,(R Z4008 u72 72),Z270,Z270⟩,⟨Z1131,Z5068,Z1131,Z1131⟩,⟨Z1848,(R Z6855 u64 64),Z1848,Z1848⟩,⟨(R u49 Z2694 49),(R Z7656 u24 24),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z522,Z4206,Z522,Z522⟩,⟨(R u90 Z1347 90),Z5313,(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨Z2083,(R Z7111 u24 24),Z2083,Z2083⟩,⟨(R (R u60 Z3073 60) u64 64),Z7780,(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4536,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1469 29),(R Z5755 u102 102),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u106 Z2270 106),(R (R Z7418 u16 16) u80 80),(R u106 Z2270 106),(R u106 Z2270 106)⟩,Z3460⟩⟩,⟨⟨⟨Z141,Z3764,Z141,Z141⟩,⟨Z1019,Z4910,Z1019,Z1019⟩,⟨Z1735,(R (R Z6785 u16 16) u80 80),Z1735,Z1735⟩,⟨(R u49 Z2529 49),(R Z7521 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z340,Z4054,Z340,Z340⟩,⟨(R Z1169 u24 24),Z5104,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1864,Z6875,Z1864,Z1864⟩,⟨(R (R Z2782 u120 120) u126 126),(R Z7679 u24 24),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨Z546,(R Z4277 u102 102),Z546,Z546⟩,⟨Z1374,(R Z5384 u102 102),Z1374,Z1374⟩,⟨(R u106 Z2177 106),(R (R Z7191 u16 16) u80 80),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u127 (R (R Z3260 u111 111) u125 125) 127),Z7818,(R u127 (R (R Z3260 u111 111) u125 125) 127),(R u127 (R (R Z3260 u111 111) u125 125) 127)⟩⟩,⟨⟨(R Z771 u80 80),(R Z4739 u72 72),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1493 93),(R (R Z6174 u16 16) u80 80),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R (R u45 Z2312 45) u61 61),(R (R Z7434 u16 16) u80 80),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3527,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4746 u72 72),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1502 29),(R (R Z6294 u16 16) u80 80),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2324 109),(R (R Z7439 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z158,Z3823,Z158,Z158⟩,⟨Z1024,Z4921,Z1024,Z1024⟩,⟨Z1754,(R (R Z6791 u16 16) u80 80),Z1754,Z1754⟩,⟨(R u113 Z2550 113),Z7552,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u103 Z346 103),Z4073,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1177,Z5128,Z1177,Z1177⟩,⟨Z1869,(R Z6883 u64 64),Z1869,Z1869⟩,⟨(R u56 Z2791 56),Z7689,(R u56 Z2791 56),(R u56 Z2791 56)⟩⟩,⟨⟨Z555,Z4296,Z555,Z555⟩,⟨Z1383,(R Z5422 u102 102),Z1383,Z1383⟩,⟨(R u106 Z2182 106),(R (R Z7200 u16 16) u80 80),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z3317,(R Z7831 u64 64),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3614,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u90 Z923 90),(R Z4774 u72 72),(R u90 Z923 90),(R u90 Z923 90)⟩,⟨(R u29 Z1564 29),Z6350,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2435,(R (R Z7456 u16 16) u80 80),Z2435,Z2435⟩⟩,⟨⟨Z187,Z3873,Z187,Z187⟩,⟨Z1040,Z4954,Z1040,Z1040⟩,⟨Z1819,(R Z6817 u64 64),Z1819,Z1819⟩,⟨(R u49 Z2590 49),(R Z7596 u64 64),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z455,Z4126,Z455,Z455⟩,⟨Z1199,Z5198,Z1199,Z1199⟩,⟨Z1949,(R (R (R Z6945 u16 16) u64 64) u80 80),Z1949,Z1949⟩,⟨(R u113 Z2921 113),Z7738,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z575,Z4351,Z575,Z575⟩,⟨Z1409,Z5494,Z1409,Z1409⟩,⟨Z2213,(R (R Z7303 u16 16) u80 80),Z2213,Z2213⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3647,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z962,(R Z4808 u72 72),Z962,Z962⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z6650 u64 64),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R (R Z2485 u80 80) u111 111),(R (R Z7472 u16 16) u80 80),(R (R Z2485 u80 80) u111 111),(R (R Z2485 u80 80) u111 111)⟩⟩,⟨⟨Z247,(R Z3982 u72 72),Z247,Z247⟩,⟨Z1114,Z5007,Z1114,Z1114⟩,⟨Z1835,Z6841,Z1835,Z1835⟩,⟨(R u60 (R u56 Z2646 56) 60),(R Z7643 u24 24),(R u60 (R u56 Z2646 56) 60),(R u60 (R u56 Z2646 56) 60)⟩⟩,⟨⟨(R u90 Z499 90),(R Z4156 u102 102),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R u93 (R u90 Z1281 90) 93),Z5230,(R u93 (R u90 Z1281 90) 93),(R u93 (R u90 Z1281 90) 93)⟩,⟨Z2030,(R (R (R Z7070 u16 16) u24 24) u80 80),Z2030,Z2030⟩,⟨(R u127 Z3044 127),(R Z7767 u64 64),(R u127 Z3044 127),(R u127 Z3044 127)⟩⟩,⟨⟨(R Z613 u80 80),(R Z4478 u102 102),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u90 Z1441 90),(R Z5663 u102 102),(R u90 Z1441 90),(R u90 Z1441 90)⟩,⟨(R u60 Z2248 60),(R (R Z7405 u16 16) u80 80),(R u60 Z2248 60),(R u60 Z2248 60)⟩,Z3420⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3733,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z999,(R (R Z4859 u72 72) u102 102),Z999,Z999⟩,⟨Z1659,(R Z6763 u64 64),Z1659,Z1659⟩,⟨(R u113 Z2517 113),(R Z7489 u24 24),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),(R (R Z4014 u72 72) u102 102),(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨Z1137,(R Z5079 u102 102),Z1137,Z1137⟩,⟨Z1853,Z6861,Z1853,Z1853⟩,⟨(R Z2731 u125 125),(R Z7664 u24 24),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z530,Z4216,Z530,Z530⟩,⟨(R u90 Z1354 90),Z5322,(R u90 Z1354 90),(R u90 Z1354 90)⟩,⟨(R u109 (R u106 Z2116 106) 109),Z7147,(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨(R (R u62 (R Z3179 u61 61) 62) u64 64),(R Z7790 u64 64),(R (R u62 (R Z3179 u61 61) 62) u64 64),(R (R u62 (R Z3179 u61 61) 62) u64 64)⟩⟩,⟨⟨Z714,(R Z4598 u102 102),Z714,Z714⟩,⟨(R u29 Z1475 29),Z5986,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u106 Z2281 106),(R (R (R Z7423 u16 16) u24 24) u80 80),(R u106 Z2281 106),(R u106 Z2281 106)⟩,Z3467⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3536,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4754 u72 72),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u62 (R u29 Z1509 29) 62),(R (R Z6306 u16 16) u80 80),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u45 Z2331 45),(R (R (R Z7443 u16 16) u64 64) u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z162,Z3829,Z162,Z162⟩,⟨Z1028,Z4926,Z1028,Z1028⟩,⟨(R Z1786 u39 39),Z6795,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2554 113),(R Z7569 u24 24),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z360,Z4079,Z360,Z360⟩,⟨Z1181,Z5138,Z1181,Z1181⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R Z6932 u16 16) u80 80),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u103 Z2829 103),Z7705,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z559,Z4326,Z559,Z559⟩,⟨Z1388,Z5444,Z1388,Z1388⟩,⟨(R u106 Z2186 106),(R Z7277 u64 64),(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨Z3321,(R Z7836 u64 64),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3618,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u90 Z929 90),(R Z4784 u72 72),(R u90 Z929 90),(R u90 Z929 90)⟩,⟨(R u93 Z1581 93),Z6426,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R Z2457 u16 16),(R (R (R Z7460 u16 16) u64 64) u80 80),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z191,Z3877,Z191,Z191⟩,⟨(R u29 Z1056 29),Z4961,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1823,(R Z6822 u24 24),Z1823,Z1823⟩,⟨(R u113 Z2604 113),Z7607,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z480 u26 26),Z4131,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1232,Z5208,Z1232,Z1232⟩,⟨(R u103 Z2007 103),(R (R Z6981 u24 24) u64 64),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨Z2946,Z7743,Z2946,Z2946⟩⟩,⟨⟨Z585,Z4378,Z585,Z585⟩,⟨Z1413,Z5526,Z1413,Z1413⟩,⟨Z2224,(R (R Z7342 u24 24) u64 64),Z2224,Z2224⟩,Z3375⟩⟩,⟨⟨⟨Z87,Z3656,Z87,Z87⟩,⟨Z979,(R (R Z4817 u72 72) u102 102),Z979,Z979⟩,⟨Z1637,(R (R Z6716 u16 16) u80 80),Z1637,Z1637⟩,⟨(R u49 Z2497 49),(R (R Z7476 u16 16) u80 80),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z255,(R Z3990 u72 72),Z255,Z255⟩,⟨(R Z1119 u24 24),Z5058,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1839,(R Z6847 u64 64),Z1839,Z1839⟩,⟨(R (R Z2675 u120 120) u124 124),(R Z7649 u24 24),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨(R u106 Z503 106),Z4170,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R u90 Z1335 90),Z5253,(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R u56 Z2046 56),(R (R Z7074 u16 16) u80 80),(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨(R u60 Z3056 60),Z7771,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R Z617 u80 80),(R Z4517 u102 102),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1447,Z5693,Z1447,Z1447⟩,⟨(R u60 Z2252 60),(R (R (R Z7411 u16 16) u24 24) u80 80),(R u60 Z2252 60),(R u60 Z2252 60)⟩,Z3434⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3756,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1009,(R (R Z4871 u72 72) u102 102),Z1009,Z1009⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6778 u64 64),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2522,Z7496,Z2522,Z2522⟩⟩,⟨⟨Z300,(R Z4028 u72 72),Z300,Z300⟩,⟨Z1144,Z5090,Z1144,Z1144⟩,⟨Z1857,Z6866,Z1857,Z1857⟩,⟨(R u62 (R u56 Z2745 56) 62),(R Z7668 u24 24),(R u62 (R u56 Z2745 56) 62),(R u62 (R u56 Z2745 56) 62)⟩⟩,⟨⟨Z536,Z4231,Z536,Z536⟩,⟨(R u90 Z1358 90),Z5357,(R u90 Z1358 90),(R u90 Z1358 90)⟩,⟨(R u106 Z2166 106),(R Z7157 u64 64),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u62 (R Z3183 u61 61) 62),Z7798,(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩,⟨⟨(R Z721 u80 80),(R Z4603 u102 102),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1484 93),Z6058,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2297 45),(R (R (R Z7427 u16 16) u24 24) u80 80),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3559,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z883,(R (R Z4759 u72 72) u102 102),Z883,Z883⟩,⟨(R u93 Z1529 93),(R (R Z6318 u16 16) u80 80),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2338 45),(R (R Z7447 u16 16) u80 80),(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z166,Z3858,Z166,Z166⟩,⟨Z1032,Z4932,Z1032,Z1032⟩,⟨(R Z1791 u39 39),(R Z6805 u64 64),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2558 113),(R Z7576 u24 24),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R Z4087 u102 102),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1186,(R Z5148 u102 102),Z1186,Z1186⟩,⟨Z1936,(R (R Z6936 u16 16) u80 80),Z1936,Z1936⟩,⟨(R u56 Z2841 56),Z7712,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z563,(R Z4334 u102 102),Z563,Z563⟩,⟨Z1394,Z5454,Z1394,Z1394⟩,⟨Z2197,(R (R (R Z7295 u16 16) u24 24) u80 80),Z2197,Z2197⟩,⟨Z3328,(R Z7847 u64 64),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3633,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z944,(R Z4793 u72 72),Z944,Z944⟩,⟨(R u93 Z1591 93),Z6506,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R (R Z2461 u16 16) u64 64),(R (R Z7464 u16 16) u80 80),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩⟩,⟨⟨(R u1 Z195 1),(R Z3938 u102 102),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1076 93),(R Z4970 u102 102),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1827,(R Z6826 u24 24),Z1827,Z1827⟩,⟨(R u113 Z2614 113),(R Z7617 u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u90 Z488 90),Z4143,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R (R Z1250 u72 72) u120 120),(R Z5213 u102 102),(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨(R u103 Z2015 103),Z7013,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u106 (R u90 Z2992 90) 106),Z7748,(R u106 (R u90 Z2992 90) 106),(R u106 (R u90 Z2992 90) 106)⟩⟩,⟨⟨Z594,Z4399,Z594,Z594⟩,⟨Z1421,Z5537,Z1421,Z1421⟩,⟨Z2231,Z7372,Z2231,Z2231⟩,Z3392⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3675,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z986,(R Z4839 u72 72),Z986,Z986⟩,⟨Z1647,(R Z6736 u24 24),Z1647,Z1647⟩,⟨(R u113 Z2508 113),(R (R Z7481 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z262,(R Z4002 u72 72),Z262,Z262⟩,⟨Z1125,Z5063,Z1125,Z1125⟩,⟨Z1845,Z6851,Z1845,Z1845⟩,⟨(R (R Z2679 u120 120) u124 124),(R Z7653 u24 24),(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩,⟨⟨Z518,Z4194,Z518,Z518⟩,⟨(R u90 Z1344 90),(R Z5268 u102 102),(R u90 Z1344 90),(R u90 Z1344 90)⟩,⟨(R u56 Z2050 56),(R (R Z7080 u16 16) u80 80),(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨(R u60 Z3067 60),Z7776,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4533,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1456,(R Z5719 u102 102),Z1456,Z1456⟩,⟨(R u60 Z2262 60),(R (R Z7415 u16 16) u80 80),(R u60 Z2262 60),(R u60 Z2262 60)⟩,Z3455⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3761,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1016,Z4906,Z1016,Z1016⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6782 u16 16) u80 80),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2526 49),(R Z7506 u24 24),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z308,Z4050,Z308,Z308⟩,⟨Z1148,Z5096,Z1148,Z1148⟩,⟨Z1861,Z6872,Z1861,Z1861⟩,⟨(R u56 Z2750 56),(R (R Z7672 u24 24) u64 64),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z543,Z4258,Z543,Z543⟩,⟨Z1368,Z5367,Z1368,Z1368⟩,⟨(R u106 Z2174 106),(R (R Z7173 u16 16) u80 80),(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u127 Z3255 127),Z7809,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R Z746 u16 16),(R Z4735 u72 72),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1489 93),Z6126,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2303 45),(R (R (R Z7431 u16 16) u24 24) u80 80),(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3501⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3589,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z907 u26 26),(R Z4769 u72 72),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1553,(R (R Z6330 u16 16) u80 80),Z1553,Z1553⟩,⟨(R u109 (R u106 Z2362 106) 109),(R (R (R Z7452 u16 16) u64 64) u80 80),(R u109 (R u106 Z2362 106) 109),(R u109 (R u106 Z2362 106) 109)⟩⟩,⟨⟨Z177,Z3863,Z177,Z177⟩,⟨Z1036,Z4942,Z1036,Z1036⟩,⟨(R u103 Z1809 103),Z6811,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u49 Z2579 49),Z7582,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u65 Z434 65),Z4103,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1195,(R Z5160 u102 102),Z1195,Z1195⟩,⟨Z1945,(R (R Z6940 u16 16) u80 80),Z1945,Z1945⟩,⟨(R (R u56 (R Z2864 u24 24) 56) u64 64),Z7733,(R (R u56 (R Z2864 u24 24) 56) u64 64),(R (R u56 (R Z2864 u24 24) 56) u64 64)⟩⟩,⟨⟨Z568,Z4346,Z568,Z568⟩,⟨Z1404,(R Z5464 u102 102),Z1404,Z1404⟩,⟨Z2209,(R (R Z7299 u16 16) u80 80),Z2209,Z2209⟩,Z3337⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3641,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z957,(R Z4802 u72 72),Z957,Z957⟩,⟨(R u127 (R u93 Z1595 93) 127),Z6546,(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨Z2478,(R (R Z7468 u16 16) u80 80),Z2478,Z2478⟩⟩,⟨⟨(R u65 Z227 65),(R Z3976 u72 72),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u93 Z1088 93),(R Z4993 u102 102),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1831,Z6832,Z1831,Z1831⟩,⟨Z2628,(R Z7635 u24 24),Z2628,Z2628⟩⟩,⟨⟨(R u106 (R u90 Z495 90) 106),Z4151,(R u106 (R u90 Z495 90) 106),(R u106 (R u90 Z495 90) 106)⟩,⟨Z1254,Z5224,Z1254,Z1254⟩,⟨(R (R u103 Z2025 103) u111 111),(R (R Z7053 u16 16) u80 80),(R (R u103 Z2025 103) u111 111),(R (R u103 Z2025 103) u111 111)⟩,⟨(R u127 Z3037 127),Z7754,(R u127 Z3037 127),(R u127 Z3037 127)⟩⟩,⟨⟨Z605,Z4470,Z605,Z605⟩,⟨(R u60 Z1431 60),Z5572,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R Z2238 u111 111),(R (R (R Z7399 u16 16) u24 24) u80 80),(R Z2238 u111 111),(R Z2238 u111 111)⟩,Z3399⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3719,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z992,(R Z4849 u72 72),Z992,Z992⟩,⟨(R Z1655 u80 80),Z6746,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2513 113),(R (R (R Z7485 u16 16) u64 64) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z281,(R Z4009 u72 72),Z281,Z281⟩,⟨Z1133,Z5073,Z1133,Z1133⟩,⟨Z1849,Z6856,Z1849,Z1849⟩,⟨(R u113 Z2708 113),(R Z7657 u24 24),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z524,Z4210,Z524,Z524⟩,⟨(R u90 Z1348 90),Z5315,(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨(R u45 Z2095 45),(R Z7115 u24 24),(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R (R u60 Z3074 60) u64 64),(R Z7781 u64 64),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨Z671,(R Z4555 u102 102),Z671,Z671⟩,⟨(R u29 Z1470 29),(R Z5802 u102 102),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u106 Z2272 106),(R (R Z7419 u16 16) u80 80),(R u106 Z2272 106),(R u106 Z2272 106)⟩,Z3462⟩⟩,⟨⟨⟨Z146,Z3765,Z146,Z146⟩,⟨Z1020,Z4911,Z1020,Z1020⟩,⟨(R Z1736 u42 42),(R (R Z6786 u16 16) u80 80),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u49 Z2530 49),(R Z7530 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u103 Z341 103),Z4055,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R Z1170 u24 24),Z5105,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1865,(R Z6877 u64 64),Z1865,Z1865⟩,⟨(R (R (R Z2784 u102 102) u120 120) u126 126),(R (R Z7681 u24 24) u64 64),(R (R (R Z2784 u102 102) u120 120) u126 126),(R (R (R Z2784 u102 102) u120 120) u126 126)⟩⟩,⟨⟨Z547,(R Z4278 u102 102),Z547,Z547⟩,⟨Z1375,(R Z5385 u102 102),Z1375,Z1375⟩,⟨(R u106 Z2178 106),(R (R Z7194 u16 16) u80 80),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u127 (R (R Z3261 u111 111) u125 125) 127),Z7821,(R u127 (R (R Z3261 u111 111) u125 125) 127),(R u127 (R (R Z3261 u111 111) u125 125) 127)⟩⟩,⟨⟨(R (R Z772 u80 80) u111 111),(R Z4740 u72 72),(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨(R u93 Z1494 93),Z6190,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2314 109),(R (R Z7435 u16 16) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3508⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31240 ok31240)
