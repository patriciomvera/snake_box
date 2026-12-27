import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1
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
private def s35529 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375377) (lf 127553281785876) (lf 57349)) (node (lf 1351717) (lf 107212987826206) (lf 1351717) (lf 1351717)) (node (lf 2056383) (lf 7379472332187444281368) (lf 2056383) (lf 2056383)) (node (lf 8389369933) (lf 8265006136212335362102) (lf 8389369933) (lf 8389369933))) (node (node (lf 1122313) (lf 3440961) (lf 129755660517446) (lf 1122313)) (node (lf 128104447385737) (lf 963869282075574307) (lf 128104447385737) (lf 128104447385737)) (node (lf 11953940561512800755778) (lf 7084324430306089467934) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 1892455) (lf 140754333794312) (lf 1892455) (lf 1892455))) (node (node (lf 11745222791) (lf 3285391) (lf 1098979471933505592) (lf 11745222791)) (node (lf 12886327468) (lf 1008923977362178134) (lf 12886327468) (lf 12886327468)) (node (lf 1044949476249747592) (lf 8264952085320225423400) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 1135037413930598572) (lf 1130533261190987832) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 100615985488007) (lf 734173610880778264) (lf 100615985488007) (lf 100615985488007)) (node (lf 135801968418983) (lf 95665028186128) (lf 135801968418983) (lf 135801968418983)) (node (lf 15101206729) (lf 963864885774172204) (lf 15101206729) (lf 15101206729)) (node (lf 7986913385) (lf 7674674271766769500168) (lf 7986913385) (lf 7986913385)))) (node (node (node (lf 1335435) (lf 3408159) (lf 7305739397988488773654) (lf 1335435)) (node (lf 8412526040113556504708) (lf 810742501865848876) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12685058221) (lf 7084360455804573614104) (lf 12685058221) (lf 12685058221)) (node (lf 12986944728738600517712) (lf 1135007169977909302) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 110511187370119) (lf 3342663) (lf 129757942218856) (lf 110511187370119)) (node (lf 59926403964965) (lf 963870386754863158) (lf 59926403964965) (lf 59926403964965)) (node (lf 15503794375) (lf 7084360459103108497438) (lf 15503794375) (lf 15503794375)) (node (lf 16040911047) (lf 10066550806) (lf 16040911047) (lf 16040911047))) (node (node (lf 12013723795) (lf 3187075) (lf 1153030369411907652) (lf 12013723795)) (node (lf 64324987412517) (lf 138546787516483) (lf 64324987412517) (lf 64324987412517)) (node (lf 100344827939109294114947084) (lf 7896107275837910876200) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 62129856946257) (lf 1130531063778312272) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 48932092846103) (lf 878307490654584856) (lf 48932092846103) (lf 48932092846103)) (node (lf 35737953558569) (lf 1135007169977434128) (lf 35737953558569) (lf 35737953558569)) (node (lf 1761367) (lf 8264961095818015064110) (lf 1761367) (lf 1761367)) (node (lf 2056435) (lf 1044909887320686600) (lf 2056435) (lf 2056435)))) (node (node (node (lf 9463472261) (lf 3457321) (lf 135250937036836) (lf 9463472261)) (node (lf 8486322021408760414342) (lf 1135001672419401772) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 516127) (lf 8265006119719660945432) (lf 516127) (lf 516127)) (node (lf 1990885) (lf 8265060189303468556360) (lf 1990885) (lf 1990885))) (node (node (lf 11476787339) (lf 3539287) (lf 1153012775078117412) (lf 11476787339)) (node (lf 15906218125) (lf 1008913531800387648) (lf 15906218125) (lf 15906218125)) (node (lf 48933166964745) (lf 8265006123018195828766) (lf 48933166964745) (lf 48933166964745)) (node (lf 128108541542568) (lf 16846258284) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 99516071190661) (lf 89620398407696) (lf 9076843033735778336848) (lf 99516071190661)) (node (lf 101716973625493) (lf 774706000279355408) (lf 101716973625493) (lf 101716973625493)) (node (lf 14027415751) (lf 7895990184446622285868) (lf 14027415751) (lf 14027415751)) (node (lf 9224480056519836713138) (lf 76974940848136) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 101165338640532) (lf 1134990677303123992) (lf 101165338640532) (lf 101165338640532)) (node (lf 94298575369917379513745432) (lf 117655261069328) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 999917328870719638) (lf 963865985285799982) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 210014640652350) (lf 9395961868) (lf 210014640652350) (lf 210014640652350)))) (node (node (node (lf 2617368583) (lf 3424565) (lf 129754720993336) (lf 2617368583)) (node (lf 10920940896786378424328) (lf 1008913530592428078) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 17248559295) (lf 9298167903037351002136) (lf 17248559295) (lf 17248559295)) (node (lf 7852630117) (lf 9298167937122211463254) (lf 7852630117) (lf 7852630117))) (node (node (lf 112711552835717) (lf 3162467) (lf 1153049059096592422) (lf 112711552835717)) (node (lf 16040452267) (lf 1135017068199903304) (lf 16040452267) (lf 16040452267)) (node (lf 99135754527527676485877768) (lf 9298167906335885885470) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 68727060930661) (lf 1130537657895387172) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 47830836371463) (lf 109955995164688) (lf 47830836371463) (lf 47830836371463)) (node (lf 65424767508503) (lf 783720896249823248) (lf 65424767508503) (lf 65424767508503)) (node (lf 1712209) (lf 819749697698054188) (lf 1712209) (lf 1712209)) (node (lf 2023543) (lf 130851011411976) (lf 2023543) (lf 2023543))) (node (node (lf 10551960982613777399822) (lf 900806791725080606) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 516157) (lf 9297870665461944008728) (lf 516157) (lf 516157)) (node (lf 778333) (lf 8265042163909842763828) (lf 778333) (lf 778333)) (node (lf 3350935) (lf 9530179598) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 548883) (lf 3490065) (lf 135249863294996) (lf 548883)) (node (lf 88253503491431971867082756) (lf 783718705078321192) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1126004373065187498) (lf 774702706307989528) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 6510338079) (lf 8265042165009354391606) (lf 6510338079) (lf 6510338079))) (node (node (lf 13745036271621) (lf 3547567) (lf 127557308317776) (lf 13745036271621)) (node (lf 8560118005452542083208) (lf 1008905279020490804) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 11953940561512599404548) (lf 8264916051025648255006) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7986864231) (lf 1130484879860072462) (lf 7986864231) (lf 7986864231))) (node (node (lf 44531361898509) (lf 3441009) (lf 9003056044246666379320) (lf 44531361898509)) (node (lf 3691421747) (lf 117660831318102) (lf 3691421747) (lf 3691421747)) (node (lf 1679563) (lf 7379517376979811090472) (lf 1679563) (lf 1679563)) (node (lf 1957999) (lf 140754334187576) (lf 1957999) (lf 1957999))) (node (node (lf 6715326495144419672198) (lf 774708756306296856) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 135801968320663) (lf 900818886352863248) (lf 135801968320663) (lf 135801968320663)) (node (lf 1990867) (lf 1135001672419770412) (lf 1990867) (lf 1990867)) (node (lf 7986815033) (lf 1153022668803866632) (lf 7986815033) (lf 7986815033)))) (node (node (node (lf 1089541) (lf 3522847) (lf 1153022669743390742) (lf 1089541)) (node (lf 88858040197222780681601030) (lf 878307491996762156) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 16980091053) (lf 810731503327019032) (lf 16980091053) (lf 16980091053)) (node (lf 1585320401323098192) (lf 900825486107148352) (lf 1585320401323098192) (lf 1585320401323098192))) (node (node (lf 756688309476966532) (lf 3244363) (lf 17181769832) (lf 756688309476966532)) (node (lf 11068532865973856059428) (lf 1135007172595253302) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 14430036103) (lf 810734801861902366) (lf 14430036103) (lf 14430036103)) (node (lf 15503777959) (lf 16845668388) (lf 15503777959) (lf 15503777959))) (node (node (lf 10182836929063844724740) (lf 3416479) (lf 1153052359644790852) (lf 10182836929063844724740)) (node (lf 64325255864341) (lf 774702701744422928) (lf 64325255864341) (lf 64325255864341)) (node (lf 130306155323595) (lf 7896125290236420390952) (lf 130306155323595) (lf 130306155323595)) (node (lf 1657386792662171752) (lf 138004682096728) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 48932092846089) (lf 918817891968114712) (lf 48932092846089) (lf 48932092846089)) (node (lf 3825655849) (lf 1008911876090232848) (lf 3825655849) (lf 3825655849)) (node (lf 65426915254295) (lf 7896071250339426730030) (lf 65426915254295) (lf 65426915254295)) (node (lf 1711436585663037500) (lf 8707908112678497615880) (lf 1711436585663037500) (lf 1711436585663037500)))) (node (node (node (lf 10000375941) (lf 3391789) (lf 114360350015526) (lf 10000375941)) (node (lf 22542605918217) (lf 864786796906020910) (lf 22542605918217) (lf 22542605918217)) (node (lf 12819292335) (lf 7896107267041817853976) (lf 12819292335) (lf 12819292335)) (node (lf 1990887) (lf 963880278936961096) (lf 1990887) (lf 1990887))) (node (node (lf 1155085) (lf 3440987) (lf 1153029267752779812) (lf 1155085)) (node (lf 1433647) (lf 1135012670153392192) (lf 1433647) (lf 1433647)) (node (lf 44535120437257) (lf 7896107270340352737310) (lf 44535120437257) (lf 44535120437257)) (node (lf 128108407095464) (lf 16846323828) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 1220741) (lf 107212987154448) (lf 140753058463832) (lf 1220741)) (node (lf 134702859460757) (lf 900806791724777488) (lf 134702859460757) (lf 134702859460757)) (node (lf 14027382927) (lf 6715425585324827770924) (lf 14027382927) (lf 14027382927)) (node (lf 8389566565) (lf 82472499068936) (lf 8389566565) (lf 8389566565))) (node (node (lf 253979) (lf 774708756708950046) (lf 253979) (lf 253979)) (node (lf 106115288719529) (lf 138546787516432) (lf 106115288719529) (lf 106115288719529)) (node (lf 9076798001593970114710) (lf 1135002771931398190) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 141304224555201) (lf 135249326424076) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 4765048839) (lf 3473719) (lf 17181376568) (lf 4765048839)) (node (lf 128104447402149) (lf 107214061568046) (lf 128104447402149) (lf 128104447402149)) (node (lf 17248559289) (lf 6641584558137745408030) (lf 17248559289) (lf 17248559289)) (node (lf 7852564517) (lf 16845438984) (lf 7852564517) (lf 7852564517))) (node (node (lf 17043571204107) (lf 3342691) (lf 8560172056890246201400) (lf 17043571204107)) (node (lf 12819226767) (lf 963882476215304259) (lf 12819226767) (lf 12819226767)) (node (lf 110514274869385) (lf 7895981175048344272936) (lf 110514274869385) (lf 110514274869385)) (node (lf 62129722466349) (lf 1130512369261789222) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 87421443301523) (lf 112163272884240) (lf 87421443301523) (lf 87421443301523)) (node (lf 93696104730989123407855654) (lf 900814488306286608) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 62128917192781) (lf 8265006130714777223212) (lf 62128917192781) (lf 62128917192781)) (node (lf 974903) (lf 6125057697579801018376) (lf 974903) (lf 974903))) (node (node (lf 122056462221454) (lf 918841536971112478) (lf 122056462221454) (lf 122056462221454)) (node (lf 516147) (lf 6715371531134182948888) (lf 516147) (lf 516147)) (node (lf 778315) (lf 8265060178308352278580) (lf 778315) (lf 778315)) (node (lf 3514795) (lf 17181032462) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1204357) (lf 3162391) (lf 101165136543766) (lf 1204357)) (node (lf 99517413531813) (lf 878307491728326696) (lf 99517413531813) (lf 99517413531813)) (node (lf 8389140541) (lf 7084333434206809341976) (lf 8389140541) (lf 8389140541)) (node (lf 15101321431) (lf 8265060179407863906358) (lf 15101321431) (lf 15101321431))) (node (node (lf 40134926082057) (lf 3260741) (lf 135253889826896) (lf 40134926082057)) (node (lf 90068884478223274941366282) (lf 1135006070465912884) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8412634141899923931268) (lf 6715398556030482104350) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7986798631) (lf 1130504671472320532) (lf 7986798631) (lf 7986798631))) (node (node (lf 10035389073414974177288) (lf 3539313) (lf 1153051259327840312) (lf 10035389073414974177288)) (node (lf 12148170899) (lf 123152819290147) (lf 12148170899) (lf 12148170899)) (node (lf 1663115) (lf 819747498674798632) (lf 1663115) (lf 1663115)) (node (lf 7584210991) (lf 1130531062973005892) (lf 7584210991) (lf 7584210991))) (node (node (lf 7896026205551489900678) (lf 810737553325326360) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 9076626847213796245654) (lf 98963563118608) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14161584277) (lf 7527082325669036064814) (lf 14161584277) (lf 14161584277)) (node (lf 7852466233) (lf 1153029265873731592) (lf 7852466233) (lf 7852466233)))) (node (node (node (lf 4630585349) (lf 3309861) (lf 107763145932836) (lf 4630585349)) (node (lf 88859811120685952352403462) (lf 963864889196724268) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 4362592303) (lf 7527091320773662916632) (lf 4362592303) (lf 4362592303)) (node (lf 17181712606) (lf 918839884616663104) (lf 17181712606) (lf 17181712606))) (node (node (lf 900812294652502150) (lf 3457357) (lf 134156391448686) (lf 900812294652502150)) (node (lf 11611234469) (lf 918839888039215168) (lf 11611234469) (lf 11611234469)) (node (lf 44535120453701) (lf 7527091324072197799966) (lf 44535120453701) (lf 44535120453701)) (node (lf 7047258185) (lf 13153894427) (lf 7047258185) (lf 7047258185))) (node (node (lf 99516071190675) (lf 3539325) (lf 8560226107782356140102) (lf 99516071190675)) (node (lf 93091568025198314593337364) (lf 864774695634010128) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 114912724033677) (lf 8265105207707556298792) (lf 114912724033677) (lf 114912724033677)) (node (lf 7986913395) (lf 1130534363923857512) (lf 7986913395) (lf 7986913395))) (node (node (lf 10330573028832560988168) (lf 963877532842246168) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 4362543157) (lf 1008916274136809488) (lf 4362543157) (lf 4362543157)) (node (lf 103367511432038939215151126) (lf 8265042160611307880494) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 141304224653501) (lf 1153055654153191432) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 13221666949) (lf 3522861) (lf 134151559610406) (lf 13221666949)) (node (lf 57727112241161) (lf 900815587818102830) (lf 57727112241161) (lf 57727112241161)) (node (lf 1581121) (lf 7896125281440327368728) (lf 1581121) (lf 1581121)) (node (lf 1925315) (lf 1135017065582559304) (lf 1925315) (lf 1925315))) (node (node (lf 42334217707533) (lf 3318163) (lf 7674674288259443916838) (lf 42334217707533)) (node (lf 61026049777679) (lf 918844288233209928) (lf 61026049777679) (lf 61026049777679)) (node (lf 57730333810761) (lf 7896125284738862252062) (lf 57730333810761) (lf 57730333810761)) (node (lf 15906726091) (lf 2097403) (lf 15906726091) (lf 15906726091))) (node (node (lf 17044108140563) (lf 95662008287248) (lf 1153052362060709992) (lf 17044108140563)) (node (lf 9002857885867424759956) (lf 86868935032848) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14966907023) (lf 7896017206044386557996) (lf 14966907023) (lf 14966907023)) (node (lf 16980549875) (lf 91268592222216) (lf 16980549875) (lf 16980549875))) (node (node (lf 1212556) (lf 878297595452440606) (lf 1212556) (lf 1212556)) (node (lf 101716973658265) (lf 6641539518842936737816) (lf 101716973658265) (lf 101716973658265)) (node (lf 5973401673) (lf 819754095744565300) (lf 5973401673) (lf 5973401673)) (node (lf 141304157438144) (lf 82472901722126) (lf 141304157438144) (lf 141304157438144)))) (node (node (node (lf 13355786375) (lf 3391803) (lf 127556503011396) (lf 13355786375)) (node (lf 101716168335497) (lf 864790095440904244) (lf 101716168335497) (lf 101716168335497)) (node (lf 614467) (lf 7527028273677414498334) (lf 614467) (lf 614467)) (node (lf 15638241477) (lf 1130512367248523272) (lf 15638241477) (lf 15638241477))) (node (node (lf 25840603766799) (lf 3309929) (lf 1153030368606601272) (lf 25840603766799)) (node (lf 131403384938639) (lf 1008918479804039244) (lf 131403384938639) (lf 131403384938639)) (node (lf 128107132035269) (lf 7527055300772736909352) (lf 128107132035269) (lf 128107132035269)) (node (lf 110016824881924623630630988) (lf 1130534359494672422) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 100615985504407) (lf 123151745310736) (lf 100615985504407) (lf 100615985504407)) (node (lf 135802102669491) (lf 94565516541968) (lf 135802102669491) (lf 135802102669491)) (node (lf 53331750363153) (lf 7896107278036934131756) (lf 53331750363153) (lf 53331750363153)) (node (lf 7986667575) (lf 8781388844198808289288) (lf 7986667575) (lf 7986667575))) (node (node (lf 303139) (lf 963877533244899358) (lf 303139) (lf 303139)) (node (lf 417819) (lf 7895963151853741735960) (lf 417819) (lf 417819)) (node (lf 1827019) (lf 963869283820683316) (lf 1827019) (lf 1827019)) (node (lf 3293449) (lf 82473304375316) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1204359) (lf 3424537) (lf 130851950936086) (lf 1204359)) (node (lf 6641602578041397330052) (lf 1008913530189774888) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12953559221) (lf 8264925054926368129048) (lf 12953559221) (lf 12953559221)) (node (lf 14967038111) (lf 963870383332311094) (lf 14967038111) (lf 14967038111))) (node (node (lf 79791760605869319544422404) (lf 3211591) (lf 15972810840) (lf 79791760605869319544422404)) (node (lf 11745452171) (lf 900819985864507427) (lf 11745452171) (lf 11745452171)) (node (lf 12027736542807803314182) (lf 7895990176750040891422) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16577798375) (lf 1130531059751780372) (lf 16577798375) (lf 16577798375))) (node (node (lf 1543675923) (lf 3408249) (lf 1153055657374416952) (lf 1543675923)) (node (lf 8929043885775664726162) (lf 1135030262339436640) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 59928551661581) (lf 7896071247040891846696) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040943791) (lf 1130534361642156102) (lf 16040943791) (lf 16040943791))) (node (node (lf 31337759301653) (lf 819738699561877528) (lf 31337759301653) (lf 31337759301653)) (node (lf 35737953558581) (lf 918834384642424848) (lf 35737953558581) (lf 35737953558581)) (node (lf 14094467220) (lf 9297969756748374245422) (lf 14094467220) (lf 14094467220)) (node (lf 1693418338862694456) (lf 8707754990291166740488) (lf 1693418338862694456) (lf 1693418338862694456)))) (node (node (node (lf 2483200005) (lf 3260711) (lf 127554355527716) (lf 2483200005)) (node (lf 127005875364007) (lf 1008913530458210348) (lf 127005875364007) (lf 127005875364007)) (node (lf 4228309023) (lf 9297978751853001097240) (lf 4228309023) (lf 4228309023)) (node (lf 843843) (lf 9298122889031309770816) (lf 843843) (lf 843843))) (node (node (lf 2885804043) (lf 3359063) (lf 17181868148) (lf 2885804043)) (node (lf 11611185293) (lf 963877535526600768) (lf 11611185293) (lf 11611185293)) (node (lf 48933703852103) (lf 9297978755151535980574) (lf 48933703852103) (lf 48933703852103)) (node (lf 7047028777) (lf 13959299099) (lf 7047028777) (lf 7047028777))) (node (node (lf 12147925139) (lf 3441023) (lf 8707908146763358076998) (lf 12147925139)) (node (lf 134702322573477) (lf 1008889885857349648) (lf 134702322573477) (lf 134702322573477)) (node (lf 936861435992506508) (lf 9298167911833444024360) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 16443662515) (lf 1130534364192292972) (lf 16443662515) (lf 16443662515))) (node (node (lf 101715094462601) (lf 89620399128600) (lf 101715094462601) (lf 101715094462601)) (node (lf 35737953443865) (lf 1008918473160097808) (lf 35737953443865) (lf 35737953443865)) (node (lf 118211661586583) (lf 8265060175009817395246) (lf 118211661586583) (lf 118211661586583)) (node (lf 1153060609606910140) (lf 101164465455116) (lf 1153060609606910140) (lf 1153060609606910140)))) (node (node (node (lf 1543577607) (lf 3506479) (lf 108863999754296) (lf 1543577607)) (node (lf 57728185999369) (lf 963865988708352046) (lf 57728185999369) (lf 57728185999369)) (node (lf 175926223028284) (lf 8265105198911463276568) (lf 175926223028284) (lf 175926223028284)) (node (lf 8929278100447367282850) (lf 1008918474234003532) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 11610988683) (lf 3473761) (lf 1153029267886997542) (lf 11610988683)) (node (lf 11142328850567594852366) (lf 1008916274136809539) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 99135754527527676485877828) (lf 8265105202209998159902) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 68727060930667) (lf 1130512369127571492) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 47830836387863) (lf 100060054863888) (lf 1153052362329145452) (lf 47830836387863)) (node (lf 1499191) (lf 918826688060915728) (lf 1499191) (lf 1499191)) (node (lf 1071971074081079438) (lf 7379517379178834346028) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 139104664461493) (lf 114358336749576) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1302559) (lf 819741998096760862) (lf 1302559) (lf 1302559)) (node (lf 864792845495992472) (lf 7526983234382605828120) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 53332287234073) (lf 8265006135112823734324) (lf 53332287234073) (lf 53332287234073)) (node (lf 3195139) (lf 101164599672846) (lf 3195139) (lf 3195139)))) (node (node (node (lf 11208417415) (lf 3522875) (lf 17181474884) (lf 11208417415)) (node (lf 11342749833) (lf 900818892459933748) (lf 11342749833) (lf 11342749833)) (node (lf 1663171) (lf 9297915704756752678942) (lf 1663171) (lf 1663171)) (node (lf 15906676901) (lf 1130533257969762312) (lf 15906676901) (lf 15906676901))) (node (node (lf 10671480971) (lf 3309933) (lf 9076734934150581715000) (lf 10671480971)) (node (lf 12953444521) (lf 1135019267223158860) (lf 12953444521) (lf 12953444521)) (node (lf 1044949476249747652) (lf 7084360464600666636328) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 139104127590605) (lf 1130512370469748792) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 118209782161559) (lf 13087146000) (lf 118209782161559) (lf 118209782161559)) (node (lf 101717107859607) (lf 900815587817930768) (lf 101717107859607) (lf 101717107859607)) (node (lf 12396716465226405969936) (lf 8265060173910305767468) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 135805928259766) (lf 8560036922513145774088) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 1351843) (lf 1008913529518686238) (lf 1351843) (lf 1351843)) (node (lf 1548459) (lf 6420241640352802766872) (lf 1548459) (lf 1548459)) (node (lf 2056395) (lf 1135006070466281524) (lf 2056395) (lf 2056395)) (node (lf 3326221) (lf 107762072190996) (lf 3326221) (lf 3326221)))))) (node (node (node (node (node (lf 90117) (lf 3408145) (lf 129752305074196) (lf 90117)) (node (lf 29140078370853) (lf 1134996726899245086) (lf 29140078370853) (lf 29140078370853)) (node (lf 1466539) (lf 7527046284777389129752) (lf 1466539) (lf 1466539)) (node (lf 1826911) (lf 864791191529979958) (lf 1826911) (lf 1826911))) (node (node (lf 13745036271623) (lf 3473729) (lf 135253218738246) (lf 13745036271623)) (node (lf 12416524425) (lf 963869287243235380) (lf 12416524425) (lf 12416524425)) (node (lf 11953832472922519257092) (lf 7379472335485979164702) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 7449944167) (lf 1130484879725854732) (lf 7449944167) (lf 7449944167))) (node (node (lf 11745353871) (lf 3342703) (lf 1107986671322464312) (lf 11745353871)) (node (lf 12886327464) (lf 117655261069347) (lf 12886327464) (lf 12886327464)) (node (lf 1044949476249731208) (lf 810740299420041256) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 1067481769849749676) (lf 1130534360702631992) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 118208171532423) (lf 711652308504789016) (lf 118208171532423) (lf 118208171532423)) (node (lf 135801968418967) (lf 1135002771930857488) (lf 135801968418967) (lf 135801968418967)) (node (lf 123709085556937) (lf 9298122878036193493036) (lf 123709085556937) (lf 123709085556937)) (node (lf 7986913369) (lf 828737104132898824) (lf 7986913369) (lf 7986913369)))) (node (node (node (lf 1597579) (lf 3440927) (lf 828744800714293270) (lf 1597579)) (node (lf 1368103) (lf 819749701120606252) (lf 1368103) (lf 1368103)) (node (lf 1548469) (lf 7527082313574408159256) (lf 1548469) (lf 1548469)) (node (lf 1585320401457348696) (lf 7527172407557188288576) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 92919001325701) (lf 3424585) (lf 130857453863016) (lf 92919001325701)) (node (lf 59927477723173) (lf 963870381587324982) (lf 59927477723173) (lf 59927477723173)) (node (lf 13490512007) (lf 7379508364282998194206) (lf 13490512007) (lf 13490512007)) (node (lf 16040911015) (lf 1130512368188047382) (lf 16040911015) (lf 16040911015))) (node (node (lf 14161207443) (lf 3219847) (lf 1153035866970128452) (lf 14161207443)) (node (lf 64324987412501) (lf 138551552344176) (lf 64324987412501) (lf 64324987412501)) (node (lf 100344827939107644646129676) (lf 8265042157312772997160) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 62129856913489) (lf 1130537660848177232) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 31337759285257) (lf 900803493190197272) (lf 31337759285257) (lf 31337759285257)) (node (lf 35737953558553) (lf 900825483422728208) (lf 35737953558553) (lf 35737953558553)) (node (lf 48934106587159) (lf 819750797209681966) (lf 48934106587159) (lf 48934106587159)) (node (lf 2056427) (lf 1062924286098604040) (lf 2056427) (lf 2056427)))) (node (node (node (lf 10000343173) (lf 3309867) (lf 17181212708) (lf 10000343173)) (node (lf 8486322024707295297670) (lf 810743601377476654) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12953575607) (lf 864774698855563288) (lf 12953575607) (lf 12953575607)) (node (lf 1876163) (lf 918844282663174216) (lf 1876163) (lf 1876163))) (node (node (lf 13624270987) (lf 3277145) (lf 8560118002699601379364) (lf 13624270987)) (node (lf 103915460010125) (lf 105564055928896) (lf 103915460010125) (lf 103915460010125)) (node (lf 57729259986953) (lf 864777997390446622) (lf 57729259986953) (lf 57729259986953)) (node (lf 1049465172316979368) (lf 15972810779) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 10268876933) (lf 83567380201488) (lf 1062977062656868440) (lf 10268876933)) (node (lf 134702591025317) (lf 783713199668314128) (lf 134702591025317) (lf 134702591025317)) (node (lf 14027415695) (lf 8264925065921484406828) (lf 14027415695) (lf 14027415695)) (node (lf 2007157) (lf 78074452492296) (lf 2007157) (lf 2007157))) (node (node (lf 828746454143238280) (lf 1135014318682636312) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 106115288719541) (lf 1135024762163740688) (lf 106115288719541) (lf 106115288719541)) (node (lf 1108007568553951382) (lf 9298122879135705120814) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 210014640521278) (lf 127552744914956) (lf 210014640521278) (lf 210014640521278)))) (node (node (node (lf 4764852231) (lf 3359031) (lf 130854232637496) (lf 4764852231)) (node (lf 11342766245) (lf 95665028186147) (lf 11342766245) (lf 11342766245)) (node (lf 12953559225) (lf 1134990677303492632) (lf 12953559225) (lf 12953559225)) (node (lf 7315693637) (lf 1135024762163953750) (lf 7315693637) (lf 7315693637))) (node (node (lf 13758734477) (lf 3195235) (lf 1153052357631524902) (lf 13758734477)) (node (lf 12819226791) (lf 1135017065582231619) (lf 12819226791) (lf 12819226791)) (node (lf 99135754527527676485861384) (lf 1134993975838375966) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 62129722662989) (lf 1130538757407031332) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 47832447049751) (lf 109964249595920) (lf 47832447049751) (lf 47832447049751)) (node (lf 65424633258023) (lf 810742494416699408) (lf 65424633258023) (lf 65424633258023)) (node (lf 53331750395977) (lf 7379562415175108132908) (lf 53331750395977) (lf 53331750395977)) (node (lf 974963) (lf 134149546344456) (lf 974963) (lf 974963))) (node (node (lf 105014031999119) (lf 900827138461597726) (lf 105014031999119) (lf 105014031999119)) (node (lf 499763) (lf 6346436649659320827928) (lf 499763) (lf 499763)) (node (lf 761939) (lf 900818889037381684) (lf 761939) (lf 761939)) (node (lf 3375365) (lf 127552879132686) (lf 3375365) (lf 3375365))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522833) (lf 17181081620) (lf 77978150488493595035746308)) (node (lf 88255274378863047984037892) (lf 810740302842593320) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1548349) (lf 9297933715856727310360) (lf 1548349) (lf 1548349)) (node (lf 778327) (lf 900819988549009462) (lf 778327) (lf 778327))) (node (node (lf 22541666230281) (lf 3178821) (lf 129756331606096) (lf 22541666230281)) (node (lf 1400875) (lf 1008913530995081268) (lf 1400875) (lf 1400875)) (node (lf 13758963909) (lf 774706004842872862) (lf 13758963909) (lf 13758963909)) (node (lf 7449927751) (lf 16845488142) (lf 7449927751) (lf 7449927751))) (node (node (lf 44531361898505) (lf 3457393) (lf 9076843020541638803512) (lf 44531361898505)) (node (lf 7717953587) (lf 1135024762163740707) (lf 7717953587) (lf 7717953587)) (node (lf 15772262603) (lf 7527091329569755938856) (lf 15772262603) (lf 15772262603)) (node (lf 7584211051) (lf 1130512371275055172) (lf 7584211051) (lf 7584211051))) (node (node (lf 7895918115861830975622) (lf 783715955561054232) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 7010591510958326464662) (lf 918833285130780688) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1728659) (lf 6715425586424339398702) (lf 1728659) (lf 1728659)) (node (lf 7986683961) (lf 7305793433487435923464) (lf 7986683961) (lf 7986683961)))) (node (node (node (lf 872488965) (lf 3178789) (lf 140747555405846) (lf 872488965)) (node (lf 88859811120685952419553314) (lf 900814488306286627) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 2072765) (lf 9297969744653746339864) (lf 2072765) (lf 2072765)) (node (lf 141302345490641) (lf 9298059838636526469184) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 900803497552822404) (lf 3342667) (lf 134156257230956) (lf 900803497552822404)) (node (lf 11068532857727317475340) (lf 1135007169977540662) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 15503777927) (lf 9297969747952281223198) (lf 15503777927) (lf 15503777927)) (node (lf 1908841) (lf 16845684774) (lf 1908841) (lf 1908841))) (node (node (lf 10182836929063844724740) (lf 3441021) (lf 1153055658179723332) (lf 10182836929063844724740)) (node (lf 64324987297813) (lf 783709901133381648) (lf 64324987297813) (lf 64324987297813)) (node (lf 114912724082829) (lf 8265060171711282511912) (lf 114912724082829) (lf 114912724082829)) (node (lf 1657386792662171728) (lf 138005084799064) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 10330428896601853558792) (lf 918841536568459288) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 3825655833) (lf 105560632983568) (lf 3825655833) (lf 3825655833)) (node (lf 65426780905495) (lf 8265006131814288850990) (lf 65426780905495) (lf 65426780905495)) (node (lf 1711436585662906428) (lf 9076842994153359736840) (lf 1711436585662906428) (lf 1711436585662906428)))) (node (node (node (lf 11074117765) (lf 3440941) (lf 11140792358) (lf 11074117765)) (node (lf 57727112241189) (lf 864786790463569966) (lf 57727112241189) (lf 57727112241189)) (node (lf 12819292319) (lf 8265042148516679974936) (lf 12819292319) (lf 12819292319)) (node (lf 1892547) (lf 9298122893429356281928) (lf 1892547) (lf 1892547))) (node (node (lf 24740152582155) (lf 3473755) (lf 1153049058962374692) (lf 24740152582155)) (node (lf 25841409253391) (lf 1135012667535679552) (lf 25841409253391) (lf 25841409253391)) (node (lf 57730333745221) (lf 8265042151815214858270) (lf 57730333745221) (lf 57730333745221)) (node (lf 7449976939) (lf 16509747227) (lf 7449976939) (lf 7449976939))) (node (node (lf 1482901) (lf 92369915805712) (lf 1099008059235991640) (lf 1482901)) (node (lf 134702322458773) (lf 918821190502694928) (lf 134702322458773) (lf 134702322458773)) (node (lf 14966988943) (lf 7084360466799689891884) (lf 14966988943) (lf 14966988943)) (node (lf 8389566517) (lf 675614716802023432) (lf 8389566517) (lf 8389566517))) (node (node (lf 221203) (lf 774706001822973982) (lf 221203) (lf 221203)) (node (lf 106115288719513) (lf 6198817661073102192664) (lf 106115288719513) (lf 106115288719513)) (node (lf 53332287348809) (lf 7084369478396991160372) (lf 53332287348809) (lf 53332287348809)) (node (lf 17249042656) (lf 17181016076) (lf 17249042656) (lf 17249042656)))) (node (node (node (lf 9597689991) (lf 3506487) (lf 108864805060676) (lf 9597689991)) (node (lf 12416524455) (lf 1135002774548742190) (lf 12416524455) (lf 12416524455)) (node (lf 1153027620231151800) (lf 6715371534432717832222) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 6778560549) (lf 1130494775062216712) (lf 6778560549) (lf 6778560549))) (node (node (lf 25839664226315) (lf 3424615) (lf 7674737348549831868472) (lf 25839664226315)) (node (lf 16040583343) (lf 963882483530252364) (lf 16040583343) (lf 16040583343)) (node (lf 128107132035271) (lf 8264916056523206393896) (lf 128107132035271) (lf 128107132035271)) (node (lf 68726792429645) (lf 137999850078246) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 100615582834835) (lf 117653515821072) (lf 100615582834835) (lf 100615582834835)) (node (lf 93696104730989123407855638) (lf 918828887084204048) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 53331750395921) (lf 864785693971841068) (lf 53331750395921) (lf 53331750395921)) (node (lf 7986667575) (lf 6789140484234552836104) (lf 7986667575) (lf 7986667575))) (node (node (lf 122058542669974) (lf 963857187447529502) (lf 122058542669974) (lf 122058542669974)) (node (lf 516139) (lf 7084306412609045069848) (lf 516139) (lf 516139)) (node (lf 778267) (lf 918833287546896436) (lf 778267) (lf 778267)) (node (lf 3547567) (lf 1153022669206519822) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1335429) (lf 3211543) (lf 108861718052886) (lf 1335429)) (node (lf 99517413499013) (lf 900812295390167080) (lf 99517413499013) (lf 99517413499013)) (node (lf 4094074925) (lf 7379481339386699038744) (lf 4094074925) (lf 4094074925)) (node (lf 1843423) (lf 918834387058524214) (lf 1843423) (lf 1843423))) (node (node (lf 79790579942186610048679940) (lf 3293509) (lf 17181573200) (lf 79790579942186610048679940)) (node (lf 11745468587) (lf 864791194952532022) (lf 11745468587) (lf 11745468587)) (node (lf 1630279) (lf 7084333437505344225310) (lf 1630279) (lf 1630279)) (node (lf 6912794663) (lf 1130512368053829652) (lf 6912794663) (lf 6912794663))) (node (node (lf 1225023080250851340) (lf 3277173) (lf 9076870042139403075640) (lf 1225023080250851340)) (node (lf 16308936883) (lf 123156241973344) (lf 16308936883) (lf 16308936883)) (node (lf 1679437) (lf 9297978760649094119464) (lf 1679437) (lf 1679437)) (node (lf 7449960495) (lf 138001997561926) (lf 7449960495) (lf 7449960495))) (node (node (lf 7896026205551422750854) (lf 810731500307120152) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 9076653869361651826838) (lf 1135006070465789968) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16443400341) (lf 7896017207143898185774) (lf 16443400341) (lf 16443400341)) (node (lf 7047159865) (lf 7674737322161552801800) (lf 7047159865) (lf 7047159865)))) (node (node (node (lf 1409392645) (lf 3326245) (lf 108862657576996) (lf 1409392645)) (node (lf 100617059377319) (lf 963864884029186092) (lf 100617059377319) (lf 100617059377319)) (node (lf 4362592287) (lf 7896026202248525037592) (lf 4362592287) (lf 4362592287)) (node (lf 140752589668560) (lf 9298077853035035983936) (lf 140752589668560) (lf 140752589668560))) (node (node (lf 900812294652502148) (lf 3490125) (lf 135255903092846) (lf 900812294652502148)) (node (lf 11611234445) (lf 918839882200670272) (lf 11611234445) (lf 11611234445)) (node (lf 48933166964805) (lf 7896026205547059920926) (lf 48933166964805) (lf 48933166964805)) (node (lf 7047258153) (lf 16845930564) (lf 7047258153) (lf 7047258153))) (node (node (lf 10268876947) (lf 3359103) (lf 1044943972181147718) (lf 10268876947)) (node (lf 93091568025198314593222676) (lf 900803493189845008) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 130306155323533) (lf 963862686750916648) (lf 130306155323533) (lf 130306155323533)) (node (lf 7852679219) (lf 1130537662458789992) (lf 7852679219) (lf 7852679219))) (node (node (lf 10330573028832560971784) (lf 1008889885857701912) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 31339638497305) (lf 109958679560208) (lf 31339638497305) (lf 31339638497305)) (node (lf 103367511432038939215052822) (lf 900815590502498350) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 139104664527037) (lf 1153056753664835592) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 13221798021) (lf 3359023) (lf 135251071254566) (lf 13221798021)) (node (lf 31338833158153) (lf 900827139535339566) (lf 31338833158153) (lf 31338833158153)) (node (lf 1441187619047702584) (lf 8265060162915189489688) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1925283) (lf 8265105227498765598796) (lf 1925283) (lf 1925283))) (node (node (lf 81000834017446539126980612) (lf 3375457) (lf 8560118003799113007142) (lf 81000834017446539126980612)) (node (lf 11142112669538808283150) (lf 963880277192015907) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 48933703852041) (lf 8265060166213724373022) (lf 48933703852041) (lf 48933703852041)) (node (lf 15906726059) (lf 1130494776941264932) (lf 15906726059) (lf 15906726059))) (node (node (lf 47830433718291) (lf 107214061027344) (lf 9076897090125446414440) (lf 47830433718291)) (node (lf 9002839869819446395028) (lf 1134993975837704208) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16040648847) (lf 8264952087519248678956) (lf 16040648847) (lf 16040648847)) (node (lf 139104664576181) (lf 101164197019656) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1540244) (lf 810737553727979550) (lf 1540244) (lf 1540244)) (node (lf 106115288604825) (lf 6715326495137909162008) (lf 106115288604825) (lf 106115288604825)) (node (lf 48934106505241) (lf 7379562419573154644020) (lf 48934106505241) (lf 48934106505241)) (node (lf 17248813248) (lf 1153003977508569102) (lf 17248813248) (lf 17248813248)))) (node (node (node (lf 10134610055) (lf 3440955) (lf 130855037943876) (lf 10134610055)) (node (lf 128105521160359) (lf 864790088998453300) (lf 128105521160359) (lf 128105521160359)) (node (lf 680003) (lf 7895963155152276619294) (lf 680003) (lf 680003)) (node (lf 15638241445) (lf 1130517864806744072) (lf 15638241445) (lf 15638241445))) (node (node (lf 25840603750411) (lf 3342697) (lf 936849883469054008) (lf 25840603750411)) (node (lf 8781505959233624260750) (lf 112161125695564) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 114912455598217) (lf 7895990182247599030312) (lf 114912455598217) (lf 114912455598217)) (node (lf 110016382146554406048989228) (lf 1130537658029604902) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 118208171548823) (lf 123158389325840) (lf 118208171548823) (lf 118208171548823)) (node (lf 105015777091751) (lf 1135001672419213328) (lf 105015777091751) (lf 105015777091751)) (node (lf 62127843385361) (lf 900814490990870572) (lf 62127843385361) (lf 62127843385361)) (node (lf 135805995245751) (lf 9002749773083725561864) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 319523) (lf 1008893184392323102) (lf 319523) (lf 319523)) (node (lf 11584834534455200006170) (lf 8264898033328603856920) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 2056415) (lf 9298122882434240004148) (lf 2056415) (lf 2056415)) (node (lf 3326217) (lf 90169885884436) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1335431) (lf 3473689) (lf 134150485868566) (lf 1335431)) (node (lf 8412526040113757855906) (lf 92369916395560) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 12953559213) (lf 783709905562746904) (lf 12953559213) (lf 12953559213)) (node (lf 1826975) (lf 9298122883533751631926) (lf 1826975) (lf 1826975))) (node (node (lf 79791760605869320014209030) (lf 3227975) (lf 16375513176) (lf 79791760605869320014209030)) (node (lf 15772016811) (lf 900819991971561526) (lf 15772016811) (lf 15772016811)) (node (lf 98531217821732469624815622) (lf 8264925058224903012382) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15638257863) (lf 1130533258775068692) (lf 15638257863) (lf 15638257863))) (node (node (lf 10134659219) (lf 3424633) (lf 1153056756886061112) (lf 10134659219)) (node (lf 1482805) (lf 1135030259721961539) (lf 1482805) (lf 1482805)) (node (lf 100344827939109294114947140) (lf 8265006128515753967656) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040911023) (lf 1130537660177088582) (lf 16040911023) (lf 16040911023))) (node (node (lf 48929945346069) (lf 864774695634100248) (lf 48929945346069) (lf 48929945346069)) (node (lf 31339772813353) (lf 963870381587218448) (lf 31339772813353) (lf 31339772813353)) (node (lf 16376283284) (lf 7084369475098456277038) (lf 16376283284) (lf 16376283284)) (node (lf 1693418338057388088) (lf 1153030365385375752) (lf 1693418338057388088) (lf 1693418338057388088)))) (node (node (node (lf 4630683653) (lf 3309863) (lf 129753378816036) (lf 4630683653)) (node (lf 6715398561535624495238) (lf 94568939651116) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 516151) (lf 7379562404179991855128) (lf 516151) (lf 516151)) (node (lf 106994141370981130044981282) (lf 1008911877164236864) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 9597722763) (lf 3408215) (lf 17181884534) (lf 9597722763)) (node (lf 15906218149) (lf 1008911876090232867) (lf 15906218149) (lf 15906218149)) (node (lf 57729796874311) (lf 7379562407478526738462) (lf 57729796874311) (lf 57729796874311)) (node (lf 108807456308923179341512744) (lf 720923) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 10268876933) (lf 3473791) (lf 1153055658313941062) (lf 10268876933)) (node (lf 134702322573461) (lf 83570400100368) (lf 134702322573461) (lf 134702322573461)) (node (lf 1062963875027697804) (lf 6641611587432091074604) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 16577880275) (lf 1130538762373087342) (lf 16577880275) (lf 16577880275))) (node (node (lf 101715094446217) (lf 83570400452632) (lf 101715094446217) (lf 101715094446217)) (node (lf 4362543145) (lf 112157702848528) (lf 4362543145) (lf 4362543145)) (node (lf 135804116164759) (lf 918829989012013102) (lf 135804116164759) (lf 135804116164759)) (node (lf 1139548161054703804) (lf 107761535320076) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 2617319431) (lf 3309875) (lf 114361557975096) (lf 2617319431)) (node (lf 10920724715757726105608) (lf 963865983540813870) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 175926223028280) (lf 963853890657894424) (lf 175926223028280) (lf 175926223028280)) (node (lf 7315726437) (lf 9298167931624653324364) (lf 7315726437) (lf 7315726437))) (node (node (lf 13758472331) (lf 3490145) (lf 1153030367398641702) (lf 13758472331)) (node (lf 11142328850567594819598) (lf 109962102440008) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 99135164195684672269221896) (lf 963857189192777758) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 62129722712141) (lf 137999715860516) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 47832447000599) (lf 105564055535632) (lf 1153055660864077932) (lf 47832447000599)) (node (lf 31339772796967) (lf 963862685005709328) (lf 31339772796967) (lf 31339772796967)) (node (lf 1071978771065159822) (lf 7527091331768779194412) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 16980549813) (lf 9127526408) (lf 16980549813) (lf 16980549813))) (node (node (lf 10551816850382935736334) (lf 864780749256523806) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 833265998702641304) (lf 7895918115857467949080) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 6510288921) (lf 864790092018352180) (lf 6510288921) (lf 6510288921)) (node (lf 3219847) (lf 107761669537806) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13355901063) (lf 3350935) (lf 114362497499206) (lf 13355901063)) (node (lf 15637749925) (lf 900818886352986164) (lf 15637749925) (lf 15637749925)) (node (lf 1728707) (lf 6420241643651337650206) (lf 1728707) (lf 1728707)) (node (lf 16443547845) (lf 1130534357481406472) (lf 16443547845) (lf 16443547845))) (node (node (lf 11745222795) (lf 3162479) (lf 1153035866164822072) (lf 11745222795)) (node (lf 12953428137) (lf 1135019264605519939) (lf 12953428137) (lf 12953428137)) (node (lf 936859236700815496) (lf 7379508369780556333096) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 139104127590573) (lf 1130517868027969592) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 100615985488019) (lf 138549404860432) (lf 100615985488019) (lf 100615985488019)) (node (lf 135802102669479) (lf 918829986595848208) (lf 135802102669479) (lf 135802102669479)) (node (lf 12396716473473078722576) (lf 918828889500385324) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 135805928128694) (lf 8707610875103090622472) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 1368227) (lf 86868935073822) (lf 1368227) (lf 1368227)) (node (lf 2056381) (lf 6641602569237720039448) (lf 2056381) (lf 2056381)) (node (lf 137453853360330) (lf 7379562420672666271798) (lf 137453853360330) (lf 137453853360330)) (node (lf 3162383) (lf 108861583835156) (lf 3162383) (lf 3162383)))))) (node (node (node (node (node (lf 548869) (lf 3440913) (lf 130851816718356) (lf 548869)) (node (lf 24741763391493) (lf 1134993975838007326) (lf 24741763391493) (lf 24741763391493)) (node (lf 2056371) (lf 7895981166252251250712) (lf 2056371) (lf 2056371)) (node (lf 6510338135) (lf 7527172402059630149686) (lf 6510338135) (lf 6510338135))) (node (node (lf 22541129293831) (lf 3506497) (lf 17181491270) (lf 22541129293831)) (node (lf 15637881001) (lf 963869282075697204) (lf 15637881001) (lf 15637881001)) (node (lf 97926681079912863791333380) (lf 7527046288075924013086) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7047274567) (lf 16845471756) (lf 7047274567) (lf 7047274567))) (node (node (lf 783713206178758790) (lf 3375473) (lf 140749837107256) (lf 783713206178758790)) (node (lf 12886311080) (lf 117658683834454) (lf 12886311080) (lf 12886311080)) (node (lf 1663051) (lf 9297969753449839362088) (lf 1663051) (lf 1663051)) (node (lf 1135037413930401964) (lf 1130537659237564472) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 118209782210711) (lf 878288798956634136) (lf 118209782210711) (lf 118209782210711)) (node (lf 105015642742935) (lf 819754091852234768) (lf 105015642742935) (lf 105015642742935)) (node (lf 123159329734856) (lf 1008900882047959084) (lf 123159329734856) (lf 123159329734856)) (node (lf 7986913337) (lf 8560117987306438590472) (lf 7986913337) (lf 7986913337)))) (node (node (node (lf 1335443) (lf 3473695) (lf 8560117995003019984918) (lf 1335443)) (node (lf 30239724216359) (lf 864785697394393132) (lf 30239724216359) (lf 30239724216359)) (node (lf 16980091061) (lf 7896017195049270280216) (lf 16980091061) (lf 16980091061)) (node (lf 1585320401457348688) (lf 7896107289032050409536) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 110511187370117) (lf 3457353) (lf 134155988795496) (lf 110511187370117)) (node (lf 59926403915789) (lf 1008906378532118582) (lf 59926403915789) (lf 59926403915789)) (node (lf 118210990497927) (lf 7527082316872943042590) (lf 118210990497927) (lf 118210990497927)) (node (lf 16577781959) (lf 137998776336406) (lf 16577781959) (lf 16577781959))) (node (node (lf 945853788350218387) (lf 3375485) (lf 1044942872669519940) (lf 945853788350218387)) (node (lf 31339638464533) (lf 711652306021711888) (lf 31339638464533) (lf 31339638464533)) (node (lf 100344827939109294114897932) (lf 900812291967615016) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 62129722695761) (lf 1130538760359821392) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 48929945329673) (lf 900827138058944536) (lf 48929945329673) (lf 48929945329673)) (node (lf 4362543159) (lf 918839882200645648) (lf 4362543159) (lf 4362543159)) (node (lf 65426915254343) (lf 9297978763947629002798) (lf 65426915254343) (lf 65426915254343)) (node (lf 2072701) (lf 1107960283043397640) (lf 2072701) (lf 2072701)))) (node (node (node (lf 11074084997) (lf 3326251) (lf 101166210285606) (lf 11074084997)) (node (lf 1384489) (lf 819750800632234030) (lf 1384489) (lf 1384489)) (node (lf 12953575599) (lf 9298023787849274884120) (lf 12953575599) (lf 12953575599)) (node (lf 1876131) (lf 9298077857433082495048) (lf 1876131) (lf 1876131))) (node (node (lf 13624500363) (lf 3359067) (lf 8707691955289546227748) (lf 13624500363)) (node (lf 130303739076749) (lf 105560633008192) (lf 130303739076749) (lf 130303739076749)) (node (lf 48933703852101) (lf 9298023791147809767454) (lf 48933703852101) (lf 48933703852101)) (node (lf 1049465172316979368) (lf 16846274670) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 12147957909) (lf 89620801110032) (lf 1099005860212703320) (lf 12147957909)) (node (lf 134702591025301) (lf 810734797835190288) (lf 134702591025301) (lf 134702591025301)) (node (lf 14966988999) (lf 783720900679024684) (lf 14966988999) (lf 14966988999)) (node (lf 8389566579) (lf 1152999579059339272) (lf 8389566579) (lf 8389566579))) (node (node (lf 101165338640520) (lf 756694358199435294) (lf 101165338640520) (lf 101165338640520)) (node (lf 101717107974313) (lf 123152819290128) (lf 101717107974313) (lf 101717107974313)) (node (lf 1108003719927611542) (lf 1008901981559586862) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 210014103650366) (lf 129751768203276) (lf 210014103650366) (lf 210014103650366)))) (node (node (node (lf 2617434119) (lf 3408183) (lf 134152767569976) (lf 2617434119)) (node (lf 101716168335525) (lf 95668451278894) (lf 101716168335525) (lf 101716168335525)) (node (lf 141300197728441) (lf 6346436652957855711262) (lf 141300197728441) (lf 141300197728441)) (node (lf 7315693605) (lf 1135030259722092640) (lf 7315693605) (lf 7315693605))) (node (node (lf 918828891447050372) (lf 3228003) (lf 1153056755678101542) (lf 918828891447050372)) (node (lf 11745419407) (lf 1135017070347386952) (lf 11745419407) (lf 11745419407)) (node (lf 114912455614661) (lf 6641602578033813061672) (lf 114912455614661) (lf 114912455614661)) (node (lf 68727060930637) (lf 140754334023716) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 84022336846697872777953286) (lf 112161125400592) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 65424633159703) (lf 819749693805658128) (lf 65424633159703) (lf 65424633159703)) (node (lf 62127843418185) (lf 7527136367765052981292) (lf 62127843418185) (lf 62127843418185)) (node (lf 974951) (lf 135249057988616) (lf 974951) (lf 974951))) (node (node (lf 122606218043535) (lf 918823944785068062) (lf 122606218043535) (lf 122606218043535)) (node (lf 499755) (lf 6420223625954293252120) (lf 499755) (lf 499755)) (node (lf 761931) (lf 9298059832039456702516) (lf 761931) (lf 761931)) (node (lf 3449251) (lf 134149948997646) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1106053) (lf 3195157) (lf 1153051256911921172) (lf 1106053)) (node (lf 88255274414891845003001860) (lf 819747502097350696) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 4362575925) (lf 6641611576436974796824) (lf 4362575925) (lf 4362575925)) (node (lf 6376054815) (lf 9298059833138968330294) (lf 6376054815) (lf 6376054815))) (node (node (lf 40133852274697) (lf 3195205) (lf 130855843250256) (lf 40133852274697)) (node (lf 3154485291) (lf 98966986162228) (lf 3154485291) (lf 3154485291)) (node (lf 112713432342661) (lf 9297933719155262193694) (lf 112713432342661) (lf 112713432342661)) (node (lf 7449927719) (lf 1130493675953225742) (lf 7449927719) (lf 7449927719))) (node (node (lf 44531361882121) (lf 3482023) (lf 1153049060304551992) (lf 44531361882121)) (node (lf 92487031301390908245950482) (lf 1135024764781297750) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 13758980235) (lf 7896026211044618059816) (lf 13758980235) (lf 13758980235)) (node (lf 62129856929839) (lf 107758045659163) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 7896026205551489900690) (lf 783709902542848024) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 9076653869361651925158) (lf 963869282075574288) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14430134419) (lf 7084360467899201519662) (lf 14430134419) (lf 14430134419)) (node (lf 7852597337) (lf 882780299661443080) (lf 7852597337) (lf 7852597337)))) (node (node (node (lf 1409359877) (lf 3195173) (lf 91270471270436) (lf 1409359877)) (node (lf 88859811084653856798556166) (lf 900827139401121836) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1564735) (lf 7084369463003828371480) (lf 1564735) (lf 1564735)) (node (lf 140752589668560) (lf 7896125303430559924288) (lf 140752589668560) (lf 140752589668560))) (node (node (lf 900812293645844612) (lf 3375437) (lf 135255768875116) (lf 900812293645844612)) (node (lf 11068532865973856059404) (lf 900825483422752832) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 8486466154191170060422) (lf 7084369466302363254814) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7047274537) (lf 12348489755) (lf 7047274537) (lf 7047274537))) (node (node (lf 1243022085866012676) (lf 3473789) (lf 1153056757691367492) (lf 1243022085866012676)) (node (lf 93089501971846011145191444) (lf 810731499300257808) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 112713566560397) (lf 918826690477129768) (lf 112713566560397) (lf 112713566560397)) (node (lf 1657386792662138960) (lf 138005219033176) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 10330573011789929414664) (lf 963853888912646168) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 35737953542185) (lf 1135012667535654928) (lf 35737953542185) (lf 35737953542185)) (node (lf 103367511432038939215151174) (lf 7527172397661583638574) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1711436585126035516) (lf 1153049057083326472) (lf 1711436585126035516) (lf 1711436585126035516)))) (node (node (node (lf 13221601413) (lf 3457325) (lf 127554489745446) (lf 13221601413)) (node (lf 31338833174537) (lf 878307492130979886) (lf 31338833174537) (lf 31338833174537)) (node (lf 12819226783) (lf 900803495874592792) (lf 12819226783) (lf 12819226783)) (node (lf 1892515) (lf 1008916275210747976) (lf 1892515) (lf 1892515))) (node (node (lf 24740152582149) (lf 3490139) (lf 1153051257985663012) (lf 24740152582149)) (node (lf 61026049810471) (lf 1135014321366990912) (lf 61026049810471) (lf 61026049810471)) (node (lf 48933166948361) (lf 900806794409476126) (lf 48933166948361) (lf 48933166948361)) (node (lf 7449960491) (lf 16846340214) (lf 7449960491) (lf 7449960491))) (node (node (lf 12147925125) (lf 94568939094032) (lf 140753326932056) (lf 12147925125)) (node (lf 6936804533563976614036) (lf 963857187447488528) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 16040730767) (lf 7379508371979579588652) (lf 16040730767) (lf 16040730767)) (node (lf 68727329300533) (lf 1153003977105915912) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 12684796045) (lf 783715955963707422) (lf 12684796045) (lf 12684796045)) (node (lf 101717107875993) (lf 6346391613663047041048) (lf 101717107875993) (lf 101717107875993)) (node (lf 6510288983) (lf 7379517383576880857140) (lf 6510288983) (lf 6510288983)) (node (lf 17249042624) (lf 1153022669072302092) (lf 17249042624) (lf 17249042624)))) (node (node (node (lf 10134560903) (lf 3277113) (lf 114362363281476) (lf 10134560903)) (node (lf 11342766217) (lf 1135002771931029550) (lf 11342766217) (lf 11342766217)) (node (lf 565315) (lf 7084306415907579953182) (lf 565315) (lf 565315)) (node (lf 15906709733) (lf 1130504670667014152) (lf 15906709733) (lf 15906709733))) (node (node (lf 17043571204103) (lf 3178857) (lf 891813887195267128) (lf 17043571204103)) (node (lf 16040452239) (lf 1008918477656555596) (lf 16040452239) (lf 16040452239)) (node (lf 114912455614601) (lf 9297933724652820332584) (lf 114912455614601) (lf 114912455614601)) (node (lf 68726792429613) (lf 1130531060959739942) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 118207768879251) (lf 117653516083216) (lf 118207768879251) (lf 118207768879251)) (node (lf 101717107957927) (lf 963864884028997648) (lf 101717107957927) (lf 101717107957927)) (node (lf 62127843418129) (lf 9298023798844391161900) (lf 62127843418129) (lf 62127843418129)) (node (lf 7986896983) (lf 738665111585325064) (lf 7986896983) (lf 7986896983))) (node (node (lf 122058542669966) (lf 963859941058854942) (lf 122058542669966) (lf 122058542669966)) (node (lf 516123) (lf 7379454317788934766616) (lf 516123) (lf 516123)) (node (lf 12765570287955020955674) (lf 9298077846437966217268) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 3178761) (lf 140747018534926) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1597573) (lf 3277079) (lf 114359276273686) (lf 1597573)) (node (lf 125906229502117) (lf 900827139132686376) (lf 125906229502117) (lf 125906229502117)) (node (lf 8389107765) (lf 7527055291976643887128) (lf 8389107765) (lf 8389107765)) (node (lf 15101321375) (lf 9298077847537477845046) (lf 15101321375) (lf 15101321375))) (node (node (lf 79791760533807327459983364) (lf 3342661) (lf 15570108504) (lf 79791760533807327459983364)) (node (lf 11611234443) (lf 864791188510081078) (lf 11611234443) (lf 11611234443)) (node (lf 12027736550504451858498) (lf 7379481342685233922078) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 108203214782563847118569510) (lf 1130517865612050452) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 1225023080250851336) (lf 3252619) (lf 1153052358839484472) (lf 1225023080250851336)) (node (lf 12282388627) (lf 123152819290179) (lf 12282388627) (lf 12282388627)) (node (lf 59928820162629) (lf 7379562412976084877352) (lf 59928820162629) (lf 59928820162629)) (node (lf 7449927727) (lf 1130531063107223622) (lf 7449927727) (lf 7449927727))) (node (node (lf 1253401) (lf 878300893584719896) (lf 1253401) (lf 1253401)) (node (lf 9076653868811560468630) (lf 864791188308672528) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16443285653) (lf 8264952088618760306734) (lf 16443285653) (lf 16443285653)) (node (lf 1693418338862825560) (lf 891787498916200456) (lf 1693418338862825560) (lf 1693418338862825560)))) (node (node (node (lf 2483134469) (lf 3162407) (lf 114360215797796) (lf 2483134469)) (node (lf 100616656707719) (lf 1008900885470511148) (lf 100616656707719) (lf 100616656707719)) (node (lf 532543) (lf 8264961083723387158552) (lf 532543) (lf 532543)) (node (lf 17181712592) (lf 8265105220901695832128) (lf 17181712592) (lf 17181712592))) (node (node (lf 1138699) (lf 3539277) (lf 17181818990) (lf 1138699)) (node (lf 15906218155) (lf 963875884313002048) (lf 15906218155) (lf 15906218155)) (node (lf 57729259987013) (lf 8264961087021922041886) (lf 57729259987013) (lf 57729259987013)) (node (lf 7584161865) (lf 13288128539) (lf 7584161865) (lf 7584161865))) (node (node (lf 12147925139) (lf 3383707) (lf 1062958370959065158) (lf 12147925139)) (node (lf 101716973740197) (lf 918817891967762448) (lf 101716973740197) (lf 101716973740197)) (node (lf 130305886822541) (lf 9298122875837170237480) (lf 130305886822541) (lf 130305886822541)) (node (lf 16577896691) (lf 1130538761970434152) (lf 16577896691) (lf 16577896691))) (node (node (lf 84122774184073) (lf 1008913529116033048) (lf 84122774184073) (lf 84122774184073)) (node (lf 3825639465) (lf 1135017065582231568) (lf 3825639465) (lf 3825639465)) (node (lf 103367511432038389123694614) (lf 9298059828740921819182) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 9445872513900345131196) (lf 90169349013516) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 1105927) (lf 3408175) (lf 17181229094) (lf 1105927)) (node (lf 57728185999397) (lf 918829992434565166) (lf 57728185999397) (lf 57728185999397)) (node (lf 1441187619047702584) (lf 918817894384107544) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1990851) (lf 963882477960216652) (lf 1990851) (lf 1990851))) (node (node (lf 9887797121270329483274) (lf 3408225) (lf 8707691956389057855526) (lf 9887797121270329483274)) (node (lf 11142328850567594852390) (lf 963880277192015939) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 57729796874249) (lf 918821192918990878) (lf 57729796874249) (lf 57729796874249)) (node (lf 9224444023324234301610) (lf 1130504672546062372) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 17044108140551) (lf 98966985670672) (lf 1153055660595642472) (lf 17044108140551)) (node (lf 9002857884217955877012) (lf 783718697226534928) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1071978771065159878) (lf 810742498443296812) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 16443662517) (lf 107761266884616) (lf 16443662517) (lf 16443662517))) (node (node (lf 1540236) (lf 810734798842003486) (lf 1540236) (lf 1540236)) (node (lf 7084382990303170461848) (lf 7084261376612771282968) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 5973401625) (lf 7527136372163099492404) (lf 5973401625) (lf 5973401625)) (node (lf 141304157438144) (lf 90169483231246) (lf 141304157438144) (lf 141304157438144)))) (node (node (node (lf 11208351879) (lf 3473723) (lf 134153572876356) (lf 11208351879)) (node (lf 128104447402121) (lf 878307492533633076) (lf 128104447402121) (lf 128104447402121)) (node (lf 1614019) (lf 8264898036627138740254) (lf 1614019) (lf 1614019)) (node (lf 16443613413) (lf 137997836812296) (lf 16443613413) (lf 16443613413))) (node (node (lf 9961448974183116652550) (lf 3178861) (lf 8560226100085774745656) (lf 9961448974183116652550)) (node (lf 11745468585) (lf 112157702848579) (lf 11745468585) (lf 11745468585)) (node (lf 128106595131529) (lf 8264925063722461151272) (lf 128106595131529) (lf 128106595131529)) (node (lf 139104127639757) (lf 1130538757541249062) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 100615582834823) (lf 10939662352) (lf 100615582834823) (lf 100615582834823)) (node (lf 105015777091735) (lf 810743593928343568) (lf 105015777091735) (lf 105015777091735)) (node (lf 62128917192721) (lf 9298059827641410191404) (lf 62128917192721) (lf 62128917192721)) (node (lf 135805189939383) (lf 1153011673687425032) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 352291) (lf 1008895937332641822) (lf 352291) (lf 352291)) (node (lf 1564861) (lf 756688307798474776) (lf 1564861) (lf 1564861)) (node (lf 1728715) (lf 1008905280094470196) (lf 1728715) (lf 1728715)) (node (lf 3244301) (lf 91269397528596) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1597575) (lf 3490073) (lf 135249997512726) (lf 1597575)) (node (lf 8412490009117514285188) (lf 1134999476013858856) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1581245) (lf 9297942723055982067736) (lf 1581245) (lf 1581245)) (node (lf 1843297) (lf 1008906379606097974) (lf 1843297) (lf 1843297))) (node (node (lf 79791760605869320014209028) (lf 3260743) (lf 16509747288) (lf 79791760605869320014209028)) (node (lf 8633859947400709554314) (lf 900819985864613942) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 12027736550504384708614) (lf 783713204097630238) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15638257831) (lf 1130534358286712852) (lf 15638257831) (lf 15638257831))) (node (node (lf 12013707411) (lf 3449251) (lf 891820484265033796) (lf 12013707411)) (node (lf 31339638579237) (lf 1135030264486920288) (lf 31339638579237) (lf 31339638579237)) (node (lf 100344237589254090412032012) (lf 9298023796645367906344) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 131407344877742) (lf 1130538759688732742) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 31337759301641) (lf 864780748853870616) (lf 31337759301641) (lf 31337759301641)) (node (lf 31339772813337) (lf 1008906378532012048) (lf 31339772813337) (lf 31339772813337)) (node (lf 134154513055892) (lf 7379517380278345973806) (lf 134154513055892) (lf 134154513055892)) (node (lf 1693417238545760312) (lf 936823495189987336) (lf 1693417238545760312) (lf 1693417238545760312)))) (node (node (node (lf 4630814725) (lf 3326247) (lf 130852890460196) (lf 4630814725)) (node (lf 8486322024707362447522) (lf 94565516730412) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 4228243487) (lf 7527136356769936703512) (lf 4228243487) (lf 4228243487)) (node (lf 1892581) (lf 9298167925027583557696) (lf 1892581) (lf 1892581))) (node (node (lf 11476770955) (lf 3424599) (lf 6789149506826970382372) (lf 11476770955)) (node (lf 12684992653) (lf 1008911880586788928) (lf 12684992653) (lf 12684992653)) (node (lf 44535120453641) (lf 7527136360068471586846) (lf 44535120453641) (lf 44535120453641)) (node (lf 128108474212521) (lf 2056280) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 12147957909) (lf 3506559) (lf 1044949469739286608) (lf 12147957909)) (node (lf 103916265447589) (lf 1134990677302771728) (lf 103916265447589) (lf 103916265447589)) (node (lf 1062962225558880396) (lf 7379481350381815316524) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16577880243) (lf 1130538762775740532) (lf 16577880243) (lf 16577880243))) (node (node (lf 828746454143238280) (lf 107212585173016) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 4362543129) (lf 1135019264605519888) (lf 4362543129) (lf 4362543129)) (node (lf 135804116066455) (lf 9298077843139431333934) (lf 135804116066455) (lf 135804116066455)) (node (lf 7986864223) (lf 108861046964236) (lf 7986864223) (lf 7986864223)))) (node (node (node (lf 4764803079) (lf 3375413) (lf 12348751928) (lf 4764803079)) (node (lf 10920940896786378440740) (lf 963877534318641198) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 175926223011896) (lf 9298122867041077215256) (lf 175926223011896) (lf 175926223011896)) (node (lf 7047258181) (lf 1135019264605814860) (lf 7047258181) (lf 7047258181))) (node (node (lf 11610988677) (lf 3514795) (lf 1153035864956862502) (lf 11610988677)) (node (lf 11745452199) (lf 109958679560259) (lf 11745452199) (lf 11745452199)) (node (lf 99135754491495030974873608) (lf 9298122870339612098590) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 68726792478797) (lf 1130533259848810532) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 30238650327059) (lf 105557613084688) (lf 1153056760509939822) (lf 30238650327059)) (node (lf 31339772698647) (lf 1008898681950502928) (lf 31339772698647) (lf 31339772698647)) (node (lf 1071978771065127054) (lf 7896026213243641315372) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 16443547829) (lf 127552476479496) (lf 16443547829) (lf 16443547829))) (node (node (lf 10551960965571011592206) (lf 864777994370547742) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 864792845495894168) (lf 8264852997332330070040) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 5973286937) (lf 9298023803242437673012) (lf 5973286937) (lf 5973286937)) (node (lf 3293443) (lf 108861181181966) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13356032135) (lf 3375425) (lf 13288276038) (lf 13356032135)) (node (lf 101716168319113) (lf 918833290969448500) (lf 101716168319113) (lf 101716168319113)) (node (lf 1613893) (lf 6641602572536254922782) (lf 1613893) (lf 1613893)) (node (lf 16443547813) (lf 1130537656016338952) (lf 16443547813) (lf 16443547813))) (node (node (lf 96217938911367) (lf 3211631) (lf 1044936275599753272) (lf 96217938911367)) (node (lf 105564794618024) (lf 1135019269370642508) (lf 105564794618024) (lf 105564794618024)) (node (lf 8560226109437932765320) (lf 7527082322370501181480) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 139104127393965) (lf 138001058037816) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 118208171532435) (lf 138546787147792) (lf 118208171532435) (lf 118208171532435)) (node (lf 135802102669463) (lf 963865983540641808) (lf 135802102669463) (lf 135802102669463)) (node (lf 14027432137) (lf 9298077842039919706156) (lf 14027432137) (lf 14027432137)) (node (lf 1112522164304265398) (lf 1153012773199069192) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 1400995) (lf 89620801781790) (lf 1400995) (lf 1400995)) (node (lf 1564851) (lf 6715389545532692463640) (lf 1564851) (lf 1564851)) (node (lf 6510321741) (lf 7527136373262611120182) (lf 6510321741) (lf 6510321741)) (node (lf 3244303) (lf 114359142055956) (lf 3244303) (lf 3244303)))))) (node (node (node (node (node (lf 548871) (lf 3457297) (lf 134150351650836) (lf 548871)) (node (lf 29140078338053) (lf 774711505823563816) (lf 29140078338053) (lf 29140078338053)) (node (lf 2056363) (lf 8264916047727113371672) (lf 2056363) (lf 2056363)) (node (lf 794719) (lf 7896107283534492270646) (lf 794719) (lf 794719))) (node (node (lf 40133315338247) (lf 3522881) (lf 13959364688) (lf 40133315338247)) (node (lf 15637749897) (lf 1008905283517022260) (lf 15637749897) (lf 15637749897)) (node (lf 11953940559313576148996) (lf 7895981169550786134046) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7047274535) (lf 1130512367516958732) (lf 7047274535) (lf 7047274535))) (node (node (lf 9346855575561) (lf 3408241) (lf 8707908139066776682552) (lf 9346855575561)) (node (lf 1466419) (lf 117655261069379) (lf 1466419) (lf 1466419)) (node (lf 12175328511995280900106) (lf 7084369471799921393704) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 1135037413527748780) (lf 1130538758749208632) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 118209782145159) (lf 756694357796782104) (lf 118209782145159) (lf 118209782145159)) (node (lf 135802505322663) (lf 864790088797028368) (lf 135802505322663) (lf 135802505322663)) (node (lf 1761491) (lf 9298167914032467279916) (lf 1761491) (lf 1761491)) (node (lf 7986815065) (lf 8707691939896383438856) (lf 7986815065) (lf 7986815065)))) (node (node (node (lf 7158066364012550996100) (lf 3490079) (lf 9076626829067826954262) (lf 7158066364012550996100)) (node (lf 56628003282983) (lf 864785690951942188) (lf 56628003282983) (lf 56628003282983)) (node (lf 1548461) (lf 8264952076524132401176) (lf 1548461) (lf 1548461)) (node (lf 1585320401457315920) (lf 8265042170506912530496) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 110512261243017) (lf 3490121) (lf 135255500439656) (lf 110512261243017)) (node (lf 11068316684945203691532) (lf 100066497790006) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 15503909063) (lf 8264952079822667284510) (lf 15503909063) (lf 15503909063)) (node (lf 16577781927) (lf 11006148635) (lf 16577781927) (lf 16577781927))) (node (node (lf 1220629) (lf 3391869) (lf 140750642413636) (lf 1220629)) (node (lf 64325255864357) (lf 756688302966505488) (lf 64325255864357) (lf 64325255864357)) (node (lf 114912724082885) (lf 9298059825442386935848) (lf 114912724082885) (lf 114912724082885)) (node (lf 13577312605488510992464) (lf 138004279394392) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 48932092846101) (lf 918823944382414872) (lf 48932092846101) (lf 48932092846101)) (node (lf 31339772715033) (lf 963875879145439248) (lf 31339772715033) (lf 31339772715033)) (node (lf 48934106488855) (lf 7379562416274619760686) (lf 48934106488855) (lf 48934106488855)) (node (lf 1711436585663037532) (lf 140746615881736) (lf 1711436585663037532) (lf 1711436585663037532)))) (node (node (node (lf 13221568645) (lf 3375405) (lf 108862791794726) (lf 13221568645)) (node (lf 31338833174565) (lf 819750794189783086) (lf 31338833174565) (lf 31338833174565)) (node (lf 12953575583) (lf 7527172385566955733016) (lf 12953575583) (lf 12953575583)) (node (lf 1925351) (lf 8265105225299742343240) (lf 1925351) (lf 1925351))) (node (node (lf 909820592747806859) (lf 3391835) (lf 9076626836764408348708) (lf 909820592747806859)) (node (lf 8707709974640019669132) (lf 107215269527616) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 57729796874309) (lf 7527172388865490616350) (lf 57729796874309) (lf 57729796874309)) (node (lf 128108541313192) (lf 16375513115) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 12147925125) (lf 86865915133968) (lf 1108013059601662040) (lf 12147925125)) (node (lf 134702859460773) (lf 864777994168942608) (lf 134702859460773) (lf 134702859460773)) (node (lf 16040730823) (lf 9297942734051098345516) (lf 16040730823) (lf 16040730823)) (node (lf 68727329415221) (lf 81372987424776) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 101165338624136) (lf 756691603313459230) (lf 101165338624136) (lf 101165338624136)) (node (lf 101717107974297) (lf 1135030259721961488) (lf 101717107974297) (lf 101717107974297)) (node (lf 1108007568553853078) (lf 9298167915131978907694) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1720439936224313406) (lf 134149814779916) (lf 1720439936224313406) (lf 1720439936224313406)))) (node (node (node (lf 4764917767) (lf 3424567) (lf 135252279214136) (lf 4764917767)) (node (lf 92919941079177) (lf 95665028358190) (lf 92919941079177) (lf 92919941079177)) (node (lf 17248559293) (lf 6420223629252828135454) (lf 17248559293) (lf 17248559293)) (node (lf 7852564549) (lf 2056219) (lf 7852564549) (lf 7852564549))) (node (node (lf 1171471) (lf 3309923) (lf 7674728341350577111096) (lf 1171471)) (node (lf 16040452263) (lf 963882481382768716) (lf 16040452263) (lf 16040452263)) (node (lf 128106595147973) (lf 7379472340983537303592) (lf 128106595147973) (lf 128106595147973)) (node (lf 68727060930605) (lf 1130504672680280102) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 84023517546404981246148614) (lf 112155286855696) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 93694038668630720082395158) (lf 864785690750451728) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 44535388905489) (lf 7896071249239915102252) (lf 44535388905489) (lf 44535388905489)) (node (lf 974935) (lf 17180983304) (lf 974935) (lf 974935))) (node (node (lf 104464276177038) (lf 918821190502998046) (lf 104464276177038) (lf 104464276177038)) (node (lf 499739) (lf 6641584554839210524696) (lf 499739) (lf 499739)) (node (lf 761883) (lf 7896125296833490157620) (lf 761883) (lf 761883)) (node (lf 3482023) (lf 135249460641806) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1138821) (lf 3277077) (lf 90170020102166) (lf 1138821)) (node (lf 88255274414894044026257412) (lf 864783498371137576) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 4362575917) (lf 6715398552731947221016) (lf 4362575917) (lf 4362575917)) (node (lf 778271) (lf 7896125297933001785398) (lf 778271) (lf 778271))) (node (node (lf 40134926016521) (lf 3227973) (lf 134154378182736) (lf 40134926016521)) (node (lf 3020251147) (lf 1135006073083625524) (lf 3020251147) (lf 3020251147)) (node (lf 13490495621) (lf 6641611579735509680158) (lf 13490495621) (lf 13490495621)) (node (lf 7986798663) (lf 9932333076) (lf 7986798663) (lf 7986798663))) (node (node (lf 1224988445433233416) (lf 3506545) (lf 9003074058645175894072) (lf 1224988445433233416)) (node (lf 12282405043) (lf 1135024762163740739) (lf 12282405043) (lf 12282405043)) (node (lf 1925323) (lf 8264961092519480180776) (lf 1925323) (lf 1925323)) (node (lf 7584211047) (lf 138001863344196) (lf 7584211047) (lf 7584211047))) (node (node (lf 7896026202252887867526) (lf 878297595049787416) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 9076653869361651925142) (lf 1008905279020367888) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16443400389) (lf 7379508373079091216430) (lf 16443400389) (lf 16443400389)) (node (lf 7852597305) (lf 8560172030501967134728) (lf 7852597305) (lf 7852597305)))) (node (node (node (lf 2483101701) (lf 3260709) (lf 101166076067876) (lf 2483101701)) (node (lf 88859811120682653817520134) (lf 918828892922937388) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 4362592311) (lf 7379517368183718068248) (lf 4362592311) (lf 4362592311)) (node (lf 15101313232) (lf 8265060184905422045248) (lf 15101313232) (lf 15101313232))) (node (node (lf 7379454317793297612932) (lf 3391821) (lf 17181802604) (lf 7379454317793297612932)) (node (lf 11068532865973856010252) (lf 900827140743299136) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 1646665) (lf 7379517371482252951582) (lf 1646665) (lf 1646665)) (node (lf 7584161893) (lf 16845832248) (lf 7584161893) (lf 7584161893))) (node (node (lf 10268876947) (lf 3506557) (lf 936857580050448454) (lf 10268876947)) (node (lf 93091568025198314593337380) (lf 819738698689216528) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 130306155323589) (lf 9298077839840896450600) (lf 130306155323589) (lf 130306155323589)) (node (lf 1657386792527921232) (lf 17181925464) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 10330573028832560988180) (lf 963853888912908312) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 35737953542169) (lf 918844280247222288) (lf 35737953542169) (lf 35737953542169)) (node (lf 103366625961301253300994070) (lf 7896107279136445759534) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 141304224719085) (lf 1153052355618258952) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 11074183301) (lf 3506477) (lf 129753513033766) (lf 11074183301)) (node (lf 57728185999399) (lf 900815593925050414) (lf 57728185999399) (lf 57728185999399)) (node (lf 864796144030826654) (lf 9298059816646293913624) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1990891) (lf 9298167929425630068808) (lf 1990891) (lf 1990891))) (node (node (lf 42332338626565) (lf 3539291) (lf 1153056755543883812) (lf 42332338626565)) (node (lf 61027123585063) (lf 918844280247222339) (lf 61027123585063) (lf 61027123585063)) (node (lf 57729259970569) (lf 9298059819944828796958) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040960235) (lf 2097179) (lf 16040960235) (lf 16040960235))) (node (node (lf 1237015) (lf 95668450738192) (lf 1108019656671527000) (lf 1237015)) (node (lf 9002857885867424759972) (lf 1008893184392282128) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 13624729743) (lf 7527082324569524437036) (lf 13624729743) (lf 13624729743)) (node (lf 13724936101522781798452) (lf 90169080578056) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 12617678988) (lf 783713201077731358) (lf 12617678988) (lf 12617678988)) (node (lf 106115288703129) (lf 6420178589958019465240) (lf 106115288703129) (lf 106115288703129)) (node (lf 53332287348761) (lf 8264961099116549947444) (lf 53332287348761) (lf 53332287348761)) (node (lf 141304157438144) (lf 81373390077966) (lf 141304157438144) (lf 141304157438144)))) (node (node (node (lf 11208302727) (lf 3359035) (lf 13154058308) (lf 11208302727)) (node (lf 15637749927) (lf 819754099167117364) (lf 15637749927) (lf 15637749927)) (node (lf 581699) (lf 7379454321087469649950) (lf 581699) (lf 581699)) (node (lf 16443580645) (lf 1130511267736879112) (lf 16443580645) (lf 16443580645))) (node (node (lf 25839664226311) (lf 3211625) (lf 9076689898154307928120) (lf 25839664226311)) (node (lf 96218744414351) (lf 1008918473160097859) (lf 96218744414351) (lf 96218744414351)) (node (lf 128106595147913) (lf 7379481348182792060968) (lf 128106595147913) (lf 128106595147913)) (node (lf 68726792233005) (lf 1130533259983028262) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 87421443301511) (lf 123156241842192) (lf 87421443301511) (lf 87421443301511)) (node (lf 101717107957911) (lf 1008900880973791248) (lf 101717107957911) (lf 101717107957911)) (node (lf 62128917192777) (lf 7527172396562072010796) (lf 62128917192777) (lf 62128917192777)) (node (lf 7986896951) (lf 8560027915313891016712) (lf 7986896951) (lf 7986896951))) (node (node (lf 999903581552427150) (lf 963857187447791646) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 417835) (lf 7527028270378879615000) (lf 417835) (lf 417835)) (node (lf 1827027) (lf 8265105214304626065460) (lf 1827027) (lf 1827027)) (node (lf 3211529) (lf 1153052356020912142) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1138823) (lf 3375385) (lf 10067050518) (lf 1138823)) (node (lf 125906229436549) (lf 963862685005930536) (lf 125906229436549) (lf 125906229436549)) (node (lf 8389107757) (lf 7895990173451506008088) (lf 8389107757) (lf 8389107757)) (node (lf 1827031) (lf 8265105215404137693238) (lf 1827031) (lf 1827031))) (node (node (lf 79791760605864921497911300) (lf 3162439) (lf 15838576728) (lf 79791760605864921497911300)) (node (lf 15772000427) (lf 878307492667850806) (lf 15772000427) (lf 15772000427)) (node (lf 12027664485213765386246) (lf 7527055295275178770462) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 16040927463) (lf 137998642118676) (lf 16040927463) (lf 16040927463))) (node (node (lf 1225023080250834952) (lf 3375481) (lf 9076897063737167347768) (lf 1225023080250834952)) (node (lf 16308953267) (lf 123158389456992) (lf 16308953267) (lf 16308953267)) (node (lf 44535388872717) (lf 7527136365566029725736) (lf 44535388872717) (lf 44535388872717)) (node (lf 13503521126143666995246) (lf 1130533262130511942) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 13745439023113) (lf 819744752580083736) (lf 13745439023113) (lf 13745439023113)) (node (lf 1515577) (lf 900819985864507408) (lf 1515577) (lf 1515577)) (node (lf 16376283332) (lf 810743597954924590) (lf 16376283332) (lf 16376283332)) (node (lf 1693418338862825528) (lf 8560181037701221892104) (lf 1693418338862825528) (lf 1693418338862825528)))) (node (node (node (lf 4630618117) (lf 3211559) (lf 11006574628) (lf 4630618117)) (node (lf 100617059360903) (lf 1008900880973979692) (lf 100617059360903) (lf 100617059360903)) (node (lf 4228309039) (lf 819738702581776408) (lf 4228309039) (lf 4228309039)) (node (lf 843877) (lf 963875880890449984) (lf 843877) (lf 843877))) (node (node (lf 1006739467) (lf 3244369) (lf 135256305746036) (lf 1006739467)) (node (lf 12684992677) (lf 963875879145463872) (lf 12684992677) (lf 12684992677)) (node (lf 40136939708425) (lf 819742001116659742) (lf 40136939708425) (lf 40136939708425)) (node (lf 7584161833) (lf 16845946950) (lf 7584161833) (lf 7584161833))) (node (node (lf 1220755) (lf 3408255) (lf 1107994367903858758) (lf 1220755)) (node (lf 99517816152213) (lf 963853888912556048) (lf 99517816152213) (lf 99517816152213)) (node (lf 1062963875027697860) (lf 1008898683024703528) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 16443662547) (lf 140754334580840) (lf 16443662547) (lf 16443662547))) (node (node (lf 101715094462613) (lf 83570400190488) (lf 101715094462613) (lf 101715094462613)) (node (lf 3825639449) (lf 963882476215304208) (lf 3825639449) (lf 3825639449)) (node (lf 135804116164807) (lf 7896125293534955274286) (lf 135804116164807) (lf 135804116164807)) (node (lf 1153060609606975676) (lf 91268860657676) (lf 1153060609606975676) (lf 1153060609606975676)))) (node (node (node (lf 1006706695) (lf 3457327) (lf 107764488110136) (lf 1006706695)) (node (lf 57727112224777) (lf 963865983540641827) (lf 57727112224777) (lf 57727112224777)) (node (lf 1441187619047702584) (lf 9298077831044803428376) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1990819) (lf 9298122895628379537484) (lf 1990819) (lf 1990819))) (node (node (lf 9887797121270329483268) (lf 3440993) (lf 1153022670817132582) (lf 9887797121270329483268)) (node (lf 11142328842320922066958) (lf 963880284506996808) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 57730333745161) (lf 9298077834343338311710) (lf 57730333745161) (lf 57730333745161)) (node (lf 1941613) (lf 1130511269615927332) (lf 1941613) (lf 1941613))) (node (node (lf 30238650343447) (lf 100066497314832) (lf 1153056760107286632) (lf 30238650343447)) (node (lf 9002857885867424645268) (lf 900812289282998288) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 999913480043151502) (lf 9297969755648862617644) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 16980549861) (lf 108860778528776) (lf 16980549861) (lf 16980549861))) (node (node (lf 12617678988) (lf 819744752982736926) (lf 12617678988) (lf 12617678988)) (node (lf 864792845495992488) (lf 7379409281792660979736) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 6510288969) (lf 7896071253637961613364) (lf 6510288969) (lf 6510288969)) (node (lf 3187075) (lf 91268994875406) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13355835527) (lf 3506491) (lf 135253084520516) (lf 13355835527)) (node (lf 12416524453) (lf 900818886352863267) (lf 12416524453) (lf 12416524453)) (node (lf 1630403) (lf 756691606333358110) (lf 1630403) (lf 1630403)) (node (lf 15906676933) (lf 1130531058946473992) (lf 15906676933) (lf 15906676933))) (node (node (lf 96217938911371) (lf 3244397) (lf 8781587028970692018232) (lf 96217938911371)) (node (lf 12953444525) (lf 112163273179212) (lf 12953444525) (lf 12953444525)) (node (lf 128107132035209) (lf 6715425583125804515368) (lf 128107132035209) (lf 128107132035209)) (node (lf 139104127639725) (lf 140754334040102) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 118207768879239) (lf 7516741648) (lf 118207768879239) (lf 118207768879239)) (node (lf 135802505339063) (lf 864786790262095888) (lf 135802505339063) (lf 135802505339063)) (node (lf 12396716473473078755400) (lf 7896125292435443646508) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 135805928259798) (lf 6789149491433807593480) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 417827) (lf 1008893184392585246) (lf 417827) (lf 417827)) (node (lf 1548467) (lf 9297915701458217795608) (lf 1548467) (lf 1548467)) (node (lf 2056403) (lf 9298167918430513791028) (lf 2056403) (lf 2056403)) (node (lf 3293453) (lf 101165002326036) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 1204363) (lf 3359007) (lf 17181098006) (lf 1204363)) (node (lf 8412526037914533249156) (lf 783720904101576748) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 16980123837) (lf 6715425574329711493144) (lf 16980123837) (lf 16980123837)) (node (lf 12986944728738600517712) (lf 9298167919530025418806) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 92919001325703) (lf 3293511) (lf 2097240) (lf 92919001325703)) (node (lf 1417261) (lf 963870381587218467) (lf 1417261) (lf 1417261)) (node (lf 14430052551) (lf 9297942726354516951070) (lf 14430052551) (lf 14430052551)) (node (lf 16577847527) (lf 1130538756333289492) (lf 16577847527) (lf 16577847527))) (node (node (lf 14161191059) (lf 3506553) (lf 8560181070686570725444) (lf 14161191059)) (node (lf 29140480991253) (lf 138549404860528) (lf 29140480991253) (lf 29140480991253)) (node (lf 100344827885064449117683724) (lf 7527172394363048755240) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 62129856946281) (lf 138002668650576) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 48929945346057) (lf 864774695835664408) (lf 48929945346057) (lf 48929945346057)) (node (lf 3825655861) (lf 100063074762768) (lf 3825655861) (lf 3825655861)) (node (lf 16376168596) (lf 7896026214343152943150) (lf 16376168596) (lf 16376168596)) (node (lf 2072827) (lf 8560226073697495678984) (lf 2072827) (lf 2072827)))) (node (node (node (lf 78582687194285503361908741) (lf 3424553) (lf 134151425392676) (lf 78582687194285503361908741)) (node (lf 8486285992611741450374) (lf 1135001675037114412) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 516143) (lf 7896071238244798824472) (lf 516143) (lf 516143)) (node (lf 1925349) (lf 1135012667536048192) (lf 1925349) (lf 1925349))) (node (node (lf 13624254603) (lf 3490135) (lf 8560036937906308562980) (lf 13624254603)) (node (lf 15906349229) (lf 1008911876090257472) (lf 15906349229) (lf 15906349229)) (node (lf 57730333745223) (lf 7896071241543333707806) (lf 57730333745223) (lf 57730333745223)) (node (lf 128108541542600) (lf 16846225512) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 1253525) (lf 3539327) (lf 1107999865461997648) (lf 1253525)) (node (lf 134702859493557) (lf 756691601501437968) (lf 134702859493557) (lf 134702859493557)) (node (lf 1062963875027648652) (lf 7527055302971760164908) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 16309182643) (lf 140754334695542) (lf 16309182643) (lf 16309182643))) (node (node (lf 84122707067016) (lf 1134996726496591896) (lf 84122707067016) (lf 84122707067016)) (node (lf 3825541145) (lf 1008923970718318608) (lf 3825541145) (lf 3825541145)) (node (lf 1108007568553951430) (lf 8265105211006091182126) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 210014640652382) (lf 114358605185036) (lf 210014640652382) (lf 210014640652382)))) (node (node (node (lf 1543626759) (lf 3391797) (lf 127555697705016) (lf 1543626759)) (node (lf 10920940896786378440712) (lf 1008901984982138926) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 12953575609) (lf 1008889886931681304) (lf 12953575609) (lf 12953575609)) (node (lf 7047258149) (lf 1008923971792142422) (lf 7047258149) (lf 7047258149))) (node (node (lf 13758472325) (lf 3539297) (lf 8707908129171172032550) (lf 13758472325)) (node (lf 11745452175) (lf 109964249923656) (lf 11745452175) (lf 11745452175)) (node (lf 99135754527523827993837576) (lf 1008893185466564638) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 68726792478765) (lf 1130534359360454692) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 47830836371475) (lf 107215269134352) (lf 1153056760912593012) (lf 47830836371475)) (node (lf 65424767508519) (lf 92366493253648) (lf 65424767508519) (lf 65424767508519)) (node (lf 1071978770662473870) (lf 8264961094718503436332) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 1135041812513980596) (lf 129751499767816) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 10551960982613777399830) (lf 900809546275553310) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 864792845361676440) (lf 711652311524687896) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 12691792317210438467608) (lf 7527172400960118521908) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3326211) (lf 114358739402766) (lf 3326211) (lf 3326211)))) (node (node (node (lf 7305658333200028598407) (lf 3408193) (lf 127556637229126) (lf 7305658333200028598407)) (node (lf 128105521160357) (lf 918833285130903604) (lf 128105521160357) (lf 128105521160357)) (node (lf 55530505183301) (lf 6715389548831227346974) (lf 55530505183301) (lf 55530505183301)) (node (lf 15369543845) (lf 1130538755527983112) (lf 15369543845) (lf 15369543845))) (node (node (lf 10671480967) (lf 3244399) (lf 1062950674377670712) (lf 10671480967)) (node (lf 11678351528) (lf 1008923970718318659) (lf 11678351528) (lf 11678351528)) (node (lf 1044945627757707400) (lf 7896017203845363302440) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1135037413930598604) (lf 1130531062167699512) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 118209782145171) (lf 138551552344080) (lf 118209782145171) (lf 118209782145171)) (node (lf 100617327796375) (lf 1008901980485435408) (lf 100617327796375) (lf 100617327796375)) (node (lf 15101206733) (lf 8265105209906579554348) (lf 15101206733) (lf 15101206733)) (node (lf 135805122822326) (lf 7231952413996934955016) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 1466531) (lf 86868935335966) (lf 1466531) (lf 1466531)) (node (lf 1564843) (lf 7084324427007554584600) (lf 1564843) (lf 1564843)) (node (lf 8389402717) (lf 7896071254737473241142) (lf 8389402717) (lf 8389402717)) (node (lf 3293455) (lf 9932832788) (lf 3293455) (lf 3293455)))))))
set_option maxRecDepth 524288 in
private def p35529 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a9403884ac87230e441fe8392a43707c490d47fd922a1ff2480c011001a062240ac00d03150d5e480881486a70d5c1fb8352a537072430384410f8645bc0ef52998c2e127c2df52978c2218ba8e8c07d23a14a560b986190b854a4e09f859aa523184c319528f8b0618ba946d28b1bba105c6a5528b882210342078d56832306447fb81a520b906460d181a91ffd06360c8801903194a261d6927ca50f4a1c944903904a6417a944c25704b240ba943cf5d1ea609547a752859e8e3d8c1958f4ea50707e40258218a50310cc30485e4a4ff0ecc1cd83ad185949f61df83bb18411c1e28485568e0b1c1c31f8704a4f71804068920d0dde0ab4496884d921a213293cc55d0aaa030c08248519112214293bc67f044149d62c885faa4e71cd43af52718e6a19ec3af526f87ea49b630a81ec86ef03e4013437186ee0dc4204526b8cfe052c110526988920e2a933c11b0315499631e92638c7e1c728c0d18105b123ce43d88f2841707c401a82a5041549860a58350a4bf02ec082525d8c2e17ea3bfc0bb01c91dee3bd86490efd468e8d185faa4b704dc0e942438d4e090a92cc61b03d5495e49f887987e6222443c525586d6494e49c8867923a219a928c59503a5476622691d8a49f111438e524d8c2a18ba14ac1fd052a009a91ac05d2469225e1af822e8faf1fb43eb88970931492e00d8658a4931a4c24cc46f0931491e175871ca22f445c8a7c78f0f1a440a88bd1170f26453a922c1bb07bd244e237806909351d3e334820f0e9e20bc4808912a4870c3c20452418f0a1e0c87e523f906a1fb291ec06b243148ee04b882d905a48e649187eea46f20d4476523588de126404b9233912e24843f6473b8cb21e8439d85faa4631a5c360522f87560ef46fd522d87e621f449a886ea45707c48e4820e923710c422a47e58fca246a914c5ff0f4d12162368484892b11bc24a52279242225a912c1f10415488e03680aaa44310543d447278aea1c9a39bc7a10e6d487e2848538a43b184c31747378e6e17ea90dc3250cbe00e410652198526030408252178eb61eda8c6c44b231917962f28622a42b122c29c5213839210e40ab81dea28310c48a052118eae1d4432c520f8ece1efa906c4170dde1eb2905c4110bfe1814904c6250bcb1164292c8db11ba221228fc51f0bca149213ec6010dca45e2059c1f9008a19f41a1827d043d02c6059800d0161481e03680b0a3fb16348fbc5490b811f6e3f787d980161f6c3ec51f5817e14ac072513f8b7617ea823c6251fbf1f147eed16d11a5206648e88189fa307ec1bc82730481021602c805b00ba015c02a80851fba404c82382e503f6480483f8fd10d4e420c3c4905904d60de411d4fd1a40241fc0fd91fd048641641c487892105021e32f820a810b043402c8057010a40542a48fd0810b043402d805700aa02147ef904905ca1aa490091d723fa42241c4913f20b502160428083010e016c02b805523ea1aa48fe91f70a9248049038fe2a3ef1aa48fe82e523ee481e7f087931fb147f60fd9206a3ef07ec35482e51fc613ac13791f723f9481e1358379048147de8fb8240a40b161c2e152038b1e17ea900c1fb0d3a09bc11f42ef81820bbc08251ff862e10228fec47709d61a6c25651fb861e0e328a0c41108b143e68a090f321ea1e1c87c5141a27e44f43c59140a27f1e4c3c4913ea3f3046c0c751f782f22fb2436c90110d947d62a48fd6a3e7161c2fd480d9246203247dc92111f515162a085450b7217ea8f8c67f00a61242449c8d1112547be491882ca3db0e645f34833823a10223f0c7e11065478e17182dd0811230e48088c28fd720a431287eb11bd207e8f1881ea3d71a9c12051e983f6090a8f3c11b03114796213845ca3c724d446951e1829204dc01341438266050c01351df8c9e1d7a8eec2f705f22f8a8edd1cf0c49476630d810303d9475e0fd86a904851fd648a87f4a3ab1974331872e901f240440748f7922a23da3dcc79f0f71474e491888ca3a31aa412048b9926a22e2424c9291091473e49388d4917f237445f51cd8fca22f2435c8bf11ba21aa8e5c41d03a9472644988d11061471e446892311dd471621581d4a3871d2c20a87aaa3831b3c38051bf92161caa8dec939029e1f94433836aa3771a6435f46c98c7a1de2363c6c70c7a1b228dcc3b5236f080c81749338d3e1de2485c933126a24123f3c7e7121546d68b68924a3670e5420182f2a363037c0ea51af83fa07fc20451ad8f3e10a437e87baa3571e0c3c09094a3531f9c4038112a34f464c22a4809910a044c3f4c7e91011469607e81eca347048c0f5485f9252217a8d0c47908f617ea8cfd1770e5d467637382aca3370c3c8ccc293084210228cbc3b10e9611548cac7a92327249c43f5191884604f40e9518f886210bc6ce518d82e207aa8c5c285060546264158835924220d28c3d16908b5461649f918388aa221e3f5888691c31f5c470863aa3031f1449d8857921a215a8bfc2d9120a214e49a8852a2fb046c013517b8b0e166a8bcc72b0f5a45de48389279252249a8bac1c9086611640f0917390fa45c649a881ea2df24f4413c8dd104d45b649a8932a2d711648b4c933126a21f28b3c0e322cb109c0ea51638856117609f81d288b711741f0845a8c530724304843303bd189e31485e10c4d45861d1842f08b5) (ReplayFast.packedGroup 6 0x1114235536981d205929b3c5db0b9a2cda94fc4990e464a7a9b2c8ed26c7489c92453618a12485209cc13902494d7e023867109214d76037826d01594d6e20e81d2a6b3111c0f353578896079a863c767218d09d613a806f01594bf634c92fca6ab4aa424d535384da01bc9595351916e223a9a7c4910cf6166a9a6c61503d14d2e03891a4a6931a5c35f534791ba1562286c50d018d4d1676c85faa36711248d953438c3607a29a0c51709094cfe8e98486a67745c40ef532b8cba1aea953d2a7256d4ae695c9248a65319dc248531d8236490297ac5ef0bea155a973c42303a94ae6450883d04594ace17392898d4608fa93dc03b090d49ae3098706a483062c0c7844b242f186c0f6520f8d5212b28d2c69b0959467607987d8926b066c973424184d60902494c1f924d51d3e0f8874e923b1a7c98e49158d164aca486c41724f523ae20b919c91d311d499d48e780824caa472c06b2655237634b930291b719b495c48d180d24bd2467c451251123363c09240810f07c404348cb8f3e485a463c60b241d076e0e481da83c307240f0420f83e2083a104c1f1041108360f8820c890311b4240448388da120a244c46d0911077e0e481de83bb07240ee423183e608c2114c1f30451126e237849a845b07cc116422b83e608aa462c44d23491276237849c9113132c9944829911220a2405c889101521ce46e88729167237446d48a791ba22ca43dc8dd114d207646e881c8fbb21ec3ee47df90f61f7a3fcc87b0ff11fce43d87f280172344005489f91a2227a3ffc8d10ffd1fde46887f69163243445848a5921a2292420c90d1081201e48688068d2b247434a48a3923a228a430c91d10c120fe48e883e90e324a443847e392521f8a457c929115d21d649a887490c724d4431485b922a216a45bc915116d1a5647586948c7723a431d48ab91ce18ea454c8e50c7517b646785ec90ef232c2f64875918a17b2439c8cd0bd921c646385ec8a0f22ac283485b9152141a1f9c87707e5211643983f2908721d41f947e390e20fca186c85b06190a4642182908fbb2114148403f8fc600fa005c7dd00151f7e3ef800aa67b193c38052cf80c64b3a95bc069256d0e4e23b8392a59b1304966527783f249da105c665041549260349248a437095490d42ef80ea0bba3a0c7a10e810a760fe829c847f07ec11f423d83f608f2110c1f90441087e0fc821e843707e410d421d83f2087211dc1fb04751b563d186d48f6f1e7c3db47b58f3e1ed2256c47709590c660ff8318843307e410c47bb8f3e1eea248c47509210e2603c8388a60b1a949824fd180f23f42060c1fd0181480603a9200a3af01f48eb51f188ea47c299dc53109214ce620183ff07194cde02384f8a66b161c2df520784da481a999c169004d474613891d0a6630cec204532f80de07ec13682e5047d4cb628885faa6570a0c05448c989962322994c03b11914b4633b92d0a33711248cd483d90f620f2972c24f25c90db61b68408a46f142429d51eba46e1aea823c607208d0e260fd838923d54a7e94f86baa64f17d42e4532583f60dec353823ca647186c990c5090aa909060fd8241047e0db48f1531f84d64742987c46f261d4c769518776a63707cc168822c890f11b4243422f83e608ba972c1f30d0e4b92060c6d301814c66135837907b94ace0f992cf05a24aca98bc6850fad090e03c81fb0712090a98ac685093147460fd91d0a62700b40d28098a62303ec013530f8b4e126a464c46d0cba121a45ec5ad0bda22f448e88c8a3a30de48e8530d817e17ea985c6d10bf523ce3f988f30d754c26446809882cf04640cd8166a60306ec9805307907a18ec43d88e88aa315442fd530588ee01ec2de84ac92471b2c471c7170c7623f449188e2a6070a1c3614921850e1b1a2aec5090bf515662ac85f10ab91fee49087fa91ff245447f5301808602ba97fc0b501e921be49a886f07e54b0634d92c0a5fb1cd43bb47fd8ffa4b3a97dd2f701294be6336809aa5ef1fcc43d88a1092f11bc24b52f586ba4ada957c069255e4ada979c1fb23a14bc60da80aea5bf01a496f52afa55e20f2977c66f24611ff607a87fd11354bb633792eb8d321b02974c5f50be216fa961c69d04ea13d496152e7807604642438167111620464908810a5cb0d7411752e38bea16fa968c475009a4b42970c2c90e2d4b7e34792a701394b7602e92b1a562026296dc5090ab502760f9809ca5b31b2c37952d78b421dea96ad25924bd48061729200a5a70dbc20452a7a54e227a968c53509214b0633892c0a59f1a2c24c40c185be0ad4060829ca59b0174347438787020e1c20452cb86ea1022964c92311c618ea963c1fb04814b1634d84e7258719c43624897a5620252348c1f300b60276348889681371b3c38140018136000404e52c189ce1afa8fcc1b723f14af623692bca4730a6c204488da472223295fc0310b8d4af60188486a5771a7495cc26f0d814ade0f98693045d3f4634e8fd0a56b0d642d0877ca567227c953822ca5631fcc957c87b11424922347c46f0d1e169424d52ad85ce4802955c28301610af615e82b308114aa68e98898a54f234441d52a58d3e24cc951c64f0e394a86160853501c9240e41e86cb0e3e21ec4818716a53f489c47645c788da199c24345c58b8a17bc2e3529d81321fc646887f08727)) (q (ReplayFast.packedGroup 6 0x882a8ec0c92a3704fc0e8520d8bfa51ac906551987620e946e65517827e1662a8ac8870bd9544e09e95118856074aa6dc0c9298524ae21591c50a661ee2430c74b082e1b9c3d4892b125a218442694da88ab1154a87d1690f85543613582f2aa171a9c11e55098192073aa83c5ff23855416146890c824b16340925503888a0bfaa80c203076a1adc23490c2a9ff010c05654fd8afe18baa7dc41f0f7153e649b94eea9ef107422e54f580ea08ea8a8c6b722a153ce3a58798a9e31c44a77c4410c1e1f12a76c3b529b50cce2098203076a0cca063c511018d53ae33c821ca9d31f243dc52a38c924a8aa73c6010f5953963b4830929c7495c3e154e1883211aaa6fc79928a21f0a42cc85905b1530e20983090736080c19694c3055d537633c821a90b3209c42c54db84060aa4a6cc3ef065d45de8bb8728a9af1c443e054d58e964882a69c0c90559534634f871ca99f19f433c87baa99b0a3415654cb88561ee2a64c6012419531e2848536a98b103ca5d887f08aa0fac1f482ad0662530e430884aa977212442f94baa9830fa419854bf89561562a5ec6110c6552ee15683ef066152e611b9268a96f002c45554878c16521aa5ac767296710d43e154b1917e16c2a32d4670e5617a4a328906a95f22cc48f54ada2da52ae303944aa9530eb422a54a784220d32a52c7110f89528e8da87a8a943469c3d5549f8ec2053c1c8549d8c1e512aa4dc4552933464c3d654978f9a18d2435c86b06d55256453851aa92745940e9804901b204bc01354918612520e20a9482a91f19ec248548d8d4608f2a45c7690f8651443cb5489862a4ebaa43c7670f85521649291c2a9070cc4430892b0f55520635b872ea8ff471416087b8a8fb161c2e0547b844a0da2a3cc3090ed208941b488671272512aa3bc7691c0d51d60a28350a8e71adc3cb54718e22519aa37c6130c6151b62b6827c90d3215c434546b925e22cc30f54698ed20daaa33d1bf0f8951964578520a8c718548c654618b9a189aa2fc4410f8645bc0f0545da2da1f0aa2dc927238551662f48520a8af052c0e9515d8ed24572a2ad1b50f55514e3cc94518fca24e2a27c12726b551363b887c2a89710ec3b487c2a89317bc2cb54478c2218c29fcd3f90a3551163f2892a917f22fc49e48a7914e24baa21c67d0435510649587e50f3950fe49688b10a4150f623e851aa877166c2cb943980a24ca2a1bc04f04310e3e0a78761071d50d6339821aa867110c1e5846aa863201c412542f88920db4179542d80b6130434980992466126aa15c1b524cd02be9a584ef02f202ba9a5c4ef269545f6039917ca8531a4c1165427823a0c62178c07505e1508e32f802f0fde1fb48f78835010e08349c48413051a508aa12c099010a0002a11c68700b64e241178309086e210e16c885710854c2601881a90b8f4c242e354218ce61b02464c02d26262234464541f80624cfa944c075251150763399230a83721bc42382aca81b00b4a06519d8096087231cc87d08b106663f68811106a1fbc0f993c706ba046431c8229233a0662a0cc4610811505e1928208a82b20b410653f7809e4fdaa09c66b2715504630c81eca81f003410f540d899a121aa05c73906315026027867d0696087aa03c29d081150160188098a80709dc1a1821ea80300ac341810d11e71c8c4798096a75b4eb410653ff88d209ac182529f8d064a7a474c67109e223a29fec053275123a602688e8a7f714849fcc8b110ed4ea613493a88aa319c49ea454f8a9e15429fbc27f0ce64fd61a0821ea7df0c9c9f753f38cde1afa9f8c66b09094f6e346802b020e4f6a9f7c66904194d063359340a7db13c436153eb8a161b529f4c30f071d4f9e25786c68faf1f5c04c53e5823607aa9f1c68d04594f869b187eca7bf01f412053dd8d1a016c08593db85a2025c91f822ca67f026499f87eea7b34f5c120863d043e087419a82b123c610241b9823aa7af0adc19e8218a7ab139c24853d38d5208fa9e8c2b10811462e174845f23154f3e0158107279b015c967923301294f2e03780aea38f12148e386baa79300ec192820ca78f01941ae822ea78b19f410f53c3861e11241c753c18ce613bc34d86c4a77f05148bd53bd82da04929ddc281008a01bc9d453b98ce6087292ec58724b94ede2f7862ea76b00f43358487064a22543f0820ca76708249d8d36310554d969b286baa75f162c09253ad905e203c09553ab8cd648948e48486a7531a7433992c7047e087c8cd821ca74f19fc10f53a58c3248129d1d2570f814e8602384f301594e7e33f821ca73b01b40dc80a8a7374cfc44c5399808a08629cbc7df114212729cac61725b54e4e8f7839f04194e46037826d01514e3e03884ef01594e3602384f501594e2e01e8486a7131a1c128822ca70f1fbc3f691ef106a0834912822d045e104c18f828d086e1f8c432836aa3d3016c1289312890700ec24142f185e21a8c8f4528985e24a220ccc11903320592987c067261d1b4e369937ca70b188c43888d4a7070c3c1a65381853619629bfc5ef0bea156a954d2a9259d119632386fe867f0cfc23283dea6fb02f414e537b8bb6173462d5379a3b2306290bc447242d4d4634b93748af34d442bc537785920bfa9bac66d0d814dce2348302a6e311a4182536f86de063a972c06525c94db602080a8a6d7) (q (ReplayFast.packedGroup 6 0xa341545641ac8237128d4d1a91049596e0b493ae86ef03fc1bb52938b0e4a4ab2cc3ef059a0da2988c43d03c104060809310ac730c448cc40fd81fa58e2a98c1472a61595e1d39656ac1f03c421e960eacaf08948225655a4be00343bf565382960d32b28c48b0eb1593e03c823eac9b04d40a38026ac9745cc22c564988660ef4ab695c2a4c3108c9305647a2e60782b22c08b1ebd590e0a28352ac8303c466f563fa16a42a438f90aeac7b100c1fc9380ac77100c1fc834eac7303dc013563783d6468c0c75635869e0d44027821c903b2074442563396262c5c32c4d798dce35e2162c4210296075c1628352ac63143c36a562f99be539c669562d8622009ab15d58706a91fa63f48884ac530a64179562583a658940ea5381a35e4e04204562780964ee2b12c04901c9588e0ea81d300921dfab10c0f103c11df6320863d0ef90c4e1898354ac3f02a427e53d188420cd49e8561da12614cc0ea561b8dca42bab0cc3ef05a9585e2458536ac2b0cd420456138296075ab08c5890b2d57de37795f6ac1f18340f0560d8afa4852b05c57d246d582620894c9121a24c41f59607910e1162a2bc42328ad58160b1860d03bd467e372856d233e539ab01c4210296580607181d6a9cf1b94a7355ff8916167aafec3b908b557ee37390aeabf30b1c1498302abef034415655f58c2e156aa45c0d12a81066624f85c480cb01940cc5471887e51c29ecc43b2915099613293d89253014c494533f896a4cfa095c039025557ce27b8274ab4712ecad1556f8d0e55baa4dc4112935555e02d9556aaab1304aaa5551806a5542464c4cb11914f7e35493de8ffb018c3fe529f89764a7a9edc06127b5529621f94a4ab4b19a4ad2449980ba1262af8c5872a2d077630681dc90c30ed4430547f885251faa12c02b284947a626b91e8a82f00e4a0b53ed8ce24fb29a0c03526814eae01e93aaa6df04849b752a1809a4a82186c1f706190a460fa82908fbb07d43ee485b88e2216a283c4710a0d577e30795dea89b10eca2655d98c265762ae5c6132b9556ae03895aaab4319f4ad053f1807a4fc2ac5c26f2b1550a60349428aa9719f4aa552bf899a4afaa15c06d28554f5e13b93d6a32f111c93651178822465a880d1170f021e243c39100ab5b186caea53558cf24d5219dc33b2b594e7e029939ea9d3107ca74535f89ea4d7a907c07d241d49de0299276abdb11048b8916d2bd957be2239538abdb183caef81df0ec2053c2e155eb8bfa15a431254d9a9b20a9aaf4c6150c61579e0ea95e5aa8e0392af1c1d303aa02ec8f055e18292075aaefc4410f8557761199268a89b182ca2655db8c1610d43b3950f2b9d5766284857f0ab5575e207845286c3183c8b8916d03be0d843e155d5889a040c0f755d38d4a16dc25655d18c0e188aa49c4272925573e1de845aab9b06149ab55cb8afe18b2ae4d16d0f8a1f042f5836310dd571e1d0845aab8b0784a188114ab8718340ac81deab83188c7ee87c2ab7f10d4a3855bd8bc6178421a876729621f0a0b8c17108960e2aaddc56d022556d6ada855aab731bf43dc55b78fd60782adad25f00ee1552ad9c5fd0c4956c61ad82d2ab5f011413c9584a6ab012c1628220a67f00c432e933f0d0a00c432e85d526aa121a095c32b025556b608e940aa713016c9c455ab89da55e2ad4d34b0c2e13bc9af85870ab94f5633884e727aa01f48d295a78a124972ad2c32b0419568e034929eab33474cacc55a184ee552aacfc27706a147ae8f5822cab3b15f4383559b850a4baa8e4c66b23914ae603492b8a39300f48e4491580d22452134c2692b0d492e00e924aa39312148e49224aab713c4aad529da792068c94e8830a5731a4c95c53c98cd64f22accc65d0909565e2729594a3b7476c3d655958a5e47c2ac3c04b2b0d564e3d7959188d21f32ac7c04f2b0956360299584ab171a74ab35589836a02a2ac3c679058a087246dc69d11b5561615d94eaab07223498954038cfa500aac0c88b059256029d6c66906564eb2ac0c835045955fe339827b0d8555f646e855eaaf746249124499896e1262abcc041015948ee91d9224aaef092404b5575a806087cab9c3410b3555c630781e0aadf196c12886baaadb45cc22b53d380fa4f4aa00c4d50cbe095ca00556b909a220aab4c60f293a45bc90955678cda1b0aab2c19f0b4e50b2ab1c69d0d81517e307945eaac31a74ab051dfa3be1c02ab0c2730d81557e33687030c8e1afaaaec6770a5e026a24dc05d0935556e33b852f092155663d78596aaab01741299554aaaf0934aaac1a901315546aa8820aaaa7011c0218598aaa320c43f89424aa5f1824a97554f8d3a08faaa6c43308ad07760ac81dc91971094465554b8686086aaa4c6770cea165aa4dc5ff2935030e06180bb0bf60fec0ea5547a38a0124a88554582fa060c01347598b0e16623a9c7530eb21962aa1c60729563f7431155418116045aa9fc44b0c3206140f5553d889605c40f3553b8c3205cc0f455398c3205cc0f55537903e189aa9ac627022654ce40588deaa63037c0eb45f18bea17c42e1552f83c20abe40f862285570abc1f282aaaa5b45b48b8844129de078438480e70abd4c9e30b93270abd54ae2c38617093e4a642e095298ec2053c94d5527888e1f4aa92c2350721548e21587b6aa43103ca66551f8cfa) (ReplayFast.packedGroup 6 0x5f6611182d4afaf0fbc18e82a6afab10ec3b89255289930d61db839f1869477e33a91deafa719cc10f57d1a2e255c2be7c3b51aa50b6e388911485af0b6c1f582d6af8b48dcb0585612f8a3932be6c66f0d8219243af57cb82f25f2630b9204af8f0c2449b893910be219c3f2833106d6066c3cc5605887258129d3c053274d5f1604795c4af8719bc3af57c18022006405457bfa8ae5afc6fa57bd89da1702b8bd71720bd5eee23d84750b2d58d63ad9634af731094b92846aaf6f103c154559fab3e0d52bdac55f093e161227ec06b09f958d621296350f755ece00b800d01c95ec6307844103bd4d76020935caae31104ab85763aec601141a657af811a3d6a453c51f114e5322bd6c45722e65a82bd5c419088a1f2c235571dae3a0bcabd4c705215d5e9e6b48c072bb635fabd2c24f1ef95e8e3778e58aa1b0a2c384950c8b63178c2d857a18116314a286c29901b61432bcfc42f08a55e5e0649796af3b317c0458d36af3714cc3825799893e5a6e30b969aaf2f049c0eb579589161662bc9c6750e01085e10b8352af2346143e2578f8532031abc6c7e70e51584e287925ca33b108cb09814b23395d8e1a6976304395e2e33c8700af131dc43e352398f4648e2bc3c85112215e1638c871b0cb15e0e2c3848b0b2d5e06ad38704aeff19b4360977d8c8e1c02bbdc70929dd06060c0817b004d5836284960caef33d747a8824b1e9d5dde2889624ae735ce460c5725ae4a548abbacc410116346ababd75718c155aeab59770ad57108cb555531884654c245fc8bf0b595dce2c685faad1f186c8d0968eaee3103c22c576fa2e2214c0ed82d3029e088c1c5576d8eb64982bb5c823103206babb4c6e71e731c4479c55bb81a256ea576caed15e2009abb3c9312ece221cba48e00aecf2494498916d110e5134ba48e34a33b5d8c8ce834cab6310fcad84363839203c4b10945f104220943f1885706c60b4a1c7c60f088245c48b6838eaecb14ccada5763869a19f41a857618ec21722bafc44b07195d761f99620ae335c64ba4575b824e544242cc0f110b258827bccf791a850fce41383f2ac6b0d3c33c9634aeb303248e541ab904620640d55757811634e2baac0f128bd1b4e3698408aea71bbc8575751a862043aba7c93d104e570aba6c79f2b4d5d2e111838cab9310fc42995c8ae9310d422c574780e60622ba2c3bf011606cab2cc43722da218cb2c886eae8701ac0545741a3261162b9fc51527e15cf621f973b8e220b62b9cc08b19e95cde22381ecae6b15cc08b57338d6a1cbab98c619030a07bab97c61b23195ade8b697148fb71f6c04c55b1ad6e33827bccc892d7e36127bbc821104a1f8c42b95b09ed33ddc7b482551ef15cb62fb8598ae5710fc8b89620ad9f5b3c7a9904504a2417ab94c14b06a95c9e3e9947eae4b0d14a8857238b0a424aa32c56d087e1c44a3257218d560a22210c4212a220d14b8d571faa220d143dd571da5e6157a0b7c16f26855c6e8e282c10f755c668b99620ae2f092c82254b9a2da52720bac17529715c5621b968aae27111c235571187520efc61a570f8d461c72b86c6a32cc3598438e570b8ed21adc83396c920bd59b63b0814f2cd95b2634c96c90ef15c268b38e2eae0f0ddc9a1570589421562b81cc9b2ad23062b80c4410c1e59aca7756ffa0aa0d7c83456fd861e0e2ab7dc08d0bba06c2b7cc06d00d6079ab7bc1eb00e607b20a3c421028e03740e756f581524db402181ceade70ddc0f356f18a12157ab77c06d03115bb618387e2a7470d6c9d156eb8ed2517ab74c49f2dcf185c2aa56e58f9e427ab71c04101555a66b4c8f7cadc33c2479b82551dc95b7e3538075047d5b76b5f8c74adb71a643bc56d980d602b40078104ada75b4c6d056d7920201b405456d59b4236fc64d81638c1a1104a2681632cd55b4e70e96bf19695b46b688253049a40b2b68cf51048e3d3ab67d6cf049e09347ae56cfa09a09647a856cd887e521ab65c08b1d015b2632086c0ad8f022c1df8f52ad2b1c44372856d28ce09f4395860307ca24140f688532d294e8e21b835f05964e8ab59c2252d655a1e30d81eb2d0e07b2b62c25520595b0e3b490baad831c7485a502ba20a40ac0ce8fa6ad7f10f48b756bd822a1cb4405c80b12215aee3b087c6ad73110c23556b7a2de3992b5ac06f258d5ace1d49044a2df1c44b10916f29dd5ac630594a4ad5f055c1b556ad829e07aab55c0c92c255aa604685dd03655a9e1e2842104225a961879652ad471d840a78394ad43183c909569f80f24c9ab4ec0e3246d5a6e97a85c0ad333dd41258facad2f022c7a9569581ce0b62b49c4110f555a46426882490b31c4442c568f86ee07b2b46c7d320d15a2e3b494d6acb359643e056898c2e483ab43c16906ed5a160788112a97f1c6c0138101297d394e2b68e52ac630a6cb18556baad65482b41c49f09f55a0606e8376acff1f4c465567d8e861e5ab3cc4252cf159ee1ff82c6acf31d6c3dd5677a93a58bab3aced1235d59ce0268598ace3127c2ac565facbe357ab37c177094a1712b36d5df2cd745bc0ef438fabbe0e3c0ef56698bea14f2b33c3bb08b559960ff962c9a5734dca738d2a86c310d41b0566382e656b2b30c7a3052e1022b2fd49d191158863079620ab93572416a4361924a24c41b09182a66705bc999565d8dce)))) (q (q (ReplayFast.packedGroup 6 0x1f040c295cd0ec2039c16c82d70516088c1c8839504ee0c54b4082c68e93103422d887d22da21fc49382f50e47539c8b38db92fe6470a376c45b10fe249c43e916d05ea10d42289457162637d458b8e651b8a5abca4391c3222e1d2c7bc8e5f0c021b5c70e8e59157609dcb69430b851e114422d887f124e21f48b69457251610d418082c906161c8c3768a891bee354ca7386e7290e37a43d487ad1bde1d143a485e12b4e512ca5987c51dee1d9438593068ddb0a3c22883010616116c43e916d086a1bb48ec965f1f9a387e70f949d19c11bb6147845106020c2c391845b10fa45b443f9457251610d483498050dda33846448fcd8dce445a376c3cd0892114421a89270dda5c0c37392210f5a17842f381031f995c0eb8c97a68ddb521cba7430b88a20c04164845b10fe249c42f887d22da515c94584351bea2c4458a8e651b0a445c8e186ed0dbe17842f3944b29660c2c70e876520d208ccb819307079a0a0c14288ef21c23df462f808d0d755436073966ca98b4714a8880c9024e0cc4a6283091abd3fae30b95ec9f9b5974a8687c48e470bd417382e504d609bc13691151fd644347c48723020e1c7c87d8fcd2f364442bb2c0df03a15d3e7309719830a56b2b81c6ed0dbe0c2c964530783e64c1c115430b86161d1cbf2886eade70b0418056d3884e038cad38407058d5abe21a94571bea371466f840d2e31596620887acab6356c46e355bb809a1dfa7bcc4151d9f45b4b2c85eb289535a6bd996e282df0ddc0b780268e771a9439d4abb8c362aec8c698089577186c22585091e124464c1585fb01be036c2c596f29047159c08b43d3ad42208c43383d28da70a3420987e287a71da419743698c02470a1b1c74b0f510cbe184839d2d5d0a3e1b1842b2a46532c3a186750dae1b4c1e98e3b19825afc6d58ecf05ea065471d96bf0882183c0e48abf1576515c6ec87431ad2104c7bc8e012fde0c243b493d902c65394a2f95df306238d414780ed126e24e4713885f10ce029c24f8331065e0dac1b4803902ba4ae43ed8f9a9ef35afc6d58abd15820f3411984491af2100c18b831530025e14400813f05e6075c07381012b76037c7174ecf9c763304b5f8dab0882183ca2b8dd930124714a88968d0192049c1ec82f5046635a420994bb126e20847674da1a8fe0c021e9c2fb05f20f4a61ac12706610fcead3870287a75d3ca918743186a0f4cb6983f31ef20e7c8344c35ada636841f98f792e0630d4b5f8c8917ba104c3b497eaae9f10acbdf5709a4ba569c2878702adab1104ba79486acdb185cbda95f487e7515c6fa8e1d06120fca7bcd4571aa65fdc65343f3a8ae36146e296411bea337c209828d087e55c40e483f28da70d8ca6586d70da638ec7bc95b91c5e15b4b368e0105ea38ec6d591bf8e2246fcb8a566d86c61b4c7bc842b05ea38ecb868daa9ef30d8cc1c86d3a996548c215879f088e5c4c8e2951107920cec17c82fb0da50d8eb8483631c763304b5f8dab05ea3de2a51c427082a539c717941b827e58027bcce3b198238f4a2b8dd9082a35a43738f791c021d2ca51949c9ef338f471d8d690dce3304b5f8dab0882183ca2b8dd9082a08cc3a587a9124a45c48b68ecfaae2077caef94ef01ce600a6bcc4490466110430795dd2cda0e321b1c2fb06c656c4bee436385f23de420b83630dce60ec6d096d31d9e5b5430b8d79215e472c28491c12ec93b3ebd183091ef2105c1b186e7051a3b3ca0d583b883a5efe22183c908d55e8ea2b8ca72f7e3652b2ec8490fc60aa619082a8863b1b9c20b8927063a179c3d651c1a3821b3cc0b43639b8a590466f84412c42517c14681c90ec20d8cb69844307925d2aa0dd75928350c76146841710921f8c18e965cae97208441287e310ae0c1cba582d2ae13515cbd1983b23b238f46ec84151c7636ac388946d2e1160eebd19839a3b20c02bd1c41d088e0bec76898371af31c148578d791cb6361c3748e649af35e8c3728d78af475e8c6c258378c3646bc8d8850923465a3aadcc4292b7160d62148408b06708cc1e68170b0631ad471d582f8042006c082582d873a0daa39cc7390ebd60ae28485fb0e6e163c3af86750a791cfe39f858d063160a60a797c8b04f0e64bcf57efb04e5fbc6ec582787620e7c70057ad88825eb2bc8c4352f21609627680aab0475b0ca9c877a9c23384470e94e71c3d6086206980eaf13182cbc4565986125962c0fc7670f31607620a94e6ae1b112c1ac8711216a186c0f581ed0aa6153484290930ae64abc82a837f2e195f6e1f783072fb5606e3b390bab0331b94a3256f383025bcac0bc63d0e3960560ad97d4b0273994b588e60acb31da4b2c58119b8e387cb8a8e64afa35f4443e580f886a5f8ac06c87d22da521ac03d457300d60068b8916d2ae253bc0739800b017202422d572181020804b90580987620edc6205807994e601621a860f22ea1164073887d22e245b40ef95df29de600e0a787610e1246cac00c70905e55ffe1d88cc0affb1b5c3a187ba8e6b1cd43bc57fb847246cabfcc43d2e315fde6ca8859851a10f442c57f58d361962bf9c5e129495fc61de8c26afdf0e946e757eda2da5292bf5d7c72d15368621f843b1b415fa620f846aafcf08cc8d957e585420cbabf1c3b108ad5f8618a95dcafbf162c2c48318afbb0be46e357db871a) (ReplayFast.packedGroup 6 0x2d3c16d841f2d710b6e1478b7f087e2f143888b6f178e1b9c16d831d29f143ee14782f916fe10fc5e28b8f0c36111c87d839707922e740f583090ed246f4b8a50fb888e0a3c17d82f9171e5fa41478b6f16fe0a3421f8bc50e22104c5e386e705b60c7449b8855294a5ac4b9d82d50bd62efc07393a32e622e72878d283286e073a86ec13f0b3919f633e875e9ef300c494e4e6585de0e1a700d82f1c02196272dc0192e8d38be06e813b039d04861c181209c3f01140544019803e0064082453fa6a214fa708c247206938069258023020937de0ff80250036062c1ca43198d6e0ed4861412182421cf418c4de988761dc4bc4925328f536ae11283a92c3251ea69cd4cb2a22471436b812729b534ae7bc948499d754e41fa845c962b04ecbb24b1182d65f82434d4510f350d9e42b893b2e290b5e0f581ed029e039c1b3886905ad2bb630d96ac90b30324a3242db85b6470488847dd82ee01ac0e247a9884e5802147d45710b20a3c6fa87a928fe515c653844122de36546fb82f70fba37623d4c85928fe515c1478df510b237dc3d48dd9086a1f76208845910fe249ca7391671bd11ea642c842728ae0a3c6fa8ceb05ee4c1a147c85928fe0a3c42c87a91a56540c6d582c916222c5421a840d08b221f443f916d124e1f748b38e112cee387a3eec435081a116443e916d22e20a4c213829f19822bb469c8e5b19c20eb42b6957129de03a4385916d29de1c248b8957101ce577c22482c90fba50bc2fc966d0ece39823eed16d29de577c8b895710c1e077c0e4838f21f60c1c2c2886f095e1f7445092cf21e2127c73085a922092bb621a840d08b221fc493887d22e2109ca73962f0c1e077cc02813f2a7a053c11b81d701b252245764cc1884e506a58ad50305922c445608abd1a3638f466094a3082a1104307892522e245b40ef95712bbe53bc0a780e70ec21c2471797671c024c9c1b284a925e6127c58a85851c4e15cc86e4e2f957a2b048d98237162a38bc35b919e962b109cb00850d02852c462138e3b16222c5466f8e65086a103422c887d10fe45b449395df29de1a2409f96011cb218043d687ab0dd61b743a388e29b5756c420a94c51b5610d422c887f124e459ca73949d2c5d36ae66096bf1b555316b578e3a9a570a3c3d4885928ae109c8b3947f06060b2469594c51ecd34ae695979ca98b02c4b7a84af00aa128c037908520aa4ae43499249298a2284834883d07aa0d641184d2baeea5d5c21a840d08b221fc49394e72f4234aaa9ec42701ba5782a81d1d9060553161d683b318811ea642c947f0f5133ae2238ceb08d51ea6a7b87a899d70f2c22395ef3046385c3bd981a8f53216417b87a910b20a3c98395b1082a33ac8b386b7233e334ca4ed6bf1b714c1e14788590836515cb898447260e459c1ed97572e725c3421f96952f4133aeb6e8cf48f5333aca7b8e6510b2106c14782f70e965e7420a8d371b8a4c1c21f8cdf2c82183cb108821104a249c40391c30f52043c30086d701925f1472c5307888e3d9cb7c96f49b0f111c92c4d85887e5882675d47f10b12aee69b82031b092166147945710b237d468086b71576548ca6586752a2242a497586c721761d9c2c992991bdd2aeea2b8df51a021adc6a98df70dce42bcbbf90a890b30a3c182828f10b233ac6c286b71576548ca6586751b0e5444854959b0d8e42ec3b38593253235fa6c3d457051e4c1c6754abb90b236141478ceb0d6e515c6c3874b21725f348544859883a0a3ca2b8abb186a21641cb91df1576532c36b95230e861e7c209936b1a621d9c37682ff126e4764aef8c74a6d719d4b844859a8ae0a3c20e8abb186a21648efc2032085216620e9713051e34dc9b588589577515c8ef82032eb22aea8efcd371a721d2c37390b923be42baa05d50308d54c1ebe79068986b510ca6e87b495773f2c9419042950f03248e241ab8356077a42cccf510b231d21f9d283205d0d8e0b882e52a790c2e3738362851f0914147830b150e515c8f283f2950f515c1f984512fde1d241198a8730660fdc22e4a8788a2515cbf78a871aa6103cc034a87a8ae1144bf7840d300a5ffa3a4c45106010fce22898092fe10c2e185947f07e51c8e206833087e70a3c228845b10fa45b48b8830b086a515c18083f30e46329c307957129de577c0ef80e70e121d843b4814f2fce373a391c45b10fe217ca6586d72a461d0c20694c5081a532c36b845b10fe548c3a18233300a3224376d1c52a22032409394ba87e70a3c2288301086a0c2ca65845b10fa45b4a91842b0f3e515c37694872b5a37bc0c283f28ddb0a3c18594cb0dae116c43f885f2a461d0c20686ed29890fce22686752b5a05f4a05923907e51bb6147840d08a2116c43f830b29961b5ca918743238a5444b46953f0192049c1e694bb2f4d0c2e147830b086a515c17a845b10fa45b43768723150e1d24c084a879b2a5a2c6e7472388b621f48b686ed10fe249c17a842728ae1c8c5458a871b2a37dcbd196b10822539c6f78de92b9a580407c80ff23c11c8e21a845b10fa45b437688830fce21fc493885f10a60bd4213840d0e462aec36b93071b8e1c44c0987290e561f04ae6856d0f02039c72d82d92c020fbc61a5307886a445a391c40d0e4656c255dc43508b621f48b6885305ea109c225874916322c746e387113026)) (q (ReplayFast.packedGroup 6 0x1a843c48f3b30bb1c7c85640978056043404b585b8f1a3bf2c2cc5190909615e348883910da0d7c3cf83c108a21f3479b578b8f461e7cbc558558f461e7c38f8e792f170aecbc55405899e5012c29c7671b3d3c2ec298e6f09823c2ac29c4b3099a39c2b6dc7a12db5614677e84bf1df13cfe78487891e7d611ec2498471df9613ec2784b5097e3c3ac27cf1309963c2a78ec7891e3961363c487871df9612e3d187a103f211d433f8658b0931e4c3c38f06b08f1e247965549883e5522133c06f008a099c05658458ad21b948ed5843b0862f243778bbab0871ba43738bbcb08310740e7583f8ce609ec15d821ab07b1c8436582a50de547ae34391eaa05b5de412b8251205960ee907854124b95f9621a85ff2fc90b66218845907ca0b62c19c711208d60c62ba80f1303560ae21986092411608e20b86e723b5606e30485ff2b6d605630491daaf3f0e94bcf58138c2a111c0f5581182ae484c1ce976a891319ac24452f180da010c978580f86b220d495b580980d602aab13c27b2c4d55de0179576b00f0ae49cf56278572589ac02c5a11225561e22294e0a60713dc98149138d26244a140c2812b0d600e817904504923d4abffc03d041d543e21a860b2a1e5a0255dcabb1be95fde30486251fba577abf9c5f50b2d5fc6308947ca45748ac5d98563177548ae2b8856b1c8512269158488afdf15bc2ba8bae8f6b107c3da57ed8bb6189aaa4c7c90f6d4c2eaa486ff0f464c2abf5c30930295fa62c0921cafa35f4422d57e588225744ae088d511be249c44396930f0a115aa3ac30f078e51d2bf1c4110dce5264bb857e18e561f9c46c57dd87625f12be7c6270a4a603abe6c40d07621bb29f5c6f527d55f16b819460af6b1be43ab87baaf4f1104a4357a3881a5f8abd0c6b720bd495e146925729495e7630285cd0c455b7e03a954e8b671d9c2d94389adbe0e22bcdc43f2b815e3e10c821b001a18f4963571b88525c6a99fc05d267d5556017955496230f345885713883a5c4ab2dc1332cb5569601c95a4af1b19bcab0563181f65e3a38cc7192c614e1e01c9386a8470944a1154d988265362a96c60f2a5952ee20994baa9cb10eca7254ed882653b249ac46d1269476e2ff91daaf1327b42e789809fbf181c7ef8622af03176c5e6577f882e1eaa9dec131277952b6a5688d2a8f303c4a3c57758f5a24bc45995d0aecf10ccae1531181e24c42bb2c44f08115d5e2f985f90ab55d3e30b85c0a60f17bc983574980f612b240fc81f0c495d1e3548658ad174474b4557418c0e4822b45cf8d2d163e82b9dc4250f754d5e30394b287130e249ab950aae730ff41fa834ea5c74b8c2af57318c0e10d4b8bc40f24115c36303843524115c2631397038a4a116ab7cc01f00220392b6ec5f30bf21552b69c5ff0bfa34bab57c7931d7d5ab62c58138ad2b02340d85125ac9a074a88ed11d224a12dc899568da23a3e34b45c4b51f29447626184cf22395a062089748ac03103cba4536bac024dac5ab5451a8a22d02b3bd1c50176579ab32d5431731597e3378673069d591e8e787aaac8310943a987baab83181cae0562f884659941a8834f03f25932b16c2430b7d58860fc81fb05114ef62c593bc8623175c7254139862204e29dec311277944be8f8912eac3317fc2fe8bbcac2b5c5c81753b59ffa40d483693b520b544be2cc834b0b2d434e007800d02093e76897913d09863e72861d02f054a418285fcfd920b604247dc50bd80e20114056481f903e077a157c609055e077a7b7c4332c8d3dae19e96149ed33dbc85e8f6b0496095c7b450bd9ede09641278f689ed73dac12890bc9edf3dbc85f824704a63da285fd0d304923e127b7d0c3217e09347b756018ae2158c5ac55e18bb6175c5f645b78b6e153aaddc0f1149156c62ff85fd19ad566e2ff9692aa07161c92e85410b8153e61a1859ea9b717fc2fe8e32a98b56ec2cc54af8846528e8d7962d0811527620897412d2551ee40f81e0a8f310f4a975451a9922d4aa0dc5710ad636b29b5c56b1a3d4c1e2fa855ea53b1f942ed879aa4c71764046857109b546162e685d71a4145de30285aca19b52bc3134de98aca5cca69cc55b0bf61624bc246ed886a4614a4345b1a4c653321cdc5b123850b5e14782d7171d0b6ebc6893a85af0b6c14793070dda34e417b8b9d06122d741cd843b16fe1c441128de9177e185c16b929d169d0b5e22382d69a731bb4983828f173a0a3c69c94f7167134e614782db16ba0e6c5b78203083a43c469c8309051e2dbc5e386e7302a3b948669781177d1bb616d828f16ba1bb498382f716fe1c44147916728fe2ee45e386e50c021adc3a591770f4d1bb698384430dda494e20e839708d51bb614782db05fe47645a7844116de104c9298bc70f3e548ca6587430dae1bb49b58937290e2efa983c28f17894a76307839b28f14a0e90887b6a4c75fb44235253971e2d744308b6ea37b48c434b9262a1f717540ac976b2b852156a5291b529cd0f4e21d83d28f8f1c4430781c9061210ec369828d126e208442a87c703be0d9416a48798b0e57b218ed1b50f590b6e14782fb05f22e3c5b78b7f082610fc14690fb169e072430782db079253945ce42db851e43ec5a781c905f62dbc17c8b7f051a10fc5e28b8f08260b6c5ce830910f224fcb8a42db85f60be41478b8f21f6) (q (ReplayFast.packedGroup 6 0x134425c907e89e713d433888dc86a31b3cc0b86fe84c7098c69b86b51a45098e35b86b91c99001e33e80071e3e31acc258263274e13cc77d83431e461e343c1835089e71e2c3c983519e4a1a64790400784c631ac9d38351068619fc73580070d621b1c41c400798d60d4433f8263274e0d0ca04984b000e13cc27884e50e7631ac2788e6b0cfe1ac43eb4e6b84c6001c63593a706a250241a1867f0afe47c427284f109e6612cb57873b9d223bfc7368ef930921a9c77391e904a21cea41ccf090faf1e4c79b467f8cfe15fc131835128123a5c63593a706863bf4c258681000e47c427984f109ca39d47938f131e2e00b412c805d0fad19fe3588f2e86a3098c63583510cfe3a642fb859a86a331ac1a884f110723c6477f483998d60d4427888390f1e3c3c79548399cee3cca1a8c26318d64e9c1fd840506a205148f888391d2a39ccc2382630162001c735825917da06a47414e6b98d6612c353869f04c6001c7358e791cf6093c38f8d249ce71e7c7398f089073098c63593a707f610141a88145273e5654058984b0d02001c78e86970d321a7441c8e6d1df23c0477e8f031e0e3b9c23786cb259a07cc44c8f050cc21cc49644839880a100434c869d071a39c47528e9f1a122fb441c83a305ee3452738c5f30bee16fc7358e7f1ce239d41af85a51c0d3a7e34e8699049a3bac3c58ef49d2b3ccc77f8e778f223c9a33ec26318d6563433e8ec08e771fb4c078e948cfb1584635984b0cfa3c7478a467d8ac217cc3178c6b2aea19f4c25879f0f9655cc34f8f3f1e6d19f663585610cfa3a7c33f84750f4617e42f981f90e7613a473a9575309239da74fc0810ac231acc25867d2aea3a7c3908ea50a021a847984ea58d2e1a6479d8f290f163c0a74fcc6b0ac255d4131867d27ea612c33f847503f23a7c78e86972ae53a7e04087a30bf217cc2808e9f0e763a9479a53f58ac24fd435580810ac231acc2584a10a0155d6635867f00a6098c2fb95749e631c943908f30aae71584b6e53f58cfa31aa97bc79f2b214b960369588a3d7094402d91eaa5c34b849e952b189da42f2953c71d05da155a78ac6972db93c4601b98589d131a647444f0f8f1a1e4c7824eed80ba00b40d1809886f71a9c1bd87789d4b3bb43b08401080a3bfc1c6824d06be3442751c7a305ce5c3a73cd78b1cf13a6602793f49ce715fc3e54c6b8bee31ac2cb4691849a1a42737c88b244e1262635c26328125cb2436c6e51d8120e6692871119dd001e00384af04c61b1a1e0c6970d85001e75f800707823adc2618e688d631e7c3e543c1800e098c02283c12fa64e9c358984f1e291ac6003826307824e9c02297d30d6212d475f46b1b09e3c4233ec6b123e10f062578263016219f403585f3003a001c3d185f90f4207e41e088391e2a19cc7378658907319f403680071d4601bc77482630802101474c8397049e0d741c586b51a210f0633e81950636100403585f300da07bc03782630f3e101473984bf1d320e5c1c58eeb1d4a0d7412792e51a2631ac41c8789088221b4aef83c1127e1044b034e99800e17dcc2880b32ae539ce75f867d00d6001c25785f90be619ccabe4e6f8d2e157a33ec045095e098c0564007895e098c33e90bd000d1ac613185f92b1a601c29d467d8cfa3c749538f110be611dc0fc87a30bf219fc39d8f351d3e3bb413193a71e4e1ac43c18f328d630c6c131940906863a6477f81a5049a615a33ed2a709ae3c3c3588781309a19f479546b18be611dc0fc87a30bf219fc39d8f2c800f3c7473b86b11e3a39dc00392f71ce5001eacb92a71cde612c2f9847703f21e8c2fc867f0e7639fc74f8e6b095e1a0478e8e77256223d441a86b9000e1da4117559783f24a9c737867f1d3e39ac0f9984b0d4239ec2f984770f4617e439d8e7f0d0212bc0298f1d1cee4bdc7399597256239e447b86cb11521cc473e94030f1239b297bc4d11ce94ac6c2586a11cf647c42898263273e0a7c78e8e772b2e39e4c2a92d8a54f4a9c26584cf095e4ac296bc1f30e620d9431d8231907a08c2958ce7504c642f2953cebf1e3b07e4339865a9e33616c7824e9f8f461e8423b974684ef4bdc04c426384c609da74ec7ef0697474c74d427784ee0d2a74dc65d099e4af233ec7a10f3e19f274ac7ed244e4b5c489467d868619f2749d3e126253a263d087770ef216841ac892886970d2c13d8ebe9d0f48bc61783a5187524a695389128cb71e8c3d084772fe90d2e32d8eaf0f421e7c3c9878f1e5619f41a5972c8cb73abc4948e870cb61e4c741c78f1e55196e2ca865b0f263baa32dcf1709860174249984b0d5609e41228e890a024ac4261802d1d063a5c74a92d125be3a6c74f865b0d3e568c74e4e899e2e130cc2580531d2600b47418e97057214c496f877f1d3e3a2434f89151d393c5e0d481a31d2d3a4e26192dc9d0700ac0168e829d0f3abc13c87931ce924a633f847504f23abc3d185f90be607e44948e710e761e2473f492992523a1cbc58f169d0f24a4757867f08ea1e8c2fc85f303f21cecbc58789215924a675789290be619fc0fc84750f4617e439d878930923cb2494c2451d5e3c647748f1d11e21fc478984d7035247a4a128e931d0e0ae44944f1daade135c7894f19b0965e2cc2f8f170e3e3c6434f8f1cb0bf612c33f84750f4617e42f981f90e76) (ReplayFast.packedGroup 6 0x274633e8319140227424dec4431e51263e4de89852d7e263a8aac3c323f5446e30394a4a23315d486ec43f3065420682990b305a23f9a78cc6071e313ca61e193e889f313e486e4a2d8882570a4f1c08b2b892696b4c824904ae43824b1cf29208513e627c857d09f2472c0648a2d234253dc362896313c62692752d09920fa3f8448a904a93c7158430d89e294d33ef481982a52101280621f94a5140229a4a974e79887e495a58ed1c30b9a51aa58bc1c908825d72578c60728e128563bc96c289f313e450a4aaf861e0f0c9304a15a1ba285416d86510c96190c23b8655155e0be473c855894a7176c18c4a15a1ba28b433e83192232032458e896315e24684a7b89a513c6186458b908693c7278c50a867d2fda0c6250ac8d9142a201cb428a52942b2364403954105f2285258ecea51639446623c84750a712b7e2ed8622945b0b6c23b96dd0f3e19f4362831921ba15842be8a2d15ca2b7c3039822a1bb472c00a802301c941b68da94c89e6311d423d90dc863b0c74a774f1f88665dc23c7cf1f0f1e455c3c2910c8f1f1e043c7911a9e3f44648af878922a93be62188458955f192c3218477003a005423a8aae9d2b5f843134b0987d60f841564ad788823f7a568c23111412abe360961e93f346843cf89f893e311e423a80e30a711c9e8d481e089f311ec23a951685b71c24328864b0e3a2abc8ec867d06320b6c30384f9127a209c45987270bfa2bdc31247278cfa0c64303847708ea11ec4f4844103be053cba78aeb2b86545c4d544f98cfa0c6423d86070f7e53bc3b09299118e27c216dc67d06321944321847708f211d48b3857d09f613e429b86ab0dae1c0479c95110c06185ca1582db1d2a1efca778761140227c439d8575210d0b6e49d87e705b62804393894885b724f4413847508f6110416d8b092b86545c4de4aafa3b219f418c86c508ee11ec56f89e30c0e1104a77893d127e209c459888703be57ac0a78ad12e9e459c56b8a2d2b865dc44d294f7155d2bde77c89790ad62bda534ca6912f13be62b48f309d871044a734e91aece45ccaa64b17962e269258ecef908ee11d4836907b096a422258bc5cf15ad2c062ff841130552bf64f88a5d0c1210f4a3d862095e32bc44bc857115bd2bc62ba856f12c52b0691585692fdd2a2e45888d894c326c484f4a3982961672292c52508ad2866a2d88d493f317fc2fe8afc9363176c2e689b0936b190c32a8973a8ae1d7a498c3b10e9610448e1948312620fa48c14319863225cc58e8415151525ce4b98ac129ee3ce430d89b51602185c79c497386321034545431992e60c6450c8ac0863325cc1478a8b13f22c5c51c8af11e72180c215879f0636005432182210ca2192c011846908c20c6417c8a61053a1c7421f8711294a0a342048ec32dda24da578ca3906362c5c32886430caa1d7c3808b1d0dce1d2c85549f995163c7c4fc9821158127e64b98af11e722c5c30d89f92d7e3a42578ca8b0636194432186550ebe2c743a591670dfe2bc48554f1f92e62a2c23c847510fa21fc8b6892714322b0491d8b1d0e96488436b8f1f15e148ee58b8f390c0652947484a1988a23cfa18cc6550c86192c328963314321b041018318a327464caa6518988561d7a88fc47508f6166288ec42b03ad3e3635c8f5c9e7f1f4c1474f3b8822528279cc79f23413cd618783c31e67110c1c54f318aea25a2797c43f1fbd3ca67b3824920a93c9e84d905d064e40da792c14f0ec21712791d6d130053c7e071853c9e3b15ac9044f198ad6189278bcfdd0c3d19f633e864b0c865fa435f4f158e3a3ce2784c57f24393a56a7789488cfb19f43cf8e948cfb1b1433e847708ea160427c4a69940203c4534467d8cfa2b9277dc44728211b163628f09097e3bec257864b0c8611d435f90709e1311d477d847720d53bee36284b3099611dc77d907e8d8b1b147848287212a3c5425a847520dd3c5623b907c8d8b11dc83e84af0c96190c3628475212a12d48374f0988ea11dc7848efb1e27447426084d7099a447a788c4b3097e3e3a244c03d09112bc6328864b0c861954b198af10dca2c72784c6430c9612bc784847508ee5a3435f8fa09e13190c32584af08ee3c442598f089e2311d423b84af0c96190c7c58f8d097e1afc7c74f0f89963e5a784c4cb0d7e3e5a73dd4ad0c49207e3048439103d2c8e591857512fd19f633e86510c9611dc23c847b0c2617ec95396dc90db1d9c856467d88f211ec33e86130bf519f62c0867d15be1e9432886430afe2b4437f886c8cfb39ec33e84771d6e12d477d8ebe8cfb3c2478784771df619f2787c47908f618ac2fd4f099cf611dc84284b3213d39ee73d847708ea41ac25c906e9dff46249f74efb895e3a9277cc47708ea3be483584bb20e13be625884c720fd3a9632586430d7d3a7e0fa81f70fc53a5e21e98309d2b184c8d04e7b9d2a39ec23a862b1d66468274ac47520d93a4617b8a6096032c04b6a89f89517515c5454e8382f224ca73fced1234139ee23a90789cf34c8c700437389ee1b1a1b6c37306d939de31e86470e0539ce03793009cd7041c0494e4d80ba00bc91d4d378eb651d2635c4170dce17fc3d64839883a578a3ebc6631e2119f633e9095210e12ec83e473b8e76404c2d490828e77169c2d2901c8cff4d3c2cc467d8cfa422425f907a8cfb))))) (q (q (q (ReplayFast.packedGroup 6 0x471471040fb886a192a063c29301b203ec0634f298b56138240ec1b3103a115a78ecf1d1c421144b934f1d886a10443008f291c3a181c78e4f298ffa32dc30d87a5084e11448b281d30192037406c8f290f9a18ca794c5811c1615845538f0b088e380c7948c37025e05ba794c08d2d021fa63f481169e4b0be4b8e4f1b8b0e4a62785c61524da00540f54f07a3b2368a782c4332ed6077a77ec4352b813bd626489c29de700bc124805b2af608ba39ec6990e7a1962775c28f12dd3ba605280a1004d3b9e05d804900293b8e0f68ee187ea07524d0c75b22f5223630a842b03a60754aa3926d03d602ec00a46cf8cd62684446938a8d431b3c35086588057015c0158e6a9db742447f3810b1ec93b663078ed6891b123406f85389daf11048b8916d2ae21f1476ac0e70e125762769c61126690b0e02582c3068e547a351c6a305ce0db411e4eb78cba1a0c38f8519238d005600a917c9d6700548924e8d802a58ba744c0152c8139fe00a94a29cfb0054a574e75802a4a0a738c0152c9934e600a8d38830300540c0416f802a05ba736c015266537ae00a97069b9b0054bc24cb9802a5a1a080c01502010dde00a837697cf0054a5f40fd802a03f2591c01527012bf600a963c95ef0054af14aeb802a524a572c0152a89050e00a81428ea700543a94adb802a478214ac01505292b3600a92108cb3005432c4027802a009a563c4c92e7d2ae6343805b04a600bc55c822f158e0eac04c4ac78cbe4e4c3f74ab980b6197c129802f106e20ec8f787f1041a0edc04c4a9785821dfa4d5c05b284626aa53ac7cb051d298628491f094bb042c91a4a53809e4ea2526c279256128e6ac1940c9453262c52495db14b128462ff86072b82188c1f0964693e317fcbba4839802a20e2416c82d1d51268601780590131248600389a112423b524d0c00704aa093c769465b8cb626844f84a018f421e7c2fb875f0cf616624f8cebd0f263aba4f4c4510f99248612a824b1dcd196e75f89210cb520b675783271d911a3e347882d1a9e1b946aa482d8dde1b9c6f5468f9bda355c3748df88cb73afc4d0865b0d8e39d473680070f420fec200879f080a09bc3478e7d2f864fcc1a686990d3616541c68f0b1ce11a3e73a87911cd9196e75f89a10d8e09bc12280070d1e3b6c32d89f1105a3b8232dc0071da63b542038401080a134c26684c1206a3b5c76c85490a8e19c4500865b1d1a0bcc76f838d1dc60b441af8a44905b001c769805b1daa17e42f985f726123b5c338882d268a4b7c7448ee2905b001c7698ed508021014500865b071a3b8c1af8a9a8d1f3afc4d086c704de091401789e913e21a3c5008a1114523cb4783882d1de928a6017868f140228442028401071a001c1fd834f14523bf4775832706be3732514c78b1d5d28467828f2b1de63cf4aab923f0d2128062008405260a0e2cb6d49f995b61b9c570468f9d7a3abc017868f1e363ba4416d3ef105a555a347c02f00ba55543f787ed23de489c9f7868f1de63a2479e49f19d7e26849f986991d5e3af43c58ecc93d327a475e84c11d6d27a675f92c11d7a133475949d187465eb24e1d341111a025a4dac26d279526c665b86e7197126ae02d957693434bdc7684995800e3aa24c7c2850d8d2616021806d036a02aa4bfc63d0eed25a608f91a307ea074a4afc3af1d21254e2c38596902b075c2cc859b009a19ec29684908ffb45048b98d848cfb15d49044655894e4c9a328c0b70ff9190e10182aa89f313e45f583b117cd13e61db83bd19f111ee008881486df071c1b781be88ef04f4a5344758b9a570218cc1f10cd600f4a5b401d881a52a200ad457002a190c32a845d23123cc200ac0150cfa0c6200ad7bb002a052c88f4015802a1874321865513621d7c27c8f390c061864529801c804721f4aa6401d803a11dc4ca8985081a5534328887c803b254c00ac01509f2007400a84f9004625a44d083ab152e0c3c1cb84752eda2b3223ac7a51369007623a847b14710056011896912be2b1c2ba862711aa249c469916d1342187400e80150fa6181ca5294ab149a2a5c4bf8acd0bfe31ac8e18a2914ea0bd48cd80a92d9628424bfc8d70fca008c79c95230c2e1d0cc0f8ab892f315d4b844969afca25a44e183bd16465c224b4cf390c2e187401187d314c1254e01185db134125263e995b88d8b15d4313464b881a192a328d17122da18a479294b28c970ebc22b44f989f2008c1de83b714e913e601189a10762265223cc2531ef104167ab8f61122a3d0a011c67d0632008c32589690bfa11e4082897909f2181c31288d322da529417b89528c97459c27c44798c96008c4a4897909f219f418c847908ea038c4f8853d0ac21bf4220897f0bfe0bdcc1989528c97008c4a4867d0632008c4b485fd15ee25e427c82f712a610f4c1942db8882570c2e7953683bb234c31341058cfa0c6416d84770ac24c8c57b4023a9ee13e433e831908f211d40ee85ff0bfa192c0118617020a038c4f8857d0a7a1bf43628ae4820b27a44d596d515d5008e27c82db08ee007423c80230abe0bdc082464b8cfa0c6427c91670c3627e20eec1dd0cfa186c79c87cb1cfd077627c82f70cfa0c6416d86510c96190c23b84790caa38042af85590c06185c2b0898f13625744469917122da27440ee80f12daa29720eec1dd15f9) (ReplayFast.packedGroup 6 0x276c1fd951b2b4e37dc4f687612a1d114e01180d11312471c064864d03f6195c22491d90f660be422989e503aa0feca8d95a70eee37da229d1c508a62be455889a72d01114e22981d507f607fc6bc83cd133a569cb6a8ab488a7103c2198453134f21f42248a688f6703240fd81fd138a472c2208a0f2bae600443e422b934e2b9caed8ab0810b3dbc22d40239312471c5038085078a0f245108a25081a08ac3d991d91392008c534c1fb03fa60023d9c989238e281c04283c9144a0f14510840d143e10c4229887d22e21ecca9f97cd14611ece50f8d85139108ae22584491392287c07897d0810b26240428a1f0456112c4e4982f01e23f62115c08513123abc8d7830108ce41a2042c1f9131240bc01a81fb208a3abc8e38a070ca61934322865703fe0d6416484492bba2c8c1c68085106e47bc105922520c219a483287b30e01021695b822b045241643438085260a417c2778f5293f30e3432686570eed26264fc8397019207ec0ff898902e22724534838d088611245128a1f0ffa471451f4a6993f20e5c4c4864d0cae1ddc3b081fb03fe05c44e4817924d25d5450f498993f226240648a69076e288420c81d494d326241de8a2493f30e5c8e381fb03fe0d64a8e922b071a0e2c91f81f9019a032400981fd003607fc91b8409085629f4055930514d240ec1528f4f209e02344fc504f93721b9c4df503b872e19340fd81f92076413c7af92b7106e47bc9f790ab27e6588485084c3142529f60fe923703fe102406880c92c16269c211841d14fa0ebc558523fa456194c32292370e0248ee21591aea46f194c32281f90f3e3aa438082a51d8148ae1fa922181920752908c449060147860fd81ff03a207540da83f50715471e06481fb0026006c0fc824523c2471cb68520b888610748d751e1a3c20324329864503f2482c81782a5238a1c04830520b8192546cb5597592421478612280130036478490580a91312022c73492212d564842910c44308c646ba908c24507bd482e1e58304a3c3091406481fb0026006c0fc9803238f546c0545183861260b28a5c75b277d443e11991faa1ff1da45ce4f8b9f1643fc3c1910e9f171e143c5914a9e57610c5b58b710dca2dca78ec60930893c1e7888f8a9e0b185c24f959c9c4355b40ef4e038866592c9884b17889a49b2580c29b27d50b0e5cf8b171c06447c70e8f051c420b0c709856b086a447c70e85ff162e380c20897408587447c70e8f051c4217fc58b8e03160232dc30d82c30a1210d435086d7246e582c2b0865b241617ec2c38e1896030b0c5808f2a9e0b0b0c8e24b01962e380c219911f1c3a0b0c20885ff16021a848c485610dae48dc70942c58eb60b14b3c4d618b9615c431342c3858632dc7838b9f1e0a384c88f8e1d0ad617f458b8e0308623c7430397171ac13c161648b1722ce0c02161cb171c06447c70e84331e0a102c2158e210bfe0b0c5cf982b0d4215842b886d7298e122c70542c3884637442138d61085638840e68b171c06447c70e84331c261c14377900329360ca419290ab058640ea782c0c923062e7c58b8e031ac2103c88f8e1d0c1210cc22c887d110a45c48b688b303c2077c9ab87c501ce1c247828e13236b15acad94f05a23e387458b8e030a123c1471097e5160216a42b095f51c313c1688f8e1d1e0a11747058c37234315c4bf651898ad617f4c155183a23e38748b38e130bfa2e7c2b58609162e380c219862511a6236446f9171100e221c0ef982b022e116c206819d1ba2464461b517d889a3c2a88fd11f186e2c5c70183bd173e5fa4705808d0bba41749558f5aa23f2c5c70191911ba2103455383b1223e32dc30a86310f9a5444aa3812f0dda38640b98deaa23f2c5c70183b1081a5534be6887d1c32184443c4fa7ad3615640a787092e012c5ea7b8b169b47173c0ac8441055d2c5e61b8da31c3a515c6e88b170bb60edc234905c9b4730dc58b917d196e1f2471096d51c321844a2b85871ba257b449291c30c023c247094b17962e53dc61b4b17962e51bc70e4b17973e45f465b86091b465fb446b881911a645b48b88195162e0e5c20e84412ae253bcaef95c303be039c38487611c32053c99384a9093e382c2ec808d03663e9c09396e303ad368e8be8cb7173e15ac6d18e129e7b54cc08a4da38a12110430485610ae2382c6d181e12b86039c70c8617093e1c1a6d1c60922e2209c469893d29de1c24b748e191e7a34462e78622962f107458b8d1128ae374483483b3223d2c5e8be8cb7083a11ac2228da305f62e7c6b094571ba25d64209828d2e5641a458b88472fad3de620e81d51ef2074a8bec447083a2a9c8afc61b224b07b4b7b8af6a23f117461b4f79b0263b9c8cb4f398c124c42350c411293211622c7d7b50f3e186c2ae85890a12156c3838f390d42163c3dd4f43885646c279cc5090ab61c1c35085369e0b142421597b50f3e2a9c2be848b091a14dc37a8f050c3615742c4858b1e853c16284857d091614dc37a921501b612343cf95a71c32181421597b5154e32dc27e85ef2a2e30dc2e78f391e0913f6284857d242a122c2ae85890b1619640138be7094256d4ace869709f93d0e32c837709425672782ce0302b25444a2b81271ba20ebc7824f3d8bfa384c2ff8e211e733864215879f2daa32dc798c447306d3cb624f974e9e57)) (q (ReplayFast.packedGroup 6 0x15d45794e9b9e7203c48d44e8d81e20212742d1670dfd37de0fd81fd03fe4154755941896471d343a3863a932f0ef41d2899694df0ec41d28a6e95cf07f40ff8ec508112b863e6944695730f148874ab5910e246a541c7672a1d27b6a4389ec94fb1da44cb4a798ec24a62229c1fb03f2114a534c5ff149f10441d891932385290e8e7979c932326445114a35a89218ba517c87910f92796a7789e49417108c5054a218c12176c507c5ff0c45282e0ff81f92e5127e62ff949c93eb28944e48a3f146a28ec51784111e39274e2ff977e937f1da455449a78f8a1c84312499195521b9c5534989951a1d2c58f482f92f61d2c4aa482d888e107c8d746c383f6006c01281ff03165d7c0c7462d8c9a19140fd8013003607e405686c308a740b4bbc904d049240e21c6c54525c50dc651d94c915e508ae4ba80f114c905c60fd81ff1e6504b630985810c59008e009801b004204b41c687431d1a07ec09681ff105a0e2c2298371010208ac0118a21105e54fc0b889891322043c40188491442290c1468a8d11d62a3c3cf91af083e0c024c8c22b025a114c416802306e2020451091d9105d262600d802501ce4902417c1ff13a635e44e981ff1486269c146843d021e5dbc400482d88a60dc4040838d0e8604b401181f908961124b9c89d3134e290cba88d8488a70e343a1812d0046004c0fc8021105a20bc072978303f2008c096838d105e0dc4115882d0e86114a4b9c79f2475114e053801b004a114c0ec818b0c9a07ec32b87770721114e009802101ca07e47938f0912e6073424585970bee46bc225845292e7008400995ff01c920be7da83271f7120b600d812d03f607fc1b88013015605c41c6882d036a05e4417844913f120be0fc87431e4e1914009982f105e262407889df13da172c4b989f4931319140098a4f14b2172c52f89738b3e3c24248482d86e2004c00d80ab025a0e340fd81ff07160c6c8b1882c905f3f641938fd486e304b40fd81ff06e20e2c9348443060120b622189870e96104c4c48ac886e307e411581fb025a0e34122802306b20dc47da8fb71f723d043348327005e08344158831106a1fc495b86911f7a3f249828fc1095e555a1b8c22b025a0e343a186530c8a004c00d80211d1a0dc43808987105a2a3454786e720c21e4484b482d83f20dc43a1882f060220b4905482f8e961934322865703fe07e422482f915920ec4757902f16460cac0e68ff686e31e7c215920b06e10e361c684432421114ebc489f4871b114c0fd812d03fe0e343228657105e1e7c4b9482f8c8a004c0fe801b03fe008473e8409085649ca229cec9241620bc0108013025a006c0118fc71d1a3b24905906508a62644224982f1fca269c1d895bb13b5269e4e980f11485264622980210026006c7468ec9241607e481f906503f607f40ff838b0812053c0e69007064a28845388a8f13a610ccbb8949d120721f4473c5e12675114e010801300363a34764920b03f240fc83281fb03fa07fc225817108120734803832514e20ef44c8412d8456191432b83c511ce1d7c096835900460f242298301134e0b240fd90510ca61914142828305da42947b1870121621a1c9c489032155269e0098021059207ec82880e5048a3f94030828304523d8c41b91d30216423c1428531214a3a6c83a48e784560f243cf882f88560dc690891ae85fb1f4c3dc412d80260084011822b078a0f2422980e50ca619343a1812d0f3e10aca9191af089611243e9982f0e3a5762096c22b078a0f3417e87430026008401183c908a603941cb824503fa261c4738a7108b6220440c812d024e0734b548a79091620bc75e828506e246ac84e482f8baa165c2c38a82825b1d0c009801b03f257fc53c808d0bba5a540558f4f1e8e00e4ad28119105e203c09648e7878a0f3417e8743079209140fc835908261d2c56488e7050a26244d391af039a26fc9428ff32072065c3c0900f06fa41024dfc51303f6081c1958f471fea400402d808d0d0e2b84117848b106e56647fc49a79d7e1e3475e49898896112450197f914d5239e1e6801b11cd114e8e28452930f28843a58a3e88a7191432b875f1f8e0a147e1878d1f810bf64c8874b137d08ae01181fd03fe26244d38e850456283c2218409083e1064229422b804608ac4d38fb91312114417e84491d0a004c0fe801b004239f450583af2a36261a4d3c9890456193432281fb002607f400d865703fe07e401089a71d5e40bc90582fd08922c8c1c68e7d039a10ac5058ff7065649cc83249a784560c14326864503f6004c0ff81f9088610749ad838b235e4b947548eab0cb639a42578ab90d823afa4c4c22b03f6004c0ff81f9060a110c20e935b071646bc97296d11d5d114e5058a1d0c8a195c3af874b1f8d08ae182864503f6004c0fe801b0cae07fc0fc8443083a0f2c1e1840901521e7c7548eab1cd21d7c1248ec914161d2c50e402388a6008c910841d05f9008e229822b03b260bc01189890192004c00d8a691fb242fc08380f11ea6269c8f080aa94d3114c1e48300934f03442be8a5484570324770822a8f67041c7b3422b804603444c480c90ca619140fc87b32a7e186c8c6822b07923abc86191af083e1c02115c0c9238a008c06880c904561424329864503a207541fd92750e0214f23d9c1fb13ca47148e58a0303aa) (q (ReplayFast.packedGroup 6 0x27940c4879f0bc229bc5f88d33027e53dc2158cc10aea3464bda8ce908665dc42078e03110a45d467988b301ce142431391852f2a15f42f78d3894df5d344f24a59885646b437e80e30f525024afc4a318bfa28c45f785fd29ee345c4f2842b02c6342c69b97cd19f92926215961d299528c651897a7127a22cca30857517e928c6a7b8a30948b15d45144a3199820c12514d461144b234c511d16d2f4d27962ff85e12da6279463c8a231a6a11045128bf7027e53dc3d48d1d19da103c22c887d22da52d2512c5ff13ca31e451196d51a69288e2ff89e518f25b4c50ad52b141b196cad349f58aea5fb24f2c5ff13ca34742ff96d3086a27d422c9771081a33b4b018d0493eb17fc21a887d22da4d5c3b09487295634d468989ed830a4e924f2c41d143a111c8af45258a4a188a18fc31f10dd277e3cf9834905b0b2441649db83fa3b440ff841d08110d96326865713be276c3bb90bb004a1d9c52c40258cae19343bb90bb03f6415400d8025089a11240c9901f06ca1d9c55049df933a193432b8a151dc1276e20889db288e277c2ff8eea93bf511c21684012fc6569c226899d0e12194c32686450dfe27d4b1f82f50d81276e20094472b4e297c52a8607308926764ce90b508c2275e40f87cc9373194c326924e933b194c3269246932f19a47794981848a194c326871d0c8a07ec32b81f90ef21b044c08769219e4394125915693032914388915092df28245068711130120b6329864d0e225b0240fc18912ea1e7c329864d0cae25cc40f920b088a255c4a7871d0e2220b44b787c913031de48ae482d831220b44a289730c1e11144a7879f2416255c88d893d104e458c9098940903f06244ad8975103e25144b9842b130211744a04981877a55a44ab8449129e25968c394f0903f06244ad91c5085625cc4ba86530c9a195c226844b129e255c38e87110ef20e943b491132de65c7c22e83d88d871b5c227c7d3299510868b389648313471406489730d8606244c08abd089e112c22489db1492008c8b384211561113e0c486c313022af44b9842b28ae29c422789371042207c2268a4922362b0a40fca93157a276c304921308ba2672227c8af10be0624361898112e626e4558844f1d7e532a227c1890d86260455e85fd158615d44cb8a93238a03244b9842d03f61b5c3d78521089e17a44ed95eb103e4154469836528b926e63618981132e1d0c54983092a22049c8b38a2508260e7c19849979372548a227cac30aea1134227498b87320c243914981831226043618f3e930326044dc947e9303262c215879f0042579c01189811392288c0b195a714612606011898b12e610b421586c32ee221f48b889b91302368417482eb0aea2c144cb89fc93731b0c0c487d2932f5814553498b92e61b0c0c4844d2a4e3682404c5fd2e611b0e0c48973101211143618a650aea107c23089818ca61914a65947f2c3a1c0a361c82d12e61114c1786c30ca61934222871d13fa1c4423090b49013118477546c381e211847f4444f94922bc456144218ad63a6a1c6c40d0cf90dd6537845a845708ac4fe4189884225cc8b18375089211340c4911f137255a44fe4189889a009400d84490312195c3268779132e10b422d887d22da0e3422786c3033220243b489d69013116c44188a510fa45b48b894ef2fa25a8438480e715364c9c2b986b50bba023424984e08d8727b4b6a95691541113e224844d132e116c43e916d071a009400d81890cae19343bc842d0c8a004caef87c113da1c241749327093e1afc05589df0d6a02347d5438d930229f4aef4375a2c610844b98ebd06ea112c4cb838d0842195c326897308961de430a8743085a18c422d88090f5e21f44408a4522da1f943b487c130ba1e5a1c6c375101229921bac42122c625cc216898b077a279422d887d22da0dd43b095df29ae27321bac42108a2458c4b9842d13160ef44f2844f0ca6193438e879f03f60dd41c8838d0d8527964fe860f045602121c6c45b10fa45b48b88611029e60bcbd889cd0e2257641c689e50ada43da4c5c9b9131645bc4c043758c2625cc2108451089e0dd41cb9163085a4814514845b10fa220c8b68807238a18bc0648561022603c44f64ebd88421144b8d8300884310ac22e8f410f9225cc329864d0cae267475e844b089a2a4c3bc871d1dc21da41d5911307b210841804ebd933a10b44ed95691d7a11245494f41885611747b789731e8211346d04f419ede26744b989db1e823dbc6d04fb5868a0f627b7c42b12e6194c3268021105a1114a3f982f0e3a5764af34a15889228545494f41889255a45494f3381a2548278ed1692e293b86561871114913b263059470905b1e7c41648098592194c326865703f225cc21581d50896111c06487790e3a3b24859903d1dc20c0c1808245053e5c6ca3f9251101241cc2b9856d23913b2621581d512e6112c76487111dc31da488f4ec98cae25cc326844b0ef20324223842b05920c048b3971b058251fc92890ad101241dc390851515e520263e986570c9a1de432982c90e3a07ec7648ee11586447c3b483a520a6116c16888089dc3195c32687790fa6194c164871d0e223b263268645216642342c086bf21321e1c8514ec58aea60ca75fc4610fa53af6524895b158645bc4ed4b058aea3af430b8b049d7b158496d8ea98ad6) (ReplayFast.packedGroup 6 0x429c84e8ebf01660c921e0d24920a50c963c690b6806712f452e402b89fa3f9c33890091d9a42740158f652b52011c27a828711ba420c859846f00c61a2c19288e92be63f2482980ad006602dc0f9806d203a1cec08c9396864b3b34ad4867109ea4d1a015d09d09fa3f9c8048081005a06940158093048a0a1413d826f20ce071c82083250412424476d84d300ca420c2738b328413414c7f3805711d23f2473587ef0fda47bc41a8209041a082c14f8637215a08b4aae908081273f9c338809311d213c41e092c51f9242cc84184c1279d024e7f3808121223b6c2698065258a420a032c057012a1fb49139249279a414c95690b28057402484e81a5005a13f47f3805701020034015901d00f601e4841905309821a4c03280931db6225a049c67111d213c41e08fc9279e42ca032c4c1005a015c122828504f64c4c52e906720821fbc84891ef11d2556ca0b8fc9054a42b2015d009213a069401684fd1fce015c040814f037e14b4122828504de419c82980650056024c7e488e91db514b6040909d0a5a410429d905300fe092434d84e717da4fb426990908a773f9c02b80810d3a01f49f690830e763b6c26092fa8a5b003484e8fe72c4e3f24083852d0b8a1cec59b452dac4e561434d84e70aa24fb4530853a89fb402435d800d00d601dc03a8f652106414c016852d208209ec9dc97d3213a3af426084fd2466244a35dd09d1d9a1aec82088e5210633f48298053201221147b2802d098209ec9dc97d327c213f6aab9067231613f2472c05309ce4694ad385508d77402435d920120a51aee35d90830a92025c84846bb908a3d9401c86bb11ca130484e48e584924b7235dc1a5213914b64228f65049200bc0398077203a420cab2909c812f1aec85388451eca239435d90a7012e0a1483388451eca00bc02d82490a5a02643f692c126c6420a296c1a92139025e35d90a7108a3d94124802f11ca14b42739083213a559480e88ed2012025c2d08929285a0d640ca91e70c324cd204bc6bb214e21147b28249005e14b42739083213a559480e88e511da402408d805b1d9a23c43f6809701323f240ca8eb3039a499c0c7844b235d23c635d90a7108a3d9429684e7210623949b148ed8d76429c4228f650492427402d8e928a5b1aec85388451eca0924472802f00b619c47668b57142604347e4804d01761244013852d0b1617ec30b91a521064d8c3f680991d664272472c4d321392116035828727191aee4728fc901764a848568725108a3d9435d84d121391aee035804d04961a1c32f86bb11de23b48f7883526c6420c27480ad01560a0c833921b278e3b92422c8e51f9202ec95090ad0e4a092c343865f1d96016c01784d52ade47ac47788ed11e247bc41a87f1010e0834117809905460a841848437108a219c8c1819f213923960738ecb11ca3d9402d84d5021a50044d548e58496197c03580471e82420c034929f21660bb4788909d1ede239475f4f6fa13a029c3c990671ed74dcc85d4f11808e3c427a0c04700d613a4788c0ad1dd70a0c2bd4ee5a01206d480e4ee1a166151c8484811a82641da3a2c595216d0d1e12288110e8a42dcaa59443068e0ce4833976304b23d923a2c6830cba11b43a288ab03e64b848294811a81250dc85b8341229d15ee83383ff8f26427219fc06f008a09920f8d0770cba11b484e8245095e3b3435b87930f1a42ec83390b708d202cc82081f1007a092c8298ee11fce0ffc27691d125e64f7c848901d06b20cfc02f819503764024a0989350232222c44788950b9a1f7c40888b726d215ea1ffc4691dc23f9c9a990b320ee42742579083259e22649ff91d323de0a7c44483ff20120c6c9224ee185ca0c0a76fcedd0f261e3485d9067216e11a4059830520820a7c9d54edd85063afe3c990669d7b01cc03b873a9d6706940cf90091dce4072739c5890ab9229e37788a69b570edc3a594410615368621587ba8b8f00c426685c69a7313349844d37802200340c7490388665dc448197e29a3b0ec429245b38c1616ca4afc40d12bd345e30394b494a7001c5294d1389823c42685c39d2fd5341600396e099fb001c9fe473d83fe1cf24b9c04325c922364b9888c99e3110c8aa427184e239ca1b9c28706e50ffe33597fe862f0ffc18b4ced800e4eea660c0071db92f9e0038ede960b001c7724afd8826597255ec39f2f8d2ac616893a2954310dc7bb4a9badee58da53ec4371b550fa61f497da94e310c4ab54a3188463aca185c413061527963268be68e83105cafb44fd800e4f42132c00704c9101e0038f6a865f10e41974317880e2bf20c4ca710312459c182418994e227947a1841f2f6a28c40c481d90f3e569c53e848b0afa487ca6380db0dea13f42f78a9b0aea29c44f2848b0afa531c37a8a3103121784bf688d322e245b4909957129de577cb6a80e70e121d846869705159a196418b874095375b546994a7d946229f42b885751a4929f60ca95e101625ebc5148d2094e328c44f285fd14e24dac68f85d90c4e234c46f9171110e3ce46788a7d088210ac3cf95c31a524974549c51105ee589253ecd170866192ca2b8cfc94e317f4518952b2daa34a2537c5871e5928c64f285fd0bc228c45378d2917de161caf89293027e53dc33d875b223a345c67e804d08660ec420684911c42053c7964a6f9462)))) (q (q (ReplayFast.packedGroup 6 0x145c3eb8483215a563c80440978076414c01590770062025c45081198fe6019a04bc03b0781019603280970fde02de8e980b682131524069d249210502de0158810815f414c859908127c50266015907727e2144c01d905300b600c44e18ac71f9242b402492f9152e42cc9ee8fe6812f00ec829802b20ee01940188067aaae4272032c02b20ee0156266909c807709bc015907700aa40240328f65007641049008fe700ae019c83393e708f1019e01d9041012e01947b2805520123f44033978d203a224485b8119101e04aa01dc03b00ca3d9490096271fce041c7e4403b812e01947b2802b20ee0154804803b0d3a48047f3805701321fbc8e991ef00ce419c0579421208102be12993c881334f9c04a409780ca3d9402a90090346065c8338fd120390196015907700aa402401d8ced00de4104aa782c900ca3f249008fe7016e0dcc848851702124d4c859809701a60a94856958b095e13bc3289082812f145c33587f70fea23e4447983d268242b4257958a80cb01bc04b920100c9025e27b957880cb3f9c8488065012e420c277935c812f407402f802b20ee33b4820866b0d3a5ad41ac80552012124c258909d0e7624d2032c041005641dc67690410cd61a74b5a806f00aa40240579083096249ec4459227259e4d4c859405580aa16840328f65269642744b9873a80cb0194848802b20ee020401884c90132407402c809720824fdc529940920ce01d485b819d1db6199c04a87ef23a6121428a8517215a09a47e440978132407403290910252419c9008fe7012e3daa094c02b20ee13240ce82530d9d026603290910d3a07ec08d8fd100f2593c8338a5305920824820909d035207940159077099200c402b810b1dea02647e487ed00921fec97f802680cb015434e802b20ee01947b286c709d64274841873b00ba3f44b279067041234e485b866f0d81019602a85a109ee4d2c84e92f10e750156032805502523d9427b8270825300ac83b8fd1203a019c44888c3213a13340cf85df0c3a42ec23487d280cf00ac83b978d213a4afc85b4055805641dc03293f720824244033954f27a6015403790831eca12dc24b889923a62b1c856866d2ac1019e015907700ca4fdc820866b007a3f4480e81291eca09c425784ef2106019c9cd8496825301949fb904103ca424404bc10b005641dc26482e72166025c28a973f0e4215e2032c6c700ca3d9483384af0252420c03e93d3213a294c1049041240200ac83b866b1eca06a47f38057283d082676682532082013c9dc97d305c60cdc8cc412980ca3d9402e84af20ce00ac83b909d092e226445091d30fe64afcaaa90b728124102032c97319da410480e8065095e13dc27790912106019c09441e5a4023f9a094c02b20ee125c44c91d32e7e025e46d90ac80cb010c13a402b80ca3d9409490a700564b0c829402b805604a4853909d00ca3d9427a80972106088c034869303ca4bc480e873b108a13cc84080b10376127483388a106ba08c20f2c129214e01940b3c2871ec9025e0328f651d9a56a409490a680cb00ac09490a700ca41049fb909d20ce1654049c791216d01960158129214e4274766809300ca420c273859102ce40740cf854f012d059e34d95a72e91025e01580510252429c766806521064f5482982490b2a42dc34d802f012e42449f68209050a0c9c83340978056014409490a71d9a019484193d520a6016c1248595216e00bc84e84d301321fbc8f792c527de0a148334065805e04a4853909d0102130404b82450492094c829906724021a747e88fe727da407476d819f0a76019204bd09d09820174249802f012e407439d819f04ed025e04b9053005604a4853909d1fa2419c0b38744812f00ac09490a7213a1304049802f00a23b34ab28693203a025c84888e92ab6149c7e490ad24ea199410582a52aa220ac7798e4d032a20d41ac810728523f9c16481e51cb5025e01780972139024e017802b0252429c84e867100a21544248908309e2424404990530492025eab28693203a00cc7f38073012d024e0158129214e427402885512106165485b816720ce00bc1398fd1203a067c900853b0125059e334802f2aaa0c9c1299414825300ac2ca8053a16e00b63c6909c805700ac853909d064a419c029802b214e059c841832520ce0d5c84e81291eca40240168ecb0cbe095c135905300b647a49c387ef0fda053c8f78835037e0834117831b06b20f6423490ba84d700ac85381291eca095c32f816721060c948338357201242740d284d7005a4c7c03e826b203a06fc9598bed27a6016485984e505ca424476d88f286af1a1c3419053216601f413592b2864b00ac1ff90a682cf402484e81291eca00ac85384d700ba059c8338259262e3bb20b3c02b214e402484e81291eca059c029d04100a6500c1924167872e01743428493034a135c0168ecb0cbe095c04c87ef0fda42ec8f7922708d2083424d930f06361cec9c3905304d60de41eb4129a13a00ac853900909fa410431b852d21061e4c83390bb05061aec2348899113a22844068357107a04a480e81b926320f74829835904964ada094c0390232019c0cd85a702ce0d641eb831b02511aee01590a70d0a011c987939d203914b684e802b214e011c274852c8c6f011c01590a7095e12fc841852d80e23b7405644fd8056) (ReplayFast.packedGroup 6 0x4a02029c1a1033a3d6a01dcfe90f663f2a01bc767290e1754434402d870a0dfc204402b805641dc01d90a7005a132c84e402d807600b401580530a06014c7b2802b20ee00ec8538e9d00a63d9401b802d0076429c015907700aa152424f84a3213a3f9c02b88c9280a40240ca819f263a407202ac02b20ee014c7b2803b214e420c02e931506962262029c03b214e00ac83b80371dbe427201bc037215a014c02c8f6480a7015482982450076429c766825904ae419c029904080b300b401d90a7005607c202ac03b214e09441258f652b5e410201bc02d005600ec853803720a6094402a4037805a00ac01d90a7006e410412b805583e23d9201bc059048a00ac83b803b214e197402a92b321661a0c38f86cb067e09947b2804b1f921f5c28c888b111e224c91388fb11ee4b64378829f068e00da02cc03b0af6429a02ac2450076429c01590771d9a005c006807500de01f47f38f652106096483393d700aa0ae41588fc90d46024c3eb4055a7ae086410e83350c7a18fc8f1823d053a0db2029c6790576561410d800f001a0cf419a824123c6191c14e836d047500b60168f65005641dc01d90a7069600b47b2803b214e00ac83b889911fa014c122825904a2095c35b86ad20ce414c82080371d9a4f4c9ef82c905ce0adc19e90b329ba1c5c36590ac80a720dc3f7802d1eca00ac83b803b214e197484e933f0f1a1e4c84190b720ce42ec1ab846900a6501451c8195033e402480e8345263e0f648298359045d014e02d805920a64c7c80e40378932420a016c0530076429c0169053005641dc9a9935d21663f2401b8eb7215a42743c690b70f26419cac990ba80a7427401690530076429c02a904104aa419c138900900a6420c342802b20ee22244459227261e40740dc920680ab00b4133905280a700b4829920f0b421aa4b44806f03f600ac83b803b214e1974136935d265e4bcc9e98fe706b258c484e80532012222444a87e100aa0114820921b20ce474480e805f1269015603781fb136a009c0bc83150249014e02192f1004e047c2e1402d805a410401d90a700aa093c83380b300a50156016904100aa56bc8564055805a410402a908304f242f202ac02b20ee00ec85386870cba4d940169041008a00ec853802b20ee1c948488279149a02c4841805523a61f5c7e482b92322086202ac06911324c52016c03b214e1a1c01590770496015484180b711de4cac01690ad0e4a1c7c770402d8076429c125802d216e1b5c033909d0f26419c85d87af08d2349c68a845b08224652033c03b1dd6429a016c03b005a429a032c64f0e0501560159077007a00ec853824b0cba0154141906700ca226445091ef107a08341cf92b680cb00ec853806926290156034802b20ee00ec8539315007a092c44c88a123de20f40439429053e4dda01dc03b20a60194820809500aa3d9401590772826222c913806709de034a049d2a921650196032909c80cf019c363406580ca40249fb809280cb01547b2806500aa3d9403393c12106025401d9053005641dc924889923a6120c28a8517215a0a047e44093a0ce019ca048092812b019c02a8f65005641dc257909d0966420c04a90bd2081025603380551eca00ac83b909d0966420c26290912b563f24257869b2ace42b428c82a526064e3c3378043216e4024195848880cf01540b3406586e6424202ac02b20ee015403290670076414c0159077213a019c04a9009012e4104339827f2461025e02d866b049228e204ac067213a0194833803b20a64fdc8208285012e02549a890ac812f0a149774095849200ac83b866b00b600c476690b7257e4eac4458895053e0a9441a87e11f92083418d82ff039a0b2417582e10b2e08a4204858906b2509a033d09d00ca419c01d905300b600ac83b8067215a025404b93f70c8a19bc82090b704924afc2e393ab1116067c1528835203a3f2477380ae812f42cc03390ad0d9600ac83b86630076414c346909d00ca419c02d803103e611b4765809527ee41041248097216e4afc2e393ab111622540cf883511c21f84116822f0e66083416786d310ca460a04bc03b20a60194833809527ee4104124828500ce42b401590770cc6016c04b86490d81025e1a282852f86507c0ca83df08d253ea04ac03b20a64274015907700ce42b43319009281a222c913805b1472092482096271f9200c40d288950fe602540838fe7021a0424848406780ca419c01d90530056019c124904127ee53e4c1f4067a13a0194833803b20a6016c015907700ce41049fb90091472199c85b8343307d019e01d905321661a3484e806520ce016c015907700623b343358a39050a40240339091012e3f249ed8fe70a9203048419565203a06dc04c829f2762489204cc07305fe0c1416482e908c608b4204883b26de227cc02409785820124182853305fe1dfc222962901c9019e84e803b20a6016c01590770cd628e4804806520ce0a1434689c31f920b0404c958105fd019601d9053005641dc0188065012e20ec3f8806680cb0194820802b20ee12bc25b90830d3655fa04bc03b20a600ac83b8031012e046444a40978076414c02d824d005641dc04b80af00ca410484e92bf216e04a48048a390906198c28990ad05764be2094c27b2811025e04b908300ca410401590770a92424413d96271f92)) (q (ReplayFast.packedGroup 6 0x4c07e421980262bda104c01315c9050e009814283ff004c3a941fd80262b6a0fdc01315d507e60098acc83e3004c32c40278026009a0f2c40d2e1905c621f918082cf1dac015412b8bb61792094d21322e6458208cc28d2e790426854824b20a9025e4d296992182094486540958216096a033c6070041016621f85ff1d89015e3048e02804b1d2ca4e4023a2da45c4307805903bd00862ba9822803b1da4015401b8ece00aa009c81f003a2c7c32686450026006c0108411082a105c5618a8d14760bec50d919101521b042294021903e007458f8067012a2b0c01181d3024e00848b38af30c0224c4a2b8a8c8043207c033801d00422c4c04a8ac300460c043e68ed1235e511c01240238ca6191432b81f90846109c54689890ebe1c040118a3b1d8e40fc8558aa705420dd42178056812b107400e806703f602548d789951d5604247578097048e2a9c50d82fb004504262348ed0812f0d640fd8eab0c9a195c757835f0ef23b3204ac01d00ce194c326864503f6195c22f8443088e11144ce8aa71c0227f41158a65039236147eb8fd9059a2a82010c81f003a019c329864503f600845618095083a459c380802314762a9c3038df7012e46bc230845f088e41a4b7f89fd06ba4a6a04bc43b132a399c7688ec1054211a4757835f06b6538a04ac0671d52191440f86530dfe007458f85ff03fa07e420e8df70c0e189446a88d9124e201c1b882f7058e29940648113087e0b448234021903e007458f85ff086a52743a18a0b1311007604a881f0042194c326801d14064764535871d0e221f3485a401d812e025440f8021159210d403381fb03fa07fc0fc96bf14d60bd450e862d02122aa4224980110fa116c22c801d072e5b442058a8f071625cc1a641098c1e07ec0fe83a12b8e058c042887d161a039c8b8916d3002185c24f97b129660bac98380c1829e5d8204bc095103e00845648067060228fc8ec8a031e3e183c011887d22da26fca594021812a019c40f80211632030404b82ff088a04248ec8a028213181c0fd81fd3002008c4698aa92bd6058c57c8a151619025e40f809508360bdc04b40c1903e025417c841d012d008604a881f0042107404b82f9088a0bdc50e91af2c4a18b42f9928e812f194c3268a6b0e3a1c444ce8ae6812b207c04a87cd012d02ce3728601086a1a8204bc81f012a025c213882d06ca59d204bc095103e0c0404b82c9002607f400d802101661b9c06083651da239f2060c6450cae1d7c4c390b8816719143298701215d026635a90a0812f275c04ac41d103e194c3268645012a02cc08491af0e3a196c04b870105fe02644e69769139102662fc85f303da07acb1181fb003607e42be81d32dd2155429b84e909ce0a241e491f8812f0254329864d02121c7417d809714121c445734097821202548d785f301660bec04c865b0bf2194c326871d103e07ec04b8921016e030408c86e50e4204a43888a54825317e42f9857d0aaa14dc9628f208183194c32281fb03f21bfc160857d0a72155496284e91ed1025e2348096813327344e280c108d20262084c81f021104666608eef048e3c02059c81f0166042617b809500ce008c8d786450ca60bdc38082f91da23b0423486e713223abc1d48a0681a7160431740b383b20254033881f0ca6193432286571c0202cc0788e8b235d02ce329864503f607f40fc89db08d202cc52f85ff0aea1824312982311b2287c40382fb14123c8c040811701923a1416340b38ca61934322871d2bb21bfc52a86e51d8246ba057c5f30bf2196c2c0855a812b195c3228653088e19342228e0113721184033881f012a0bec38080af139a272438886e722b102be05795fb143d02be07887111fdd025632b864d088a110c4dc8461130225ba033c067012a256c22f846308d202bc4a591af0133193432281fb1dee2c1412586c11e6d025e0fd8013235e17cc77b8b0503d609249ce8e80812b207c21a897528ae0252033c975103e25ec04b895b0132034c21a80670dce1b9405940d383fe07e4b29409592aa25ec04a8fcd0c0202ce210894c813307f41fd802107ea006c009881f012e109c73e895512ea25ec4a686e706021914329870112b607fc830806707320ebc219895712820d8c4a2409792ea207c04b846708c202644aa80af129602cc17b894f0183194c32681fb0e3a1c448d780b797ce3c0c1238ef0816725d44bd86530c8a1c044a686e7040633048d740af92ea207c4bd86530c9a191417c82fb129e1c044a686e71e2a46ba04cc46108ce25d440f897b0ca6193432281fb002607f400d802101321c044a686e71cfe33047808eef048e252c17c8f15129d0266230846712ea194c326801303fa006c01082fb05ee253c38e871101323c0c73f4099929e252c0ff81f9069a25d4329864d0e221c7404c8225048e09344ab8f7112e605c204cc1fb002607f400d80211de239fa04bc975103e25ec329864d0c8a07ec32b8097083211ac4dc8443088e11144ab89451c02253c38881c921c63fbc88a82251562252c20b82fb1299025e4ba881f12f6194c322809712960bec380894d0dce191432b875f105e456a04bc95512ea193432282450d821adc1da910c812b25ec4aa882f07623cea049d25d0959019e88b895480b717fc3504059a93e577a02bc3092459015620885ff0bb6) (q (ReplayFast.packedGroup 6 0x184431785792fd24d6c316863f0ac2472c064847308e2072430794f70ca2180437293fa8ca32b8c29b89c08c7f5fa456e89770a6e04fc4dd45798c7e15e2326c14f2bbe19163b085de8c7f184431791cb2fd23c24567846d0c8a1ad42ee863e8c8b53dc4d4463fa0de23a484a44fd90f6247a09ac42123b2292c30084fd2a0a18dc2058a2714e607540e9814701b204d4104822a8c6f105427e462d8f9218c22c7c6e527f113be239846f09dd10862c7842108a23c2421a859d15d22b842108f090b1e5fa44b391630a6e26a22f9c08d103917b64c1919113a9179630a94fc8b1f5fa4210858e8bbf184490245c78b52577a2dcc20926990b3628486132b5a040caec82cd0e365d242dc85b58cb617ea2c7cf09159d15e67848af48a6f065429b44b18922254a210d7e909622b74210897722c626ec29bc5dd0a6d10862588579084215e4258951b23ca03242c78b208b3b174428a458f88da16744e5858f114d1676300846d08e611c40e4860f10ee22c428e858f8ac24872210c9ff164226ec30783bd084115e62bc84b12fd2163c56e8b2123b2299ca828a3d23ca54f421389bb24b6174c115828103062c1a2c8c5d10bba26ba2c7c6150c5e5fa44b085dd0ba2250c4b6857baa7605cc2c391f68af312c4bf48b2112ee2b748ec8a672a0a28f48f28537137509a6213916501b2074c06e82688a6f11b4237808d1eb641bc29b907c8a771d2c1d886011e751376307887482cf0d640b344db811a11b4237811709b6228c4024421839211cc23886012a2a1082258c4dd0a7654448b1814b0aaa5fa430984b124391556bf4846d08de25844a186b50bba41bc84a92c120f912c632d84510aaa573c1de887d2fa221e425845558c1e10cc4c9840d07625f3471089af029e540a2a8c523135d14ee22885398f9a51ba29bc04700e202aa296c6d70e863682279c887074a116a26ec52d09e6144c26e91632a8e54448e2842b0f3e5eccb7c82cf2c4a08ac98e851124b9137629691c5019213cc446844d0896551ca8897e901b205bc29b84dd14a22544523898d011a1fa48b044dda38a0364446844b2a8e5444bf484dc8a6f15942b6896089bb1c440b7846d08de14dc54e895913321ad4046872d09ba21ec487416f825e05ba29bd4570e220e94b8a893b127e1f9c443872d12361ad42068a7a8a5b14b427985390a6e1784bf48ae30aca11bc29d8a41084e459406c91e52a7a074c92d897d03fa2704115806d011a01ec7ab453ba3b229b437495be8a7314b427988ad116a45b4428853914821ba48ec8a6d1e6625f229cc42722ca03640e980dd04d2099c536844b2e2a2aaa29bd7e915c6159423684710a36147437480c922ca2902296d7e908da11c437286010822539c296892d1162146c2b2896089e75fa4236847113c2159429b84f3140914debf489e108561594236846f0d6a14dc26c887b0d6a1594487891f1bd21cb436b86e90e2236844e589cf0e861e741dd82f5138d14de2ee845d130513ce208860109e514b6208860109f9123e247875885070a1414185028a4710d428a41678ef6059a28ac47308de145228bc8bf290d14563b394870c1622fa27ec46d08e215b4279c6e5292a539a277c337117616ba275d4c90dde13a649688b10a45139e30a8632898b1b5c6d044b18c1e110407380f106ca296c55b8b07077a55a4ae78aa310fa220c8b8916d1082077c3e295df029e1c243b097e72366285c24dc2230d6e022c12f4499a2c6267a244c47308de1dc42da437786ee039c0f0945f104e1d8449e977b0b02121624f92e92dd1120e0a5917a88f329e4aef436588de17541ba836488a7036c06f8071004d1086208954c86cb072423984710c1a175443888bb06c90ffe36b96168783180437286a0870b11cc23885ed110e5a021bbc49f1f4d0dd619291cd12725e9a1b8ced910f90d96239846f02b216ba1b1c61928f90d7e04583b303650d7620c924286b71d0c3ce43578bb65c221a6c6272a6655021a5d6790eb658aa1a3d10d1f5a0934870434583fa16721a1c8cf09f108a6284842b2f6a3d0c3cf85fb1ce608a4580858b03e2040428696f10956009a19fcd2919d21ba4699433d8c023c6219bc47108e621c219ac57f24d50c962f185e10ece16b2175c72d121653ba130c3a507560e7c610409d848e02720d8c615030207aa02fc6b701160efca40872d03620454130825f0f3a1e6c365870f00be19a496b42a58fce210440386b7011655041df9481054a0982174c43508225f942ff84570f161e44a2a9356802b186c284821b05d210041fd81eb002a074a174c9690bf50b9e284861b0f3e17ec21581030fa61ee4a9186f90e6e08a496d85330b264472171c41d1e610b462fe8f18859f10acb3b42cd8afe1c1a15bc5a90b4a4082150d4571bc10a0601380d903a909fe44288b310fa45b421a86070bfe269c02d427b81625a5a13cc6130afe4c8213bc06915a2492213ad021204e169481142738cea1b440f840138026457a138c0131dcd09b6009858e84d7004c7744269802645f2133c0131e150996009912484ab004c7bc401580260052125c013107109260098a308483004c744423d802639d2118c0131ce10606009818082df004c0b7422d802639b2115c0131bd508a60098dcc844b004c65c421d80265a3a080c0130201086e009837681fb) (ReplayFast.packedGroup 6 0x259c236846f2a56073c56744db87da042c1258a0509b6285457d44db821610862fe842087db1884085860709b62b2c4e0851b15f617f41f6451b886a146c093814b1522192c1d7887d110245b440c9357035e1d840a78a15274a281228dd6511419136e310810b2a22136cba684350c0e11b423984710a5a16742fe861f11a6235443a88af0a361b5c6d085951e1916764d4862711be13a4443864b14fd14b621a81270f3e14b44d4858709d229fc1d7864b10fa22048b6881926ae06bc3b0814f0c2e49742e48511095207f2296c5fd0ad6250c30383ed877a0fb226dc6212a22049c0858607133e136c559852d09d229cc1db83e68a5b15ac4ae43e78bfa11b423984710c3e234c46a887510be22bc1f383f10a3614b419844dba38a18844cf95110216257456280c908da15d426d8aad0b3a5e0a310c621027e54449ad8aca8c43114409f8620821704d408545af849627da2c7c32f10ce163a085c09115fe042c32c85af13660edc32b45af82160244a7b84e90b5e2afa32cc09114ea25c232bd4571511195643e96808217042c32a809109de25c232ac09102162afc32b89f70882183c3cf842b09d22a242068e212a9a5e440a7887d0e1245c48b695712966497407387610a1e19543e9823c8217024408594f71365042e9ad80910cae27dc093865d12e207243078337104255c4238847310ea205c0d988ad012211b432c810702161474577465d812225c404881270cae27dc307814b1512604455286590a462c6c3cf861724ba14440fe8187095251f232cc0912e9a29d232bc0910c32195c228909f01221f4a32bc4df157d188604895112dc915468b189b289d3052c4d044898c323bec22391c52a2209c40f54147828e086a210c47308e2072430493848497186426f41398b1a05f409c41cf8ae2498c31388a311ad04d6125842122c6073c291813f29ee13a430285510912251cb97813512b11546302852308da11c42a88ab30ad6187c90688d5144e22bc21395090a391546302847308de283c1f688d311aa22e449391770f0a566a274d4f7027e073c291809112e22bbc0488abf0aa213a437791e5146d16be1d88a8889d311b423884e92cb1154604880c901a2075c2138a36826b182c239846f0269073e4be8afb027e024458d85fd0c0a15ac23684710aa2188446a88af0a3a03445208427039d15460488b1b0bfa18142b5846d08e203242d74523812217fc3008aee89d711b423889cb09d6279a210c24b0aa2195c30284210a46072423884730bfe4e12291d4f70a462b2a210c421140a089622e8b1507ea0892210c6570bfe108232bc09129ee148c55f41e7889a03f40f346538046194611983048b231e043974551a2c6092e1258091136610842fe89a90bfe27042c8879f0b421544171899e8b23260c210846f06e91226239847103924e121f6c47308e2188c1f688d307ce21d2125c59102b60564244824b0a46053c4ee8a95089649622f6c5ff1486470a2d6c5ad0ab90fb623984710a4a0fb49c2424b883a074c0a48127029e056420e815b0c0a092c9ac894713b2515c92d91cb13aa032432889e701b6009c32985ed0c4d194e239846f11a6235c45c881922ee0d7c3b089c707925492328c46d08e217f42b585af8c462a2c28e424b849601dc237907c8b3b165483745918912164423784730c0a16bc8e688d70c4617fc2ce8651140a14dc565465188de11cc30285af239a235c31385ed0c0a11bc23985af239a24e431b8651158918fe3b3863e8ca3446c8ec8a4a8c6f10ac28b45ed928e15d44ff45ad8b16086a2cec4890c0a11bc23985af239a235cade86228b2311bc23986050b5e230441497b089fb07f40e844ef8fa20a3a244c60b012211bc24489f7039205641ba84ee89130244a2b8a8909122a9427e8b1b0af310ac009c44b00251226305843b0ee2056c244839d061221aa27ec09128ae2a2429b8abf1a162a9422583af086a13f48b38a370c1611cc23795d710fa22e457685ae8a6f107428bc447002513f60488aef09fa25c228ad1a7299113f630d809128ae2a2426f8abf2c12342c51b8aa5084e112c13244df883a111c13244218a6e0fb428a413588761dc428b4091826a5fa423684210af22b54a7b9457135e164454283b70b3a2c3c3a58091142e2c1c17d86b51b5628ca048c46d08de024435c84df09fa1e722ced1cb0f9253a496891268af310842f685792fd253dca2b86370ca21744239846f0ece16742d684411172260c4ea8917076e53ca328c9e12daa268a31bd1cb2fd211b431b87c929d24b4483c463795c62814220859c8bdb0954210c13508425fa4239846f155a2adc2e8860b0ece16b445c89170bda2774a2b8a730c6e10b421d888d152a2b2ca31874b133e18fe1db87988c6f108409a8ab72fd2167455645ed826a108455b860b08e611bcbf48aad0ba21d9c2d691cd0b1f24e4aef4579826a182c307825513dd155635a87948a6f11cc23784710c161d9c45e449981621b1c7ae41358aaa10842bc855508422b142aa84210a6e27744ae97e9155a04d424c8aca8a6f10842aa81c90c1e3c245598421158a5fa455685650b1e2b2c4ae84998a6e12622c7c46d08e611c4300858e8af33c245594555a6b618fc2bc94f70aa915e69ad82550c2218b431f85792fd219444f08a050c0218dc29b85ec8ca3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x102c5e1846f176e57ac5df8471174e11642068b8d2322573c59b44718f9251fa237c6fd235a142407187a90b2a14f2205c0b916fa2f04a78893f110e24dc493838b22822e9c2058b8d082a539c5db80e32395102e1c58bc101722df4388970129e224dc493893f110e45045d3814f1276215c2209167176e539c1f282d52322088c59b8f3502ae2e6a1c5c0b916fa11045b6838b174e5dc443e916d29e22f021c5c0b916fa2db4146844103922f04a788711126e24ecb808857029e0b54111838b17361f1c0ab8b8d23222cda1c5cb7d16da110c79a8b8d0da60c1c1b4c38b07920bfa13fc2390479097618783c51af103d6208944b22d25e7a05cc60f088203d45c6840b174e103422c887d10fe220c8b8916d1092217c42097b12ae21f0c3e2814f01ce1d84384827f178610ac1d8876917365f9c8d9823716b6088c12e8b6d017207ec59b433385ea296212ec20304ba1e04199979729b109fe4b582c9171a2e9c13f8bbf0882103422c887d10fe249c76c8369176d09fe002860f0882103422c887d22da1f143e1868913f2016c13f87470e9a248a205c0f508de102c17b841d171a2db423482f921e246e45ad440b883a2e3417b840b16d911be07a8b8d17862f0417b8b6d10c20be45ad440b85f22d6c61a91de872b2e6c100c77b003903d63078441084603d45df9191166e0e545e1879f2ad22e6c224830f233648e42048b6d05160a642058ba72b9e0ef4207887d10fe5f44bc88e2122da21240738709029e1f0c3b091b3047208dc12081ff04621b5c1aa82012f6d102e3e497b8872b464459b860f088205545d396810822274443e887f173645c48b6892708920c3cbd887c3029e1d841ca823725ce5ab406f8bb729ce2f020aac14b26b503d60aa8bc301ea1874b3f40f585ee464459b80f52ad22e6c17c830f233905565e08155174e0a4613f968082ab0bdc5b68c6b124a249c8b8840b17364644b508b3681eb0f3c1e180f5166d02e65e0879f017103d6ab48b9a817325945be82930c1e10cc0e4829f2fa204a422d8b9b10fa466c224917122da2e3420497b10f8a103418381550e1621bc05c80f50ffe0a42205c821126e577cbd88761029e26f21b2c761081507362c38fea82171e0c3d54091893e14242be96e6800b02440028971012200141478005012207340858afe839b0244002846f13ee073458d83650aa1042e0488005039a2c6c2748a890b0e11bc4fb842b0f3e042caa3925b08ba26cc2ee8ad908e224e4433925d0c2e127c288929928fa009c3b08187065e2a92238c0050122042c0e68b1b085611744d985dd15b2161c237847913ed11be0488005039a2c6c215810b08ba26cc2ea85dd15fe0cdc56c41cd800a024408587a50f9e53dc4d985d515fe16bc04887a50f9e53dc20e8091000a042c4d9846f28ae07540e98a89039a11cc2918471290911ce0488005021626cc2ee8ad90baa3c1457f4471839211cc23884dc8a370324093911c839b0734138821900ee01ac809819f1ead13ae0e68149080209c410c807706c507be30c820903dd13962be961689b7161c78285092f2a09c490a446daee2194c43e440b8be257d21fdc69907db073c360438582ee0e121f3c0a1070b471406fc0db01be009a0e7c66f0cda368209ac4a92e9d0016002810b0c0e04d40e785d70bb62b8c4e0813f2ca22bec2fe94f715964a4caf8858708e611c4a2b91e5152249c494583b1252a28140e495152a99073e8b1810b0bb6175c00281351346073c4c1833789b654420e7c10b0bae176c4d185870c0e0724220974d135217f419b893707d904d609a85db0b9a458c4d741358b9a2c3a002c10b026a173400240098f061f0a002c6070bfe11cc238800513de072443a88d30c4a00241f38ae88013181c2ff847108e600144f781c910ea21c449b95df124a459c51987832efd00160028ab7083a111c00491b10c3600540f64009800a2adc4b686070bfe11cc2388ae9067a234c43a83fb039d00164b68435070a0fec4d7846d1d620024002945723ca04fc5428a3324ee3a3c75389f904064eb21fdc46d1d6211bc75a85d915aa13942458eb90ad62ba21c2c6070bfe0e1209ac1350c0e17fc239847108ba4794a8d929307ea102c1fd80c90e8654e43d5892510ea0724ad384ea826b042c2ed8134890b1f0c3e287610e12121226dc6190b0e04dc0a484010186082401384a506c5100630c858703d207b4771820908024c32210c28d02e10fb653c87c2826b250c30385ff012211b4239846f08e204d44d4856b067a234c43a8eb11d6a3ae42728584826b04d4a9f89990c0e17fc73d85610ae2268c2848f05091a005607c8014826b181c2ff847308e2260c0e4887510e2234c49b8821067a1894a7795711352158438480e72729042e08581350bfe181c23984711d764e121a2ca190c45073ea7b89ae826b042c09a8621039e2c3c1f689ef08422ba44b689af13de181c236846f0a122c1c2ba96bf0c4e296c46988d9045245c48b688a50bde5ec4ab892132bbe53bc931814f01ce2a8c3b0870915aa46cc286857d0916585c11b91230f5e0d121f6c135039e042c583860707da234c8b694a523b2296a1f6c6c512d90f9e2b5896c839f1884085860707da136c24481cf130613a44ea83b72e9a279c1f3856b128d0f9ea88812707cd073eba684211352) (ReplayFast.packedGroup 6 0x45fa343c28d0e8112660468822831f0234b9a4115811a1ad4b5e4057831e045402a8f0900ad044604685730d6a045c405872e80af015402b97e9022202e4724808d05f234cc05886c71f19044605c811105f202c43638d2101161adc7ae41118172023435a82f90931034e046868680af02e430980d32396032402b8685011a04442b985671ca9044608880f11b8236dc3728687822e202c6f44111aae250c408846859c925afc6d74683a35255c202bccdb19a2015c64c411580aa063c05c86831c6e32fc309857f0d0a4a3c71285730882183c76c880102291a1636b86e72d3a359a08ace25011a519c76a81148d0701540c78683292e160471285dd1c6e1ad471686e50f9a45248a686c705ea1c12341ce37197e02e4b5f8da88b3b03c40898801100645c445794592621063e8ec818e8a1b108c239418f80aa09546d480b904aa38dc0c78d672a0a38b41ffc7cd2b95063e12a916722ca38b406480578c02606202ac05500ae13bc05c405580ae167402a8c3f0522316a02dd4571849002630380092fc901562ce818f082202e402a86830ac215d42b585711caa392430d8509091a016c6e081032b5a143496d81810e120b0c30383a32f21016e284843107fe016a341c18f0b3a0d5620885ff2e19063e05c859d00ae01543428e37031e019e0338d66831f38dc2ba861b0c0e063c6eb8415308a476c71686d70cd2038c3d485090a7a196c93a418f8c0e031c2ba95ad0206113434185ff0c4a23544938293084e1b94c2287a707c21d0c823870905e601e40c78231080a001c1aa468580ae02e42ce86638bfe198a341d1671c59167605c8c5d00ae167471c466981c65832333c6e901a229c20c7d6392336063a331cda9223238da330c2011c2d19768e591b10cb3496c06d818103cd194e8b38c048be315d42b58e548bdf1054c224059a3b2370a02bc53700ab02e402c84ef0bde17fc02c80b90c0e17c402b8433082219f402a8c5a80af02e402c80570bde17c430385ff187e11043e88e370aea0084c0d86252fee411c6b380e711a61d8438491712f625a8417a814f1bfe34648d9808b046e3d9ca9e80a88c43001420b84410bfe189482388d311aa45b449395df2efe1eb439886890cc21b7c47145f18c0e17fc65f8bdb082210d409545ef80b238e462e80b90b3b398c2ba8356867b15ac1ab4057817216bc2f78057067a17c405c4057987e305c2088056867b459c2ce8f390ffa45c419e8e2c8bdf17fc65f8411086a1a84b8686d70ac215ac2b88cd10a12585c66440598172016453a448b88d240ba238cdbf19b25afc72f405988e2182405c80590916317462d802105ee3012245c05905ee02e402c8471083a182432985ff08820be424585750042606cbfb8625208e188467480e70ec2234c3848469011645c47b396a12dea01b46ae806f2365122e17c841d0c1211146c08d33082e17bc2b0856b0ae2395472491cb091645c48b697b12d4255c4a7795df029e386407387090ec25d5c2ac838f27be46ca1c7d16d2bbe1d848b897b1029e0e4411b838f062a037a2f7c5ff0c4a236440385ee8ca710743048e630aea110417c8d3513c6039c2f78801100e45c48b688d92f625a84a7795df2bd6053c70d87090ec2395c8d8850d24b646cc11b80268bdf5d64aa0433d91a60cf2238c0b900b2337430382f70bdd016605c860700b217c48b385af0cb211c4469917122da3614bd886532bbe37046db814f0ec261144de84151b25016666e8c9900b2336a2cec5ff1442235449394570b39196660b8e9718b511c62ff8607067a18942b085750ae239542388e488caf326488c8cda8ca73614b508d9e891717fc30388d3124a0b4431287ad1caa15842454621888217fc3038d8119d215d404597f70c4a411c3b088d311b245c442097b12d42053c6ae93c30722354411184150766097c38f98148be3181c2d785ff0bde11042f88021082e316c6e095051b0a03c472a882122e254bc284892711a617643d686251c921b5c2b096168be33504b5f8d808bdf321c0108cda8b5f33746e196bf1cc5122e24586d7298d16b622081c91b0a03c4146945f0ec25d2a2ced1c31b2515463b48cb289bb1434013447383aa074c02481b1889606c405d926c8817544413891c4872b03640b7426da35a142437e85fb240659a20bdc5ad04d902e60bd8607177e102c5e180b9169a22342258394881705ec26e8ba70bc25a0443f89272386102a0bdc0b9169a11cc5df817b0a462e9c446844b089a2e6c5be8bc10a5a5294206893f171a221ca899161166d14b621a916b2949148e30a862c82f72f0c05c8b4d08e62efc12a8ba702f62db4213916503a6037406c82670896148a0bdc0b9169a11cc5df8255174e2f0c30a91d916fa450407a887f1736249c22594c903da07acb7b8bb701f205ec06f84fc8a4703d45cd4357877a0d5a239c0b9169a148c26e852d16da2e9c5e0843508de2edc2fe8569306611ca296c4dd174e2f0405c8b4d086a5dc443e916d223611ca171c4470f3e186c17182cf03d908b6a88812f238a551c0f380db0459148e5e184dd174e02e45a680f52fca2e6cb97936689bb02e429b8b4c88f3237c443982088e747645be447181c64d82205d45717190e2e43e88d3124a115c50787912b3502e6220860f01722df41c58bc129e224f449f88b3110e)) (q (ReplayFast.packedGroup 6 0x17c41ab47339b02202472a4729980a314420785750bfa034437487332bd617a429088b5110e21443944733881e235446f8849110e1ca638183eb2ee105ee215879f02f51c6e61f87178fa61c362ed909e8ca31944c0046c39c6e15d46d486c315e11c0e06886e905591bae79f80b88dc71bec37b81f08d5f5c9c01246678116520428c81168cc710d408a8df10c0e103490485fd08de3952136c0e104d916be71b835718b5160e35786e30e5d0c4638686db0e55045623785f081eb1da470c40678c1e03d2012c02529ee019c71c81151b06009418891911be6104c73180b9086a5dc443e887f11065fa445788070fce392c2b9858323b2337476c8e570dd20344397851f099e045a2c1ce631b8616bc146871128c6572470d4311804a53dc03381151b0638e42078e610172009473185750c0e10d4b98852d2ee217f46e1887d110a395c8ec917122da22cc09f8cdd2ae253bc36280e70e120c442be937f2f2914ee79c917111a618248da43ff8c824cf20b7c62b0b0616d2033c02529ee05bc01280670cce02e478491d90a7505be0b783ff00cd05be716802500ce02e40b78e368a7746443318cdb1caa37c4219853a8cc7104433183eb086633448cf890d0d6e1b7664382f518e5198e1e08de7222e479402c416fa322375c20a86dc802f198c21381fb03a6005c0b74201840237fa36ed19f0d6a5fa47124667822a0c02033c66708a2019a333c0b909de019c004c4350011198e2138e2e8013104422c887d22da00244fc465581be472a273c56b0dca2bc208ad1e50049019e08a8066861b15ccb994067861a38d405c8e3709ce459c03344e79c6a02e471b85751c5a47643728cbf0c1257ac01088d91ace1f9ca4082f51a3112662ff8625239e5322186c02529ee0c32211c2592f490c3605c86631c6908163b49852803b1dec00e8e0e83b71da47074115a9ee0092069c6090fd63ce202fc5751ca5016637286e71aed015e09d80dd30810096012805f1c72015462e805900ae034c66e84330c1e3b5c43e977108b6360c1dc82f51a69034e8ec805880bf009405c805500ae317402c8e6323b23374307857f1dae241402f80e72bb21c2417c8d350a121adc39687290ae6034a02fc60f1dae200417c8d3501165d640874059804a370c05c811519ba03c402c805f18b9045608a805700aa15fc273411593d20162069c6d72c2e392a02cc0251c72009402c85af0171016602a8057004a317405c919701ce398c30a8dc30e2204549478e4a80af009402b8e3900b2337421981c918ba02e472b8b0b00aa034c30781291c3611240ed8d83081e0344bb8887d110645c48b68807108255c4bd894ef2bbe126407380ed01d2053c0a887090ec2392c8d997e70b02088c69a975701160ee412d8203040a37cc0058423061e10243b1828b061a21ba0edc02518ba02e430781291c36112414982f51a6a022c1dc845b10fa220cc00884104461a8c73140d399ba370c078805f877a5f4202cc0250172015462e8e5700ae38e402c8e6300be199c6c1405f884e11cc70d8f1d22c1015e012805718ba015405c85af1cae472c0648e630ada0bdc6c187050dd2422c2c080d31c95015e12a8054804b009405c805500ae076c628805f182e47645ed8ed90ca9017e0ed8c510ffa017c5ed41db83b62f6c4d687170d13183c21983c10c021044350949d08b21bac36e887d22da52cca7786890e621c0a38bc1db0ffa2f6a0edd609180a109c239805b840230ca012c05500ae009422883fe804b015c012805b23b2076a381c71711fe1b7a0edc435082202e422c887f124e21f48b691710e0611440ed94e71aee3344481957129de577c0a780e70e121d84383d7e706091c0e20887032c12383c4e88cd08e0735744e88c86804b459c01247018f4247fa012c0570e02015402d80b9086a0a4c208845108b21f3443e888322e245b442080251caa33444e894ef077a55c4707870901ce112417a82f30937126c6944025886a104422c887f124e1804a73802519b655a46f882c3233604b432d4701a3b2016a02fc57f08a21f34273405b80aa016c2bf805708a2525a002c00500bd1bfe0028b228633001418c46f9800a1f6a378c0050fbd1b7e00288a88da30014455463b800a18ea367c00511c1002e002800a8ca700143ec442f81ce053c9a6405b80ae114402a805b0601076e72a96091b01016e05c842f0822194c02d8e5519b63704213860101e2527401284590e8637c443e888302964b9c8b888070192076c087815701160b0c699830f2b3d016e329841108b221fc49394e700b5194e2198431193110be21786531caa180401294571be1194e217841108b221f443f916d124e539c6db842708e65c54707442f886210bc6cf827d884e11ca02dcdb70ffa334202bc05500ae30fc13e865318b609548e5935b17b6459c06480db180a110430786e700b62494496916d109a1f14155870905f209e4aec8bf100ee080c1188c2480b70c2c02d465380ae316c05c8055187e09f4628856d0dca180420e91cb0c260bdc60296252c46105c05f9179233e1c2435a855b0b02312213ec057187e015405c8c1704aa2f6c078860f18b61c4413e817118a20a3432946cb8bba1aee35a879a8d5b4c449098d9e8d531dec00e8e188d471adc12f41158ae6045213ec6e50ada09f439583e507c2) (q (ReplayFast.packedGroup 6 0x3d42ba81b30c4e18940c489f518661adc3c5878327b1038e06480e308e215d466d8c5b1b8234cc0458200816b007417c801d004a1f2412091cb0192063c3cf80b908e202d406d811108860f2408e81f50aea360466d8df11b82104c2d641f588e208740fa8e9b03ee176c82e41f599b63264bf68fdd223504761e4844304920d7411a829d2672193c323877682231dec0158551040a03d42ba8e9a816b02e40c7801d004a1f24238824123960324aa3841f0f3e589408e80b5017a110c1e4835d0222017c13f81f5043a234c46a8e9b0bb645c48b688af1b8235046db81f72a6a5ec4aef85fd0dd22b5c3b28763205e03b40a8851f0e160c62120c02528fe0904012801d22ce472c0c780b90f92017c17b80e381c611c208ec11d0cc1090617d801c83b71dec0158551040a03d40ed80f10ada1c9c2f0859c843b0b9c62c42019e7203c4ba841b391a623648b8916d100e045c0d994ab186506ce909808b1a19038e06481b30402038c0fd8e9b182e176c1a6420184fe07d446c8e9b100e550460b41ff980a022c67441fb97b6336c6438c732fda0a9446c411d8c0e017c0fa811d22e2234c13f411d9e721ab460b401f803e0474a0341f7982e0edc6c941f599a217f432b41b39a6631ccb5f8cf280bf017c2f88e5e831f009431b801c822b111c9ad954701110446a8f93551b41022630d93e5043902163d7859e803b0454784801c8073112c446401d810a009408a801d019e336c08880b90402116cbe8887d01ce45c48b697b12bbe53bc0a7876101ea1c248d997e7046e00e462d81fb060900e610080cf19b65f44073845b10fa45b4aef876122e25ec40a794ef0e125f9c69991b3047208dc11187650ec6220440c8883108203a407681c9086a2c0c30981510116097c12d86b90d661e1c72481b30b0200e42ad800b0a22143c36881ff0d9a37c4206831e810b009408a801d022202e4042808922c63142044d7e928ae02248b18c48811315b406784350d6a458c5ed8c250c1e0bac20683b130421c248ba8e2110fa220c073814f22da1f9caef8de90ec21da436b8c331b421c643574085819e0224668860f2ad20ef4ae780851c1e21f444180e722e245b442097b129de577c0a787090ec246ccbf3849a811310ac06784350ada063c120858106220ef422d887d1106220440387e70fca160c14181c9011207d40fb8a81081a21ba141c3bd08b622043f2881911061f9c420880710fe22bc43e916d09c60a0a2c1c56d032a0914045866709460f7c7c090e70ec213d487c44e38ada31cc27187870e5e1ba436e44e38ada52cc2f485e105ea321c06885ae850715b4164800521e631cc17a8283190e11f406886e90a3d0c46b3c875b25ce052cae786d70192167c43f847d115e147a120ccc915a602220c7c3bd08b6220c40388a50fce15b435a85dd1bd202340c7851909c5033e226888c803b044408a8025017200746e0820108b6033c43e972b19b508061d883bd1be2464462d40cf911a112c354401d819e02e408a80250dd62234225801c819f04540888025017210d410096bf14ae02248b18c168113183c2b683bd2b9e5f4443e888301da03a48b8916d100e1f9cbd887c52bbe160c0a8870f0e161d8c368800b0112033c08b4201848208048b18bda8403090464c871113d610d4ae7887d22da1f048e280c904010906215888d089647143bd80c9005608143b48a9f0402117461942018eca1d8c2b695cf10fa21fc441916d115e201c3f394a5022e063c18885830bd21784368851d11264af2088c02522c61ccc65f8025022a1c6c21584411c5a38dc05c82011ace1ba4307856d28ce1c24068868301ce184c61f81111c4a1604bbb855a83ff10ac187825d046207fc120962b2239080671b80c722c610a43078441052638b42b6879f187e080422482f50812346418a86b701160bacae2870901ce0bcc11b9547004d1cce8ec871b817200946d4871b1c6e38b465f80f10ada2a1c341471b804a0454446844b04011b0e28781f88d5f5fec0fc4395877a3a32173cbdb1d36305a13fc2d10c4e176c62841158172045479f422d81ba009a08ac02508560b9c05c81150d5e0e5471b8d810c0e10d4bb8887d110a45c48b688b326ae1f1416887610e123954580822d19b6077c0f0814f01ce1f4c07a827f23650e5605c80250fa60e54331c57514910e5601287d329961b5c05c82e7022a1abc1ca8575086a198c2fe8d77081e5dc4465887d1106379c8b687e72f9e4d5c3c3872e8cc75cc4b86840d119635421cac5750c0e359c1ca87291c590e562ba819501a21ba4af588d511b2212445788070fce4764155851f0226045c3978cbf23aa133c0768257283d045618080b9004a1b0c17381152a26198a08ac0b9004a045417383950e36459c375471b8c0e1b0c2fe95eb0cae236446f87d30fce221ca65845b0dae5fdc3c4872e8dd73344b5f8db6872b009409dd51102760e548e245af8dd21482251c6b729025ff43cb42e78dd61c6c05c86af004a0b9c30384352a2247142d780db0e6615842ba85711b02336c724977110fa45c48b681e129de039c3848559094607f2399c6af0e3616bc01287298fa629222d7c72901710b9e38d80b90d5e009439487330fa616bca6586d706ae2bc41738c168e6715842ba85711c92186c284848d02f51ca62f887330e52) (ReplayFast.packedGroup 6 0x1f120d3c1a7283a1982023c06b092e4db40548e1f21a6011c123953f0cc21c6c29f80908e3715ac2ba8c550b3a595c7094661a092384482d453d80fe11a4287805d00d60204366849701ce1b7424f8617095e168433095ef24be49e429e907b20920e3c82d892925be0d64952802a8cc301ac257936d0152387c0238043276a14f6b06855080bb1b3428784970dba01fc30e84690e36017479186610f9615d42b5853d2d8e315238dc49f0c2e57bc28096830fba19c49189278892f185ca7a953f0e35017603f846108d2143c36e86cd00ba459c2a8405d893e185c25785a120f63d6482d805d092e228441e87f31dda3ff439381eb202a1c6c46890488e4f12bc1388fbf284a06a4843450f8a1e1b7238dd3d3251201d493c46c98c821b2238cd6690b2d1baeb6c95ef01611b7636e865b0dd514f637e8509057214f4b3c93a68dd71874ad385848dbb1b3403f86c708d2196c37590890dba416a375d5a715811b763c990868da3496c116450f893e143a366c2fb00fd1ace3ba83908d5f161caa986a901551ab699485950f751aa6036807128f91a2eaef8bce8aaf127c2e28f2d254a4c1a287c6170ab2155c974850f29a105f630b81eb02fa086a123d615048e093cb624247a072091c82643fd849e41521a3c34707fa3e2412890d6834f422482d824f209106460c88f471ea6069c7ad46679df601fa232c63d08c9198682d8f59049a4122100c6350882080232bc5ff0bfa315a11dd1d729ea523411d950b2d3d18d663390dd18ed17de5f280d3179517ce2fb873f081117c62fc96e90cb516be2ff85fd1b7916b6b67928727a6001c158802d0b9116762ba856b1b751646003841b056250622c1c17f052a00b22a8c5750ad634b22a7c56921b9138e384950c82035dcc08044a58b0e16fc03d9204892b335488c8c96891715d457844798bae2e8a178c04726510abe30e82ae80c7125c924849500c641543458fe905e242d21bdc61d0cb6569c157cac12e450a0e21997a284c30f6408e905c84031824adb411d823a09841004241830e05fc0134201877a0ec460f411d84c230b41db8dca80ff01fc3cf82010c3a161ca9e81f7023a4974287851103f2129cba78241036608240fac5db1649070e2ed8b34823b01fc274858703861e7c8b382010c3a07dc08e925d0a1e07e425381f50bfa09045a541f5886a5744ba788df029e221c15798211689070e100807f09d22e1c8b3879f084e18740fb874303862d1c0fa85d72a562e8a0fac201084e459c03f879f09d22e1c30e81f70e86070c5a38ba50bfa181c31181cd11a5070e2c38ba50bfa181c30c845d1662176c1db86232a86235c5ca87e52b9a06140fa879880ff459c03f953d050604f624595f080ff11e4213953d050657c409f92930cf6075c06c81b300fe49c439c966f024a08b203fd53d084e04fc0eb80d903664a4c9de813d0eaa09ac252966f00fe0dec0e142838c3a1f3c10091672c32109c84f945703a6049c2ed8b2d166224c459e413d884e04f49de8282846b053c11a447988f201dc213821889371d64938917a8917523c9494479884e11dc039821888ef161cba744718eea1dcc9254423afa64e9c27f43fd88460d1a1c7cf3d0c4d037606c80dc867f4414814819f1f11037606e8208867b010c88e431f8a9e1722188d3072e9d0bfe206982685cf237c44397a2836705dc0d9428383ae08b606c822c84ff0c544ef42018402109c2c3925b2a7a0a0425482418c2e5d3ca9485be846b1c24993421d80e26092100c11d23ca515c1009167084e074c093821d046a0cf465242358bb60ef421a8607081a192cbe785f310fa15842b5916d090a331a10ecbd917a217f423c8f188403515c8b38cbd0bfa3c6446b881911aa249c5ea85db2a8632b42d08ca1076e470c6629511238a049c06c97452d5231b465d81fd094a08d483e81fb9252412a0fbc7d32a4503f630c844d03da07ac0be80fc83eb153cbb041db8ed229f20d9c16d004d04be0b6812f0381063e27581d2823b0474213814781fe086208ed53d0801044609c814681eb109c23b40e3aa720ff40b9965b045502d688d85751fba5fb202fc01d29ee017a032d625017a102419d94271b421904032405f804a00748e5841f0172090402f94fb2a4619d405a940b2e4a0f6c17f80f5051e038c495863481c71e7c07140f5816a090402f801d004a107ca05972507b60bfca7d95230cea472c3cf80b9213e4dec2ba8a4901c70b3cb12809b017a50ba05ac025003a017ca7d86d7239603240c7841f01725efc05a828f05f21dec0158551040a10f4ae581da816b0be4088405f84820094a88801d0f9202d402f8c591a6235fc1df9457286e07dc6f7405f8172063c0129511003a472c06487c9016a03d40718445024e047402f857519b6316c699937b2e8a07d440b411d831e00740128607017254448e580c90f9202d412080f501c607ec08e9457286e06cc6128bf1180a07fe1da81f78406122a0d9c445019206cc0fac469071d06ce40088d3022e18940458188823b02e40c78241016a07ec00e80252a22472c06487c901ea038c2228127083e1e7cb12827f017a234c46a88d908120d748b6884910be201c3f38307022e07fc08e8c5b184a2fc462886e90c850476aa08d3319fe0cfcaef83b70826164419840f58ef61984303802b0aa2)))) (q (q (ReplayFast.packedGroup 6 0x17fc20885248257103c09543418882127c30b917122da07840ef80e7029e59c497a87092d76172219ec14f14dd0426a978fdf01ce042219cc5db1fbd0c4ea958e2286231b94b2c42ef83fa45ea158c42b052f4714b1280bf034d090e24c94c90dde17a4a1f423f874a52ac8b4823b881e246a11ad547080108063b48c2c83f707ecb988355040108865dd871116f5085661e8c112a0a3112109c3a5181d07ee2ff85fd03f508061ab8c0a83f70d5c62b404b8442013c025911c8313010419e417d8856589203fc301006b01fc17b803480c7475c031974e82231a6c2df41098e1259c2070c5f5063d02968809144806b01fca7b86cd00fe106c0708587006a08ec08896b8806b161c07086cd006a01fc20d85a1014a41541bd84af093e29bc94c9085213e244c44c88a123a61fcc084818908d605f422384432dad06261be83db042608541a0939d25d6402c7b391e921510426257904312c60424a0984f520f1044611d861727a64c941bc85c881c300d436680e1014a161c08895532721044630e807f0d9a1f2c08892010d8e090c5374111847654fc23084690f3e106c94382bb056216441ae829721a64f143dd40e18d9a00d403f80a508d2161c30b8111253205f435480e082fb5b3c79186992841044636380b12d9d02968b380a481c3554c05440a596be2d545ac80a18bfa153a04bc7111e5d018e8eb962c80bb1e8cb09404796a243745a1403b839e1afa01ac07f05ee1b3401d803501223c1424f857d00fe011caf7805d0142497cb0640478d9a00ec01a8f05008e5d0c070960c808f1b3401d80350122127c2be805c8077011c1bd403580fe0bec03180470836185c01d80e7012e1bac035849f006a57bc91e927909ee07eca1994f5022242a41fe9068806b01fc17d803b012e1bac24f806b00c6011c20d80a91c3e434c02184472a7e11ac1ed803506e65ba49748699014900d603f803b012e01ac17d80a921a6111c023841b1c3e11aca9f83db06364db401a40a58ef21cd41894035a152410c32f8034812f025c03f80a500764804af790d301ce011c0be40a580fe025caf7803b01ce011c17d841b022202941e594f521523d9c1289054814b434c1a38d0529ea01d49e98e650b06171204bc03b01ce01fc023809724020294869817d85f63d9c82a8111049a258c83482b12fa6117c20341118aa20442052c07f05f6025c363849f095e00ec900804708360a7c223953f02fa11ac1ed80290636084c82a908512c64ecc8214097807601fc02382fb0836025c052856101ce3b447b390a9047e094412c905520d253d4177836c8223062410040a5808e0abc24f8500812f5c4ca9f811107b500ee03f80630c2e0bec30e966d0bea00ec363849f0ab213c42df92ed0b2d00ee031861d2cda14442fa803b012e0ce42c280a503663cb204bc03b00fe018c30e966d0bea011c30b82fb083602c4be0849f2e9e16fc77d96ef08860df4235403b80fe018c30e966d0bf217d402382fb0836199c18885610a8208d401d82b90566185c04b823b06da0e1c2d6433980c60c460238559093e0aba11cc6930939018e031855300fe0bec18882390dd6185c951858714de3a0c2df41fb87960f3c22f81b903f508e603f82fb00c615342a9805d04710c4603f82fb237a018c03f82fb0aa6153418880b100d64cdc054431180c6154c2a685010473011c157421f88861c02005c0ed01d2002a107d773045907ee2f98f2c80c701fc17d92652462185cb9b8063088608ec11c82b9041d018e03f86172e6e0bec9329231254607ec023841b00c60ae416094cb041e08ec751836d070e0d743af878e841f01fc17d804720860abc084849f0aa208d2031c2fb24ca48c420d8063058e087c107429784764f4c1c0837f0845087e74c9840841f001c20492a324ca083c187833912661e3a107d53d043d018ea3f8350806b0a7c2d08fcb20860abc01a84af093e083c842882b244e018a11cd1cb00fd07ee14b871d094e1a7c090c6172669011e03f82f7008d01ce11c86b2808f01cc0fd804680e71b74039812104d705e453741218d9a011c2b0807f00e657bc36e849f046a18743e584690afa08ec2ab816d0b0e452c94c8121254a59b4288859104d63c8a11ac497046908fe24b8200834f1e7c92e40738c3a011c358807f08c211a436e86cd034e0c443e5807329ea5b7c03a953f047e434c90c863d01520d7410f928680e7127c234841b075601cc03585c51e465b3c97682bb0f750eae23485430a9a0eac79196cf05760ac433985910daa1cf478d43ab89ee387c1234311834e1b7424f807f08c21b3420d83ab0476090c188442384764c9c9f492b324ca503a188c5c506220e0435396608487127c30b824300f24acc97143ab8c3a1f2c03f846914de01fc77d849f0c2e106c2c385bf0756061c3b987750dc61eec97682471c3e5b3a1d5d6d712023c8c21182bb2cf1069e023807f0d9a1b742b08469034e07ee2a1861d0d6249720d3c49f0c2e12bc2d08efb092e069c2fb858714de16fc82e907d04860eac0fd42358c0e1894469917122da18d4bfb97b129de1d8411a4497a2ce06262fe818918e1069e2ed85f680bb140427d86712461011e287805d00d61b3424b86dd093e185c03f84690a7a011caf7925f24f21c240d3960d0ad615d42ce8cd50c1210f479c8827127a) (ReplayFast.packedGroup 6 0x120e14c849488470ebc4bc43fd81a21ba439782ab2e42045a1c5c5cf0c3a1f4c84f4047808e18743e9807f003a173c84f42d1884e004a08ad457170d03861f5870281371e7caa380892a21011e1c5879f022a011c211807f00be17f46d182d111a645b446a88492d9a026ca4382f907c20fac16888d70fca206446c87e71082201c46a88490ad6038438184988137026c64e83fd290d108e02382d111a645b446b87e5103223643f38841100e15ac2fe807f00be5b3403f805f1b46173c17d82f7193a001431a404780fe017c2e785fd1b460e2c24182e300fe17f402f85cf1b460e2c24186070c4623643f38b51168215a43748423008d120e3cf95472a22120c22380888907181c2fe8b510ad2187c469916d22360bdc5a1445f8ee252c21c5c41d0a2e0e2c03f805f0bfa181c2e7862311aa249c6d1861d0e0a14f426287cb22990e2e29b807f00be17f430385cf0c46234c8b68da32d9a0bdc46a892711a645b464e8109193d0ac629b8b508213539c1f0948680371dec00d409bad9a31ea03fc09b00fe042461e8435056200d4601840f08b221f48b693570ec2185c2c382ef0b7d0ba643e97708563026c0848c570cae01fc61e810b882210d430397e505d20e2c43f916d124e042c9ab42af8ade189a084c07f006a0ac40844217881e10346a741098c3a1f3c386407f80fe026c62a8607006a2cd460185750042315c2448bd9092e234ca9581090c4d01fe03f91d9006a01fc04d8607042e33546428b4b0bb600842ba8cd70c4e0a5e1ad82f918e1085e2ed82970c3a189c4698217092e143a14bd52b158107d63a181f4813701fc8ec809b055e0a5c5ea85fd006a2c945e683db8ad65cc214bc2af013600d420e8bdf07b60a5c5f043db855e026c01a8bcd0dd22c942b5860701a217f49068c6b082e229c486919f124a45e41f584cb22da1c243e18bd70ec2127c94c9623260d0abe04d83790c3a026c01a85fd0c121894469821711aa249c24b870509ee13c484541fb881e4622095cc8b0dde338a04dc09b0906117a04dc3db025615ac15788d5124e00d430e87d303f64714aa382cf2a46532c84991f50cea026a1edc12b0ad623643f3880711aa22bc2fe861d09c60f6c271807f006a236440388410fce235c40c87e5055e04ac2b582c905f21262271c07f006a236440382af025615ac645948b09bf0be463b4499af020014632412b855e23643f380350bfa01fc5a88b41025615a43748423a9020be459f43db81a21ba429081130e561414271435b91ae1f9446c87e729021adc1df86d706b50abe46984970c3a1f2c1574217842e1612157c8d3042e0aba095cb470c0e2d0421a812a83f7514421186070ad607ec1ed44958892490a1adc35b1b41117e30385fd08bd120e30485fd15bd117eaf585250c45108e24c94c92f010f6e662920d19010d5e1ef9069067313e41d9927c844314140d341dd8a0a49720e1c6071e2e1efa0c2c5690ad62e0204dc09b2cd9038663b948b191503162b1856b16d102d60d3805d018901fe03f80e1016a30545bd81850b5e092c64b85db05de54ac060941b03b9061607080b516f616746dd80351a7e01fc30380211b7a122424a82ef084502d6070807f030a02d432b8b3509122f64b5f8c54816b0614070807f0442185c26f81c3016a33520e1cd8522e2234c0e14221ac322eec244911b169624f445981c3aa562b04bf6418581c200d40c28b3500fe185c0e185d7188e54ac26f8bd88387300ca3c833917b20b8c62b418581c201fc0c285db087e3f7c110871128f239742448494830b06140e185db0673181c30b862311a623548b889272622274c3a184df03eb550ca838cb1155e32920e1c6070386188cb3288d5124e274ca838743155e2e2a0c2c607006a0d5c2ed95430c46356c4699171262254fc64241098bae311a070c07f08be07d42b085690ad6038414f8ac1170214fc30b892522e2042426f8b508213182421e81e103be039c0a7979881c307d42b585630ac217f401a8b6116d22ca421f8617006a176c19c979b0212550c384876116822d942f896712dd2061407041f588be0f6c24181f501a2090c60e8dc90dd237242fe861d0bb65fb4a9a88d51d2a039c45787090a421414b3642438bfa090a0fac48307b6117c03f81f51705120e1ed803508be2fe46a28d470dca5fb446a89272a0e48a469d874309050f6e03f845f07b512662ed8be083eb532424c892f0c061824459862709be07d21edc0350bfa181c86e862511a623548b689270a7e034c29e86190a9e17f431288d9100e03441ed454f8c3a1f2c6c495072956355416183c32e2514fe5e494c916e114f667194c9191514962ed8bde8a1f1f2c8494217893e03020a6c75d029a085a27bcc092992318a27ac72f09e31b943748c0a898b1b943748c8c892f0304177c79f24ba144402e84a7095207e4177445f806a01fc20f8296818345b48b886172a5a5ec406095de8847181c31288d322e2185ca9697f72f6203062fa80c087fb1ba40688b0887b7044c0739736879f0144356434b884a0d2a1d5c5f510290e1621386d081eb0f4407a416d82da0e1213bc69304ed0d0e228834286bb110c1ae41678b42059a1c0c03500bd0dfe2248ab886f7185ca81429d88663882062c0c505390de62b4856b16750db63a184c515f90d5e01a8b6a868f)) (q (ReplayFast.packedGroup 6 0x2cac4b2839707620b1459642498b025a0a047c2f5011e2fd462184352cce21f48b8916d04d2521c5ef8c5b0c9a5ec2047c2f500ce092461e8bef086a599c1dd86b710fa45b4431948718a209fc0478bd884ff0a4c22697192b5a277c618814f060e51a2047cc3d086a2cd45f7966710fa45b4a438c510182127c3638c470162023c7ae424980ce10a417a829305921e7c134821304922cc45f58bd50ada1adc13f8359233630841da905f039e1b1cab186c1095e160425090d104ee43aa13fc201185a577c1d4893912761f943f384a284931e7c2148293042609a421a827f0ada0c645e582492cce1adc43e8883110245b43f387e5290e1cb4251801d0f7a12143638bd70162023c7c2431988521e7c149843504920c46132845a84930eec1a183a5049109fe21a8b25164e599c132c87d22e245b4bd894872bbe097e0a786450039095e279893e84a70bbc7694249892a2fa2109c3df092a0f720b8c293089209fa0aed68b1e263c1a081c5030d3613ea05bc103182102661098c1080cf026403387ca8133019c1478b3880cf019c04c80b70e0a057462a8c030dce05c459a91cb083a0954b128ec117b202f423496bf20c2305417c8bef10c20ea46118495186105c6afd8c0282bb019c05b8705013205740b884f7124a45c48b6825517be5ec4bd38215abbe053c3228c5a82e3026430080b70e0a1b948e5825501925ecc0b88215082e5324492892d22da2134a668b2b0d16467c3c39096842b2ca4a328bf882e305c4a64892d0fce1b9410a8b250ada520417c8bca842b5324496884d124a45b420b80c90dca577c17c846926da0aac8308f5f0f12094c8cf8b2682e31b94594856d21161604b718c011ebe023c8ee415dac365d4c60440b78836057462a824917b2111c8cb981301ce085412b8c150e220bec2348bef04be54fc628860b0ece05c4015828b071224741c180b70811097e5f78c15186253d4b594257849247645ec421582ba09245ec82fb05ee30548cb8c550e22085485a854d21261c948de90a884932cd462a82f72d7e30520aec09902ba2cec30091cb04aa03645ef82f7183603c46c2945f1042209c3b08927127a470cb6687691852316c61b8249030e26f20aec0990dca180417b815d239609540648b2528ca2f3a10ad0af06a242d20aec2f701321b9430091cb019205742b69465042a24b43f3948105f62f9210ad81d28ae30320aec60f1656215420a8113a8ae2cb204ccc5718c6044c38284f1167a15b412a8be12d7e3074845858105f2313c36380988227318c089825517c1044e59e96bf05ee3072081c3b1181902ce213826480cf0d840338c57188a3184059810317c211cc213983882072cf42b684350c1e5afc60e8103181613c4068977128ce1a0c43e887f11061c24073917122da212440387e72f62577c155811709ea053c3b082572fce2fda081cb3d2d7e307422482f505262fdcb33887d110645c48b6980110821f9cbd895df29de088c0a7876129021c7c3b383bb00be097c0cc808f189d02ce61c8c4518ae02cc5f09839167a15b41348c1d0e225adc8b280d90192200443e8905022e044cae382ff08b61cb404080e717ee30ac1cb86ab269a08441248079051102ce59e8c570ada30e421a860f0166302c27880d11e3e519c341887d10fe1c3c38580ed01d245c48b68849115e5ec4aef82ab0a3e05743b7831881675afc60e8c39297221f4ae382f517ed019e1b08067188230f459886010dca02cc0818bd506222ffc8ec8214862309a48b288591821040e61e8c2d0622117c4828103127a209cbd8814f0dca37a45378c3a890b1604242445fa2da040e10095de818f08b48b240b3966230f40598bd5089611cc936842717fe040c10a40b396625afc608844901662ffca64890d124a0a2c32840b396625afc60882f517d602cc2b686e5120a5202059cb312d7e3044149844922e26004bd88237029e031a033c3610166314cb40887d22da117c618806717b24764b8a8c1488bf5a0443e916d08be2f64a9f91d918a25ac460a445fad0221f48b691712f62577c0a787610bbe5e9c62840c7818e108ea9e81fd2912009a1b0cc551886318c62f841106c20b0c59d96091812109c2118bdf04d2459460d8ef910fa45b4a26805f01ba051c9a6442398c6019c6214361936e318c59d96091812109c2398bdf0ffa1a22188c163187e316c300841106c20c421f4c59d16f50dfe3b083e8852f173c303843b0ee2117c2f195c083eb07d430e871683eb0a5c223809b03e90a5e0fa84f9008e0dfc2e780472daa0a5c3628b4a852f011c469916d2236325c5a585750b9e0a5a1bfd6d519a907d6023807f03ea17fc72e8e570b9e1414a6d85ff28ae58642118dec83eb07d4023807f004a1264469916d289a14141bf82c31c2a0a446fe437f808e126446f888711a645b42e7850f2236145c7198dbd1dfa57f407d87611a5e0dfc6f64517808e126446a89270a1e31ac14882d11ac9143e718810b1cb9141629b81f5808e01fc0fa85ff2b62397472b8a2d0b9e45c446986270aea58620fac04709f2368c66a8cd703ea0a4465e41f59b46011c24c88d5124e173c0fa44f980fe017a22fd44d02b6117a0faccd70ece07d450844e38bb60d1224cc6051a210f161e296fc869710c4325414b861e052c973976d078a0d2a244c3b7170d) (q (ReplayFast.packedGroup 6 0x364ca2b8c0d00aa323c50a81f4838717f41c440558386015411291911b1a57bcb97817e844b070c112945707f23032112c1c300aa515c6c641c3844a0e040e1803505c75cbc00d4225844a070ca2b805529ee2e1a112c22529ee070a112c1c328ae01546a5828d044a375448691631bb90abe28484e48387515c157803500be0f441718c2922ce17343b385750e22308c2fe81c287a32cb4171d16703e90abe15782e306010abea2b83d100aa10bc2128c2917f60abc615442f802a2e1a212d45700aa00546a5928d1bba376c2ed86e713e10fe60fa80158c3610748d880152e6d0f460fa8c23008e2cb42738c2885770f4415d43e38b2615721d6c57d20b50e862b7982287131d9c23a42bb8eb659e415d9642855f1b9c2454259ab4e196c11fc57d09b629ba102c5cd0ece070a023cded008e30aa0bfc77b040a00aa09cc5d9055d015609c823f00aa10d40bf9771049334ec1c085cd0ece3bf42fe846f1b2105fe11f805508a221f48b68d1726ae52ac00e876113da362a09cc23f00aa00246cc4055847e0154a8981390702173401a84510c3a09240fa817f182a17f477e42498dfa092209cd51304b204e45fc425988a210d4bb8887d22da521c274801c8273114427495db0039015611f80550702173421a87672b82580c2d74055a32201546a385ff04b1015621a840f00aa04e42ff80252bb6307212cc10b1a8d08fe1c4945704b20e8409d972f16c608fc5c243a18712515c12c8451165a07d41cdc46f06010e26a2b825908a21d241c0846f027607d4611856b2f8a15e408e4259a8ae09640048b9284b3515c3a48381084e117412c88df110e450422d83bd1855096630285cd2f3a518450785fd0ac230ac12c8dec84db1e7c136438391a645b468b437f8aea15ac62a40558c3a116409c888500aa22ccbce413980fe54c409c807f0a12086c782865b24b9096628491a11bca5834b0b866901921b5c5388d5684a31d2c3cc8917123222e4493839a849f00440068192849b0944126824f04b23dea126d0df049a3ea2128d1071f0e094486a436b9ffe3fc40cf8f4686c33e7c7ce84bf1f250d460288490831701ec0c542579912095c6534343834a3d4218cc69b0ab10c5637d87571b4106be3c181ae8623129c39a4133862a04cc9d742fd9cee4dd2174c3c3061e597c36095630d3233c216cc30f2c690b4e0e4860f29c90b1e0e79230858b2af43e142998d6e00da13fc5d5045509968b6885310de0dfc3e04257840631d2124c42505f908be2e886ba845b10d4c069770842b0ec410a404b8856533c025422b8ece514cb6641998e220664b8a414185165f6499c413182620504013421587763402108c6110c59082638882ea83fb41b4a4340f78b0e18544628b1701ee03f40fe967309f908061d29715127e221c49d88571272219c3b4891b07ca0f8cb9e842f06d507cebd387670ba224e43f2855481d315b407441db8e220c720c3d4f1081a0ec40c341999276215c49c886703b5061e55a893e82ff1d9c60b414b82960e848f6414b97d20eb460f40ed87f20a64b1240b790620832047cd852d221a1a033c08f01da02dc03382f71831019e047806701da2ce462f96bf0c6e2f7205bc08f01da2ce4a2b8c2718a6317c2b68c070dd20344209814b17e605fc5ee937901a21ba405b85b082ff5afc17c8c1882975204bc3864281db023c79f8b38811f019c04780998f9251ba047c067011e0c0404c8c43086a033c5ef80ed22e245b4bd89487042903b621a82e9181103a6a3880b78bc2519204cc30101322ffc61e80cf17aa2cc4068856d0d0603b407480e708821ba44cd80b700be521c49b893b127a212445788070fce209c155851f022e52046f497b1007a057c37c40b78c1e1104a338709016e30ec2c09670816f37a424b89048133033c04c8c0317b210d478f887d22e245b4bd894872bbe053c3228c508133033c21a8099179a2c9437497710ada034443e887f110645b445788070fce521c28f81171bd2007423e808104922f5a04cc435016e099404c40b7886a1ba4bb8887d110645c48b687e72f6255c4a4394ef2bbe37a40a780e7003a1c243b087690e0e06646174099b042116cb338bfb074a2f8c12e8bfc811f026404783028133023c03380991836310c2148b3b28fe02dc5ef847305864594a88954702ce036462d8209026e08aa05bc4310852361430780f1104a380ca2f97d110ae0f9420687610ece1da41cb82d31852316c61b822304224ce48fd83912e7205fc0c387af045a0b1a04cc08f00ce10a404c8c3d182a2cd4b5f8bd908e6095c6184099811e019c214809918221c44598856d2d7e2f5430a847322ca551c100802b0ef64a9406e908d269a47f41154099885202dc13f856d01320c44122842907620e940f982c50b0249345e9814b17a107ce1d287110ada10d435a872d120a241c484891122da214c45788a3110e5294b5887c105b23be42f485e10f161d8c3b280ef07ca0b540f9822f107620f444f849d09c21364083847f0a421b6c31d43118e2210d4214845b10fa220c8b687e72d621f04396801d0ec25c5435a82c5093e3b4a162cbd708e630ba04cc429179e11cc607809922ca551c0b380c901b20074c05820901ce4d3213fcb2b164a11cc597825784ae5c5205bc27f2d7e0c441cb82c5016d0c4621a831084ff) (ReplayFast.packedGroup 6 0x28459a416ba9ee00d405c84410926070c0b5449397562e940508b76891f17fc1d797030931005e00b802288fb07cc61e85ef188911e68b38022886311bc011407f80462f3201ac07f006a008a1fcd5a700bd07762ff81dc82e7008ca2b8c2b17f62cb4614817317a10fa68d5802a820717fc08140e3883a0c6c17c90f10046302c5fb85cd01c50f9e2f68bc8871f17b45d04083810603bc1c743db8b9e016a1d0c08d2df61ad4794822e870f181458e8c62870717b46314379965a17b459e43658bda2d4a1a3c79f06f50d161d78431068d0c7e2fe83f88627305460d85ef18390ba62cd83cf0b2d09ae8f280228487073443e4131878e04c211ec41905d1035630d80d4844318642bd421786f2019a059c615016507ee32b806683eb08946ca41f3832a07d20bdc60f0c41035e30b831e81ab3d0c0bd400381ae000c06a41dd8c0a2c720b9c6090041008ea7b8022828709642c241339f1642b2081ca190c49038e101903681a71a741f6402381c6515c081802301a635946408d4b0bfa18245b3856b0c4a235445789272a0e35b4099813f223a03242fe95f108fa088428e413381a6008c09940d3a8ae04fc06981430c1205cc2fe81f301a215ac31288d5115e17340ee801c83e7008c069814308f21734a95801c82e7050c0698023020617342eb83130039050e069813f0046040c0718cbd168e03442b585cd0bae090c00e8cbb198a123c3cf83d12239034e09f945701a617f40a180d10ad6189c46a88af02e6077694995f1140211f40ee851c82e7034c0a181730ad6189c26c88d282e7038c01180d3028603442b5824322c633120a1c0d30bfa008c0718b470c12188c469916d2f4e073400e40d38206515c071802322c6034a09ac38705e5034ea6d8cbd1baa38cc3048344818b1104a9785a928bd008e081945703e604d4011821703f5008e09a860903e617f401180d3003a05cc0a186250ad603141358b6482e7103411e40d3881a17f40b940238bfa04d4219860903e6515c5b1856b01a6189411288d311be45b4443966719ca52ac6a483cd0466008a10bc1350c1207cc0819457042e353c1d8829d029e5f3400e83418b0e0bbcba7423d8bfa10cc304839905fe0a7443e8885029e45c445981e10c4a039c2b09799018907ee6a78a691af904d60f9810301c632142fe849703e6038c0818c850bfa1e7c0fd801d026a175c09f8c83223a123c1e84135a8ae04d463e41fba8ae5f3463e41f38682182411e85fd03e6515c0fd840f0506221445986250ac210cc43e917103c2039c314814f22da0ec4bc893570e120d920fdc1fb0bfa182478f887d110a45c445986290c4a053c2b18a6f17110d0611e81f301c6515c1a085fd070617f45a883b10dd215a422d887f110a22bc45986250bd250f4af8438381a215acc10887f110a22bc45986250bd2147423e95f0868317f41ed8b44847b07cc08180e328ae458c11e860908664a4caf8874324e227e42078ded076260a414e423dab622d2c20784350c0e19f466a41738b9a10cc0b941f3845a00720b5d7cd1715040e12c8103070604ce5b380e3190235ac2ba8a290039040e1c1945702d6040c6ed8e3f0bda0fa2081c133020615d451483e882d718743e98133299607cc09f816b223a007429a85332f3a17343b3837528be124c07392f52a2d07ce09988d31446136a099c10301c60e0c30394570c3a328466185750042331402587d32996548c36b874328e2324c099946102d60072099c8d311aa23648b6884910be1f9ca5594ed0e5e32b463686ab0d6a0f34588823305120f9c65d410381c60e0c303861d17562d1c1a087d32996548c3a1813f047a05ac88e801d0a6614d40b181f3172a2e8c09983e702050d06a2b8b8708262eac5d69823074231ac3738561174624944f8834122e245b4171801c87070e0c26e9457094e35541488d5689bb038c1c184dd09c210cca2b861d0fa6532c0b5801d09ca1164511887c89cb10345228d5489c3515c2538c7c89bb0e0ca2b84a716c5136eba6801c870709641c18433081e18e41c184d99446007211ec42b29961bd411e438381c6515c1c184d904b2007426d85752f9a32a226dc3552fba32aa26cc00916a50e0e0719457070614240d384a2870713641c1857519510e0e12c801d0706518226ccb45094f0964251416b827e57c429a911c826705ac09944a3af9a0072173c40d0a590b8e2e397b082e7182468e414388660b9a09ac40d0c0e10d468e40e3a9ee0b8c00e858702e604d4a2b953b01f2050ca9f81bf0382038c05183d689435f345b342e38b420b8a24ed44d22d20bfa24bc10b191905d6026948e82630c3c0ba848302610d261a49330892b2f6c2e58bd688ff5b5402dc25900bd006e00d805a88eb0964012445f8036017a080c1011e090bb678282ed01210b96172823709b9040630b850902010576b45815d1e26344c787442f897a44ca00dc5a1003501be03780a886ff0c3c20c91e31e690de61bc837f166910960e18c3c81a715ac06941db8dce105c0ed43e984b200721e8c0e5049302fc92e422587a208941e88b7507d234ec1c085cd04925f946cc424987a22dd412483e987a20fa4112cd8d29ee08921f4c05507a2323c78f840f10fa46248b68d9104b2345c6c94185830a0fa21fcca252f390f468c88225a8ae303402a8c8f2daa))))) (q (q (q (ReplayFast.packedGroup 6 0x189446a8927006a079402b4035803609ac0fd8607042e189446a892711a645b401a805f28ae0004023838700fe11f408180e2808f011c6148109184501fe00d803500be09ac10b81fb0c0e00041c382f708f9015e0238c291d86308a02ad1d902e50056bb8801508b1006e135801b0006015422894570c3a1f4c02b86631851015e00d80550f3e1424be6803e80ab006c135803500be10d4a2b97cd071217f4611401b84d6015402b8c4300fe09ac61b808300362f7a03fc26b0856000403f8bdf2396551c32c407f84d60d640008003002e3024a2b8c290f3e0be45fa820300fe15842b88c4d0a12123408080030ae209aca2b8c29076a110400082c900be4decbd3876707120dd449c945f04ee20fc04a407f9452016a00dc24b0035015e03f805700a9020e0b1805a80af096402b407f80aa09aca2b800100fe020c8ec8bd08107142400185750f3e28a401f407f80020154041807f26b6472caa380db030204dc0f3407f80b6000c2ba826b28ae000400b804b085601fc04d8097040640d47a18a4924b611a4172824706e63c8a04dc2f90001025e5148bca80ff28a403f4083800601542ba861d0e5101561359457000200d410b805f00aa47645148bd080ab00d402f826b042e10ac3cf80010106112402a8c5518861d9c2fe820505ee1c2407682cf026a00aa041c03500af09ac00d405580024764001803500be09ac10b8055145251845ec807f11aa17f41c484131092038202ac001006a017c1358a2905ee2f52011d1d90001005e17b8332802b10345fd4003800609aca2b8379012d000e001826b0225000e041805f0002000c8ec94f7164a2cec51497a7042e15bc49b846f1666212417c8b29055e583459386d70192190a001c08300be000c21880148007020c02f800301965f345a38bab174a15a45144003966210d40014015af9a2cc2000c01703e6000402a8015010600746858057060200040f9801501060074011805505a2366c2478da480af005c00081f3002a0e6a00bc6070046000402a80171836015c223801501360c4a02bc0230002005c595857500aa304421a840d03ca0d5422c85fd183a221460a879f01aa22cc284803f0afa35846094023804607cc00080150002008c0f980f300ae096400e85cf0c4e158406a8575093217fc02a97cd1c7d03ce01181f311a645b412c96cd003903361db827e80af008c0f98001002a008c0f9800104b2015402f8d0b0602000412c805f00aa0b441c7861d1291008e00080230496017c223843f002e005404d81fb0711008e02b805b004600042f680548047015c02d80570002008c02a97cd002e311406a8c430afa446c61d80cd1279015e000801700aa00d400e843f2f9a1092011c0230a6e0002011c001004617fc00b810b1661008e000861b01e6111cb9b809b03d65bdc07c8b3d02d2009c02b802281e7181c000805501e611e459882e7167503ce24980cb092d03364598d60819704ec01140c58bfe181c27140a1a2ce07ca04bc0b90107096401a400383e6070c59a40018002000c04b80a1018a338c2ff8513193a10fc30389fb08f20964a2b8bdf19b632a424c85cf082a0d1446a88d911ae3cbcae089f11986249c40388190e2a1c4c3b686d7083a1eac157874d0dfe33343678571011a23d408b86f30192033406581d70106049c3788153035903163cf809700023274050850908f211bc01f945717be322c654828d0b9e10fcb6683b7071224dc11585e706d902860008035012e327421f8cdb0386335204bc0a100b6025a050c097000615d400080c5027208945e780a1044a15d42e7862711be221c07d8c9311ae1f946858c910ece0edc1ad822f18ce03cc64a41398b4215d488d848b127a1b5c45986270b9e0abc24a40c588f2025a050c1dd193d025e30380030002025c88c80a12b61025e0f98225179e325c2fe809729ee324a050c1f30c3a02842458bd90dae53dc2274097886a0e32001c0010006515c5a2400380022d445a180a11696000c00083650002181c5a88b43294a24f44598937109202845a5843f08f22c942e784990c4e179c2b0856f0a1211bc5a48b412c2e0edc209828d0da61b5c154822a8003515c0b58001012e04e4531815f070237046a280c51b9205ec2b8823f1b65057e23c96d5183504e609c805b02d504e6522800081e70f241d6409782d6025c23a809702d603163cf83f8812f000479c8827127a10f4a43403fa4ba017a000c16b0002000c23c96d5165500060b58609087a00045c894a50e2224f4b80882711660784073803f01720e047828023171204e4596403f82b211e4596400182d60004001c259017100060b58513030a0c7c1f385ff1b46105421e86090392529438881db21ba025c49b8939127a45b4b80831d0ade16a42d385a3124e3a7c0b0815f018a1b8436c872510e61eac079850710b61d1c3f987f90de2223c36f800309021a5416582270fc600041918321007d0c7e5e487112e02056423c8b3c830b061421896d5167506160b1843d0c120724a528711126e24ec49f970110ae221c0a7815908622cbc2378b29051a1b4cb0082d5060e2cc4111844306d105ae0b584a7030a00d418f8a291b6d0c7e01a831f00bd129e01a80f10a765afca2f87671ca905ae01a80b902d60614514416b82d6124a24bcbc901422ef2249c1f31676) (ReplayFast.packedGroup 6 0x53dc09d41c38556163a0d1c29103b60e7429b81f302ae105418484390e964d6c09383312922239c42e40e388d2038a0b3c26708420a5a071d0611ebe068c80140df824a1b9409a40398386037c65480671bf200e42918dda807311440338df901be32a40718c29007237c412a85dd066e378a01cc1c301be32a40338df902ce00e46e84255aa7e0982033c0e31852070c06f8ca904aa376c1de841100ce1bb46f840678386511c3d281c301be32a412a87cc8003000403342cb800229d2150c00105410aae00090fe84c7000413142a980022aea152c0012e210a8e0008bdc852f0004603429180022e72147c00116fd09fe0008d4284d7000464d42678002306212dc0011b8d095e0008bc4849700045d4423f80022ee2115c0011b9d089e0008e08844b000472342218002397a10bc00113e508560008cca841b0004669420b800232d2102c001194d07ee0008cde83e700045a741e78002389a0f2c0011c7507760008d5283b700045c741d78002309a0e1c0011be906e60008c58830b000462f41818002312a0bdc00116dd05de0008d5e82eb0004644417380022fca0b5c0011a6105a60008d0082c3000467a415f800231d20a9c0011a1d04fe0008b5c827b0004691413b80022ce209cc001178d04d60008db8825f00046df412580023712089c0011cb104360008e1c8217000467041098002393a081c0011c8104060008bb081ff00046f040fb800236c206fc0e31852037cb6a8df081bf037c5c891cb019203ec2b080ff1a060be46cb80f10d0503fe0008df50c22161caf68801239603245c880e32a8230a207dc001252e37d2079c5451da5038e07194f71bb5038e0718ca908a2037a071c0011bea493411080e1800a017a06fcddb01be0ef40418c2881bf00043078ddb086637d422d887d22e245b40ef94b32f4e053c3b085df1be1035636491ba8197150c2da40c58c1e0dda04bc3e9012d030e8c880828177185493680c304cd029607f80f90436086427e84272df10136000905d1ea640440e2819f00cd00ce7a9902f005e091482282890d26032c82b804d1fb200cc0629234809b00048178f531d5e013482d80a50a86152c29792750322071c033404d8002039c349802f1d5a12f4924923525724abc44c889b021a10dc8f788b71f72013405d92a120c21994912820d053e0a3415183090efe210c28987210aed00ce019810720b623a47dc40cb896e19ac01784870d2639ba052d02f20c223a47dc8f53014a0316260905c814b4ec41054083800a017c041916315c102864d88c7e8137026c052910122121e2c8a9409b8e86233488091470f22442a04bd09b012e4292041c00500be458c041809b014206e40dd92930b0e1174a8d95f12aa60fdc33d92710922049422985c48143026c002805f027e4a4ca8d95f102ea2c540df81d101b606ca04dd163000a017c09f858709364a62041c00500be026c041813f0b0e546caa9813d025e07040bb80de8107026c053808320d2458c3e7409b827e071a04bc7870055025600082568107000410a8dd9076a346a03fc001171e2dfc5e38d2b17390196000828e800b515c002405b800213ba002d4f7000a458c29c4005a9ee00040028f3f171d0016a7b800480431ac43e580212a21011e3b3844129bd0016be680470f4a1f54002405781a21ba41554055886a11b2023d16300025f3471e4035873e3b3a011c0011e7d00868e2842b00c9006e2b09732802b509cbb2400980020b5a002c001051e2ea2001c63f122e24648b6885f29821f0a000c02300120004001945703e6001430380150bfe000c0f98da300b50056654802122ce31f2004c0010006515c0f98005001237e4655857505b609646f94009800607cc02d800328ae00042e78015008e32a42ba97ed06b6026c63440058002000ca2b81f308fe2d12000c01b000607cc1ed800303e6001400082c3052e016a000c00303e60964000800303e6002403f800500be459cb6a8ce300060edc00081f3001201fc6458359006a0b2402a8571199a0abcb0686d701920be463b808b0406190c423884b109e22e441f88b304b6126413b832480ab000402b84de800b001400181f304b2117a002c00303e60964000800303e6002403f80350aea189c46b87e5103223643f38841100e017c8b382db000a015415282f918f101560008003001215d431388d322da23644038841114a1f9c46b88190fca07cc03f805f22ce0b6c00288d51092026c02a80578c4e235c40c8003069a146c1af405588260edc3b394870742231c3cd83eb18de1c7ca69960c800b0b2400282f918c900d600181f307b6002400181f3000200d4125807f08bd00d601a8009000607cc000825900be011c5a88b41076e1d9c02a8b490ade43341174055876e07cc157960d05f21b5c0648b3f0c861adc94e884a808f5b5400140358142000a00dc0c5000500561c58002801318743e9870d0007006c135803500aa011c001800918c5000e1359457086a005444288b310fa45b48b8801b0006000414886c504b2017c17191d917c1015600d8001008e0154001826b003600d400080570aea15c4626838305da009203fc41d0cb9015e001826b0c0e006c0238057083a515c000861d0f96040c60582f921e2477c5fb4057988a310c0108bfe808f459c01ac01b0c0e09aca2b81fb042e)) (q (ReplayFast.packedGroup 6 0x5ba06dd44704ad036612b8611018a10cc517864a81a70314bad80d317560ebc21980d921f602e206cc2570c22034c5d580c5145e6082069c0d3017203141db84412eb643ea069c21104ad032e3e494bd2a921d442c3861129f61e7c2fd82730eea03cc2e140c5a8ae00e2057c5dd0c8a537a02cc411086a14b42f0860b00b21a8204ac60b0ece1754128409188760802039c3bd0dd901be2c380cb252d01b62c080c4805b02bc1658007812202bc00d806f000e53dc0b94007a9ee001c04a802d05ee0ed416c81d6800f0254032879f08ce00b400382f701be01cc0008297238a551c06d806d03ae540436383ed0afa496c4f2406d847a01b2039c02d000a017c0bc807307da5e8204ac02d000e0bdc04a810d0752037a04ac02d000e0bdc0329457012a0ed40ee81ff075208aa04ad02f012a080cb85822a812b5c2c0bb406f8122006c016800705ee065403780d3054a0364a2b902f03ba05dc1e9809481bf515c154902e81b3065406982a528ae40bc101822b2ad202568ec809481a7054cab480de80df006c04880d906b206543cf802d000e0bdc071806f02d20edc8e295472daa05ac069905f04c60bb41e840d3839e1b1c95d84af093e411413b905880df01bc79180d3250d01bea88806f12e6091c1fd839081c7037c1df8537238a02541f940df8a6e057a06cc02d05ee0b62036c48327060c3c118837f23c601b47b440af8036024409f80af01b2037c1df813a81bf02bc0168007027e037c20f879f01c60ed40ed40d98036024405782f702f604fc12b802d000e04e406c8467024a1ac443083bf03b6038c09d412fa3b207ca092c13f01bf0ea414840d9805a1114a708008815f03640578467001102be17b817b027e03640ed825701be02bc016800705ee05ec09f80d903b6080c862844508d605ec09f820304ae1ebca8082fd0cda1b1c36097830d32431c02f40d9827e02bc12b802d000e1064092813b025e4e0c1a9874302621adcac387af0556036497690ac826300b4bd5412f824a051409d412585ee001c01680af083204c4092812e826310143cf87a31e025e4c1a7412f805a001c20c83530e864e0c148813f04ae1adc9ec91d90c1e07ca092c419015e0bdc0168007088a0494b1d834f06ba0c1c14882ab087647640f9815724aa577a092c34905361d6cbc99060815f0bdc0bd8257000e1b5c12a86e7015e04e2071c1312705036614882ab27b2442c307877b2cc607ca057c41f0f7204fc12b967903b6540415786c6805b11a4a2b8008800f0bdc2228007005a11a423195a100ca095c06c94dd0cf253ac203800d05be0b843db80ae81b31ed409c945702f604fc43081da805b00b403282f728ae119c878402d85ee515ca2194dd01b200b206fc861027103660bd82570dce04e405ec41f0f7500b6a2b81db027e0bdca219399286e50d4a6e8007049a5e3c16e802d22224034194915a805b119c071802d037a04ea057c44507fe0b4c18b82f306ba4b1a048c28f00ca024413f812508d21184147801b02c214dc8b3826b026a15b4057879f238a5444aa3971b05660af406c833b069211040fa91e5076a099c14c812f20b6050c1208a6e815f024413f916708d2006c12d80df23ca0584133945703ea0ecc83082c122c9024623384690036058414f94f704ce0efca2b81f521e246da00dc2f90032006c165828e80370be400c82fb051e0194233853704d6006c1478a87017a02bc09780910e120cf4b804091ace20244b1140bd824a03ec2b986b50d060bac84480e70e120c6401d401b84d6006c057d4f72daa099a00dd1c52a8e47d43cf803e8033006c00c824905f60be40578b831e1236f4382856d0dd210748e59625211602fc2c08db51d82425c2e8803e815f0be40bf401b80320bec17c80991a8d006612482f905f600648e5935b009214dc63d8b612fd248747848d3d0cb647d4168830d120a45b4bd3803e8033006412482f9025a1e94a23802500362de417195cb1b59006e3d29447004a1b9c00d830d1bd2572c5bd401b8ece2414484916d0fca521c117842d24a5006617c82490036105c37387a505f6006438491c128da02bc7848c9723964d6ca7b945729de032409380011b2224dc3a583b7297502be8cb854d252e009448e886c80330be4230846908ce0bec16b8537015e006403bd6230caa01dc13c40af8c26576405791cb26b65894a7b94572f6602fc05e92670ab617ec2af84090b025f7c90795d307210b5e309846705f6161cbf48f090cb65ddc2fd401b8dce0b5c00d853716850b6e2ea863e85af0c2ca2b8b7480372494496916d0fce5e9c05c97e9252e006c5bc421f8c9e4df410f42d38c7a5df2124c2f905f605fc6e48b811a8a0b6c23382d72fd2196c7848dbb05a61c140688fc50492589216bcdc91702351401282d705c724341f581fc85b73724ae582d32f5105fe20f87c92f7e511c0bf42d79e1236ea169c2d11a8a1bbc6dd42d18dce1b9469f4261898a32143738cd6825704ac66a42559e5653a411f817b0dd2095a0e1c15902b632da037c18900dd068e0d1813903b654448e281270192070c147825705f204fc12a82f702f509562098291073e0c2435b820329860cb436b885f1b4224643a182ab0f2d070e0ed81c302f60a34209853703e60b4c14841c383b60a4429b81f323ca070c09d41a38346) (q (ReplayFast.packedGroup 6 0x40449394c902e624ec3f3800702fe24fc44396010a262ed48b180012daa5a840058ba3019602e20bfc6e90ada1caa003c173127e221cb00893b100e144c388800702fe38aca7b8bb5000215b4a4580191a4d05fe32d97b1029e458c00096d52d42002c0b4842b00be18442c387750bf61b0c17440078212001c0f34173af62053cab880e7088253bcaef94870e121d840b48109044a0bbc99341698bbe017a0a8cd8f19f60bd46a640d9adaa35c2060c0d9000102de1d38dca80ef10cc2288023018600041de845b10fa45c4bd8814f2b860074307916d0c8a52ca037cccf0782331a02bd1970c2201ba005c00b1bf6089c02b80991c19015e7058057001637ec29b8caf172e5afc17b8d9c80af002c6fd82270a6e32bc20e91cb172e356420b8e0b2d7e3674222861300ae55c40738f091c0a5894076946d017e1c247924057801637ec113865b1ab2105c8e580c90a6e32bc20e935b1042209c4248927127a23aca7394ef05163814384883300ee5762005c0570016383432d841108a202dc65780c3185e5924ad38e06816f015c2f2822680af002c7068b971c0a382cb048d59044e0f04219918f04d232ba005c00b1ab210d402b845b10fa45b4a438e072e9a0c54a9e8491039a1d6403f8cae80af002c6ac84511d0e54641dd82bb1a11002e22884352c0221f48b694871c0e002c743914b2a31002e11384351c16580443e916d290e381c5cb829f00ae32bc00597d129de3b6407387091c0a57d4068856d0a2257947df4057853e089c22880cf0601002e113857f1c0a15843078a99086a11447058b97018630bc0608d592ee2103c37480d110fa21fc441917522e245b4424885f115e201c3f397b12bbe015c381851f2916045c39781510cbe0fbc01e8197033a1e040058723016d030621a8e0b1c0a0f0470691c5044e11440618c2f0cb6184cb6a95cf1c0e21f406085410952083a0b0c77b00561d9ca3b4143ad9a050a0a9c1d103a65b8c035926e8253183c09441458c16050e02d80b8821b14dc10240d78286035c086818502a655a40fd41438286001411041438286016c0fd80d7021a10ec0a283e5005a07941218458828b07ec0a2802d03c905160e480d7021a10eca2b80390612103491682fe8287050c06280f119d607ea0a1c05b03f6035cb75810c81af031403287d301ae0614062815303f600b4078945f0ec21d9cbe5805e81af050c062815303f6515c01c8145076e5b5402f85870f3e00b4078945f1fb21d8420580d682a7031429b8022828b031401180c508d201920a1c7cb00ca0312092c2c9005904660a18153028a05847ca41058c8225fa06ac0d5076e0ed40b940d582d20efc0eb406383f20662028c1990961013e346931a8067016c13c817f034e06ac2ac8581260e18642af844b088e1134675800125d2018ca3787cd01aa01449179553033204143d78fb5009e01240928f2300663ee48618ce6820b04640c883dd048a3a940de81a5020906f68028ffb1f9e24547fa4051a8de1f340009553033205743ad805107b206420d5c17f03c60d8a0d3c1a700b618642af85110b71069e0bf81e304361634ba7419b9c8a1ba46ba419992a601448bd417f82fe5b7402d81838b02196a0bfc05b252e016c936854324b9051e06280951ca254146b940338066416208cd04b06863fd207fc18101fe0ebc0f3407f8c32052409b821b09d63b8a02dc05b034e144403f8119028e0524a9381ee828f544402d411980b610ac0a3407f80ca01fa02dc53700b601fe0b7945703b633ac09d8119049605fc09c83af0c024764a9f807e82ff10ac0bf8183043208d20bfc5370496515c0ed840d19d604ecad6828f2a7e0a4401a887d0695046677d91d92a7e039c1478291023205fc0bd4119818a0d9c08c417f85f604fc0cc80c482ef103c28a416f84b208fa0b5c6d70e3e59f46d0416182a612ec7d041538286051426884b91f2d051626a84d3085d050e1b08f9d09ae13048984135829649fc6104131856e43ba092c3f52cf5044e01b8cbe81ef459c00040d986d603640cb81a5202d03667ad819b1e9102be33d87ba812b515c08980f71c6202540a780d90002604c66a81591caa02bc1088e5c815f0364000809501ee38c4089814f302633540ac8e5500721d2c1db860f088204940578e42824b036400080f71c62044c0a7981319aa056472a844100d9025601c80f71c6203640008113024a1f2472e83b7012a395429b935b19aa049c220860f018a5ec40d58827011a24f42428e42824b049466a81132f62209c49e97a7288e3952092c0f70a6e38c207bc0f71caa0364aed800081ef03640008113086a049466a945701ee54fc01c8dbb1c261034325803510f9049630785870226184406c8001018a0ef474695ed1b7621f4b338f1f1a5a0bd46bd40d981a653dc71840d388a2030a062c25701a62d4406c8bc90a462eac09280c5086a1e7c22b887d22da521c05c95a72a8e029420040c584ae034c5a880d91792148c5d5840d018904960698b5104ae0e941de8b9f28c62cea071c43508a9036606c825701a657a45a840d981b2037e3d287cc81b30ac4069c0d3167653dc0698b3b018a0c6c04140d381b202e40ac80c501a62f2406dc3b7012903660698bc901b22eac06d91cb0b0e095c308862f04ae184406295ed124a470c3008bbb0a56) (ReplayFast.packedGroup 6 0x8e0cd86e50dce35ba005c00b00b200cc02a96090046331c284865b150600fa011c03300aa582401180670bca390a005c00b004635ca02cc05500ce00cc3fe800b00b228acb40868910fa3b646b7405988a2019c06184352ee221f48b8916d1db25ec4aef8001029e1d84516816880ab008c062400b801600ce01980231ca1002e8b3806708a24794213841100aa0164000800b0162515c53b8cfb1bbe0ee4045806f1946183c701868880df11cc1ea8f5280170914a2b91e50002109c208805500de002c4e88ca303a601de03f816080df015402c829f00ce09f40a887fd1945015622880c300de01dc0118ccd081a0154033407780463132037c4510946196c03386150b0e17ec213953d075603642004059806610d40338bb50822051c8f28b330c9621f42138055169211cc134800b006a2de202ac4350c9621f48b683af08a2183c4af95df04be0a72019c02308a200cc02a8e4302c6333202ac0330046114466680c3189a019c1b895ce8067019c8e295470362002c0b0876900561794aa391c500660374052934c8067551c8e286150f3e0b3c072934d017e44fa011c03300b20154011843508a2030c00095fd0772022c43e888322e245b4420806f198e183cb5f81292fa2077caef94ef1b5a002c073814f0ec21c248d982230d4501be011805908a2030c00095fd11061f9c403808b048a02c402a843500ee15b4037811708560324363911d0d6e52041e785191f1d016602a8baf000e2d2202ac02300ce1144122830304d20c12011c43500ce008c5ab80551a3e01dc1e08c6f1a4e10ac067847319de080400540558046019c02a8c6f059a114418140558046019c2288ed910fa3c7cb408ce714b2349a011c02300673c240334023886a11440198055018600040688e4508225a0443e916d0046002c4e8806f23b25c546d6402380b2008c663405980ce11cc8ec953f084e01646d640d188a2019c0618001086a01dc1e0856d00de038c005844b0a1a11cc9368de5084e039c1d78d7501a2602a071d16110fa45b48ec97151b69015621a8bb507822eba019c05500ce002c3b4865b01c6033c0b0802b254a00cc2db85bd2699038e22880c300021da41d28023086a2d24663856d2b9e21f443f888122da22bc3f297150f861f0407d8c9480ab019c011865b08a201542248233018610ac44680011692331c1de845b10fe220c42488070fce038c17a8c83081e15b438183fd05164b4a071c44900ce22345a483bd08b622043f2887f115e21f48b684512bb600742b68233086a0f14651840d01ea1d8407187c101f717a42f0816b05ea14840688c8281eb177c0334055886a019c01180d30002573c43e916d08a2576c00e842b08e63254388817f0f81008e30780550016008c07d96bf12ca14b40c38b89077a103c187800101ea2da207dc07716f1008e17a802280ab1144ab480c30001008e3078435089209741198055004621f48b8916d3002077caef84032d4501562288397076201546a640d98c2a161c05d94fd09d60fd48b2962280cf0a8406c97cd00cd036615084510202515c0418181086a192c43e916d22e203fc10a8d852f6255c4a7795df2d4203ec0a780e70e121d8400597e7027a02c404583df1ea5019e02d822480475534c10840f1a99001e03381630046001c28994f70002084406c406782c6008c003851300ce2ed430094f70002036430885872bda24948e18147a8ae2e22033c06702c6001c28981471a7a35d46b987050dca53dc17c800119ce02c4b22414782c6051c17b8db2828f058c01180070a26069ca7b800101b218442c395ed120a24940d58147303a06f617b8db48357106c28981aa828f15b46f28d8f0dca0be4a408cfa80cf001c01181630a26069ca7b800101b218442c395ed0c5a2494b5f8e51028e18048e18067083606ae1e1912f2d490366b6a80b901b20bdc34241a780161da4aef893d104e058401597b10c22161c364814f00a20c442e041638046144c0d3800b0ed2058caef801d127a18442c388272f62053c2ef85c10d921a9439a8050834f008c003819710fa069c0d5982117465afc71441ab832e21f428981ab16d22e245d196672d4e2d5a0d5c60f2d7e03c4a2f87610ece00742ef817900020e5471441a78046001c0cb887d034e369c69e82832cce363cb538cee834f008c003819710fa196c0d381ab1ba6466c6b141ab8cb6599c0a8825d2336339a0d3c023032e21f40d398211745069e0118007032e21f4c108d630046065c32d85130186000443e982105260bd468a8427076a084c13d41978c1e11048b8916d2f621f0cbd3825e8047040401181010213035c065d6bf0059001e3078007104221fc06582a102026084988802d03cd032e00388212f62053c43f89370a26183c2208197019604220cbc1fd0f860616322805e800f110414f8513124e5324003917110fa04240c282a13042079ca7b818105420edc215879f0a2654448e29625024e02fc87d803e830b001c8b8887d0a26249ca648109104e24f430784412f4e1f0c02f817f8ec2094a084c29f02121104a2b8de5304238ac20e91cb26b653dcb128127000202fc1db90fb1c9618440b9c5870b69001e0038173124e53247284173800e144c06b80cbaf62053c8b18001145a017c30882ef28f9001e49394c902e624ec3f3800702fe)))) (q (q (ReplayFast.packedGroup 6 0x94336863d0c821ddc3b390ad05f603620b2c1290ac200243d29496824b1584338866d298d048e35e805b02521584338866d0cde048c0049549298e2ef2091c6bd00b604a42b086710cda048ca6386710cda19bc5de973b17165f344a9805e8247531c5d24101acf21d6ca1d40e9820203a409281231f0904068738f81027243d2074cf7f01d243a2005c00b265204020b1c7af287504060b181650202043c7d141659f3203b489a41639f52450c081913882c303f484241579eb604047ab41419eba055c7ad410b87861064187965f0d8e46ec1378cf081df3f047dd81351f8503ae06e81190f3503462348fd8806b05d410b802d006a035c032828d2eb21b5c37386e908c2119c234816102160834a2b87bb040a1d0c20987112a22049c0688421294a03bc07589371092217c0a082a707e2072c10383310ca60edc1cf881305460594070816d1d410506a52893b10ae1c440ba9457040a104c21f879f051a0b2473c94e5060e082c204821f26fa0504323974d0eed0346a8887bb0f3e180c1f1403580ca11a42309759005a035c0ba828d28ae081420982ad108e1c442d880350bd603420b0d7591f8a035c37391c502150346068820a81f34ddc01640cbad7e099a013c099004e361c00482a301960572013c001013206e4284815d02c21e7c3058163088e476430d826703da5bdc8d1871101ce03e4013826d02cd058e0dc860b029e0a8c220966b2f4d058604c82cb0011057604c80d682a302c40a840db83d6053c06d40b7816a02dc683839d19f102de93f80b682af04d47aa41518d8e002a0a5c071066905267ab80f51ea9051e30891f2828b065c43e4143a0c63d840ce9018826309d409890ed0b56440a098c5a7026104fe7a9905d033e404200fc50b003d04f627f80fa8277037406240fb81f641fc84a80f520e103ee07d8101026a41aa07dd07d01f641ba071c0e301ba31da041c13b07960f1c041413ba9ee515c1eb4007899a001a09cc4cf000d04d62658006825f159c003412b8bba001a094c573000d049626480068247131c003411f8ba6001a08cc5d1000d043e2618006820713040034101897e001a07fc4bb000d03f625b800681f712d400340f58966001a076c4d7000d03a626a800681c71ae400340dd8d6a001a06cc6d704a902ee0a480ba80c3065419c404f80c2013a068c43f04c9033e0ca835681830ee41d783a319ed02d60a5813517d502be3388350814b0194004408d811a001a04ccf090001024e29591f2811f0984095408ba04a43f40cf8f8481030ef4244407f838e06440004077823e048c037c1bf0181019e3a8961080b715940034055a65202bc248404780e21504049403f8a0204640034023886a00fa005c15d000d0026a2b8023001604e4004860122ce08fa004c023001604e402381db0e9654f4004824b2d2624948b68143086a521c14780fd0039011e004824b03b607cc8b38a4f0c0208fa005c023084e002412581db010604ec1d7840d0f3e002c0f9895f2a9a074c43e887f1102049c431885f1032011c0198290808f0ebc0ab832f035e262a005c0090496020c09d81db081a011c14881f7055605143a1800a808f002412581db010604ec1d7953f017210d40fb8743007f182c3b385d529bd008e004824b03b6020c09d83af081a008c01f80b91d2204ba01fc05b0012092c0ed808302760ebc2068435004600fc22b887d22da45c4025842b0f3e05ec0f995df29de2744ab897b10ec21c2414880e7029e5f9c12c813f01da080ca17902e807f04e4004824b086a05ec0ed808302760ebc0bb816e804705ec004824b03b6020c09d83af051e08ec43e916d01ae5294a78814503e5002600480d680331834023400980121ac40ed94f702760edc0d187cb0032008c019c3152a7a017c01f858705de017430b8511048217242388422804714dc0f9844105320bec09f40198a6e07cc220860f00121f2c35881db29ee04ec1db81c90346110c1ac841d02f6104c092828f0e2253c41468e79127224ec18391cd0fca215c20482d5016a02e40ac85d50ece0a642d986cb255d002e21d82c480070edc2ea87670c16000a003c0070016040406b853701960852005c00b03ce001e78480070016008c714400780462ecc29b8ccd000e472c06480191ae60bec17b82b91a4a36cc6c280f1104a1a0c4038561021e4a4404084690d8e4a1a00cc0070046390c29b8ccd1766472c9ad8049053e0264bd98e510e0a1bbc04780191a4a02b47af808b29ee3132011c023000f002c0f38537042a001c08140238046019c019945700aa01dcc0e8b8880ab249403380550a6e2d248b691712f4e5ec4aef814f030900ce03380331769019e02a91cb019214dc019802300ce01bc03f8007199d01fe29b807f303a515c0038ca280ff15b429b892d0fce520417c800718dd01be011803300aa107429b91cb0192019c7228cc70882183c3098077124a01bc8b8916d0ac20784a7780e70e122a4c2ad4077a8ae53546ef406f925a1f9ca4082f91a3d019e0338cc72d7e36b2033c0e9000e325202cc58726150156a3780330f99008e01180338856074ca3787c90016388c5d180331b4e5afc65d888d089601da019c00b019e001c65d4023804600cc29b80550dca2ebc66396bf05ee36b202ac537176a333cb5f81bc8067002c71186e51c55) (q (ReplayFast.packedGroup 6 0x8630b86ae803f029401a87d2803700cc0108537005a472c9ad80c9024e53dc04c804d003e009408f803d02b2016c0d6801b103602c44038f49022e046c0c5806b006100f6026802d29ee0264010801f004a047c9ad91cb009200cc29b806505f601d41e4803d00a63d2c08d827124ce062c19a97b280eb006c17d8025023e063403a8f4b02b6070c05081291d9101d617d80490079019604c8021004a047c019853701621b1c0718fa0803f013401694f700ca007c05880331cd201d48b3803106f63d6203ac0b1006639a49ad91cb009201d407280bf028d01d605886c70c2218bc298814080d702c43638f5d02a23d5c29880ff1eb1007e17d802d009a53dc9ad91cb0092007c01ecd693012052c055401f805a0be417d804d26b6472c035803d003d01ae32d82fb0c2201248fa91f2803f0be417d804d005a00cca5e84610cb63d64308935b083a00c400f865509520cd2032c02d009a4d6c8e5804900ca0bec308862f23ea05ca032c04d005a4d6c4c2861100661b1c7348f5d02ae1514317405b81e25d44b07404dafd200b2025c1b52f7900f629b91cb04b25952019c033005900d601087ca806700cca7b809880675fa4046402d85960086010946f00c900863e480212e360242010c03500661f2423091c5081600b416492d500ea01ac21f95472a2211a407394570f3e1ebc01e804b0efe03e4010828907225d3497e403d80661f2423091c5081600b416492d500d611a4a2b91e508de0bec06a804c806b00cc3e48461238a102c01682c925aa01d4035846901ae14dc01a803d0e220254b8d82b902be050c9778f6880671f2406b94570f3e14dc05b802d1b420b243a180b3012a016c078810d019a1184a8891c5057a00cc19d405b8a6e1f24a2b80d7005a53dc16480b3012a0274068402181ae00841f182af0c06024c094805a816f02cc3e4846f0dae035c3cf8537016e08342b680bb28e246fc3058033041502ee3e4802c816f1f2408440b38f92024204ec0d5076e0814b5f82f903e902568f280cb0545024e30b802781c2009a048c53701ae002401696bf0069007e00f977280b70234ae2405780b6059200cc6c7005e46ea002c00528ae2e2a002c009000a2d2c00c809317490066a7b8001076e00145a5800923964d6c093844121f602e4308858700ae2ef43a580c52bda245c492830b16d60bec1c28b59094a1d84a394005800a14dc5d240058012185422894571716025400e80190002518c5cc839906120244bea800516f50066a2b8b8b013a112c00c8b98813b02745de888d001102762288095003a515c5c580090c2a027400080191732112c06d409d88a2025400e945717160024a31849d17310256a2b8b8b2a7e2e6400c8ceb000102460048091018900660048d0b0172161c00c83f5031e075200cc0b324da02eca6281d08007000c05c801916e60024308879f0b0e17ecad3851102f9006600c80df0006025405c4093828a608200cc009000602e400c821116e5015e10880088033002400180b900322d04bf4805680330024062809d16ca02dc59497e90256031406e865b00124a5c220860f0b0e18442da837b00321d84079401980124a5c30887c3126e24e449387e500321e545b58743012614a42938718816f4a5c308817907965fc490281c50d4a13b40b0409d8c1e512c49b8927001200647848b6a8033607400c4095a88e0022001c0030033515c5b1400380061282002c14f2ba9000e00180051651000e1db85d5012a00240018b730a4600645a04003812a1054a278002812b00243a1874b2a922dca029c0531f050226363802f269101a606080b6807b14dc17d8034806304a40978094805f05ac05e8089050a19cc338866f0d7a0914143826f00623e4489590d9219200bc9f7882b106a489c348912d007a44842a48547260a0364894403d8c7a190495b92b5024900c633786730ce200c407e816901ea3dd47cd803d27de01a44158835244e027495b81251f660d642d0877c806319bc33986710a92151c0858031000e42d42a4866f0ce63fb482a804f020a410a085cf4502ce3df2082c83723de4fbc85c40d98d1a013c9e38fd2817b02240528613011218ca047c5452e91022604482850ce219b4337808f026502260e78088811f254c08240898f9a02f40bb857f02d6042c35e82850ce619c4337863d0c82254c2cf805f0eee02240ba8f27005616942d4808f064e05b44c2901a811f05bc819934b1e9d022635e865b050a0364339866f0d565ce417d814d0112023c104801a82ef02f4338866f146902f6336866f0f9602f43e941758f9a0bec347410b821605ae35e82850ce20a1c0b5410b850a19cc338866f0d7a0a1c085817502ee0c9c0b641779ee61e447b6417582da0c9c0b7cf27000e40c2085c6bd050a19cc338866d0cde00e4b9d87cd0216035c30980392e72196c4a997f32c86017c54d818d02ba047c0e1901682c3196c02340f581ea0584837416982d23ec207ed0db01fa3df20a4c1491eb641bc07e907c82930524003810320d505b683a8f63000e426a0b5d05d1ea6001c82b4169a25603f489d41679f123ebc7d88f911eea013c01e8efe81eb03d40818007224103d67cd80f51f210496034823881b31af406c812502cb025409780c48247110401b40d982461e9435e81290ce219bc092816512a6) (ReplayFast.packedGroup 6 0x3ec3558089260e04ac0028019212900ce06e8033211100460488010800700f4001401b8036000a019c129000500b6046800280571c0c0014025807e08a2011c03f0bf5001600e811f000602340ec81591eb6019c80b400380d200fc001807b018a037401180b9000600bca7b80010a6e0554002802516a60edc0914005805e000c011853702aa02e4a7b8001000a180401596d51689008e32d800329ee016c014802106f6151400a400380060074017808b000203142c380690032001c009c0dd2129000e01f800300462eb4017808b000203142159457170e02046858b950026010c01b803b01b9008e001802f01160004002860100560452003c0690255000e01f8033005a02e401780d3000211443e6822d0006001c21487bb0e860ef40114007805e001a016c451005a034c02387cd00d5011e2c3802f0002031406e812b00321f348a4402d8b0e00bc0698001077a1144062879f00d200b406e812b008e0064080913d07b20d1c1be8040808f0374095801921f9011601f805680830104be44043888210d45a3403b80760132003c069000d01062a28120807b161c0ca808d0256037401080191f4100c6220806c80571d2c8e1944505b5009601c94f718564d6c8e58537009232acb6a8df30082016c2c380250bf62e4c8fa96bf002e3662014c5870031007e0128052802b02647ae9095020641fa004c00900862614c0493428023022403c400d850e02c2005c095003d001e003803d0e0a014c17d8010800f002c003801f010601f42324007801a001c000800b00a6004412285490a8e025c14f804b00b2196c2c3983b00be047c837904b2132425409c804f028220dc10e91ef005201140439036801b002c07d40078016014c04787cd001a002c0038052801b002c02985410a920044018865b008e028c04f84ad241e0e4c32484651cee0bd42fd87af0f62167c15d858b036a06ec14a81e907220052005c07f08d21f34178806100224ca4006943900de01fc33b87af00a2002c8ec847b079a01da005c1630b12002c3718300801747c4a1c932905e2021403080110f4a1ebc33b8051013639dc14f802b241e1a9c0058fa5228e043c89b409baabe007c34e829f00550186030807d80fa058a042c6770f9a1ebc028808480ff50e4178807e80571a04014806f005606548258d3706b2026a015c07f00020f343bd802b213640dc7ff873106561d3a04dcf5b2136265c81b4083803e1a6c041406788f6488a003c09700ce1bdc37d81f1000e020c09e40078d36026c0038140813702740a04097aabe39dc38287af00ce254c3bb8096811f03ec041c373029101660189559261500460088705007a0c12008c6c70106004409e854905820162042c11900bd0166363814101de012c0038107027500460428011010650e403f865b08d24dc415a82bf26520034a1c806f00fe023c03b83d722960162047c36f25950216008808323b20214a1c937300fd02166758031231a1b1c09e85490ef64d0c90b87cd0f5e167c0db809a8023020c00080850022023c046813a80230214041865b28724ca4008800d00de02642a485452481023e3638140810b000404186c71eba42540d2800728724002041c2f10cb6020c4c280a1011e021423240a185e21b1c07d40838162020c17886c7038253fc03880fa813b03b409c906e800f4254003907080171b5c005819900be026484a85a520fd02660ab80ed021e41f204ac05306e61a5c03c814926be02bc4c7807e812701040d985bb2659022ea7b80c280973f6c7f081351fc5011e02d804b0116029c02085870b3206d432d92050d4a011a045c5870b3206d423b404b8116012a048c69b003d012e020805b0b0e1aa4aa98599009602b2045c04100b61aa49d040598082016200cc041003e00640884077849e064c03b867e8013054c004406d80da002203ed3b7001101ee316800880f309e40044075866a0022035c12d001101a6bf4800880cb51bc0044061a92e002202dd2970011015e947800880a74874004404d8c5e0022020c611001100fe3098008807b1f24004403b8b02002201ac57f001100ce3188008806318ac004402f9e120022012c1830011005e00b8427070a075200bc00923ca0bdc17a8017046e00bc1ea807d004a09a40194025884e074c00b802500fa01e423b4025826e031a00bd1e501ee00248f2802505ee0f640188269002e00d4a23818c802f0bdc00b87cc806b40ac19f81a903423d32018c2f50012005c17b91e501621f34096402f80d202d200bc009004a47941348017005e5bbc08d9510805f0d04004818923ca0bdc1ec811d04d20bd405480710065005e004803123ca009417b83d9023a005c134803305ea00ba019c01d031a1dec098402f801200bcb648ed2805f002409e803f0b0200ba018c0092fd2479401282f707b2047400b80010f3e00bc018803b01d2023c045813b011a3e0c09a8f7e806300bc8f283d9023a00043cf869b01d212ac2a491e5084e074c09f8545263900be213953d00a9009617a80252a2211241498025005e00c4163840b05e500c60178973004a05c4213953d05025c6c03d8595027900be004802523ca0bdc1ef80170002018409f97e9016100b601880570009009617a916705ee479400087cd019d007e363802f0d7d002600f8008801f003c006804109f9))) (q (ReplayFast.packedGroup 3 0x44c3b383eb07c210fc0758c931232005c424802b1901001600380690009001e0ca945700721034006812b005a01cc003805e801b002ca2b8039081a10d4c10807310fa017c4318a6f1e36053c3cf85870046515c01c876123060b0c02e85110eea018c120400b8f9a0192002c02d02560654009800d1eb50006002800f00160004a7b806900a601943e6802900d2007c2c38347008215140499553002900060008031006a0044019400b801e01a4013801d0232002a00cc02f0001002e06e90950122002a007c00501160572003c0211eb5001600d8069005a001c0ca8f5b001e02acc04806500e21f3403a842b00aa) (q (ReplayFast.packedGroup 1 0x247ad400180020014661800b000e011400180dd28ae32841db8113087e009464940078002001465e806900020014661800301ba515c00e8ca1076e) (ReplayFast.packedGroup 0 0x101160062000c01b00d200b40958001032a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35529 : (runProg 6 (evenMask 217) (s35529,get4 s35529 0) p35529).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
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
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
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
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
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
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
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
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3329 := (m.bitC 1 0 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4291 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4445 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4473 := (m.poolC true [26, 35] [16] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4489 := (m.poolC true [26, 42] [16] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4685 := (m.poolC true [42, 61] [16] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5894 := (m.poolC false [15] [12, 60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6233 := (m.poolC false [10, 15] [12] 0 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [12] 0 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 27] [12] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [12] 0 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 54] [12] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 57] [12] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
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
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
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
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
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
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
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
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h14 h16 h60 h63 h64 h72 h78 h80 h88 h103 h106 h108 h120 h124 h127
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u109 (R u106 (R u78 Z2362 78) 106) 109)
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s35529 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3392,(R (R Z7196 u16 16) u80 80),(R u1 Z3 1)⟩,⟨Z883,(R Z4240 u120 120),Z883,Z883⟩,⟨(R u93 Z1492 93),Z4956,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2337 45),Z5658,(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨Z141,Z3616,(R (R Z7456 u16 16) u80 80),Z141⟩,⟨Z1031,Z4445,Z1031,Z1031⟩,⟨(R Z1733 u42 42),Z5211,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨Z2575,(R Z6028 u64 64),Z2575,Z2575⟩⟩,⟨⟨(R u103 Z345 103),Z3823,(R Z7715 u108 108),(R u103 Z345 103)⟩,⟨(R (R u88 (R Z1251 u72 72) 88) u120 120),Z4676,(R (R u88 (R Z1251 u72 72) 88) u120 120),(R (R u88 (R Z1251 u72 72) 88) u120 120)⟩,⟨(R Z1869 u108 108),Z5347,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R Z2782 u120 120),Z6516,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z555,Z4054,Z555,Z555⟩,⟨Z1401,(R (R Z4822 u72 72) u120 120),Z1401,Z1401⟩,⟨(R u103 Z2061 103),(R Z5495 u120 120),(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u60 Z3054 60),Z6831,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3462,Z7344,(R u65 Z29 65)⟩,⟨Z934,Z4318,Z934,Z934⟩,⟨(R u93 Z1531 93),Z4980,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R Z2457 u16 16),(R Z5703 u120 120),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z176,Z3651,(R (R Z7474 u16 16) u80 80),Z176⟩,⟨Z1102,Z4490,Z1102,Z1102⟩,⟨(R u103 Z1797 103),Z5236,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u113 Z2613 113),(R (R Z6233 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3866,(R Z7740 u64 64),(R u65 Z446 65)⟩,⟨Z1316,(R Z4715 u120 120),Z1316,Z1316⟩,⟨Z1948,Z5376,Z1948,Z1948⟩,⟨Z2843,Z6608,Z2843,Z2843⟩⟩,⟨⟨Z575,Z4080,Z575,Z575⟩,⟨Z1418,(R Z4847 u72 72),Z1418,Z1418⟩,⟨Z2189,Z5527,Z2189,Z2189⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6863 u108 108),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3512,(R (R Z7409 u16 16) u80 80),(R u65 Z62 65)⟩,⟨Z986,Z4363,Z986,Z986⟩,⟨(R u63 (R u29 Z1569 29) 63),Z5007,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u113 Z2508 113),Z5756,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3724,(R Z7500 u64 64),(R u65 Z232 65)⟩,⟨(R u88 Z1137 88),Z4536,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z1827,Z5263,Z1827,Z1827⟩,⟨(R (R Z2676 u120 120) u124 124),(R (R Z6332 u16 16) u80 80),(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨Z499,(R Z3974 u72 72),Z7806,Z499⟩,⟨Z1347,(R Z4769 u72 72),Z1347,Z1347⟩,⟨(R u103 Z2004 103),Z5425,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨Z2942,(R (R Z6716 u16 16) u80 80),Z2942,Z2942⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z4115,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨Z1434,(R (R Z4890 u72 72) u120 120),Z1434,Z1434⟩,⟨(R Z2237 u108 108),(R Z5573 u120 120),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R (R Z6939 u16 16) u80 80) u108 108),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3566,(R (R Z7439 u16 16) u80 80),(R u1 Z100 1)⟩,⟨(R Z1015 u24 24),Z4404,(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨(R u88 Z1641 88),Z5049,(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨(R u49 Z2527 49),Z5855,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z292,Z3765,(R Z7622 u64 64),Z292⟩,⟨(R u88 Z1178 88),Z4582,(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨Z1843,Z5305,Z1843,Z1843⟩,⟨Z2745,Z6392,Z2745,Z2745⟩⟩,⟨⟨Z530,(R Z4011 u72 72),Z530,Z530⟩,⟨Z1370,(R Z4799 u72 72),Z1370,Z1370⟩,⟨Z2030,(R Z5450 u120 120),Z2030,Z2030⟩,⟨Z2999,(R (R Z6789 u16 16) u80 80),Z2999,Z2999⟩⟩,⟨⟨(R Z748 u16 16),Z4215,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1468 29),Z4935,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2297 45),Z5612,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3328,(R (R (R Z7075 u16 16) u80 80) u108 108),Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3397,(R (R Z7200 u16 16) u80 80),(R u1 Z16 1)⟩,⟨Z904,Z4258,Z904,Z904⟩,⟨(R u93 (R Z1499 u77 77) 93),(R Z4962 u120 120),(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u45 Z2386 45),Z5667,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z152,Z3620,(R (R Z7462 u16 16) u80 80),Z152⟩,⟨Z1039,Z4451,Z1039,Z1039⟩,⟨(R Z1737 u42 42),Z5217,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u49 Z2586 49),Z6104,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z357,Z3828,Z7720,Z357⟩,⟨(R u29 Z1255 29),(R Z4680 u120 120),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5353,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2787,(R Z6532 u64 64),Z2787,Z2787⟩⟩,⟨⟨Z559,Z4062,Z559,Z559⟩,⟨Z1406,(R Z4828 u72 72),Z1406,Z1406⟩,⟨(R u109 (R u106 Z2115 106) 109),(R Z5504 u120 120),(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨(R u60 Z3061 60),(R Z6838 u64 64),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩⟩,⟨⟨⟨Z35,Z3467,(R Z7352 u64 64),Z35⟩,⟨Z957,Z4328,Z957,Z957⟩,⟨(R u93 Z1535 93),(R Z4987 u120 120),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R (R Z2461 u16 16) u64 64),(R Z5713 u120 120),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩⟩,⟨⟨(R Z188 u72 72),Z3665,(R (R (R Z7478 u16 16) u64 64) u80 80),(R Z188 u72 72)⟩,⟨(R Z1117 u24 24),Z4506,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u103 Z1809 103),(R Z5243 u120 120),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2617 113),(R (R Z6296 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z480 u14 14),Z3875,(R Z7765 u64 64),(R Z480 u14 14)⟩,⟨Z1323,(R Z4736 u72 72),Z1323,Z1323⟩,⟨Z1953,Z5384,Z1953,Z1953⟩,⟨(R (R Z2862 u24 24) u64 64),(R Z6640 u108 108),(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨Z585,Z4087,Z585,Z585⟩,⟨(R u60 Z1422 60),(R Z4854 u72 72),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨Z2199,Z5536,Z2199,Z2199⟩,⟨(R (R Z3180 u61 61) u64 64),Z6869,(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3528,(R (R Z7415 u16 16) u80 80),(R u65 Z66 65)⟩,⟨Z992,Z4378,Z992,Z992⟩,⟨(R u93 Z1590 93),Z5015,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2512 113),(R Z5775 u120 120),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z247,Z3737,(R Z7530 u64 64),Z247⟩,⟨Z1148,Z4546,Z1148,Z1148⟩,⟨Z1831,Z5271,Z1831,Z1831⟩,⟨(R (R Z2680 u120 120) u124 124),(R (R Z6340 u16 16) u80 80),(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩,⟨⟨(R u106 (R u78 Z503 78) 106),(R Z3984 u72 72),(R (R Z7822 u64 64) u108 108),(R u106 (R u78 Z503 78) 106)⟩,⟨Z1352,(R Z4774 u72 72),Z1352,Z1352⟩,⟨(R u103 Z2010 103),Z5431,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u60 Z2957 60),(R (R Z6764 u16 16) u80 80),(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4194,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1444,(R (R Z4899 u72 72) u120 120),Z1444,Z1444⟩,⟨Z2241,(R Z5582 u120 120),Z2241,Z2241⟩,⟨Z3306,(R (R Z6944 u16 16) u80 80),Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3577,(R (R (R Z7443 u16 16) u64 64) u80 80),(R u1 Z104 1)⟩,⟨Z1019,(R Z4408 u120 120),Z1019,Z1019⟩,⟨(R u88 Z1650 88),Z5195,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u49 Z2531 49),(R (R Z5972 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z302,Z3774,Z7691,Z302⟩,⟨(R u88 Z1182 88),Z4599,(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨Z1848,Z5321,Z1848,Z1848⟩,⟨Z2750,Z6416,Z2750,Z2750⟩⟩,⟨⟨Z539,(R Z4016 u72 72),Z539,Z539⟩,⟨Z1382,(R Z4803 u72 72),Z1382,Z1382⟩,⟨Z2044,Z5459,Z2044,Z2044⟩,⟨(R u63 (R u60 Z3006 60) 63),Z6793,(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨(R (R Z772 u77 77) u80 80),Z4220,(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,⟨(R u29 Z1473 29),Z4940,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2303 45),Z5620,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3337,(R (R (R Z7081 u16 16) u64 64) u80 80),Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3422,(R (R Z7296 u16 16) u80 80),(R u65 Z21 65)⟩,⟨Z920,Z4272,Z920,Z920⟩,⟨(R u29 Z1504 29),Z4968,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2409 109),Z5675,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z161,Z3637,(R (R Z7466 u16 16) u80 80),Z161⟩,⟨Z1065,Z4463,Z1065,Z1065⟩,⟨Z1761,Z5223,Z1761,Z1761⟩,⟨(R u49 Z2590 49),Z6192,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R Z375 u16 16),Z3832,(R Z7726 u64 64),(R Z375 u16 16)⟩,⟨(R u93 Z1286 93),(R Z4693 u120 120),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z5359 u120 120),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u63 Z2796 63),Z6548,(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨Z563,Z4070,Z563,Z563⟩,⟨Z1410,(R (R Z4834 u72 72) u120 120),Z1410,Z1410⟩,⟨(R u106 Z2171 106),Z5512,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u60 Z3068 60),(R Z6847 u64 64),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3495,(R (R Z7401 u16 16) u80 80),(R u1 Z39 1)⟩,⟨Z962,Z4346,Z962,Z962⟩,⟨(R u29 Z1555 29),Z4993,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R (R (R Z2484 u80 80) u108 108) u110 110),(R Z5721 u120 120),(R (R (R Z2484 u80 80) u108 108) u110 110),(R (R (R Z2484 u80 80) u108 108) u110 110)⟩⟩,⟨⟨(R Z192 u72 72),Z3675,(R (R Z7483 u16 16) u80 80),(R Z192 u72 72)⟩,⟨(R u88 Z1122 88),Z4518,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1819,Z5249,Z1819,Z1819⟩,⟨(R u60 Z2642 60),(R (R Z6309 u16 16) u80 80),(R u60 Z2642 60),(R u60 Z2642 60)⟩⟩,⟨⟨Z488,Z3879,Z7770,Z488⟩,⟨Z1330,(R Z4740 u72 72),Z1330,Z1330⟩,⟨Z1963,Z5403,Z1963,Z1963⟩,⟨(R u49 Z2895 49),Z6660,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z590 u16 16),Z4100,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u60 Z1426 60),(R Z4863 u72 72),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2212,Z5546,Z2212,Z2212⟩,⟨Z3199,(R Z6882 u64 64),Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3534,(R (R Z7420 u16 16) u80 80),(R u65 Z70 65)⟩,⟨Z999,Z4383,Z999,Z999⟩,⟨Z1606,Z5023,Z1606,Z1606⟩,⟨(R u113 Z2516 113),(R Z5784 u120 120),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z263,Z3756,Z7580,Z263⟩,⟨Z1167,Z4556,Z1167,Z1167⟩,⟨Z1835,Z5279,Z1835,Z1835⟩,⟨(R u113 Z2713 113),(R (R (R Z6348 u16 16) u64 64) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z513,(R Z3995 u72 72),(R Z7839 u64 64),Z513⟩,⟨Z1356,(R (R Z4780 u72 72) u120 120),Z1356,Z1356⟩,⟨(R u103 Z2021 103),Z5437,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u106 Z2978 106),(R (R Z6780 u16 16) u80 80),(R u106 Z2978 106),(R u106 Z2978 106)⟩⟩,⟨⟨(R (R (R u78 (R Z719 u77 77) 78) u80 80) u110 110),Z4200,(R (R (R u78 (R Z719 u77 77) 78) u80 80) u110 110),(R (R (R u78 (R Z719 u77 77) 78) u80 80) u110 110)⟩,⟨Z1453,Z4924,Z1453,Z1453⟩,⟨(R u60 Z2250 60),(R Z5594 u120 120),(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R (R Z3314 u120 120) u127 127),(R (R Z7053 u16 16) u80 80),(R (R Z3314 u120 120) u127 127),(R (R Z3314 u120 120) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3591,(R (R Z7447 u16 16) u80 80),(R u65 Z118 65)⟩,⟨Z1023,Z4426,Z1023,Z1023⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5199,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2551 113),Z5996,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z308,Z3799,(R Z7704 u64 64),Z308⟩,⟨Z1193,Z4604,Z1193,Z1193⟩,⟨Z1856,Z5331,Z1856,Z1856⟩,⟨Z2755,Z6436,Z2755,Z2755⟩⟩,⟨⟨Z544,(R Z4031 u72 72),Z544,Z544⟩,⟨Z1390,(R (R Z4809 u72 72) u120 120),Z1390,Z1390⟩,⟨Z2048,Z5467,Z2048,Z2048⟩,⟨(R u63 Z3018 63),Z6802,(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4232,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1478 29),Z4946,(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨(R u109 Z2319 109),(R Z5639 u120 120),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3357,(R (R Z7173 u16 16) u80 80),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3434,(R (R Z7303 u16 16) u80 80),(R u65 Z25 65)⟩,⟨Z930,Z4296,Z930,Z930⟩,⟨(R u93 Z1527 93),Z4974,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2421 109),(R Z5694 u120 120),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z165,Z3644,(R (R (R Z7470 u16 16) u80 80) u108 108),Z165⟩,⟨(R u93 Z1082 93),Z4473,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1788 u39 39),Z5229,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2603 113),Z6212,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3859,(R Z7731 u64 64),(R u1 Z408 1)⟩,⟨Z1304,Z4702,Z1304,Z1304⟩,⟨Z1943,Z5367,Z1943,Z1943⟩,⟨(R u103 Z2829 103),Z6588,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z568,Z4075,Z568,Z568⟩,⟨Z1414,(R Z4840 u72 72),Z1414,Z1414⟩,⟨(R (R (R u106 Z2184 106) u108 108) u110 110),Z5519,(R (R (R u106 Z2184 106) u108 108) u110 110),(R (R (R u106 Z2184 106) u108 108) u110 110)⟩,⟨(R (R u60 Z3075 60) u64 64),Z6851,(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3503,(R (R Z7405 u16 16) u80 80),(R u1 Z43 1)⟩,⟨Z980,Z4352,Z980,Z980⟩,⟨(R u29 Z1565 29),Z5000,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2497 49),Z5741,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3716,(R (R (R Z7487 u16 16) u64 64) u80 80),(R u1 Z206 1)⟩,⟨(R u88 Z1133 88),Z4532,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1823,Z5256,Z1823,Z1823⟩,⟨(R u60 Z2648 60),(R (R Z6317 u16 16) u80 80),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨(R u106 Z495 106),Z3883,Z7782,(R u106 Z495 106)⟩,⟨Z1342,(R Z4746 u72 72),Z1342,Z1342⟩,⟨(R Z1972 u110 110),Z5410,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u113 Z2928 113),Z6676,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z599,(R Z4106 u120 120),Z599,Z599⟩,⟨Z1430,(R Z4871 u72 72),Z1430,Z1430⟩,⟨Z2230,Z5554,Z2230,Z2230⟩,⟨(R Z3208 u110 110),(R (R Z6935 u16 16) u80 80),(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3542,(R (R Z7435 u16 16) u80 80),(R u1 Z90 1)⟩,⟨Z1009,Z4398,Z1009,Z1009⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5042,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2521 113),(R Z5807 u120 120),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u78 Z281 78),Z3761,(R Z7596 u64 64),(R u78 Z281 78)⟩,⟨(R Z1172 u24 24),Z4571,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1839,Z5298,Z1839,Z1839⟩,⟨Z2736,Z6368,Z2736,Z2736⟩⟩,⟨⟨Z519,(R Z4003 u72 72),(R Z7845 u64 64),Z519⟩,⟨Z1360,(R Z4790 u72 72),Z1360,Z1360⟩,⟨(R u103 Z2026 103),Z5444,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨Z2990,(R (R Z6785 u16 16) u80 80),Z2990,Z2990⟩⟩,⟨⟨Z724,Z4207,Z724,Z724⟩,⟨(R Z1462 u124 124),Z4928,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨Z2260,Z5603,Z2260,Z2260⟩,⟨Z3319,(R (R Z7071 u16 16) u80 80),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3596,(R (R (R Z7452 u16 16) u64 64) u80 80),(R u65 Z128 65)⟩,⟨(R u88 Z1027 88),Z4430,(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5206,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2555 113),Z6012,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u103 Z341 103),Z3816,Z7710,(R u103 Z341 103)⟩,⟨(R u88 Z1232 88),Z4614,(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨(R Z1865 u108 108),Z5341,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2777,Z6500,Z2777,Z2777⟩⟩,⟨⟨Z548,(R (R Z4036 u72 72) u120 120),Z548,Z548⟩,⟨Z1394,(R Z4816 u72 72),Z1394,Z1394⟩,⟨(R Z2053 u39 39),Z5476,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R (R Z3047 u124 124) u127 127),Z6812,(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4236,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1486 93),Z4952,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2325 109),(R Z5648 u120 120),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3380,(R (R Z7192 u16 16) u80 80),Z3380,Z3380⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3393,(R (R Z7197 u16 16) u80 80),(R u1 Z4 1)⟩,⟨Z894,Z4246,Z894,Z894⟩,⟨(R u93 Z1493 93),Z4957,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2382,(R Z5659 u120 120),Z2382,Z2382⟩⟩,⟨⟨Z146,Z3617,(R (R Z7459 u16 16) u80 80),Z146⟩,⟨(R u88 Z1032 88),Z4446,(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨(R Z1734 u42 42),Z5212,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u49 Z2576 49),Z6036,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u103 Z346 103),Z3825,(R Z7716 u108 108),(R u103 Z346 103)⟩,⟨(R (R u88 (R Z1252 u72 72) 88) u120 120),(R Z4677 u120 120),(R (R u88 (R Z1252 u72 72) 88) u120 120),(R (R u88 (R Z1252 u72 72) 88) u120 120)⟩,⟨(R Z1870 u108 108),(R Z5348 u120 120),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R Z2783 u120 120),Z6520,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z556,Z4055,Z556,Z556⟩,⟨Z1402,(R Z4824 u72 72),Z1402,Z1402⟩,⟨Z2067,Z5497,Z2067,Z2067⟩,⟨(R u60 Z3055 60),(R Z6832 u108 108),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3463,(R Z7346 u108 108),(R u65 Z30 65)⟩,⟨Z936,Z4322,Z936,Z936⟩,⟨(R u93 (R u78 Z1532 78) 93),Z4982,(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,⟨(R (R Z2458 u16 16) u64 64),Z5708,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨Z181,Z3654,(R (R Z7475 u16 16) u80 80),Z181⟩,⟨Z1113,Z4491,Z1113,Z1113⟩,⟨(R u103 Z1798 103),Z5237,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2614 113),Z6260,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3868,(R Z7747 u64 64),(R u65 Z447 65)⟩,⟨Z1317,(R Z4716 u120 120),Z1317,Z1317⟩,⟨Z1949,Z5377,Z1949,Z1949⟩,⟨Z2846,Z6620,Z2846,Z2846⟩⟩,⟨⟨Z579,Z4083,Z579,Z579⟩,⟨Z1419,(R Z4849 u72 72),Z1419,Z1419⟩,⟨Z2193,(R Z5528 u120 120),Z2193,Z2193⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6864 u108 108),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3524,(R (R (R Z7410 u16 16) u64 64) u80 80),(R u65 Z63 65)⟩,⟨Z988,Z4370,Z988,Z988⟩,⟨(R u93 Z1580 93),(R Z5008 u120 120),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2509 113),(R Z5757 u120 120),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3729,Z7516,(R u65 Z233 65)⟩,⟨Z1138,(R Z4538 u120 120),Z1138,Z1138⟩,⟨Z1828,(R Z5264 u120 120),Z1828,Z1828⟩,⟨(R Z2677 u120 120),(R (R Z6333 u16 16) u80 80),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨(R u106 Z500 106),(R Z3975 u72 72),(R Z7818 u108 108),(R u106 Z500 106)⟩,⟨Z1348,(R Z4770 u72 72),Z1348,Z1348⟩,⟨(R u103 Z2007 103),Z5426,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨Z2946,(R (R Z6733 u16 16) u80 80),Z2946,Z2946⟩⟩,⟨⟨(R Z615 u108 108),Z4116,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1440,(R Z4892 u72 72),Z1440,Z1440⟩,⟨(R Z2238 u108 108),Z5575,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R Z6940 u16 16) u80 80),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3572,(R (R Z7440 u16 16) u80 80),(R u1 Z101 1)⟩,⟨(R u88 Z1016 88),(R Z4405 u120 120),(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨(R u88 Z1643 88),(R Z5052 u120 120),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u49 Z2528 49),(R Z5858 u120 120),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u78 Z293 78),Z3767,(R Z7629 u64 64),(R u78 Z293 78)⟩,⟨(R u88 Z1179 88),Z4583,(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z1844,(R Z5308 u120 120),Z1844,Z1844⟩,⟨Z2746,Z6396,Z2746,Z2746⟩⟩,⟨⟨Z531,(R Z4012 u72 72),Z531,Z531⟩,⟨Z1375,(R Z4800 u72 72),Z1375,Z1375⟩,⟨Z2041,Z5454,Z2041,Z2041⟩,⟨(R u63 (R u60 Z3000 60) 63),(R (R Z6790 u16 16) u80 80),(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩,⟨⟨Z767,Z4216,Z767,Z767⟩,⟨(R u29 Z1469 29),Z4937,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2298 45),(R Z5613 u120 120),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3329,(R (R Z7076 u16 16) u80 80),Z3329,Z3329⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3399,(R (R (R Z7201 u16 16) u64 64) u80 80),(R u1 Z18 1)⟩,⟨Z906,Z4262,Z906,Z906⟩,⟨Z1500,Z4964,Z1500,Z1500⟩,⟨(R u63 (R u45 Z2394 45) 63),(R Z5668 u120 120),(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩⟩,⟨⟨Z158,Z3632,(R (R Z7463 u16 16) u80 80),Z158⟩,⟨Z1042,Z4452,Z1042,Z1042⟩,⟨(R u106 Z1749 106),(R Z5218 u120 120),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u49 Z2587 49),(R (R Z6112 u16 16) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z360,Z3829,Z7721,Z360⟩,⟨(R u29 Z1261 29),Z4685,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u109 Z1905 109),Z5354,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u63 Z2789 63),Z6536,(R u63 Z2789 63),(R u63 Z2789 63)⟩⟩,⟨⟨Z560,Z4066,Z560,Z560⟩,⟨Z1407,(R Z4829 u72 72),Z1407,Z1407⟩,⟨(R u109 (R u106 Z2116 106) 109),Z5509,(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨(R u60 Z3062 60),Z6839,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3488,(R (R Z7382 u64 64) u108 108),(R u1 Z36 1)⟩,⟨Z958,Z4329,Z958,Z958⟩,⟨(R u93 (R u78 Z1536 78) 93),Z4989,(R u93 (R u78 Z1536 78) 93),(R u93 (R u78 Z1536 78) 93)⟩,⟨Z2469,Z5715,Z2469,Z2469⟩⟩,⟨⟨(R Z189 u72 72),Z3670,(R (R Z7480 u16 16) u80 80),(R Z189 u72 72)⟩,⟨(R Z1118 u24 24),Z4507,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R u103 Z1810 103),Z5245,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨Z2628,(R (R Z6300 u16 16) u80 80),Z2628,Z2628⟩⟩,⟨⟨(R Z483 u42 42),Z3876,(R Z7767 u64 64),(R Z483 u42 42)⟩,⟨Z1327,(R Z4737 u72 72),Z1327,Z1327⟩,⟨Z1954,Z5385,Z1954,Z1954⟩,⟨(R (R Z2864 u24 24) u64 64),(R Z6644 u108 108),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R Z586 u16 16),Z4088,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u60 Z1423 60),(R (R Z4855 u72 72) u120 120),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨Z2209,Z5537,Z2209,Z2209⟩,⟨(R (R Z3181 u61 61) u64 64),Z6872,(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3530,(R (R (R Z7416 u16 16) u80 80) u108 108),(R u65 Z67 65)⟩,⟨Z993,Z4379,Z993,Z993⟩,⟨(R u93 Z1591 93),Z5016,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2513 113),Z5777,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z250,Z3738,(R Z7556 u64 64),Z250⟩,⟨Z1160,Z4547,Z1160,Z1160⟩,⟨Z1832,Z5272,Z1832,Z1832⟩,⟨(R u49 Z2682 49),(R (R Z6341 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u106 (R u78 Z504 78) 106),(R Z3986 u72 72),(R Z7824 u108 108),(R u106 (R u78 Z504 78) 106)⟩,⟨Z1353,(R Z4775 u72 72),Z1353,Z1353⟩,⟨(R u103 Z2012 103),Z5432,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u60 Z2959 60),(R Z6772 u108 108),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4195,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨Z1445,Z4921,Z1445,Z1445⟩,⟨Z2247,Z5587,Z2247,Z2247⟩,⟨(R (R (R Z3311 u120 120) u124 124) u127 127),(R (R (R Z6945 u16 16) u64 64) u80 80),(R (R (R Z3311 u120 120) u124 124) u127 127),(R (R (R Z3311 u120 120) u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3578,(R (R Z7444 u16 16) u80 80),(R u65 Z115 65)⟩,⟨(R u88 Z1020 88),Z4414,(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨(R Z1655 u80 80),Z5196,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2532 49),Z5980,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z303,Z3787,Z7697,Z303⟩,⟨(R u88 Z1183 88),Z4600,(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨Z1850,Z5322,Z1850,Z1850⟩,⟨Z2751,(R Z6424 u108 108),Z2751,Z2751⟩⟩,⟨⟨Z541,(R Z4025 u72 72),Z541,Z541⟩,⟨Z1383,(R Z4804 u72 72),Z1383,Z1383⟩,⟨Z2045,(R Z5460 u120 120),Z2045,Z2045⟩,⟨(R u60 Z3009 60),Z6795,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R (R Z773 u77 77) u80 80),Z4229,(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,⟨(R u29 Z1474 29),Z4941,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2305 45),(R Z5621 u120 120),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3339,(R Z7127 u64 64),Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3424,(R (R Z7298 u16 16) u80 80),(R u65 Z22 65)⟩,⟨Z926,Z4274,Z926,Z926⟩,⟨(R u29 Z1505 29),Z4969,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z5676 u120 120),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨Z162,Z3639,(R (R (R Z7467 u16 16) u64 64) u80 80),Z162⟩,⟨(R u93 Z1070 93),Z4470,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1765,Z5224,Z1765,Z1765⟩,⟨(R u49 Z2591 49),Z6200,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z3847,Z7728,(R (R Z377 u16 16) u24 24)⟩,⟨(R u93 Z1287 93),(R Z4694 u120 120),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1924,Z5361,Z1924,Z1924⟩,⟨(R u63 Z2802 63),(R Z6576 u108 108),(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨Z564,Z4071,Z564,Z564⟩,⟨Z1411,(R Z4836 u72 72),Z1411,Z1411⟩,⟨(R u106 Z2172 106),Z5515,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u60 Z3072 60),Z6848,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3496,(R (R Z7402 u16 16) u80 80),(R u1 Z40 1)⟩,⟨Z967,Z4347,Z967,Z967⟩,⟨(R u29 Z1556 29),Z4996,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R (R Z2485 u80 80) u110 110),Z5723,(R (R Z2485 u80 80) u110 110),(R (R Z2485 u80 80) u110 110)⟩⟩,⟨⟨(R Z193 u72 72),Z3677,(R (R Z7484 u16 16) u80 80),(R Z193 u72 72)⟩,⟨(R u88 Z1124 88),Z4519,(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1820,Z5252,Z1820,Z1820⟩,⟨(R u60 Z2643 60),(R (R Z6312 u16 16) u80 80),(R u60 Z2643 60),(R u60 Z2643 60)⟩⟩,⟨⟨(R u106 Z489 106),Z3880,(R Z7776 u108 108),(R u106 Z489 106)⟩,⟨Z1333,(R Z4741 u72 72),Z1333,Z1333⟩,⟨Z1966,(R Z5404 u120 120),Z1966,Z1966⟩,⟨(R u49 Z2902 49),Z6664,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R Z591 u16 16),Z4103,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1427,(R (R Z4864 u72 72) u120 120),Z1427,Z1427⟩,⟨Z2214,(R Z5547 u120 120),Z2214,Z2214⟩,⟨Z3202,(R Z6883 u64 64),Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3536,(R (R Z7421 u16 16) u80 80),(R u65 Z71 65)⟩,⟨Z1003,Z4384,Z1003,Z1003⟩,⟨(R (R Z1627 u16 16) u24 24),Z5024,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u113 Z2517 113),Z5802,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z270,Z3758,Z7582,Z270⟩,⟨(R Z1169 u24 24),Z4565,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1836,Z5280,Z1836,Z1836⟩,⟨(R u113 Z2714 113),Z6352,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z516,(R Z3996 u72 72),Z7840,Z516⟩,⟨Z1357,(R Z4782 u72 72),Z1357,Z1357⟩,⟨(R u103 Z2022 103),Z5438,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2979,(R (R Z6782 u16 16) u80 80),Z2979,Z2979⟩⟩,⟨⟨(R (R (R u78 (R Z720 u77 77) 78) u80 80) u110 110),Z4202,(R (R (R u78 (R Z720 u77 77) 78) u80 80) u110 110),(R (R (R u78 (R Z720 u77 77) 78) u80 80) u110 110)⟩,⟨Z1456,Z4925,Z1456,Z1456⟩,⟨Z2251,Z5598,Z2251,Z2251⟩,⟨(R (R (R Z3315 u120 120) u124 124) u127 127),(R Z7067 u64 64),(R (R (R Z3315 u120 120) u124 124) u127 127),(R (R (R Z3315 u120 120) u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3593,(R (R Z7449 u16 16) u80 80),(R u65 Z125 65)⟩,⟨Z1024,Z4427,Z1024,Z1024⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5202,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2552 113),Z6000,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z314,Z3800,(R Z7705 u108 108),Z314⟩,⟨Z1200,(R Z4606 u120 120),Z1200,Z1200⟩,⟨Z1857,Z5334,Z1857,Z1857⟩,⟨Z2757,Z6440,Z2757,Z2757⟩⟩,⟨⟨Z545,(R Z4032 u72 72),Z545,Z545⟩,⟨Z1391,(R Z4811 u72 72),Z1391,Z1391⟩,⟨Z2049,(R Z5469 u120 120),Z2049,Z2049⟩,⟨Z3041,Z6803,Z3041,Z3041⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4233,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R u29 Z1483 29) u61 61),Z4947,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u109 Z2320 109),Z5641,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3359,(R (R Z7188 u16 16) u80 80),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3436,(R (R Z7304 u16 16) u80 80),(R u65 Z26 65)⟩,⟨Z931,(R Z4298 u120 120),Z931,Z931⟩,⟨(R u93 Z1528 93),(R Z4975 u120 120),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z5696,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨Z166,Z3645,(R (R (R Z7471 u16 16) u80 80) u108 108),Z166⟩,⟨(R u93 Z1083 93),Z4474,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1789,Z5230,Z1789,Z1789⟩,⟨(R u113 Z2604 113),Z6216,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3860,(R Z7732 u64 64),(R u65 Z434 65)⟩,⟨Z1307,Z4703,Z1307,Z1307⟩,⟨Z1945,Z5368,Z1945,Z1945⟩,⟨(R u103 Z2832 103),Z6592,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z569,Z4077,Z569,Z569⟩,⟨Z1415,(R Z4843 u72 72),Z1415,Z1415⟩,⟨(R (R (R u106 Z2185 106) u108 108) u110 110),Z5521,(R (R (R u106 Z2185 106) u108 108) u110 110),(R (R (R u106 Z2185 106) u108 108) u110 110)⟩,⟨(R (R u60 Z3077 60) u64 64),(R Z6855 u64 64),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3505,(R (R Z7406 u16 16) u80 80),(R u1 Z44 1)⟩,⟨Z983,(R Z4354 u120 120),Z983,Z983⟩,⟨(R u63 (R u29 Z1566 29) 63),Z5002,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u49 Z2505 49),(R Z5743 u120 120),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3718,(R (R (R Z7488 u16 16) u64 64) u80 80),(R u65 Z221 65)⟩,⟨(R u88 Z1134 88),Z4533,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1824,Z5258,Z1824,Z1824⟩,⟨Z2651,(R (R (R Z6321 u16 16) u80 80) u108 108),Z2651,Z2651⟩⟩,⟨⟨(R u78 Z496 78),Z3884,(R Z7795 u64 64),(R u78 Z496 78)⟩,⟨Z1343,(R (R Z4747 u72 72) u120 120),Z1343,Z1343⟩,⟨(R Z1974 u110 110),Z5418,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u113 Z2933 113),Z6696,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z605,(R Z4107 u120 120),Z605,Z605⟩,⟨(R u60 Z1431 60),(R (R Z4872 u72 72) u120 120),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨Z2231,(R Z5555 u120 120),Z2231,Z2231⟩,⟨(R Z3209 u110 110),(R (R Z6936 u16 16) u80 80),(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3560,(R (R Z7436 u16 16) u80 80),(R u1 Z91 1)⟩,⟨(R Z1010 u24 24),Z4399,(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R Z5043 u120 120),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2523 49),Z5809,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u78 Z282 78),Z3762,(R Z7604 u64 64),(R u78 Z282 78)⟩,⟨(R Z1173 u24 24),(R Z4574 u120 120),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1840,(R Z5299 u120 120),Z1840,Z1840⟩,⟨Z2737,(R Z6376 u108 108),Z2737,Z2737⟩⟩,⟨⟨Z522,(R Z4006 u72 72),(R Z7847 u64 64),Z522⟩,⟨Z1362,(R Z4793 u72 72),Z1362,Z1362⟩,⟨(R u103 Z2027 103),Z5445,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u106 Z2991 106),(R (R (R Z6786 u16 16) u80 80) u108 108),(R u106 Z2991 106),(R u106 Z2991 106)⟩⟩,⟨⟨(R Z745 u16 16),Z4210,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R Z1463 u124 124),Z4931,(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R u60 Z2261 60),(R Z5604 u120 120),(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨Z3320,(R (R Z7072 u16 16) u80 80),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3613,(R (R Z7453 u16 16) u80 80),(R u65 Z129 65)⟩,⟨(R u88 Z1028 88),Z4431,(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5208,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2556 113),Z6016,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u103 Z342 103),Z3818,(R Z7711 u64 64),(R u103 Z342 103)⟩,⟨(R u88 Z1238 88),Z4615,(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨(R Z1866 u108 108),Z5342,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2778,Z6504,Z2778,Z2778⟩⟩,⟨⟨Z550,(R Z4042 u72 72),Z550,Z550⟩,⟨Z1395,(R Z4817 u72 72),Z1395,Z1395⟩,⟨(R Z2055 u39 39),(R Z5477 u120 120),(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R (R Z3048 u124 124) u127 127),Z6813,(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4237 u120 120),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1488 93),Z4953,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u110 110),Z5653,(R (R u109 (R Z2328 u77 77) 109) u110 110),(R (R u109 (R Z2328 u77 77) 109) u110 110)⟩,⟨Z3382,(R (R Z7193 u16 16) u80 80),Z3382,Z3382⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3394,(R (R Z7198 u16 16) u80 80),(R u1 Z7 1)⟩,⟨Z895,Z4247,Z895,Z895⟩,⟨(R u93 Z1495 93),Z4960,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2383 45),Z5663,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z147,Z3618,(R (R (R Z7460 u16 16) u64 64) u80 80),Z147⟩,⟨(R u88 Z1033 88),Z4447,(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨Z1735,Z5213,Z1735,Z1735⟩,⟨(R u49 Z2578 49),(R (R Z6044 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R Z347 u72 72),Z3826,(R (R Z7717 u64 64) u108 108),(R Z347 u72 72)⟩,⟨(R (R u88 (R Z1253 u72 72) 88) u120 120),(R Z4678 u120 120),(R (R u88 (R Z1253 u72 72) 88) u120 120),(R (R u88 (R Z1253 u72 72) 88) u120 120)⟩,⟨Z1871,Z5350,Z1871,Z1871⟩,⟨(R Z2784 u120 120),Z6524,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z557,Z4056,Z557,Z557⟩,⟨Z1403,(R Z4826 u72 72),Z1403,Z1403⟩,⟨(R (R Z2082 u72 72) u120 120),(R Z5499 u120 120),(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,⟨(R u60 Z3056 60),Z6833,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3464,Z7347,(R u65 Z31 65)⟩,⟨Z941,Z4326,Z941,Z941⟩,⟨(R u93 Z1533 93),Z4985,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R (R Z2459 u16 16) u64 64),Z5711,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨Z182,Z3656,(R (R Z7476 u16 16) u80 80),Z182⟩,⟨Z1114,Z4495,Z1114,Z1114⟩,⟨Z1800,Z5238,Z1800,Z1800⟩,⟨(R u113 Z2615 113),(R Z6268 u108 108),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R Z455 u77 77),Z3873,(R Z7748 u108 108),(R Z455 u77 77)⟩,⟨Z1321,(R Z4734 u72 72),Z1321,Z1321⟩,⟨Z1950,(R Z5378 u120 120),Z1950,Z1950⟩,⟨Z2852,Z6624,Z2852,Z2852⟩⟩,⟨⟨Z580,Z4084,Z580,Z580⟩,⟨(R u60 Z1420 60),(R Z4850 u72 72),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2197,Z5530,Z2197,Z2197⟩,⟨Z3158,(R Z6867 u108 108),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3525,(R (R Z7412 u16 16) u80 80),(R u65 Z64 65)⟩,⟨Z989,Z4374,Z989,Z989⟩,⟨(R u93 Z1581 93),Z5010,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2510 113),Z5759,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3733,Z7517,(R u65 Z239 65)⟩,⟨Z1140,(R Z4539 u120 120),Z1140,Z1140⟩,⟨Z1829,Z5266,Z1829,Z1829⟩,⟨(R Z2678 u124 124),(R (R Z6336 u16 16) u80 80),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u106 Z501 106),(R Z3982 u72 72),(R Z7820 u108 108),(R u106 Z501 106)⟩,⟨Z1349,(R Z4771 u72 72),Z1349,Z1349⟩,⟨(R u103 Z2008 103),(R Z5427 u120 120),(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u60 Z2947 60),(R Z6747 u64 64),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z4190,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨Z1441,(R (R Z4894 u72 72) u120 120),Z1441,Z1441⟩,⟨(R Z2239 u108 108),(R Z5577 u120 120),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R Z6941 u16 16) u80 80),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3574,(R (R Z7441 u16 16) u80 80),(R u1 Z102 1)⟩,⟨Z1017,(R Z4406 u120 120),Z1017,Z1017⟩,⟨Z1645,Z5193,Z1645,Z1645⟩,⟨(R u49 Z2529 49),(R Z5864 u120 120),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R Z296 u72 72),Z3769,(R Z7632 u64 64),(R Z296 u72 72)⟩,⟨(R u88 Z1180 88),Z4584,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z1845,Z5314,Z1845,Z1845⟩,⟨Z2748,(R Z6400 u64 64),Z2748,Z2748⟩⟩,⟨⟨Z533,(R Z4014 u72 72),Z533,Z533⟩,⟨Z1380,(R Z4801 u72 72),Z1380,Z1380⟩,⟨Z2042,Z5455,Z2042,Z2042⟩,⟨(R u63 (R u60 Z3004 60) 63),(R (R Z6791 u16 16) u80 80),(R u63 (R u60 Z3004 60) 63),(R u63 (R u60 Z3004 60) 63)⟩⟩,⟨⟨Z768,Z4218,Z768,Z768⟩,⟨(R u29 Z1470 29),Z4938,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2299 45),Z5615,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3333,(R (R Z7079 u16 16) u80 80),Z3333,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3413,(R Z7286 u64 64),(R u65 Z19 65)⟩,⟨Z907,Z4266,Z907,Z907⟩,⟨(R u29 Z1501 29),Z4966,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2395 45),Z5670,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z159,Z3633,(R (R Z7464 u16 16) u80 80),Z159⟩,⟨(R u29 Z1044 29),(R Z4454 u120 120),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1751,Z5220,Z1751,Z1751⟩,⟨(R u49 Z2588 49),Z6116,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z366,Z3830,(R Z7722 u64 64),Z366⟩,⟨Z1278,Z4686,Z1278,Z1278⟩,⟨(R u109 Z1906 109),Z5357,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2791,(R Z6541 u108 108),Z2791,Z2791⟩⟩,⟨⟨Z561,Z4067,Z561,Z561⟩,⟨Z1408,(R Z4832 u72 72),Z1408,Z1408⟩,⟨(R u109 Z2122 109),Z5510,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u60 Z3066 60),(R Z6841 u108 108),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3489,(R (R Z7398 u16 16) u80 80),(R u1 Z37 1)⟩,⟨Z959,Z4332,Z959,Z959⟩,⟨Z1553,Z4991,Z1553,Z1553⟩,⟨(R (R Z2482 u108 108) u110 110),Z5719,(R (R Z2482 u108 108) u110 110),(R (R Z2482 u108 108) u110 110)⟩⟩,⟨⟨(R Z190 u72 72),Z3671,(R (R Z7481 u16 16) u80 80),(R Z190 u72 72)⟩,⟨(R Z1119 u24 24),Z4515,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1815,Z5247,Z1815,Z1815⟩,⟨(R u60 Z2637 60),(R (R Z6305 u16 16) u80 80),(R u60 Z2637 60),(R u60 Z2637 60)⟩⟩,⟨⟨(R (R Z484 u14 14) u42 42),Z3877,(R Z7768 u64 64),(R (R Z484 u14 14) u42 42)⟩,⟨Z1328,(R Z4738 u72 72),Z1328,Z1328⟩,⟨Z1957,(R Z5386 u120 120),Z1957,Z1957⟩,⟨(R (R Z2865 u24 24) u64 64),(R Z6648 u108 108),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨(R Z587 u16 16),Z4097,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1424,(R Z4857 u72 72),Z1424,Z1424⟩,⟨Z2210,Z5542,Z2210,Z2210⟩,⟨(R (R Z3182 u61 61) u64 64),(R Z6873 u64 64),(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3531,(R (R Z7417 u16 16) u80 80),(R u65 Z68 65)⟩,⟨Z997,Z4380,Z997,Z997⟩,⟨(R u93 Z1593 93),(R Z5017 u120 120),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2514 113),(R Z5779 u120 120),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z259,Z3739,(R Z7560 u64 64),Z259⟩,⟨Z1161,Z4548,Z1161,Z1161⟩,⟨Z1833,(R Z5273 u120 120),Z1833,Z1833⟩,⟨(R u49 Z2694 49),(R (R Z6344 u16 16) u80 80),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u106 Z505 106),(R Z3990 u72 72),(R (R Z7826 u64 64) u108 108),(R u106 Z505 106)⟩,⟨Z1354,(R Z4778 u72 72),Z1354,Z1354⟩,⟨(R u103 Z2013 103),Z5433,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2964,(R Z6778 u64 64),Z2964,Z2964⟩⟩,⟨⟨(R u78 Z714 78),Z4198,(R u78 Z714 78),(R u78 Z714 78)⟩,⟨Z1447,Z4922,Z1447,Z1447⟩,⟨(R u60 Z2248 60),Z5588,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R (R (R Z3312 u120 120) u124 124) u127 127),(R Z6991 u64 64),(R (R (R Z3312 u120 120) u124 124) u127 127),(R (R (R Z3312 u120 120) u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3585,(R (R Z7445 u16 16) u80 80),(R u65 Z116 65)⟩,⟨(R u88 Z1021 88),Z4415,(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5197,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2549 113),Z5988,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z305,Z3793,(R Z7698 u108 108),Z305⟩,⟨(R u88 Z1184 88),Z4602,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z1851,Z5325,Z1851,Z1851⟩,⟨Z2752,Z6428,Z2752,Z2752⟩⟩,⟨⟨Z542,(R Z4027 u72 72),Z542,Z542⟩,⟨Z1388,(R Z4807 u72 72),Z1388,Z1388⟩,⟨Z2046,Z5462,Z2046,Z2046⟩,⟨(R u63 Z3011 63),(R Z6799 u108 108),(R u63 Z3011 63),(R u63 Z3011 63)⟩⟩,⟨⟨(R (R Z774 u77 77) u80 80),Z4230,(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,⟨(R u29 Z1475 29),Z4942,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R (R u45 Z2312 45) u61 61),Z5623,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3351,(R (R Z7157 u64 64) u108 108),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3427,(R (R Z7299 u16 16) u80 80),(R u65 Z23 65)⟩,⟨Z927,Z4276,Z927,Z927⟩,⟨(R u29 Z1507 29),Z4970,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2412 109),Z5678,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z163,Z3641,(R (R (R Z7468 u16 16) u80 80) u108 108),Z163⟩,⟨(R u93 Z1076 93),Z4471,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1786 u39 39),Z5225,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨Z2600,Z6204,Z2600,Z2600⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z3854,(R Z7729 u64 64),(R (R Z378 u16 16) u24 24)⟩,⟨(R u93 Z1292 93),(R Z4695 u120 120),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1936,Z5363,Z1936,Z1936⟩,⟨(R u63 Z2805 63),Z6580,(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨Z565,Z4072,Z565,Z565⟩,⟨Z1412,(R Z4838 u72 72),Z1412,Z1412⟩,⟨(R u106 Z2182 106),Z5516,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R (R u60 Z3073 60) u64 64),(R Z6849 u108 108),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3498,(R (R Z7403 u16 16) u80 80),(R u1 Z41 1)⟩,⟨Z970,Z4350,Z970,Z970⟩,⟨(R u63 (R u29 Z1557 29) 63),Z4997,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R (R (R Z2487 u80 80) u108 108) u110 110),Z5738,(R (R (R Z2487 u80 80) u108 108) u110 110),(R (R (R Z2487 u80 80) u108 108) u110 110)⟩⟩,⟨⟨Z194,Z3679,(R (R (R Z7485 u16 16) u64 64) u80 80),Z194⟩,⟨(R u88 Z1125 88),Z4530,(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1821,Z5253,Z1821,Z1821⟩,⟨(R u60 Z2645 60),(R (R Z6313 u16 16) u80 80),(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨(R u78 Z491 78),Z3881,(R Z7777 u108 108),(R u78 Z491 78)⟩,⟨Z1335,(R Z4742 u72 72),Z1335,Z1335⟩,⟨Z1969,Z5406,Z1969,Z1969⟩,⟨(R u113 Z2921 113),Z6668,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z593,Z4104,Z593,Z593⟩,⟨(R u60 Z1428 60),(R Z4866 u72 72),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨Z2215,Z5549,Z2215,Z2215⟩,⟨Z3206,(R (R Z6932 u16 16) u80 80),Z3206,Z3206⟩⟩⟩,⟨⟨⟨Z88,Z3538,(R (R (R Z7422 u16 16) u64 64) u80 80),Z88⟩,⟨Z1004,Z4386,Z1004,Z1004⟩,⟨(R (R Z1628 u24 24) u64 64),(R Z5025 u120 120),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u113 Z2518 113),(R Z5803 u120 120),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R Z271 u14 14),Z3759,Z7583,(R Z271 u14 14)⟩,⟨(R Z1170 u24 24),Z4567,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1837,(R Z5281 u120 120),Z1837,Z1837⟩,⟨Z2731,Z6360,Z2731,Z2731⟩⟩,⟨⟨Z517,(R Z3998 u72 72),(R Z7841 u64 64),Z517⟩,⟨Z1358,(R Z4785 u72 72),Z1358,Z1358⟩,⟨(R u103 Z2024 103),(R Z5439 u120 120),(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u106 Z2982 106),(R (R Z6783 u16 16) u80 80),(R u106 Z2982 106),(R u106 Z2982 106)⟩⟩,⟨⟨(R (R (R u78 (R Z721 u77 77) 78) u80 80) u110 110),Z4203,(R (R (R u78 (R Z721 u77 77) 78) u80 80) u110 110),(R (R (R u78 (R Z721 u77 77) 78) u80 80) u110 110)⟩,⟨Z1460,Z4926,Z1460,Z1460⟩,⟨(R u60 Z2252 60),Z5599,(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨(R (R Z3316 u120 120) u124 124),(R (R Z7068 u16 16) u80 80),(R (R Z3316 u120 120) u124 124),(R (R Z3316 u120 120) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3594,(R (R Z7450 u16 16) u80 80),(R u65 Z126 65)⟩,⟨Z1025,Z4428,Z1025,Z1025⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5203,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2553 113),(R Z6004 u108 108),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z323 u39 39),Z3810,Z7706,(R Z323 u39 39)⟩,⟨(R u88 Z1228 88),(R Z4607 u120 120),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z1860,Z5335,Z1860,Z1860⟩,⟨Z2768,Z6444,Z2768,Z2768⟩⟩,⟨⟨Z546,(R (R Z4034 u72 72) u120 120),Z546,Z546⟩,⟨Z1392,(R Z4813 u72 72),Z1392,Z1392⟩,⟨Z2050,Z5471,Z2050,Z2050⟩,⟨Z3045,(R Z6805 u64 64),Z3045,Z3045⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4234,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1484 93),(R Z4948 u120 120),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2322 109),(R Z5643 u120 120),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3375,(R (R Z7189 u16 16) u80 80),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3437,(R (R Z7305 u16 16) u80 80),(R u65 Z27 65)⟩,⟨Z932,Z4306,Z932,Z932⟩,⟨(R u93 (R u78 Z1529 78) 93),Z4977,(R u93 (R u78 Z1529 78) 93),(R u93 (R u78 Z1529 78) 93)⟩,⟨Z2435,(R Z5698 u120 120),Z2435,Z2435⟩⟩,⟨⟨Z167,Z3647,(R (R (R Z7472 u16 16) u80 80) u108 108),Z167⟩,⟨Z1091,Z4475,Z1091,Z1091⟩,⟨(R Z1791 u39 39),(R Z5231 u120 120),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2605 113),Z6220,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3861,(R Z7734 u108 108),(R u65 Z440 65)⟩,⟨Z1309,Z4704,Z1309,Z1309⟩,⟨Z1946,Z5371,Z1946,Z1946⟩,⟨(R (R Z2835 u120 120) u127 127),Z6596,(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩,⟨⟨Z573,Z4078,Z573,Z573⟩,⟨Z1416,(R Z4844 u72 72),Z1416,Z1416⟩,⟨(R (R u106 Z2187 106) u110 110),Z5522,(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨(R (R u60 Z3078 60) u64 64),(R Z6856 u108 108),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3506,(R (R Z7407 u16 16) u80 80),(R u1 Z45 1)⟩,⟨Z984,(R Z4355 u120 120),Z984,Z984⟩,⟨(R u29 Z1567 29),Z5003,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2506 113),Z5745,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3719,Z7490,(R u65 Z226 65)⟩,⟨(R u88 Z1135 88),Z4534,(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z1825,Z5259,Z1825,Z1825⟩,⟨Z2670,(R (R (R Z6324 u16 16) u80 80) u108 108),Z2670,Z2670⟩⟩,⟨⟨(R u78 Z497 78),Z3885,(R Z7797 u108 108),(R u78 Z497 78)⟩,⟨Z1344,(R Z4749 u72 72),Z1344,Z1344⟩,⟨(R Z1975 u110 110),Z5421,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u113 Z2934 113),Z6704,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z612 u80 80),(R Z4108 u120 120),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u60 Z1432 60),(R Z4874 u72 72),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨Z2235,Z5557,Z2235,Z2235⟩,⟨(R u63 Z3228 63),(R (R Z6937 u16 16) u80 80),(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3563,(R (R (R Z7437 u16 16) u80 80) u108 108),(R u1 Z92 1)⟩,⟨(R Z1011 u24 24),Z4400,(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z5045,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2525 49),(R Z5812 u120 120),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u78 Z290 78),Z3763,(R Z7611 u64 64),(R u78 Z290 78)⟩,⟨(R u88 Z1175 88),(R Z4575 u120 120),(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z1841,Z5301,Z1841,Z1841⟩,⟨Z2742,Z6384,Z2742,Z2742⟩⟩,⟨⟨Z524,(R Z4007 u72 72),(R Z7851 u64 64),Z524⟩,⟨Z1368,(R Z4794 u72 72),Z1368,Z1368⟩,⟨(R u103 Z2028 103),Z5448,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u106 Z2992 106),(R (R Z6787 u16 16) u80 80),(R u106 Z2992 106),(R u106 Z2992 106)⟩⟩,⟨⟨(R Z746 u16 16),Z4211,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R Z1464 u124 124),Z4932,(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u60 Z2262 60),Z5606,(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨Z3325,(R (R Z7073 u16 16) u80 80),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3614,(R (R (R Z7454 u16 16) u80 80) u108 108),(R u65 Z130 65)⟩,⟨Z1029,Z4434,Z1029,Z1029⟩,⟨Z1712,Z5209,Z1712,Z1712⟩,⟨(R u113 Z2557 113),Z6020,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z343,Z3820,(R Z7712 u108 108),Z343⟩,⟨(R u88 (R Z1248 u72 72) 88),Z4616,(R u88 (R Z1248 u72 72) 88),(R u88 (R Z1248 u72 72) 88)⟩,⟨Z1867,Z5343,Z1867,Z1867⟩,⟨Z2780,(R Z6508 u108 108),Z2780,Z2780⟩⟩,⟨⟨Z551,(R Z4043 u72 72),Z551,Z551⟩,⟨Z1396,(R Z4820 u72 72),Z1396,Z1396⟩,⟨(R u103 Z2057 103),Z5479,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R Z3049 u124 124),(R Z6817 u64 64),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4238 u120 120),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1489 93),Z4954,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2331 45),Z5654,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3385,(R (R Z7194 u16 16) u80 80),Z3385,Z3385⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3395,(R (R Z7199 u16 16) u80 80),(R u1 Z11 1)⟩,⟨Z900,Z4254,Z900,Z900⟩,⟨(R u93 Z1497 93),Z4961,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u63 (R u45 Z2385 45) 63),Z5666,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩⟩,⟨⟨Z148,Z3619,(R (R (R Z7461 u16 16) u80 80) u108 108),Z148⟩,⟨(R u88 Z1034 88),Z4450,(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨(R Z1736 u42 42),Z5216,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u49 Z2579 49),Z6068,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z354,Z3827,Z7718,Z354⟩,⟨Z1254,(R Z4679 u120 120),Z1254,Z1254⟩,⟨(R Z1894 u39 39),Z5352,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R Z2786 u120 120),Z6528,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z558,Z4058,Z558,Z558⟩,⟨Z1404,(R Z4827 u72 72),Z1404,Z1404⟩,⟨(R u109 (R u106 Z2110 106) 109),Z5501,(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨(R u60 Z3060 60),Z6834,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3465,Z7351,(R u65 Z34 65)⟩,⟨Z943,Z4327,Z943,Z943⟩,⟨(R u93 (R u78 Z1534 78) 93),Z4986,(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,⟨(R (R Z2460 u16 16) u64 64),Z5712,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨Z187,Z3658,(R (R Z7477 u16 16) u80 80),Z187⟩,⟨(R Z1116 u24 24),(R Z4498 u120 120),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R u103 Z1808 103),Z5242,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2616 113),(R (R Z6293 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z459,Z3874,(R (R Z7753 u64 64) u108 108),Z459⟩,⟨Z1322,(R Z4735 u72 72),Z1322,Z1322⟩,⟨Z1951,Z5380,Z1951,Z1951⟩,⟨(R Z2861 u64 64),(R Z6632 u108 108),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z581,Z4086,Z581,Z581⟩,⟨Z1421,(R Z4853 u72 72),Z1421,Z1421⟩,⟨Z2198,Z5532,Z2198,Z2198⟩,⟨(R (R Z3179 u61 61) u64 64),(R (R Z6868 u64 64) u108 108),(R (R Z3179 u61 61) u64 64),(R (R Z3179 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3527,(R (R Z7414 u16 16) u80 80),(R u65 Z65 65)⟩,⟨Z991,Z4375,Z991,Z991⟩,⟨(R u93 Z1582 93),Z5012,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2511 113),Z5774,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R Z244 u77 77),Z3735,Z7520,(R Z244 u77 77)⟩,⟨Z1146,(R Z4540 u120 120),Z1146,Z1146⟩,⟨Z1830,Z5268,Z1830,Z1830⟩,⟨(R (R Z2679 u120 120) u124 124),(R (R Z6337 u16 16) u80 80),(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩,⟨⟨(R u78 Z502 78),(R Z3983 u72 72),(R Z7821 u108 108),(R u78 Z502 78)⟩,⟨Z1351,(R Z4773 u72 72),Z1351,Z1351⟩,⟨(R u103 Z2009 103),Z5429,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨Z2953,(R (R Z6749 u16 16) u80 80),Z2953,Z2953⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z4191,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨Z1442,(R Z4896 u72 72),Z1442,Z1442⟩,⟨(R Z2240 u108 108),Z5579,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u63 (R Z3237 u61 61) 63),(R (R Z6943 u16 16) u80 80),(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3575,(R (R Z7442 u16 16) u80 80),(R u1 Z103 1)⟩,⟨Z1018,(R Z4407 u120 120),Z1018,Z1018⟩,⟨(R u88 Z1647 88),Z5194,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u49 Z2530 49),(R (R Z5894 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z300,Z3773,Z7689,Z300⟩,⟨(R u88 Z1181 88),Z4598,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z1847,Z5317,Z1847,Z1847⟩,⟨Z2749,Z6408,Z2749,Z2749⟩⟩,⟨⟨Z536,(R Z4015 u72 72),Z536,Z536⟩,⟨Z1381,(R Z4802 u72 72),Z1381,Z1381⟩,⟨Z2043,Z5458,Z2043,Z2043⟩,⟨(R u63 (R u60 Z3005 60) 63),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨(R (R Z771 u77 77) u80 80),Z4219,(R (R Z771 u77 77) u80 80),(R (R Z771 u77 77) u80 80)⟩,⟨(R u29 Z1471 29),Z4939,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2301 45),Z5619,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3335,(R (R Z7080 u16 16) u80 80),Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3417,(R (R Z7293 u16 16) u80 80),(R u65 Z20 65)⟩,⟨Z908,Z4270,Z908,Z908⟩,⟨(R u29 Z1502 29),Z4967,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u63 (R u45 Z2398 45) 63),Z5674,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩⟩,⟨⟨Z160,Z3635,(R (R Z7465 u16 16) u80 80),Z160⟩,⟨(R u29 Z1050 29),Z4462,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R u106 Z1753 106),Z5222,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u49 Z2589 49),(R (R Z6173 u16 16) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z3831,Z7724,(R (R Z374 u16 16) u24 24)⟩,⟨(R u93 Z1281 93),Z4687,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5358,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u63 Z2792 63),(R Z6544 u108 108),(R u63 Z2792 63),(R u63 Z2792 63)⟩⟩,⟨⟨Z562,Z4068,Z562,Z562⟩,⟨Z1409,(R Z4833 u72 72),Z1409,Z1409⟩,⟨(R u106 Z2170 106),Z5511,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u60 Z3067 60),Z6842,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3493,(R (R Z7400 u16 16) u80 80),(R u1 Z38 1)⟩,⟨Z960,Z4334,Z960,Z960⟩,⟨(R u29 Z1554 29),Z4992,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R (R (R Z2483 u80 80) u108 108) u110 110),Z5720,(R (R (R Z2483 u80 80) u108 108) u110 110),(R (R (R Z2483 u80 80) u108 108) u110 110)⟩⟩,⟨⟨Z191,Z3672,(R (R (R Z7482 u16 16) u64 64) u80 80),Z191⟩,⟨(R Z1121 u24 24),Z4516,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1818,Z5248,Z1818,Z1818⟩,⟨(R u60 Z2639 60),(R (R Z6308 u16 16) u80 80),(R u60 Z2639 60),(R u60 Z2639 60)⟩⟩,⟨⟨(R u78 Z486 78),Z3878,(R Z7769 u108 108),(R u78 Z486 78)⟩,⟨Z1329,(R Z4739 u72 72),Z1329,Z1329⟩,⟨Z1962,Z5388,Z1962,Z1962⟩,⟨(R (R Z2866 u24 24) u64 64),(R (R Z6652 u64 64) u108 108),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R Z588 u16 16),Z4099,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1425,(R Z4859 u72 72),Z1425,Z1425⟩,⟨Z2211,Z5545,Z2211,Z2211⟩,⟨Z3195,(R Z6880 u64 64),Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3533,(R (R Z7418 u16 16) u80 80),(R u65 Z69 65)⟩,⟨Z998,Z4382,Z998,Z998⟩,⟨(R Z1604 u127 127),Z5019,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u113 Z2515 113),Z5781,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z260,Z3741,(R Z7566 u64 64),Z260⟩,⟨Z1166,Z4555,Z1166,Z1166⟩,⟨Z1834,Z5275,Z1834,Z1834⟩,⟨(R u113 Z2708 113),(R (R (R Z6345 u16 16) u64 64) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z512,(R Z3994 u72 72),(R Z7830 u108 108),Z512⟩,⟨Z1355,(R Z4779 u72 72),Z1355,Z1355⟩,⟨(R u103 Z2016 103),Z5434,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R Z2971 u42 42),(R (R Z6779 u16 16) u80 80),(R Z2971 u42 42),(R Z2971 u42 42)⟩⟩,⟨⟨(R (R u78 (R Z718 u77 77) 78) u80 80),Z4199,(R (R u78 (R Z718 u77 77) 78) u80 80),(R (R u78 (R Z718 u77 77) 78) u80 80)⟩,⟨Z1451,Z4923,Z1451,Z1451⟩,⟨Z2249,Z5593,Z2249,Z2249⟩,⟨(R (R Z3313 u124 124) u127 127),(R (R Z7038 u16 16) u80 80),(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3589,(R (R (R Z7446 u16 16) u80 80) u108 108),(R u65 Z117 65)⟩,⟨(R u88 Z1022 88),Z4422,(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5198,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2550 113),Z5992,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z306,Z3794,Z7703,Z306⟩,⟨Z1186,Z4603,Z1186,Z1186⟩,⟨Z1854,Z5330,Z1854,Z1854⟩,⟨Z2754,Z6432,Z2754,Z2754⟩⟩,⟨⟨Z543,(R Z4030 u72 72),Z543,Z543⟩,⟨Z1389,(R Z4808 u72 72),Z1389,Z1389⟩,⟨Z2047,Z5464,Z2047,Z2047⟩,⟨(R u63 Z3012 63),Z6800,(R u63 Z3012 63),(R u63 Z3012 63)⟩⟩,⟨⟨(R Z776 u77 77),Z4231,(R Z776 u77 77),(R Z776 u77 77)⟩,⟨(R u29 Z1477 29),Z4943,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2318 109),Z5638,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3352,(R Z7169 u64 64),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3432,(R (R (R Z7300 u16 16) u80 80) u108 108),(R u65 Z24 65)⟩,⟨Z929,Z4291,Z929,Z929⟩,⟨(R u29 Z1509 29),Z4973,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z5693,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨Z164,Z3642,(R (R (R Z7469 u16 16) u80 80) u108 108),Z164⟩,⟨(R u93 Z1077 93),Z4472,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1787 u39 39),Z5226,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2602 113),(R Z6208 u108 108),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z3858,Z7730,(R (R Z379 u16 16) u24 24)⟩,⟨(R u93 Z1293 93),(R Z4696 u120 120),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1937,Z5364,Z1937,Z1937⟩,⟨(R Z2810 u39 39),Z6584,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z567,Z4074,Z567,Z567⟩,⟨Z1413,(R Z4839 u72 72),Z1413,Z1413⟩,⟨(R (R (R u106 Z2183 106) u108 108) u110 110),(R Z5517 u120 120),(R (R (R u106 Z2183 106) u108 108) u110 110),(R (R (R u106 Z2183 106) u108 108) u110 110)⟩,⟨(R (R u60 Z3074 60) u64 64),Z6850,(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3500,(R (R (R Z7404 u16 16) u80 80) u108 108),(R u1 Z42 1)⟩,⟨Z979,Z4351,Z979,Z979⟩,⟨(R u29 Z1564 29),(R Z4998 u120 120),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2490 49),(R Z5739 u120 120),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3691,(R (R Z7486 u16 16) u80 80),(R u1 Z195 1)⟩,⟨(R u88 Z1132 88),Z4531,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1822,(R Z5254 u120 120),Z1822,Z1822⟩,⟨(R u60 Z2646 60),(R (R Z6316 u16 16) u80 80),(R u60 Z2646 60),(R u60 Z2646 60)⟩⟩,⟨⟨(R u106 (R u78 Z492 78) 106),Z3882,(R Z7780 u108 108),(R u106 (R u78 Z492 78) 106)⟩,⟨Z1341,(R Z4745 u72 72),Z1341,Z1341⟩,⟨(R Z1971 u110 110),(R Z5408 u120 120),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u113 Z2927 113),(R Z6672 u64 64),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z594,(R Z4105 u120 120),Z594,Z594⟩,⟨(R u60 Z1429 60),(R Z4870 u72 72),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨Z2229,Z5553,Z2229,Z2229⟩,⟨(R Z3207 u110 110),(R (R Z6933 u16 16) u80 80),(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3540,(R (R Z7434 u16 16) u80 80),(R u1 Z89 1)⟩,⟨Z1005,Z4397,Z1005,Z1005⟩,⟨(R (R Z1629 u16 16) u64 64),Z5027,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2519 113),Z5805,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R Z273 u14 14),Z3760,(R Z7587 u64 64),(R Z273 u14 14)⟩,⟨(R Z1171 u24 24),Z4568,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1838,Z5283,Z1838,Z1838⟩,⟨Z2734,Z6364,Z2734,Z2734⟩⟩,⟨⟨Z518,(R Z4002 u72 72),(R Z7842 u64 64),Z518⟩,⟨Z1359,(R Z4789 u72 72),Z1359,Z1359⟩,⟨(R u103 Z2025 103),Z5441,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u106 Z2989 106),(R (R Z6784 u16 16) u80 80),(R u106 Z2989 106),(R u106 Z2989 106)⟩⟩,⟨⟨(R (R u78 (R Z722 u77 77) 78) u110 110),Z4206,(R (R u78 (R Z722 u77 77) 78) u110 110),(R (R u78 (R Z722 u77 77) 78) u110 110)⟩,⟨(R Z1461 u124 124),Z4927,(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u60 Z2259 60),Z5602,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨Z3318,(R (R Z7069 u16 16) u80 80),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3595,(R (R Z7451 u16 16) u80 80),(R u65 Z127 65)⟩,⟨(R u88 Z1026 88),Z4429,(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5204 u120 120),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2554 113),Z6008,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z340,Z3813,Z7708,Z340⟩,⟨(R u88 Z1229 88),(R Z4608 u120 120),(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨Z1863,Z5340,Z1863,Z1863⟩,⟨Z2769,(R Z6448 u64 64),Z2769,Z2769⟩⟩,⟨⟨Z547,(R (R Z4035 u72 72) u120 120),Z547,Z547⟩,⟨Z1393,(R Z4815 u72 72),Z1393,Z1393⟩,⟨(R Z2051 u39 39),Z5475,(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨(R (R Z3046 u124 124) u127 127),Z6807,(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4235,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1485 93),Z4950,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2323 109),Z5645,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3378,(R (R Z7191 u16 16) u80 80),Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3460,(R (R (R Z7306 u16 16) u64 64) u80 80),(R u65 Z28 65)⟩,⟨Z933,Z4314,Z933,Z933⟩,⟨(R u93 Z1530 93),Z4979,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R Z2456 u64 64),Z5700,(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨Z175,Z3649,(R (R (R (R Z7473 u16 16) u64 64) u80 80) u108 108),Z175⟩,⟨Z1095,Z4489,Z1095,Z1095⟩,⟨(R u103 Z1796 103),Z5233,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2612 113),Z6228,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3863,Z7735,(R u65 Z441 65)⟩,⟨Z1315,(R Z4714 u120 120),Z1315,Z1315⟩,⟨Z1947,Z5373,Z1947,Z1947⟩,⟨Z2841,(R Z6604 u108 108),Z2841,Z2841⟩⟩,⟨⟨Z574,Z4079,Z574,Z574⟩,⟨(R u60 Z1417 60),(R (R Z4845 u72 72) u120 120),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R (R (R u106 Z2188 106) u108 108) u110 110),Z5526,(R (R (R u106 Z2188 106) u108 108) u110 110),(R (R (R u106 Z2188 106) u108 108) u110 110)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6857,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨Z61,Z3510,(R (R Z7408 u16 16) u80 80),Z61⟩,⟨Z985,Z4362,Z985,Z985⟩,⟨(R u63 (R u29 Z1568 29) 63),Z5006,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u113 Z2507 113),(R Z5748 u120 120),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3722,Z7495,(R u65 Z227 65)⟩,⟨(R u88 Z1136 88),Z4535,(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨Z1826,Z5262,Z1826,Z1826⟩,⟨(R (R Z2675 u120 120) u124 124),(R (R Z6328 u16 16) u80 80),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨(R u106 (R u78 Z498 78) 106),Z3886,(R Z7801 u108 108),(R u106 (R u78 Z498 78) 106)⟩,⟨Z1346,(R Z4768 u72 72),Z1346,Z1346⟩,⟨(R Z1976 u110 110),Z5422,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u113 Z2939 113),(R Z6712 u64 64),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z4114,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u60 Z1433 60),(R Z4889 u72 72),(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R Z2236 u108 108),Z5572,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R Z6938 u16 16) u80 80),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3564,(R (R Z7438 u16 16) u80 80),(R u1 Z99 1)⟩,⟨(R Z1014 u24 24),Z4402,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨(R u88 Z1637 88),(R Z5047 u120 120),(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨(R u49 Z2526 49),(R Z5853 u120 120),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u78 Z291 78),Z3764,Z7618,(R u78 Z291 78)⟩,⟨(R u88 Z1177 88),(R Z4576 u120 120),(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨Z1842,(R Z5303 u120 120),Z1842,Z1842⟩,⟨Z2743,Z6388,Z2743,Z2743⟩⟩,⟨⟨Z525,(R Z4008 u72 72),(R Z7852 u64 64),Z525⟩,⟨Z1369,(R (R Z4795 u72 72) u120 120),Z1369,Z1369⟩,⟨(R u103 Z2029 103),Z5449,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R Z2994 u124 124),(R (R Z6788 u16 16) u80 80),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R Z747 u16 16),Z4214,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1465 u124 124),(R Z4933 u120 120),(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R Z2264 u42 42),Z5608,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z3327,(R (R Z7074 u16 16) u80 80),Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z139,Z3615,(R (R Z7455 u16 16) u80 80),Z139⟩,⟨Z1030,Z4435,Z1030,Z1030⟩,⟨Z1724,Z5210,Z1724,Z1724⟩,⟨(R u113 Z2558 113),Z6024,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u103 Z344 103),Z3821,(R Z7713 u108 108),(R u103 Z344 103)⟩,⟨(R (R u88 (R Z1250 u72 72) 88) u120 120),Z4675,(R (R u88 (R Z1250 u72 72) 88) u120 120),(R (R u88 (R Z1250 u72 72) 88) u120 120)⟩,⟨(R Z1868 u108 108),Z5346,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R Z2781 u120 120),Z6512,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z554,(R Z4044 u72 72),Z554,Z554⟩,⟨Z1400,(R Z4821 u72 72),Z1400,Z1400⟩,⟨(R u103 Z2058 103),Z5494,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R (R Z3050 u124 124) u127 127),Z6829,(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4239 u120 120),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1490 93),Z4955,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2332 45),Z5657,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3388,(R (R (R Z7195 u16 16) u80 80) u108 108),Z3388,Z3388⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35529 ok35529)
