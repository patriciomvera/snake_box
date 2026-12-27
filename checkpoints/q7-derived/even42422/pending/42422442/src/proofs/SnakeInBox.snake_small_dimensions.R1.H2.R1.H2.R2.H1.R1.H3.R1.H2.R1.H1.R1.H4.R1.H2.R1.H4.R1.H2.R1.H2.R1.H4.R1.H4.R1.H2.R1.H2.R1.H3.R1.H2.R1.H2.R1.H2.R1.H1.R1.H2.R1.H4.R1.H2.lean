import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1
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
private def s16643 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9372062992111659581512) (lf 57349) (lf 57349)) (lf 2056381) (lf 2023655) (lf 1135002771930857507)) (node (node (lf 1155085) (lf 698139315632504846) (lf 1155085) (lf 1155085)) (lf 8412670170696942895236) (lf 16711852213) (lf 98962489376798)) (node (node (lf 963870385950048390) (lf 138005219508342) (lf 963870385950048390) (lf 963870385950048390)) (lf 5436399631) (lf 141304291885304) (lf 1134999473396383784)) (node (node (lf 15772016811) (lf 7674728314962298044424) (lf 15772016811) (lf 15772016811)) (lf 761933) (lf 3293511) (lf 1116991671687970868))) (node (node (node (lf 2483101701) (lf 136353804124246) (lf 2483101701) (lf 2483101701)) (lf 8389140541) (lf 1117020816129196200) (lf 954873085252239432)) (node (node (lf 25840603750407) (lf 137998641856532) (lf 25840603750407) (lf 25840603750407)) (lf 5436416071) (lf 113039213253971786519593046) (lf 13422362654)) (node (node (lf 29140078370853) (lf 17181139000) (lf 29140078370853) (lf 29140078370853)) (lf 14295916741) (lf 3211529) (lf 7527172396562072010796)) (node (node (lf 1360121175480811534) (lf 140751447654456) (lf 1360121175480811534) (lf 1360121175480811534)) (lf 1585320401457348688) (lf 3309923) (lf 1116992771199598646))) (node (node (node (lf 13221798021) (lf 96767426232328) (lf 13221798021) (lf 13221798021)) (lf 8523341879) (lf 1135037413930598572) (lf 14362001443)) (node (node (lf 14026907785) (lf 1130512368188047382) (lf 14026907785) (lf 14026907785)) (lf 128107132035271) (lf 9150697582724241866934) (lf 139646433230878)) (node (node (lf 12282306695) (lf 1062958374113345606) (lf 12282306695) (lf 12282306695)) (lf 6510272597) (lf 3440925) (lf 100067235512366)) (node (lf 16308953267) (lf 1990851) (lf 3391869) (lf 13690830912))) (node (node (node (lf 1188972292462395396) (lf 1130538755527983112) (lf 1188972292462395396) (lf 1188972292462395396)) (lf 680003) (lf 139654017630382) (lf 1144052856904466556)) (node (node (lf 12147925139) (lf 11812429880) (lf 12147925139) (lf 12147925139)) (lf 44535388872717) (lf 2056427) (lf 7822320299542938452008)) (node (node (lf 1333122668064743460) (lf 1130533264412213352) (lf 1333122668064743460) (lf 1333122668064743460)) (lf 1827019) (lf 3277113) (lf 1144009971320225838)) (node (lf 35737953558569) (lf 1876133) (lf 136352529055774) (lf 17046683712)))) (node (node (node (node (lf 548883) (lf 138552156323916) (lf 548883) (lf 548883)) (lf 2056383) (lf 66527500509225) (lf 900827140072210486)) (node (node (lf 5167489029) (lf 85221681070094) (lf 5167489029) (lf 5167489029)) (lf 98531217821732469624815622) (lf 15369674933) (lf 1144013269854748702)) (node (node (lf 10067542152) (lf 138001863180344) (lf 10067542152) (lf 10067542152)) (lf 1712209) (lf 3162371) (lf 139649252048936)) (node (node (lf 97318390243469) (lf 1153030365385375752) (lf 97318390243469) (lf 97318390243469)) (lf 16980353229) (lf 3293529) (lf 112162266251316))) (node (node (node (lf 4630618117) (lf 16643981408) (lf 4630618117) (lf 4630618117)) (lf 499757) (lf 15906726091) (lf 1117002666804314179)) (node (node (lf 11745222791) (lf 1044920335634071572) (lf 11745222791) (lf 11745222791)) (lf 57729259986953) (lf 136905775538359) (lf 963886874261880862)) (node (node (lf 99517413531813) (lf 1130517868833275972) (lf 99517413531813) (lf 99517413531813)) (lf 1761367) (lf 3178765) (lf 116559775957036)) (node (node (lf 16040452239) (lf 1153030369411907652) (lf 16040452239) (lf 16040452239)) (lf 827427) (lf 3309929) (lf 112162400469046))) (node (node (node (lf 1543577607) (lf 882790748243132424) (lf 1543577607) (lf 1543577607)) (lf 12819292335) (lf 1135037413527748780) (lf 1117010368419266646)) (node (node (lf 1712265) (lf 1130538756467507222) (lf 1712265) (lf 1712265)) (lf 128107132035209) (lf 8121147449) (lf 1135043453861691422)) (node (node (lf 15503581319) (lf 1130538759688732742) (lf 15503581319) (lf 15503581319)) (lf 6510256201) (lf 3408159) (lf 11677466670)) (node (lf 11363464596172608782372) (lf 7047258149) (lf 3359103) (lf 14227767360))) (node (node (node (lf 1188989886728839174) (lf 1130484879725854732) (lf 1188989886728839174) (lf 1188989886728839174)) (lf 1728707) (lf 16309182643) (lf 963864884028997662)) (node (node (lf 14295670933) (lf 108863463579718) (lf 14295670933) (lf 14295670933)) (lf 130306155323589) (lf 17249050861) (lf 7822338313941447966760)) (node (node (lf 11879653513) (lf 140753058881640) (lf 11879653513) (lf 11879653513)) (lf 2056403) (lf 3375425) (lf 819754092523339828)) (node (lf 66524816023593) (lf 7986815079) (lf 810740296400142376) (lf 7822338331533634011208)))) (node (node (node (node (lf 1597575) (lf 9371909876321398472788) (lf 1597575) (lf 1597575)) (lf 1400987) (lf 13282196222757367775272) (lf 117653516083264)) (node (node (lf 13758472331) (lf 1044920335231418382) (lf 13758472331) (lf 13758472331)) (lf 963880284776317062) (lf 1135040162306883764) (lf 1116992771199516702)) (node (node (lf 156136825651220) (lf 138002668585016) (lf 156136825651220) (lf 156136825651220)) (lf 14027432137) (lf 3260675) (lf 95669054717996)) (node (node (lf 6936768500368374268044) (lf 108863462883384) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 6510338079) (lf 3539291) (lf 1116991671688233012))) (node (node (node (lf 10000343173) (lf 138555109113976) (lf 10000343173) (lf 10000343173)) (lf 16980091061) (lf 68726792233005) (lf 1144024269602144328)) (node (node (lf 14026924173) (lf 1071941933398343700) (lf 14026924173) (lf 14026924173)) (lf 4899512329) (lf 136905775440087) (lf 1135023662652096542)) (node (node (lf 125906229502117) (lf 1130533261996294212) (lf 125906229502117) (lf 125906229502117)) (lf 65426780905495) (lf 3162383) (lf 11543511084)) (node (node (lf 11879702697) (lf 1153035867104346182) (lf 11879702697) (lf 11879702697)) (lf 106994141370981130044981282) (lf 3482023) (lf 1116992771199860790))) (node (node (node (lf 1122439) (lf 936833943771676680) (lf 1122439) (lf 1122439)) (lf 1441187619047702584) (lf 69826438291503) (lf 786499)) (node (node (lf 1543675923) (lf 882795697320525860) (lf 1543675923) (lf 1543675923)) (lf 1044945627757707400) (lf 141303956300009) (lf 98967321215016)) (node (node (lf 126456052383878) (lf 1130531063778312272) (lf 126456052383878) (lf 126456052383878)) (lf 1549304248956272712) (lf 3309861) (lf 109962840309806)) (node (lf 1499191) (lf 15906709733) (lf 3506559) (lf 14362001472))) (node (node (node (lf 13490004101) (lf 85221546852364) (lf 13490004101) (lf 13490004101)) (lf 97926681115941660810297348) (lf 16980533461) (lf 95661806960670)) (node (node (lf 47830836371475) (lf 127555161251944) (lf 47830836371475) (lf 47830836371475)) (lf 8707854109071898132676) (lf 14093884496544365527102) (lf 9371864816135868874792)) (node (node (lf 128104447385737) (lf 1130534364192292972) (lf 128104447385737) (lf 128104447385737)) (lf 9224371956932425629850) (lf 3522881) (lf 9297978767246163886132)) (node (lf 516139) (lf 16040927463) (lf 963862685005709347) (lf 117661166649416)))) (node (node (node (node (lf 873778601320824964) (lf 138552693194836) (lf 873778601320824964) (lf 873778601320824964)) (lf 1548349) (lf 1117020816129425608) (lf 138551552344128)) (node (node (lf 13758734477) (lf 1107970730014720014) (lf 13758734477) (lf 13758734477)) (lf 1646665) (lf 69827109511223) (lf 6442975262)) (node (node (lf 303139) (lf 138004547862584) (lf 303139) (lf 303139)) (lf 14430134419) (lf 3416479) (lf 100067101294636)) (node (node (lf 8707709974640019669132) (lf 936856486444400708) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 778271) (lf 3490145) (lf 139650057355316))) (node (node (node (lf 11074117765) (lf 698136016694919176) (lf 11074117765) (lf 11074117765)) (lf 4362592287) (lf 130307900154029) (lf 1117009263874179139)) (node (node (lf 1712271) (lf 738675561106538518) (lf 1712271) (lf 1712271)) (lf 7047028745) (lf 140204310323415) (lf 1135024762163740702)) (node (node (lf 1026919682362613892) (lf 140750642700356) (lf 1026919682362613892) (lf 1026919682362613892)) (lf 1108007568553951382) (lf 3277079) (lf 9298276000423524368428)) (node (lf 12282405043) (lf 1876163) (lf 3449251) (lf 963880277192015936))) (node (node (node (lf 13355835527) (lf 1062934733338279944) (lf 13355835527) (lf 13355835527)) (lf 175926223011896) (lf 139654017663206) (lf 16913031292)) (node (node (lf 3556941829) (lf 1062939682415673380) (lf 3556941829) (lf 3556941829)) (lf 13758980235) (lf 1040507) (lf 100066832859176)) (node (node (lf 57728185999397) (lf 1130534362313244752) (lf 57728185999397) (lf 57728185999397)) (lf 1810635) (lf 3277107) (lf 963865984212058158)) (node (lf 16577388695) (lf 1941733) (lf 116561319460894) (lf 786496))) (node (node (node (lf 13490266249) (lf 1130517865075179532) (lf 13490266249) (lf 13490266249)) (lf 117111478853765) (lf 16980582613) (lf 819754091852234782)) (node (node (lf 12282159251) (lf 130853696135278) (lf 12282159251) (lf 12282159251)) (lf 8707854107422429315212) (lf 9445881521099733975230) (lf 9298122875837170237480)) (node (node (lf 11745468587) (lf 140754334695542) (lf 11745468587) (lf 11745468587)) (lf 794717) (lf 3293509) (lf 954862082686713908)) (node (lf 1564861) (lf 16577847527) (lf 918841537910636588) (lf 136352864600136))))) (node (node (node (node (node (lf 548869) (lf 116561923440716) (lf 548869) (lf 548869)) (lf 1564851) (lf 1892551) (lf 819754092724666420)) (node (node (lf 3020005387) (lf 738675560569667598) (lf 3020005387) (lf 3020005387)) (lf 8412670172895966150788) (lf 16980418773) (lf 12080021534)) (node (node (lf 1237141) (lf 17181311131) (lf 1237141) (lf 1237141)) (lf 7449747471) (lf 17249059068) (lf 1144006672785342504)) (node (node (lf 1417261) (lf 1153029265873731592) (lf 1417261) (lf 1417261)) (lf 1024093) (lf 3342663) (lf 1144013269854847028))) (node (node (node (lf 4630585349) (lf 138552827412566) (lf 4630585349) (lf 4630585349)) (lf 4094074925) (lf 1117020815994978472) (lf 963880284506996808)) (node (node (lf 3154370575) (lf 1130511268542185492) (lf 3154370575) (lf 3154370575)) (lf 44535120453641) (lf 113038991888536552793096246) (lf 1117002666804314142)) (node (node (lf 55528894308389) (lf 17181925432) (lf 55528894308389) (lf 55528894308389)) (lf 14832804037) (lf 3260681) (lf 109962706092076)) (node (node (lf 11142328850567594852366) (lf 7674737355146901635140) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 843877) (lf 3178857) (lf 1144014369366474806))) (node (node (node (lf 7231862348606289805445) (lf 138000521560072) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 4228243487) (lf 1067481769849749676) (lf 14362001475)) (node (node (lf 1450125) (lf 1130517865746268182) (lf 1450125) (lf 1450125)) (lf 128107132035269) (lf 2039929) (lf 16643981342)) (node (node (lf 15503646889) (lf 1130533262130511942) (lf 15503646889) (lf 15503646889)) (lf 8120885333) (lf 3490077) (lf 900815587818078254)) (node (lf 1089971177462849682) (lf 1089999768121016514) (lf 3416479) (lf 1117004865827602496))) (node (node (node (lf 1188989884648439812) (lf 140747891343368) (lf 1188989884648439812) (lf 1188989884648439812)) (lf 1614019) (lf 7986896947) (lf 92365419511838)) (node (node (lf 14295408787) (lf 16845766712) (lf 14295408787) (lf 14295408787)) (lf 59928820162573) (lf 1711436586065690716) (lf 7896107275837910876200)) (node (node (lf 11879653541) (lf 1071984265065775208) (lf 11879653541) (lf 11879653541)) (lf 2056415) (lf 3359035) (lf 136351119769646)) (node (lf 66524816023607) (lf 15369543845) (lf 138551552344094) (lf 1135043453861691456)))) (node (node (node (node (lf 77978150488493595035746308) (lf 139651667968076) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 1466539) (lf 13282196222757368004680) (lf 954863182198366262)) (node (node (lf 5167751181) (lf 882790748645785614) (lf 5167751181) (lf 5167751181)) (lf 127008023060679) (lf 1135043461781422292) (lf 954863182198259742)) (node (node (lf 1269907) (lf 108862053597240) (lf 1269907) (lf 1269907)) (lf 6510223437) (lf 3187075) (lf 9298275998224501112872)) (node (node (lf 130304007577765) (lf 1153035862943596552) (lf 130304007577765) (lf 130304007577765)) (lf 6510338135) (lf 3359067) (lf 116560312827956))) (node (node (node (lf 2483200005) (lf 16912449632) (lf 2483200005) (lf 2483200005)) (lf 8389107757) (lf 16040943819) (lf 1117002671837872200)) (node (node (lf 95667109314694) (lf 1130531059751780372) (lf 95667109314694) (lf 95667109314694)) (lf 5436416069) (lf 140204444672231) (lf 116554675683358)) (node (node (lf 95119098552453) (lf 1044942876092203076) (lf 95119098552453) (lf 95119098552453)) (lf 7986667591) (lf 3195149) (lf 9150539918246993887276)) (node (node (lf 8781505959783715651726) (lf 8560226106682844512324) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 843843) (lf 3244397) (lf 116560447045686))) (node (node (node (lf 4764803079) (lf 1130511267736879112) (lf 4764803079) (lf 4764803079)) (lf 17114325175) (lf 1957999) (lf 1135024766928781398)) (node (node (lf 14027202697) (lf 140754333909014) (lf 14027202697) (lf 14027202697)) (lf 1044949476249747652) (lf 8121032761) (lf 1144052852273938462)) (node (node (lf 100067236446342) (lf 140750776918086) (lf 100067236446342) (lf 100067236446342)) (lf 8120967253) (lf 3473695) (lf 1116988373153087534)) (node (lf 11363464596172608782356) (lf 7315693637) (lf 3383707) (lf 1117009263874179136))) (node (node (node (lf 1188989886728839172) (lf 698140415009931276) (lf 1188989886728839172) (lf 1188989886728839172)) (lf 1613893) (lf 16980582643) (lf 11543085086)) (node (node (lf 954862087049461892) (lf 138001998282822) (lf 954862087049461892) (lf 954862087049461892)) (lf 130306155323533) (lf 9445872513899808129212) (lf 7896125290236420390952)) (node (node (lf 15637815465) (lf 140753058619496) (lf 15637815465) (lf 15637815465)) (lf 1728667) (lf 3408193) (lf 7379517383576880857140)) (node (lf 11511308765289750364200) (lf 7047274567) (lf 819747494782369827) (lf 112163608428616)))) (node (node (node (node (lf 1204363) (lf 14227865684) (lf 1204363) (lf 1204363)) (lf 2056363) (lf 13282196222757233557544) (lf 548928)) (node (node (lf 112711552835723) (lf 1062934733740933134) (lf 112711552835723) (lf 112711552835723)) (lf 1035937878814244998) (lf 1135043460841767092) (lf 1135007169977434142)) (node (node (lf 156136825651212) (lf 127553751547960) (lf 156136825651212) (lf 156136825651212)) (lf 14027423944) (lf 3285391) (lf 810742495222071340)) (node (node (lf 8707709976289488486564) (lf 130853695766584) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 8523604055) (lf 3318163) (lf 1144013269855109172))) (node (node (node (lf 11074084997) (lf 139654620758136) (lf 11074084997) (lf 11074084997)) (lf 16980091053) (lf 13429720636300764741676) (lf 963886874261880899)) (node (node (lf 1171593) (lf 1130534358286712852) (lf 1171593) (lf 1171593)) (lf 57729259970569) (lf 136905775308983) (lf 1144030862041055262)) (node (node (lf 810742502202318980) (lf 1071964473856475204) (lf 810742502202318980) (lf 810742502202318980)) (lf 135804116066455) (lf 3195157) (lf 136350985551916)) (node (node (lf 11879686313) (lf 1153049061244076102) (lf 11879686313) (lf 11879686313)) (lf 1892581) (lf 3252619) (lf 136351656640566))) (node (node (node (lf 13355786375) (lf 1130517864806744072) (lf 13355786375) (lf 13355786375)) (lf 1441187619047702584) (lf 8523735087) (lf 1597536)) (node (node (lf 7748434236364146507923) (lf 891802896575283236) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1044949476249747592) (lf 17249018089) (lf 9297969753449839362088)) (node (node (lf 126456052433030) (lf 1062963871671484496) (lf 126456052433030) (lf 126456052433030)) (lf 778333) (lf 3326245) (lf 112161863598126)) (node (lf 65424767508503) (lf 1908965) (lf 3539327) (lf 1117010363385823296))) (node (node (node (lf 1384585) (lf 137998104985612) (lf 1384585) (lf 1384585)) (lf 97926681115943859833552900) (lf 16980533429) (lf 95663954444318)) (node (node (lf 30238650327047) (lf 138004279984232) (lf 30238650327047) (lf 30238650327047)) (lf 8117504253868195217548) (lf 141304358953199) (lf 116559507521576)) (node (node (lf 128104984289417) (lf 140754334613612) (lf 128104984289417) (lf 128104984289417)) (lf 6510321749) (lf 3547567) (lf 9371765743541136310324)) (node (lf 1007679) (lf 16577798375) (lf 963877533915988008) (lf 9150548940839411433544)))) (node (node (node (node (lf 1089541) (lf 139652204838996) (lf 1089541) (lf 1089541)) (lf 4362575925) (lf 1117020816129425576) (lf 139646432993344)) (node (node (lf 918828891447050372) (lf 96767426330644) (lf 918828891447050372) (lf 918828891447050372)) (lf 4899528773) (lf 69826975260727) (lf 524318)) (node (node (lf 352291) (lf 130852286480440) (lf 352291) (lf 352291)) (lf 1744981) (lf 3514795) (lf 9297978762848117375020)) (node (node (lf 8707709976289488437388) (lf 936857585956028486) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 8523603999) (lf 3514795) (lf 900819985864589366))) (node (node (node (lf 13221601413) (lf 698139315229851656) (lf 13221601413) (lf 13221601413)) (lf 8523358271) (lf 139104127590573) (lf 1117009268907638868)) (node (node (lf 14027202703) (lf 96767426347030) (lf 14027202703) (lf 14027202703)) (lf 114912455614661) (lf 140204310192311) (lf 1144031961552699422)) (node (node (lf 12282355881) (lf 140754334285892) (lf 12282355881) (lf 12282355881)) (lf 1108003719927611542) (lf 3326231) (lf 810743596881182766)) (node (lf 12148170899) (lf 1925351) (lf 3187075) (lf 13422362688))) (node (node (node (lf 1237127) (lf 1130533257969762312) (lf 1237127) (lf 1237127)) (lf 565315) (lf 1144045712696983726) (lf 17046683715)) (node (node (lf 5704425477) (lf 1071946881670430756) (lf 5704425477) (lf 5704425477)) (lf 15772246155) (lf 2072827) (lf 9297978760649094119464)) (node (node (lf 57727112224777) (lf 1130538760359821392) (lf 57727112224777) (lf 57727112224777)) (lf 2056413) (lf 3391797) (lf 117659421818926)) (node (lf 1107989974220161174) (lf 15906676933) (lf 117660831105054) (lf 136347495694400))) (node (node (node (lf 1006739467) (lf 1062934733606715404) (lf 1006739467) (lf 1006739467)) (lf 125908377247941) (lf 16980582581) (lf 918833285130780702)) (node (node (lf 14429642899) (lf 138004682637422) (lf 14429642899) (lf 14429642899)) (lf 8707854109071898083468) (lf 9445881521099197104318) (lf 9371909852132142661672)) (node (node (lf 11611234443) (lf 96766150508552) (lf 11611234443) (lf 11611234443)) (lf 8389369941) (lf 3342661) (lf 963869282075672628)) (node (lf 1548467) (lf 16040911047) (lf 95661806960675) (lf 138551887888456))))) (node (node (node (node (node (lf 155655) (lf 13690994764) (lf 155655) (lf 155655)) (lf 1564843) (lf 1908841) (lf 98960543318068)) (node (node (lf 5167489035) (lf 96767426281486) (lf 5167489035) (lf 5167489035)) (lf 1630279) (lf 16980418741) (lf 1116991671687872542)) (node (node (lf 1237129) (lf 17181925552) (lf 1237129) (lf 1237129)) (lf 7449698375) (lf 17249059064) (lf 136350717116456)) (node (node (lf 59926403964941) (lf 7674737322161552801800) (lf 59926403964941) (lf 59926403964941)) (lf 14832804045) (lf 3211609) (lf 109963242962996))) (node (node (node (lf 1409392645) (lf 139652339056726) (lf 1409392645) (lf 1409392645)) (lf 499765) (lf 7449976939) (lf 13422362659)) (node (node (lf 9961448981879698046982) (lf 891797948303196180) (lf 9961448981879698046982) (lf 9961448981879698046982)) (lf 7047028807) (lf 140204444672243) (lf 13690830878)) (node (node (lf 88255274378863047984037892) (lf 891820488761327684) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 14295802005) (lf 3293449) (lf 7822338316140471222316)) (node (node (lf 11879702671) (lf 8560181070686570725444) (lf 11879702671) (lf 11879702671)) (lf 942181) (lf 3211625) (lf 109963377180726))) (node (node (node (lf 1105927) (lf 85221278416904) (lf 1105927) (lf 1105927)) (lf 8523341871) (lf 1135037413930401964) (lf 14362894422)) (node (node (lf 14027202701) (lf 1130531059885998102) (lf 14027202701) (lf 14027202701)) (lf 114912455598217) (lf 8121147497) (lf 16912449566)) (node (node (lf 12282355847) (lf 1071965573368102982) (lf 12282355847) (lf 12282355847)) (lf 6510272585) (lf 3522845) (lf 954858784151830574)) (node (lf 1482805) (lf 7315726437) (lf 3506557) (lf 1135019264605519936))) (node (node (node (lf 9740205152082650513412) (lf 140746616168456) (lf 9740205152082650513412) (lf 9740205152082650513412)) (lf 1630403) (lf 2023667) (lf 11274616862)) (node (node (lf 12147925125) (lf 107763951951940) (lf 12147925125) (lf 12147925125)) (lf 59928551661581) (lf 1711436586065559612) (lf 109962437656616)) (node (node (lf 11342749833) (lf 1130534363923857512) (lf 11342749833) (lf 11342749833)) (lf 1826971) (lf 3391803) (lf 138550143057966)) (node (lf 35737953542185) (lf 1892455) (lf 139651063988254) (lf 1144050653250650176)))) (node (node (node (node (lf 1106053) (lf 117661971955796) (lf 1106053) (lf 1106053)) (lf 1466523) (lf 13282128667113555558440) (lf 1135014320695902262)) (node (node (lf 9887797121270128132100) (lf 1130511268139532302) (lf 9887797121270128132100) (lf 9887797121270128132100)) (lf 118210990497927) (lf 1135043461781422260) (lf 100062001020958)) (node (node (lf 1269899) (lf 138001997414456) (lf 1269899) (lf 1269899)) (lf 6510223433) (lf 3195139) (lf 9372062974519473537064)) (node (node (lf 130304007577741) (lf 96766553161742) (lf 130304007577741) (lf 130304007577741)) (lf 794719) (lf 3391835) (lf 117659824472116))) (node (node (node (lf 4630683653) (lf 17046683744) (lf 4630683653) (lf 4630683653)) (lf 1024061) (lf 9224444023324234301610) (lf 1135017070347386952)) (node (node (lf 9597722761) (lf 1062934734143586324) (lf 9597722761) (lf 9597722761)) (lf 57729796874309) (lf 140204444672215) (lf 14227767326)) (node (node (lf 125905692598437) (lf 1130531062973005892) (lf 125905692598437) (lf 125905692598437)) (lf 5839052823) (lf 3244301) (lf 117659287601196)) (node (node (lf 97318524526761) (lf 1153035866970128452) (lf 97318524526761) (lf 97318524526761)) (lf 876579) (lf 3309933) (lf 9150539923744552026166))) (node (node (node (lf 1543626759) (lf 891797947497889800) (lf 1543626759) (lf 1543626759)) (lf 17114325167) (lf 8523735147) (lf 1144031961552699459)) (node (node (lf 1712305) (lf 96768030367780) (lf 1712305) (lf 1712305)) (lf 936859236700815496) (lf 17249018103) (lf 7527046293573482151976)) (node (node (lf 126456052433064) (lf 140754334302278) (lf 126456052433064) (lf 126456052433064)) (lf 8120967241) (lf 3490079) (lf 1135002771931004974)) (node (lf 12148056213) (lf 7315693605) (lf 3408255) (lf 1135023662652096576))) (node (node (node (lf 1122439) (lf 738675560435449868) (lf 1122439) (lf 1122439)) (lf 97926090784102505085681668) (lf 16712098005) (lf 1116987273641295902)) (node (node (lf 1237015) (lf 114361021718608) (lf 1237015) (lf 1237015)) (lf 130306960629957) (lf 2089087) (lf 112161460944936)) (node (node (lf 15637749897) (lf 140754334580840) (lf 15637749897) (lf 15637749897)) (lf 2056395) (lf 3473729) (lf 819754094670823476)) (node (lf 11511308769138242404392) (lf 7986864231) (lf 900827139132686376) (lf 116561655005256)))) (node (node (node (node (lf 1597579) (lf 1144030862041153620) (lf 1597579) (lf 1597579)) (lf 2056347) (lf 136904835915977) (lf 1597504)) (node (node (lf 11610988677) (lf 1071941932995690510) (lf 11610988677) (lf 11610988677)) (lf 8486466154191170060422) (lf 2023543) (lf 1144014369366392862)) (node (node (lf 1288081174635470870) (lf 138004279394360) (lf 1288081174635470870) (lf 1288081174635470870)) (lf 14430150867) (lf 3293443) (lf 7527082324569524437036)) (node (node (lf 8707655931444491223180) (lf 17181311032) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 6376054815) (lf 3375457) (lf 136351522422836))) (node (node (node (lf 13221568645) (lf 139654889193596) (lf 13221568645) (lf 13221568645)) (lf 4362592311) (lf 139104127639757) (lf 963886881576763476)) (node (node (lf 14026924169) (lf 1130538756333289492) (lf 14026924169) (lf 14026924169)) (lf 7047094345) (lf 140204310421719) (lf 14362001438)) (node (node (lf 1026919682631073957) (lf 1130534361507938372) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 1108007568553951430) (lf 3277077) (lf 138550008840236)) (node (lf 3691421747) (lf 1925349) (lf 3309943) (lf 138550679928886))) (node (node (node (lf 10134610055) (lf 1044920334828765192) (lf 10134610055) (lf 10134610055)) (lf 175926223028284) (lf 140203773485231) (lf 16643981379)) (node (node (lf 1220629) (lf 1130512369127571492) (lf 1220629) (lf 1220629)) (lf 1044949476249731208) (lf 140754200477928) (lf 9371756729744811786280)) (node (node (lf 1384489) (lf 1062963869524000848) (lf 1384489) (lf 1384489)) (lf 12765696389844770111562) (lf 3457321) (lf 954858784957300782)) (node (lf 65424633258007) (lf 15638241477) (lf 4496818206) (lf 1135024762163740736))) (node (node (node (lf 1646729) (lf 1130511268005314572) (lf 1646729) (lf 1646729)) (lf 117111747322053) (lf 16309199029) (lf 11677319198)) (node (node (lf 47832447049751) (lf 129754184507500) (lf 47832447049751) (lf 47832447049751)) (lf 8707800064226900869260) (lf 9445881521099734106334) (lf 9371900844932887904296)) (node (node (lf 1044931881915941000) (lf 1108016360619688046) (lf 1044931881915941000) (lf 1044931881915941000)) (lf 6510321741) (lf 3195205) (lf 900818886352961588)) (node (lf 1007667) (lf 15638257863) (lf 13087604776) (lf 9298122893429356281928)))) (node (node (node (node (lf 872488965) (lf 9372062998708729348180) (lf 872488965) (lf 872488965)) (lf 4362575917) (lf 1049465172316979368) (lf 918844288233209928)) (node (node (lf 1171471) (lf 138000521658388) (lf 1171471) (lf 1171471)) (lf 57729259987013) (lf 69826975162423) (lf 136347495432222)) (node (node (lf 417827) (lf 138004682096696) (lf 417827) (lf 417827)) (lf 5704933397) (lf 3547567) (lf 11543248940)) (node (node (lf 1433647) (lf 140753461706862) (lf 1433647) (lf 1433647)) (lf 17114587351) (lf 3539297) (lf 100062001102902))) (node (node (node (lf 11074183301) (lf 1130484879457419272) (lf 11074183301) (lf 11074183301)) (lf 4228309039) (lf 139104127393965) (lf 1135023667417153620)) (node (node (lf 1155209) (lf 138000521674774) (lf 1155209) (lf 1155209)) (lf 128106595147973) (lf 9372063017957968363734) (lf 786462)) (node (node (lf 11745435783) (lf 1130517868967493702) (lf 11745435783) (lf 11745435783)) (lf 1108007568553853078) (lf 3375389) (lf 98967723868206)) (node (lf 16308936883) (lf 1892547) (lf 3219847) (lf 1117002666804314176))) (node (node (node (lf 1630343) (lf 1071941932593037320) (lf 1630343) (lf 1630343)) (lf 581699) (lf 131407344877742) (lf 1135043458626453624)) (node (node (lf 5704687637) (lf 140748495478820) (lf 5704687637) (lf 5704687637)) (lf 1679437) (lf 2089211) (lf 11274813480)) (node (node (lf 57728185999369) (lf 140754334384208) (lf 57728185999369) (lf 57728185999369)) (lf 1810587) (lf 3424565) (lf 11677728814)) (node (lf 35737953558581) (lf 15906676901) (lf 548894) (lf 16643981376))) (node (node (node (lf 9597722763) (lf 1130534357749841932) (lf 9597722763) (lf 9597722763)) (lf 117111747289221) (lf 16711983317) (lf 954862082686615582)) (node (node (lf 14429642887) (lf 135251742646390) (lf 14429642887) (lf 14429642887)) (lf 7449747531) (lf 9408965512754617893054) (lf 11275075624)) (node (node (lf 15772000427) (lf 882802293115224072) (lf 15772000427) (lf 15772000427)) (lf 761941) (lf 3162439) (lf 98962489475124)) (node (lf 1548459) (lf 1958119) (lf 95663954444323) (lf 139651399532616))))) (node (node (node (node (node (lf 548871) (lf 136353133035596) (lf 548871) (lf 548871)) (lf 1564827) (lf 57731139051561) (lf 12080144436)) (node (node (lf 3020005381) (lf 138000521609230) (lf 3020005381) (lf 3020005381)) (lf 5839069255) (lf 16980287669) (lf 1135006070465789982)) (node (node (lf 1220745) (lf 107762541953080) (lf 1220745) (lf 1220745)) (lf 7449665551) (lf 17249042680) (lf 138549740404776)) (node (node (lf 59926403915789) (lf 8560181037701221892104) (lf 59926403915789) (lf 59926403915789)) (lf 16980353237) (lf 3277145) (lf 9150485879449511854132))) (node (node (node (lf 2483134469) (lf 9372062999808240975958) (lf 2483134469) (lf 2483134469)) (lf 8389107765) (lf 16040960235) (lf 13423370312)) (node (node (lf 11745222795) (lf 1130517865612050452) (lf 11745222795) (lf 11745222795)) (lf 4899528713) (lf 136905775538391) (lf 1117004865827602462)) (node (node (lf 88255274414891845003001860) (lf 1130512371275055172) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 990909030104334484) (lf 3326217) (lf 112161729380396)) (node (node (lf 16040468655) (lf 8781541999571487998020) (lf 16040468655) (lf 16040468655)) (lf 827459) (lf 3260777) (lf 9150485880549023481910))) (node (node (node (lf 1006706695) (lf 137997836550152) (lf 1006706695) (lf 1006706695)) (lf 8523341855) (lf 9298226494919463764140) (lf 1117010363385823299)) (node (node (lf 1450121) (lf 1071941933532561430) (lf 1450121) (lf 1450121)) (lf 128106595131529) (lf 66528440295481) (lf 17046683678)) (node (node (lf 15503646895) (lf 1130534361642156102) (lf 15503646895) (lf 15503646895)) (lf 8120967255) (lf 3359007) (lf 95663954591790)) (node (lf 31339638464533) (lf 7047258181) (lf 3539325) (lf 963886874261880896))) (node (node (node (lf 9740205152082650513412) (lf 140754333794312) (lf 9740205152082650513412) (lf 9740205152082650513412)) (lf 1663171) (lf 1990867) (lf 819749693805658142)) (node (node (lf 14295408773) (lf 138001864065092) (lf 14295408773) (lf 14295408773)) (lf 130305886871749) (lf 14020088513050138345532) (lf 9150485872852442087464)) (node (node (lf 15637749925) (lf 1130538761970434152) (lf 15637749925) (lf 15637749925)) (lf 1728715) (lf 3350935) (lf 139649654702126)) (node (lf 66524816023605) (lf 7449944167) (lf 810740295393411107) (lf 1144052852273938496)))) (node (node (node (node (lf 1597573) (lf 9298122900026426048596) (lf 1597573) (lf 1597573)) (lf 2056371) (lf 108807751456828358694338600) (lf 116553870237760)) (node (node (lf 11610988683) (lf 891797947900542990) (lf 11610988683) (lf 11610988683)) (lf 1035945575462789314) (lf 1135043461781291188) (lf 12214255646)) (node (node (lf 156136825323532) (lf 114359611818040) (lf 156136825323532) (lf 156136825323532)) (lf 53331750395977) (lf 3219847) (lf 9372080988917983051816)) (node (node (lf 130303739076749) (lf 7305793436785970806798) (lf 130303739076749) (lf 130303739076749)) (lf 8523620447) (lf 3490139) (lf 12080382004))) (node (node (node (lf 4630814725) (lf 1144050653250650208) (lf 4630814725) (lf 4630814725)) (lf 12685058221) (lf 1941613) (lf 1144024264971190339)) (node (node (lf 1171597) (lf 1130533258775068692) (lf 1171597) (lf 1171597)) (lf 7047028805) (lf 140204444672183) (lf 1117009263874179102)) (node (node (lf 99517413499013) (lf 1062957274601717828) (lf 99517413499013) (lf 99517413499013)) (lf 7986667543) (lf 3293453) (lf 9298122878036193493036)) (node (node (lf 11879702701) (lf 8560226107782356140102) (lf 11879702701) (lf 11879702701)) (lf 942147) (lf 3285391) (lf 12214599734))) (node (node (node (lf 4764917767) (lf 1130512367248523272) (lf 4764917767) (lf 4764917767)) (lf 1441187619047702584) (lf 69826438324271) (lf 786467)) (node (node (lf 936845489046913160) (lf 90170355810340) (lf 936845489046913160) (lf 936845489046913160)) (lf 8560226109437932765320) (lf 16712130793) (lf 783718700582027304)) (node (node (lf 126455515512966) (lf 1044949473161969744) (lf 126455515512966) (lf 126455515512966)) (lf 1549304248285167688) (lf 3195173) (lf 1144009971319963694)) (node (lf 846776247694688404) (lf 6778560549) (lf 3473791) (lf 1144030862041055296))) (node (node (node (lf 1122437) (lf 96767426265100) (lf 1122437) (lf 1122437)) (lf 97926681079912863791333380) (lf 16712097973) (lf 1135001672419213342)) (node (node (lf 30238650327059) (lf 138002669371472) (lf 30238650327059) (lf 30238650327059)) (lf 130305886822541) (lf 14093884496544902398014) (lf 9298077839840896450600)) (node (node (lf 97318121808009) (lf 1071986464089030764) (lf 97318121808009) (lf 97318121808009)) (lf 1663131) (lf 3506497) (lf 100067638165556)) (node (lf 516157) (lf 7986798663) (lf 954870334661230632) (lf 9298113886230101524552)))) (node (node (node (node (lf 1597587) (lf 136353669906516) (lf 1597587) (lf 1597587)) (lf 9224227824150015983770) (lf 136904835670185) (lf 136347495456832)) (node (node (lf 13758472325) (lf 1130534357884059662) (lf 13758472325) (lf 13758472325)) (lf 1035945575395639430) (lf 69827109511255) (lf 117653516058654)) (node (node (lf 1288081174635470862) (lf 129752774836280) (lf 1288081174635470862) (lf 1288081174635470862)) (lf 14295916691) (lf 3350935) (lf 98967589650476)) (node (node (lf 8707709976289488486540) (lf 891820490170613828) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 1040479) (lf 3408225) (lf 138550545711156))) (node (node (node (lf 10000375941) (lf 1130480481410842632) (lf 10000375941) (lf 10000375941)) (lf 4362592303) (lf 139104127639725) (lf 14228676692)) (node (node (lf 1450127) (lf 140754333892628) (lf 1450127) (lf 1450127)) (lf 5436416009) (lf 135805995245751) (lf 1117010363385823262)) (node (node (lf 1026915284316102788) (lf 1130538759554515012) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 999917328870719638) (lf 3211543) (lf 139649520484396)) (node (lf 92487031301390908245950482) (lf 1990885) (lf 3342711) (lf 9298276005921082507318))) (node (node (node (lf 1171591) (lf 1130531058946473992) (lf 1171591) (lf 1171591)) (lf 175926223028280) (lf 140203773452463) (lf 16912449603)) (node (node (lf 3556941843) (lf 1044925283906158628) (lf 3556941843) (lf 3556941843)) (lf 15772262603) (lf 1024123) (lf 819747497601056808)) (node (node (lf 31338833158153) (lf 1130533262801600592) (lf 31338833158153) (lf 31338833158153)) (lf 1827037) (lf 3457327) (lf 116559910174766)) (node (lf 11437512784544570728498) (lf 15638241445) (lf 109964249595934) (lf 1144031961552699456))) (node (node (node (lf 13490266249) (lf 1130512367516958732) (lf 13490266249) (lf 13490266249)) (lf 112713432342661) (lf 16980582629) (lf 1144009971319816222)) (node (node (lf 10256777044238822162438) (lf 138004548419692) (lf 10256777044238822162438) (lf 10256777044238822162438)) (lf 8707854109071898132620) (lf 9445881521099734106302) (lf 9150548923247225389096)) (node (node (lf 3154485291) (lf 140754334629998) (lf 3154485291) (lf 3154485291)) (lf 8389402717) (lf 3227973) (lf 918833285130879028)) (node (lf 11585104751533025017898) (lf 1908967) (lf 1135014319756378152) (lf 13422559304)))) (node (node (node (node (lf 1409359877) (lf 14362083414) (lf 1409359877) (lf 1409359877)) (lf 532541) (lf 9150634525732254580904) (lf 954873077803057219)) (node (node (lf 2080497675) (lf 85222083723284) (lf 2080497675) (lf 2080497675)) (lf 40136939708425) (lf 69826975031351) (lf 139646432968734)) (node (node (lf 1351717) (lf 138005219033144) (lf 1351717) (lf 1351717)) (lf 5704818709) (lf 3178761) (lf 1135001672419377196)) (node (node (lf 61026049810447) (lf 891820483057057848) (lf 61026049810447) (lf 61026049810447)) (lf 17047478486) (lf 3162467) (lf 12214337590))) (node (node (node (lf 13221666949) (lf 738675560167014408) (lf 13221666949) (lf 13221666949)) (lf 4228309023) (lf 1135037413930598604) (lf 1144030862041055299)) (node (node (lf 11879424137) (lf 1130511268676403222) (lf 11879424137) (lf 11879424137)) (lf 110514274869385) (lf 9372063017957968363702) (lf 136347495694366)) (node (node (lf 15503581353) (lf 1130531063107223622) (lf 15503581353) (lf 15503581353)) (lf 9076798001593970114710) (lf 3391773) (lf 819750796135940142)) (node (lf 12282388627) (lf 1925315) (lf 3375485) (lf 954875276826345536))) (node (node (node (lf 1122313) (lf 1130534357481406472) (lf 1122313) (lf 1122313)) (lf 614467) (lf 139654017663150) (lf 1144050653250650179)) (node (node (lf 10182981059645083369476) (lf 140754334023716) (lf 10182981059645083369476) (lf 10182981059645083369476)) (lf 59928820162629) (lf 2056435) (lf 7527172394363048755240)) (node (node (lf 1333096278779002888) (lf 1062977065811017832) (lf 1333096278779002888) (lf 1333096278779002888)) (lf 1827027) (lf 3359031) (lf 1116988373153349678)) (node (lf 66524279136309) (lf 1876165) (lf 1597470) (lf 16912449600))) (node (node (node (lf 7453250302387237781643) (lf 140754333827084) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 8412634141899923931268) (lf 16711983285) (lf 963869282075574302)) (node (node (lf 14429905047) (lf 135251742384246) (lf 14429905047) (lf 14429905047)) (lf 7449747527) (lf 141304359002361) (lf 1116985074618466344)) (node (node (lf 11745452171) (lf 7305793433487435923464) (lf 11745452171) (lf 11745452171)) (lf 8389369933) (lf 3260743) (lf 12080119860)) (node (lf 1548443) (lf 16577781959) (lf 11677319203) (lf 9298276015816687157320))))))
set_option maxRecDepth 524288 in
private def p16643 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xf5c09b4a55805e0f3c52981c70af6145c0934a53863e09c2528c3e3027116661f181368b1b062409b45138b6a0cb417dc5130afd0bd617a835905f509b6016826c835306a42c645918b3216422dac04f0b690d3e264834e949f06041e14a4d864a0a0a525c9e3081529261f883d1083509b618f826c948b0fcc267841a94630f142054591805216421eac03507aa09fa208c4cb0821164e18f859291ab0ff40a88019037e034a469c38508270c9c1b382f282d305a4028858e8823104c1d184108b9f01ec28645cb8b46102a2e1c053052116f61f8841c8b770b6403f45b191a623541b845af93da09b22d0c2e104dd166e1e8841c8b33278c2064593881a0f1c01685a513da09c2206c3c7081916461708a1a8b1f069c2c6c3fd029d14d629a800a897b100425e41a38552068a2c5c2630b9d0cc612e83308647046419141278232049a136c25b04d909ce12d82728513097414444ef89b213ba113c4d7044d139626b84e489cf135c27344f189b213c22b9c2af148915162b985448ab3166c2ac45678b361662293c5670a4d14562c985148b03164c2c0452f8b2614ba2aac5b10aa914462e1851083ef170c0fb45658b9615922afc5cb0abd06de2d781b68a5716f429545098b7614221d8c5a107610d562c883548acb162c1aa45598b1e0d52288c58d06a907de2b281f6836f15640db400b8a22002a284c5090015145628a800a879b0a9c5184027879a009a1c4c4db0711284e1cc8a12805705640154a0987ee2822069c10b01a513d626e84f489f3137427c44fb89ba13ea141c263050510b6270842c852b099414a4461845a118213fc26304fd27de02d89f6940f015c5034a15849628520a9c05d02a528061318a008b6f00641de814e83370abc2db4195832a07f40cd4a47857e0a4a29cc2af0a7129160168538946b0f6c51a49c984922722521c39d09f9290621383c28b6f00b450c89e30a7114ee2db853a947f16a420549f783b227da29cc25b078e14e251dc5670a4e0002292c5930a4a0002506c9d1049d16d612e8a3a84e3096c1384589803e019a02cc059052d161621384f308b115d602e85b28ac70e3c506453182da1072251c5bb0a61004e00980aa874b172c2b181f6869f096c18f802d069e16142c485bd0b2615d42da8271074a128a51ec4b306750a06131828094770cb41444a3584c600ec51a4425884a10ca51cc0d101ed281e0d28a06946f0ef400c4a3585de09fa519c459094b12941e14a3180960fba2dbc5670b6d28be1e88155083501ae511806280d3109c221400180d200040354a27939e1522511ca270ae90fbe12e83ef06560a221afc1a7140d0cf613282bf14450cee19d835f067927d602e89f493d70c5419c45cf88ca0f7c1e14539863e09c2198c3ef06620a220d1c1a3009616a403384938b261492015c11900550a3e132828e891f16bc29c44498b920452222c05d13d50ede24983b7091d0ed622483b50889068e1f5840e824b068c26c85ce804f04640138187024912f625f84bd03b20cda0bdc17b003128b60dc8216945707fc108819094530ff41e1454f80ca153c513c5bd0a412896032857d8afa16ec28f4a23806a0a02137c25b04dd28862dd857c943f0d741b782f2943b0464092446789be119a50dc25b078e0ab4137446788ce0dc2015c1c7079200ac0934a19878e0abc2074a17870a09d41794a1589ba0e7425d84f89427090c05181168b0f08dc2c34a11890611c41e14a0f87420954275c5990b3615ba1c4c38909d5143e26d84eb08ca0f641e1450d8016143c2864a0d874213c4505c5430b2913f612684fc94130f5c0b3841c86470f2409241cd807a0f840e6813886430c841918370940f0fdc0b5814e940b0f4c20d4a038382085a2c3c22104a9144e2898587069d13f626e84fc8ac316bc2b0489784c6010400c4541800a00042a045338b7a14ca44ac897112a0dc2500c3e3008209fa2bcc5930af1150606f8541069d27fe2de854e93fb0b042a9c3f50525145e28b855280ff043403f49f98b5e161a148c26505210a4e132829293eb09944fc454793ea151a4fdc44b0355138e26b84e293f3100c14949f7880205424fac5cb0b2927ce07180e7003127c61c28326852f099414b49e593ca0e822d9c26508060a5a0a9c40302a514b62d9852c8a6b16bc29a45ab8b6616aa2a0c5410a6527be26d84ea93db16f42ba49eb880605424f4c9cf0b2d279e2ca83a093cb17042cb45b9882e0b522aec34f0aea15062de85848a7f15742dc85408a33146429f811089ef137427b49e38aea16f42d24743847609143a14227844e13924f0c3f908b1108e1f98418884310841d9842293bf0ecc1da845893bb095c2e249db810210bc4e949d98a8616fa4ebc5c113ab089423049d382f2065a230c4d708c127462b589cf8b8614fa4e6c9c304a1272e094822f0321156e2e1855a84cf099c1348370939306e44e3c179045e085a4e2c3830221270e2e0856a88c30e0c272445f88be0eec23045d38ad209422cfc5d30ae3094428ec51d0ae1142e285859f0761173e27885cf0aaf16c42ab45c18b8617024e0c255022e26fe2b489bd8b96151a4ddc1170b9317442a6c59b0a99150e2e585c88a3708bc0c942598b92172c2b442578a36150a0f7c25903de095a4dcc379043e04424dbc391047204524dac30b100d) (q (ReplayFast.packedGroup 6 0x2a4a093c4c905f5009e0138953019a23d2075c2650187042c086805d003100be1e7802f0a9e2872013c02710f6030c47a400182ba0002013c08101d6224c02b80b7004d02ae0d280aa81d703ac42c808100a2009c0b486cc81d70204075803100ba1ba2075c6cd122e007408582b7029e05540b1816b14d623644af8521079227b44ff81270b4200ac0e2892f115a00fc19280ea829f069c0a786e986022502366c30312dd17e61cd81168157043402b80aa89c70e0c27145d391da0bfc474457d91e20aa4474414f80ba053a2bcc9bd0ba514d629a80de858b109c103820d07a2292451484a903b509de2568334806b0f6c01a82c504ed04d61fb8167083611ec09a45538042007443643ef809628941e640618a420182170c3db05d201a2145c04b0511010e2138a288063009c02188f111c2132c018884102ba0ae40008521092627fc2d4828b04c6099447288e907d62862145c4cb051623941e38a1905c20f941f388fd07b2119452088f88517042c086828b003100c602188f111c2009c1f780310996042c086801904c6099447288e9078e041c082889b11760cb40164031806a00cc01888e5119a226c0ac8a5487df0abc1f78299055e0ad4292c8e511da145e1ed827687df00d447242e187d21314207412f825e0642145c041007e2334015889a84ef0ba413f4043804e0dbc085835d021a010c00c826304ee0bcc1df83d1120613a421f427790de043408580430032098c472802904ca23a41df8277004e0f4410881ff05360a2c0c888cd08860f3c16e826f0af6149c064884111c2012c164c15700cd0a2e504828b02ce106a145c26511d20b24420804b04c6239414d802902ea018a13bc10b021a28da139c57d079905d628f8a21079a133c47e40b9910a0c1c47c40438086055401383f707a2106c2698902808705d4472801b004e0f4410881ff0172109c0218841006600c40c888cd1136110c1e7831f05ba09cc2bd851714c62382021c0b907e2009c1e8800f084e0f0c0ba88e50562010c4fe88e9000205b602582b10a3e28841f7846511f9010e02f88e510de0d741b588ed143e0b8414584431136010c193812b063e1ba205cc17511ca21bc0b68841056202e447682e10516226c13b826c85170ac400d803d119a168413bca3b0af502e60ba88e502da2104158801b004e08440ff80b9007a064446683cf000214844f6826f05ba0ed42748902817305d4472816d10820ac447c835d06d6226c0218327063e059c37082c111d202e40e3c307110905b601383d102da0b241fb853082db05d4472803111360c7c1b5835d064e21bc4768a1f05c205b43744175804e08440ff80410322071c1fb8174838f0f4413b82c3057a23b447482ff00d223e20bac4191205009e2fc88f510de05d447280351082009c14c82a70572071a013c03510820104466826b0a4a009a135c15711c105d643788f50bf2006c1b7835d06d609ac1e582e505f205d40c388cd006600f4420889b064e0ac4529831f0af61fa4293800100c60554025804911d222ec2d9828b01fe05420e3c55311e105d61ae836f04d60be443788f505ca17e40ff8211032e05d401e81c68aa3012c03141c7913609ac1ae836b0e4905d61ae836f04d60be443788f505ca17e400d81ff0422065c0e38841119a0b941e588e102ae009c366855102ea15e41378299053e154e2a988e8838f2334018889b0e2a071c470471583fe08340e787148e4b0c9c18f87249093134c46e461d8c3a010401a883e8c3b212401988d08bf307fc108819706de042c1ae810d11ea21bc30e85f9112e0be22fcc8cd030e042c08685f905ca239444bc2630031187643788f503fe08440cb836f02160d740868897154e006417c88e502aa099417283cb005223a4554861d04de01dc2bd88410a4e2a8a554c29d053e23c40b88840954f042c086813707720062552c23904a517e6085810d0bf20062551c04b00c90bee19582fb07dd022e04581129543138454fc42b06e114461c784d906f2144254ec315064d2a6e2398485078504961228453024929be1208a6e86c30d9c1b08338952f09343d3c4ad073a13e23c3c4bb152d1dae3d3878703c61daa3d3c1e703ba1e9a54cc24d09f5034e18c80d28297015c0a54a9781fe076a54ac247073613c2549c3dd026d27ee04e89fa839306d40ef81c894df0e3c5374a8187262a02548c23b09dd2a3e09481bb039d2a2604a8a88951b05e40d7824d03552a2e0f282509513023c00c4a8793861392538c39b14e12a161fe814c95070c5c0694a81892e13ba53fc19107ba04e253ec315066d29ee02b801894f302640cb49bb848e26ec2774a7788a613c253ac5cd0b82089a539c37b09c927664ec84e4893f127c2774a71848229be24c84ee944706440be843e8abb03b424a81da826b0f5c09a402d863e00b42ae827082030f5c01981368027015400981008a4b14942a84539803e162451185388353015c0d44a53803e0ac45294a6d8ad20952140c3e305010a0e1f18041050529ae00e804700c90a06020828094d3147c51085b493c7278c137441987a6134c20c45a1879e1682216c2d70859299e1fa841c829f100c0a7457d8afa018a532c5290119298e01681c7024d29861f0813894bf06e412481da85270ecc1494a5d845e274a52dc09905e9296607d80d294af) (ReplayFast.packedGroup 6 0x1b5a160c9d104a90ab64de8a6c854703b4084429f8522161a14ec9bd142509ae10581fd042209aa14bc255052301f42b541a5834a171a144c4ad148509ce4e381bd078509c632983c284db26f408b408b84560dfc21884e70b8a095c045426b949e085a106c239046a1a320e3c457078505f60be842c836f08d44e641a58a3a09520d1c0390b19063e07a8175872a04520b8c147078505be26c856280470a74011416d855a16420b5c3e71461053e1258786829b0e6c4dd4141823a06da09ac2290115026e1cd809a80d709040354045845a011208cc16b0b3504061bd822681e3013c198401b87be006a075c0410b31030e0b8810081730b1c1ea405d80ba0a42045c381011502c61c0825313a2022a052c5c70a3a161a04dc24709dd01f62e0846080d70e4c24f4069873626f42a1811503a613ba032c07b004a14d202bca0b09dd01560d5807d14f5011e1108a72808b0e0c089403f887a0e2201ec4ab094900ee019816f029d00be17382ed06e1009e1ec80428047008c1e383eb00ce068c290851f13da288413883430515007601083c90345006e01f8a4c80230fec22c400180020532006c011078500060068001007a009c01d88e9008e00bc476801b003a23e402a803100d6011202ac02700020f4402b800d007623a4023803d146a01a4472401d805e00ec2e9401b803a006c43740458096019428f83011442221402a804480af00bc4768027001a00ec47480470002017c01e82cd00ae21bc00e82ff07de23e447e806b87e21614481405784c600bc013800d007623a4023800107a200f400d83ef11fa174c232804311f100be013800d007623a4023804b00020f4401e810d00ae2394017802311d2012c1b2836b006201941f7817502da23f41f9841b0282016c19b84c080d3008c025806507de05d421188fc80af0b0c28b404785320a7c151852480770994061800d801a00c401d88e5056200340188037113600e4466803b11ca00f452a88e08003009c0008047053228d409a4047808e23c2017c2eb0136060c0c7802f1199011e0008057007600dc01e88e5113602bc44280470a71015e0758001004e015c213803d004e23a4025801b00ca14844f689ff00d2069416e82eb05de23b450d88e480d300f40138183031e0c8c466401b821a006a02bc00111f201a405c401b8036015a034c0b10ba5015e011802111ca2334177818f0135000601880570001011645d833111f9000603588e900d200c4022803d11e20aa402d8001003a0194290851f0a562884442803100b6009c1ee800d002201ec18380a5118e109c1fe845d027a04e409b8183011a0b7454d843e814b0fac2da400187d60aa44358a69000221c2034c06b006215f44748069033a051402d813d11e209740188045007a154c032851f094628841f582890232220c43688b900f6029407880f50bd6142208cc031008a00f4032851f14420fac144825d0946148408c888510de22ec03d850d01e20292034c06b00d202e605c88e880d3017c03580cf0aa628ac0188045007a009c21382e10afa23c44728065078e14844f6826f08ba0b741d98068831b12ec19f413591e20acc472406b80ba00c201ec027007a01ac09a814d8886210209ac8f102ba2382035c15507a201ac0558031002204d41f9814d084e28cc524414d91f2055403580ab006201744748057038d04d609a815500d602ac02d8030826b0fdc0aa83d100d602ac018800d027200441088207041a076c5178057029a06ac213846f078502ae01c854e80d7110c420826b119900f6013806b04da05541b7835d0b360a5c16280ab007a099415e82c10186246c0ab88db00720bcc09a40ab82aa0f44522403d852e055416289450886166c0c6836f01560d741b2836b112a0a64136803d0aa609ca162c3f70b1e069c008805b058a0532139c04704e625d201ec59b053202ac1b7836506ba0dac0a7803d017600341af8895128a25d445889331236011c18f8126852f13a41e8815507ee106c2cd8299015609b414b814f007a00e405d801b026a0b7450f82c1099e0ed44448899111e222c44083ed06560d3a1dac047060e018c45289250a420c7c2d7429787a205541fb841b015609b41da85a100ba111425982968b430dbc1b2835d06d616821dac3d102aa0fdc20d884906ca05541fb836b076a0174222829701fe0ce21dac26d02ae02ac1da418d821a063406282cd00760bbc04d44e984da0fdc0aa81d1029a069c0a8800d029e13a41b2836b088a02ac1b7835d0b430ed40ab8883060e16c2274c8db02ae246a1dac90b060e2222136c3d102aa0fdc20d844309a6218a05dc041029d01ae013844300d602ec2d086e881772114366885480d7110c0aa811f029e062c01e800d003601042c78715017601ac30e8839108a20ec42e8855078e132c157802d06520c1c2d9884c80d71c94023806b125622a415880630a4e15ec13682dd09d20ed2035c0470572057444f890700d615ca274c4e912d20574490471582aa00342c780ab0e2a214441f890f02ba253a428c91b02ba258a41fc3030e4b22440ae88888e2b214441c830310b904d60c583dd026a0ed2374c91302b6233a2d0c15d0b411b360ac815d107d168642a815711ad166e1fb859a8a9f0f740c781368887031c02880bd00610f3e1e88a66834b0f64221414f8316))) (q (q (ReplayFast.packedGroup 6 0xbc2145c28b0532004c21080b50076004c240804111590a2e14580b50076215c153893e851702d401d82b9054a213a060c0c10196065a099c5af140102d60648299002600ec05a8041050212042108133127a0a944a84133856a0a8449f40b5816a0aac14d893c816b249c150892880770a641b6835b05160a4c154879b016a00ec06580bf05ee280445440b585320a4c154803300a60994109836d10de030405a807f003204cc0dd85c28267004c1098201026604e41ee819690df0a64145829305521e6c15a88ee8f37058c4968a0111e6032c2d7477582c623ca2d7c01306da0d6c05d889105ed0a4e15c816305160a4c49644119262090447342a98516212c149c3e300450a2e157816305320ac442b80530526008a0b1c3d70b5d004e009816302cf0f84011416382c623aa078c3e301e104fe1ee88f681e323ac011c4e109be0994437401382c60594421816302ce23cc0aa82a90eea1044011889f0802050c09f84e109be0f8c1318a2905520fac0b185a314420a2c194890111f603c418388bd0026221a3bac16311c5008e0b1802311cd1dae3b5879b0eea077c3de45af89c2137c13285ae80470554011426f85ca09ba120c4e109b60902458c4e109ba0042120c18b048122b6456884b054e249a456c29b0562213a454c2af056a24a2263c923098e25e2452c4c50996247a44fc4e109be098c1f183c2913708e41c88a0e84e71374139489783c6155a449c893112e262244cc899054e0adc4d8489993160a844c4488f911e26c415589a8912f0ac44d4489385360a9c4c1488f850a0a844474891831203aa447c9ad053626c2445c2c1137122263dd83490f910486090878e80af0e3c02b44f7849a13da2cfc415059510d610d81e70b3d10b621a842c910b086c2e5415b844a0442011c04b004500760ad801c8e3f087c38f42118422000421781ff032d21ee10f887a910708ac272488181fe28f238fc2290e3d203e40787f506821fba407c3450692203a43dca0d022506ee07081ba90e3165c1d045478a8e0e82437c403078521b63e683410fa90ece10f8a0e852b0ecc14a405780ae0e82435c38f1521218e1c7823b141d217611d816e90b30ddc1ba86ee8e3f08b438f4319843e044a0ddc319037521561bb83730f99209e4df8534903b08ec0d246a9903a0d1c1a586a8903b1abc1a086b6902320741a3834b10212076413834110391f4e10f8aa48f731ee41a687d290a3025c00c41bb837629623e5c23904a9151e2a381148f8f1f2c3e9834b0f8d21364e181ee90931b241a586b0834b08840d283ee908b0e4411c88418742151c08b45798af2045a41fc66703c619b23e5c34706821f2a295c52b09150dbe2a189bd02f206bc124836e90771634513818e907304d44e885348b3f08ec2cf8a808fb70e7454c479d8b8213923c8c2a30229166e124859a8243048437e4787836a072a01fc233007d1df64df85568edb08cc10b459183ce164221fc3dd087d072e11281cb0b191c9621e84f3097205f45084715895a27aa374c4bb13d511a6273856a838711a418c81c28daf126429245b18b621df42d9876c8b631b5c2d985b08daf1f6c0ef879c8a9708ec2a546cd888613c22afc9bd0a860dba0ebc55f03ad174e10d85d28d1b087c12a461d892a0cea080c58d13ba0402290c9cf0a4117e62fc882c839703740e545f988a61d722f5c1bf03b5174e11d85cb83ce094a2d9c1dd03c61e422d8c1e70f6116be1fa83c28a4315ac29045a1837e085a090c1210e61166e4de85430712082c1b7454f8a9e0d9c50b459988fa11b40e34591849e163e4e189d48b1b08941be80dd0221139e1168383139e1704273436f848e0dba0c7c23f031d16162df822689cf01144ed84e68afb0e0c53a8a7080830104528453f84420a4412741cb8a7e072a01cc197032600e45304037807200dc0e745258a4a15a20e3c455038d15c61cd8247022901a612380688ac7091c2fc455d871215a22abc235049d154e18a854f84ea27c2220c3d90881152e2cf84f08a73073c295813684830f74220405b80b614e20eac2410736026c0ea81148a7306ac1fe81508a6b087412a43898736091c4de8543071114ae1f081ce8a4b150c04d4521847609521dac2450769146625781da8a2f0a7429e41a18a96155c0d0450b86ae0c9a274c36906b60c9a260c2e513c506b60bc81ad0325116e1fe845a85d70bac06a84bf845a2712224c2470736112454a435f845a0d7a22ec08108b9129642188e302ba23ca251c3d30785127e076846482b3248c4b6815911bd12760ae886689370fcc25f40f5872a091c03580f50891119606a810888bb095c022444380fa1732218c1ab07fa0146028815084e70934139437f86fe0b8c27344238936127428585ca82e311fc4e484df02e10fbe11084e487db125404d43d58a3215aa0b8c9c909c205c2139c45708aa09ca133c2670a1d0f4614e85688163078c10f80b0876b0e5c53b4393888a0cea1c4c09b0aba04521a7c23b069d0dbe54a89fb0bf10d7e2e089cf070601142738081085e29721aec22104760a5a1a7c5bf0b8e0d0e0348570855b0884156433f83c62652198c0f5072a0c8e12789bf02290bbe08581bb138d0bb61c1822d05d604420a5c14b13190bae4ee8460858b0bac16286fe85d707a40f087b085c301f42a442c583c6) (ReplayFast.packedGroup 6 0x73400688a1108e007c1f182630076138426f804b009e247c1e682fb0b06160418d85270b520a0c03382e9099e28a40b5891c809f0034200889e8067245420088a4805b248c014c4cb12d9005626d84dd0a01004614185af11dd003e006889f080200a400a8013001a010400784810022227c01d836306d22294201833500ea1fca014c3290052004400682bf0b8500a60088029065a0cac08288c88053252419781051181005600683e306120a0c2d784e104c6137c51488fb001a0f8c008833d06120a0c2d78014801f0044007800d002600a41638961017623ca014c309001a004c02082810266120421088f2802f12042104011802e0044078800c802f0044007800d07c6004c05d8023128500460078309001a227c0098285002204cc05d801705fe25c200bc3f105a500461428309001a227c1fb82d3094a004c01d86e4801f0044007884300260034075842f042608040088197002e23ac009800d01d610bc10982010022065c05680c2802f004c00680eb057e02645004011801e0c24006889f02660044163816307e2213c17f885e80230034184813302ce031c169400f80be0c24006889f002e003c3ba802905a60042014c3f111f6005617f88ea801f00341848133113e0f8c00a816307e21054007401580be005200bc05f061200341f184050022005601182d28023003401d801302661294372400f89ba136c280897705fe2532006c00d02c6005402f800f06120b544fa400d801e0c240558029001a00444a1400d8052249c006893f001e0c2400a805f059e02ac01d801305be1b7c0ae890c802b00a40b3884f018e00a44754011831223aa007c0110052059c49f800d87ee004c26f84e107ae0f0c0078a57002e0054006802911d606bc2db4011805200cc0088927116224d2008c033005a013c0088029016a251a008c4e109ba0324008885e809f00cc014804f128e00a405ac79b11d5013e01988b1123a0574132803b0026138426f83e1039a0f0c45983e50b2500ce0168167019200cc014892711d6213c1f383c5007624340ae840d0b4a27b413780c510ed00ce014803312860904475403382c60bc427084dd002200cc120897107ce013c4988013039a0a4c45784c30335013e12080cb099d00ce09f8022805b00a40b3893c805300b4055804f016a00a41548951078e00ec00984e109ba0f8447781890346255c43c82e504de15dc2d580330306109422d895880670f840098137006624440ae8852805300a427084dd07fa1162061c301110d00a617f802d016a02ac0c5896511f60f5c145897105be0f2c01d8013034621f4014826f0aee15ec29685270186154442f40c380260f5c0d1887d06da0d8c1ad83690186060c503889500f602320c5c0b505fe00b4055828b12e20b7c142803b080a0b2c3f5418989c2136c1ee818b088d02d6016892900260bfc180893503522232027c02d009e02ac27084db016a24c41ee84470316239a05ac03b00261b940f5804f005a00ec00984e109be0f5c0c480b5126e0fcc2fa83c2831324a427084df0bda0f0c1f882f8816b0f5c00984e109be02d4009802d009e0f5c49480ab050a062417188750346239a17cc2ff126902d62fa80b50e09062624a836309ba0da419a82f8809f013c06a802d050a00ec00984e109be13a41f08293063e1b842f7818885f31bc424b86ea809f004c0e6804e84df00a4137428b89c2136c21f41eb805a0a14165404f914200b401d801307c20a1427084df06c60da40278335116a0cac26485f30dc61bdc0c4c59f0785013e45384e109ba0bfc4f088b2805b00ec00984df09b6062401683eb07c2073414984e9098612440e2804f078e28640cd85a7114215840f588b5099a22da0f5c28504ba138426f836309ba0da424a832b066a17cc37d85f1145222cc226842303d5013e1f084df0026073401683eb03120a1401d84e106c60da4451890905160cdc45f804f065a16d42f9857f0786123c2008a3903a624da145c3e10026073401d82a90312228c082828505a2212c02585890a3e288442d83cd126d00b6154892d03120a1401d8013039a0a4c27488ab063e1b8401682d083130aa401d801303120a2c496885700960be40e688ab063e042417d89f712cd0a2e14582f989860a4e1f0829285170fac0c4803b00260a2c42588e70f36090449a893102d6168c51083cd0b6a24dc4fb88be85170a2c154828503120b442528241099e00ec009836d06b60f840e681a309d2228417c83a310e50a2e154828503120b4401d801306da0d6c0ae84a510960a2c12083e1039a068c274883d05f220dc1d1c31f05ca1fa20c4c2a90076004c01983e1039a0a4c09b84c3005a10441e383a3113a09040b48189115e22cc434816b00521302208c01300660f8409b8411085e03021d1c01300760aa40e683e1052600b41f584c3078e292c2b9402d898624b4455831f020a23141968513074600b2093c32b0a82049a42dc4e109be17b420083c28f37138426e845b834e116a145c28b10b5133e48c815d10b50bc64b0824111e50aa650482a9082a137c27083d707860bc426784d312f10bc6142836306d2125419583350c890aa61eb82938026137c26d81cd09d2122a145c241108503061098201018102d620a83c2807702d401d829905160a0445640ab80260db41ad82f30156)) (q (ReplayFast.packedGroup 6 0x1446f802b10ce0764263801c805700ac48240ad89be137424d402b8196248c00280b5017205644b680ad12f20fa401540ad8022257427084df017e05a420083c310fe02b44bb83db07ce05b449d402b800a237c1e484cb081e16944ff802b020e22da05cc0b5017e046405640b592ba02d4155893a816b257405a817306da0d6c05c82a1129a0f3c05f82f6816b0ad44b640ad92e6257400288df04260db4100835b05ee21fc0cc82e3030e1c8201bc2c1022500d6008824903722724177810d042200dc0a280188053082c0fe81ce804300440488850803f00441ee8042802f0c343f540158722088c11c8a0e8023194c014802104ca09a400885e1068e0d2c2ed85d9073a0cdc07581030185004632980290042005400f83910c2a0de400b801101aa26e44e7859707420c2405a40118ca600a401080c50186004200ac653072200a4010861504ca09a4078839d066e03b44db89bd0ad2165400a8035061209041d04015802a194c01480210c2a18ac09386088053194c30a826502c60734014818904c6005431585d706960304310853d015a031406a89b8815b06240748015018602b2137c3b50b92284a131c263031200a43298345068e18aa131c653031200a4311834d0c9106263298379031109061bc86528313194c30a81cd02c6098c18483a10b2a26f42a181890c2a194c0e6816304c60c241d085950a8621ac2ce851d137a00a412089b7065e1924264803a848300a412081cc84c700a401a42418bc2125c2ed4029805215a430a81a3039900a63298615002e09940e6854310d612544de8241136e03b419d8029065e192a120c2410c2a194c0e68543137a058c0c442418ca6005c2f1802988f200a20f5c21b1515073630a865306f2087c0e680750bca194c30a826504c60b34184889a839b18c430a85e50ca60c3409941a981aa222a0d1c23b0d19066e28e8126832715a4552418d8a0a00fa0c5c179035e06aa060c9bd0a8626dc0608a90831309945488495067603b44db85de8077087c01d40c587720f04062401f803e0d2c1a0864882cf157c4f340b78426059a018c0b7015e00c20b5c2390a69059e002819282c70e3c1c885e4816b02d401ac26504c60b341de83b904ca098c01a82ca82bb08e4346413f83ba086c3be818e82670de409f404f86ee04ca010c04f002e191432c8479004104fe10f889a826f13fc01f41338442226a078c39d04ca09a4078412783c607ba082c30b074103c607f818c81d7005c2f140df93862a92066c1b904961462062c48d0187098c1348387064d0306076861c817707940f7404981da26da008c619002218f41a5865d0682192c027866104760e3c26c82651102183400a862d009217dc0f0837304c6087c2ab85690ad6150c4e784f113720c7418f8565060a267a008c01109021972008c26504c60d1c32580e9002203fc07685e30c1a087c4db89bf112d02d600a8626815b005c3164015816a02ec00a8299077a0ee429880ac81770a641de83b904ca0a6c15782ab016a02ec06040b581920052056c26504c602b44d282b5134502b615282a1135500561318265002a02d414c83bd015902d615382b90562269200ac01504c6099414c83bd05360abc4c380ad8832224a00ac263002a25f2027c39d009d0056066801480670e4411f8546802f098c1328033015a02d400b80bb0556005415a89a502e6265a05dc01504ca098c4d182af135e05cc4cd40b5802e005413182a105360a944d581731331005600a826504c602d2056c03304ca005c056829901660ef41dc80bb05560abc14d80c1883a26ba05dc26504c6223c14c83bd077202ec4d182a51356134c20f40bb85320ee4132826305420ad44c789a50b7a0c0c4d340ad8066005c1328263015a02d605a897f0542260205ac2ab05362612056c033002e0056158801480f3046c08e81f6806700cc184822d0706177c44d861480bf06cc0948194809f0994134827680970e0c020404984ca098c20b807905a1005e00b8383006601061c680aa802f005c313403b8476094a01ac079083500ce1df83bd07720f0413840298c8a00861a08636803f18d41a3863a802f0c24132826300ea0b3200ac26504c60adc15389a28027012401082c880230c542858a7c801f199420486c2801b20a437e84090fed0016006800f002a001418d8010800b0054007800d113e00141fb8950800b0054007800d113e00141fe8958800b003c00a88ef001e005400981cd114e005c0068041038a00ec44880bb10f2255c012816b0b4a16a4299849301be00140688063118604144294017801e0054006889f12221324265895b07e6254200ac013001a01041f184df09b6007c261848b0052005400b802c8053003400f889f058600cc00682c3003e130c00a8028803f003402782bb009e00d4025801f0026003402081cd001e227c01d805f06220a0a02fc1c509b6137418d848104ea017c37f870d0e1621641c780ab8742019e03e859680bf057441e884f024e1004430404f806a012c00f8013001a010401d828109021b9c00a849c8097004c0068041039a227c26f820109b61374107804b050214ac16184010a061352025c013001a0104240800d113e00541fb896c803f003444f8035003e0fdc48a40358026003407580350181007e00683e3003e008c486401f8026) (ReplayFast.packedGroup 6 0x225c14b84bb0c15001e001815d00a60ca4328839106f2098412f81d70a7a273c4de85650ad6045412980ed000e07ca0ebc65106f2044406a8003001201d415181d6801300240d186510c5e187c27f834b0c5107ce0ae81f3018e23fa0f9c651035204220ebc00302ba19444db89bd0ad21f2a004c1a30ca20d241a6863f09fe18e2003c1a3075e002400383ab0992074c15484a082bb068c32882950549054e2cb89cf0b2a26f432889b7137203b410440038ca20e441bc800304be09841aa851d02ba184a001c25d1296096c49c80530ca2001c00183ab074e054c1528297142a075c31c8349051e18a20ebc25d1296096c49c81f503e619441a6834b0c3e182c15e812703c625ac2b484c503ad0a5e0d186510556197a0a9c25d1296096c49c81a30ca2001c00183ab074e130c0a9863f069218bc147c075057a219414c896a82a709744a587a7142a09340a940538ca20ac414b865105620ad415982af06f2226c328829b054213fc12d893904ba252c0298865000e000c15b8063092616a412e894b04b624e41d583a7081625ac1fa82bd051d014e03a8052856b0acc328839106f2098412f83550a3a1f2c32882b1052d0ace32882b1043e0a5a150c1a305421942158c4790caa0abe32183470ca10a2e2ac85c508c2195a0d1c65104c2097c288856b034619441c7837904c2097c2888597074215242e6828b0ba90aae1a5863e842712c4253802a83bf01d413a831105a9072e10f8330825b137427d812d03f2084c1b8842913dd06d60da81df03950aa629d80f6854f0c442a742998532018a152c6170696183a150c64d068218fa14dc29b0c8e0d2c319429b868e0d0431c4299892628fa14bc6110682183a142c28509e10a5627f861a852710f41928a5a80a7014c14a833c85172a54142c3030ac50a0e061801904fa0c9a140c9d503ce213213cc2791539053e0dc814e83e309d40f84267835e099a13fc221154908664de854d0ad2174455284c91521082606a820780ea0422011c3ff004507c61c282ed08c203542e2845d0825070611d822106ee094c26489d910d506161a586b2806f07c40c28036835b08dc507418b87b210a4015417387a2161a096c20706ca13ea085c12d0359041e068804d0a1102e625481c103b5023e08580bf0421011e11d838f0d99009e09d86dd004e011c04781af04ce04ec383408f849205140b9813b011e02e407681db095e1c1205cc23907320822047c2490316112c04784431529023e09d8708808f04ec3324027827602e43328249035e05e40a28173015a023c10882170432062c013844b04ce04ec11c8281050609fc36a85e70bd20e6c278844907120e0c2e8853d0b7e04442a6804701a2158c026810685071b4c387855d0ba50a0611c8249035e05e40a28173015a023c10882170432062c013826702760a0436981e707320c8c07681db09761be41a3870085031b4413fc2390b2102e609d86dc811f09240d78179028a05cc05680bf0216085c10c8095011e0264040818b004e099c09d86650dba02e437786d30702044c29e82390492098c2cd81e70e1e1c2c07c85188173051436881010de6038c18b80f9017102b612484df09ba062c27089df015905ce12481fb037e070405f817284cf09240bc814509b608cc13380bf02161682133c23309b609240bc8211140605ca013c22f004d08f61ce84ad09fe093427c4201873a080200bc30b002d080607f86e88197081406540b7840202da0bec43902f9068611e81a08427136c1334011802200fa065c213019509de1ce84fd030205ea139c39d02f613e2138c233087a29e2135c4db0ed909a6126821684cb02bc0c84263870221ea120c21f01ba222a113c21f1115088e10f83810221083e10f8239052d08261708114836f08840db84e483fb0ddc06fc22103ce037c11341ef86ee0fba0f6c21f03b30e441bc825310f615a42b78081137a159c08b83a1013a0c2406741d1871e13c20e7c5690a69073613f8326838f07740f74199873a1c520c4c4b902d905960ee878680b30fd402c4043808606aa013c03509be009c05b405182ca01420c3c237107106060c0842c82f712e425a802a803f05e400f417382f2062c0d7801f93a6007c0c8403b843e0f5401d4171937a26da0b6c39d09e905a6119846b08ee27bc0b1c437005500b61fc89ef084e00b20acc42707f600aa0abc4670642124208cc2210f95041e2e685d1139e153408b8065897e0194022401180221c92081c011038d03c6008859881d7004413940cb802209aa062c01102e101560088054807b004401e40438022010a013c011004d030e00889f28183004454d40bf80222a2205cc01111a902d6008817a815b0044514405d80222842016c0110a1d00ae00883c28033004400c402380a6291a00ec51d03ba155a009c01309b613742814013800a237c016896d0026008c015886713ea00744a6402d8022138426f80b88047248c261802d015a13244bc4013817e00b40158867017e25b405a894d0046001446f892302ae07441ef893b05660174194820909b6137410780ff1196076c00984b30a4620043ff856113f207b41a88377103902fe05a894d07a6008a05ac01109c2137c05a896d01730fdc25140b5850a001446f802b10ce137c1b1820909ba083c1b480b503b6007426184bc816b)))) (q (q (ReplayFast.packedGroup 6 0x48e414812b03d2064c3d740d18ad2018e0ac82728017193c35e875d00161bf2016c21f05bd002e10f839b0476136412a85210ad215ac2b682cf044626f42a18555010a02242b88117152a026c068804d00061144227819f0312002c28f81f7005a118c0d18141024607940b0815f080e018a072c01f00e6039409d86bd0f5e0e6c1c0821f025611ec3c781dd0076127c15f412b83ea20a2072c01f0d7a09bc3ae403d89fe00f202ac23302f2274c12684dd05de015422b8455018100c611c803081bf06bc0bc82b280c305b403040af81c2039400c401f8fb202bc1c0812b105a1af41cc81690eba007c3d7824d035e137441580df03321e3c11782ef04fe078437e813d055d066610f81dd02020afc0e5881301da066440f40df835e20a417880df04fe08bc3c7401f8d7a20ac11c84dd056e1e3c13e8829003e07ae0f2813b0df905a60b9882a817f12bc12681af02f202e40ed810303f606fc05f401f895e09340d78239043e094c13182bf0ad2020407689bd0172076c08b81fb013a007c546412b8e62022c41540af815e1f62075c0ed013a0ce42798a8c815f03ac4164031846606bc0bc8267018a027405780a9014e00c43c981170322097c4de80190ad204ac0f5870281d70ba435e80eb09fe11e423d88130f1e163429e89bd14261d740ea8a970f5e20ec40f40eb8d7a0e6426d882902d209340ea82f10f5e06bc0bc82390466087c26d825304c60afc171856b010203b440f89cf13a6085c1ce80eb086e1e3c0bd858d13d6204a0b4c8290d7a08e410f875d142615244de89cf0ad20b3c111808101aa094437e8029110a1e3a01ec24d02d20d5c54c84f908aa00f2178c1af02f216c416282ef056704f415941d5835e05e4126823304ce02bc054803113a607540a3816285d7040c54c42e98e621af411c88388253079c2bc4029836604a401442e58e7e1d7c33982e383c6072a08ecaa504a608dc339411b823604741d2412582ee0492128c1e904a109fe234827e83270dbc0c942df8b1a079450642db8dae174a168c1af13a50b3e1c0831883eb12640fa425f82f2092412f42cb85aa0fd4166406581a2019215bc1af006909f60f3853e842b0c2c15b413182fe04c201bc23b039e08841a7802d006e138a062c0c5042a00d20e0c221150e070212cc259112d00864ea85bf137a15c4010856284e726f42b880ed072504c61248a2c8217029c0548018807309341ce8a9908aa09cc27c84b508ae136c0bc81af046603ac0b1810b007103ae12681af02f20bbc0758001042210bc04a851b00aa04c4239810281d709340d7817901d6297428d8095026209f2003c22d06ea001a164c55f0b0902fe05f8216858f114c186816e820b0e344f48104855f04a405f82af00bd09e61c3827885870e3408241cb847e072a082c37502090b061178a8e854308e4150415787be055a15fc239064500d61178034857b08dc11d82390ced0aee11b82390ce9096612c8a6e85730c2c3e042b784860a9215ac2370a69066e0cd859c856702fc4e5427b870a09ec19342b186660422014c02913950abe1ec82ae83870dac0e140fb81f60422157ca230329073623e81cc842f065c1ee819083870da40e182168557145c2c642a98fba0d2c3e442a581460a2a151c28908de0a8a075c39d086e10ec075817b09f906a610f81a880e301c408442a388fe040a150c23b046a1a5214dc48508e609da14cc0d50aa509de0818276852f0bac2a942958f9e16343c140b58f9e1e0c08087e6812702d40498018851f26d41d0426989ba05e4134428b8722210213ec0eb00a909b64fa888084d708ec2ca83430b3902d605a801884c31d5c1a58762842701fc1b082db042502d605a85ba84bb03fc52f40fd81fa097212fc1bf04d5097607d801884b7121c410834b101900f623b803c841300f427b416989fe11dc0b4846b020612ac27b41ff891e002a0b1c43b02c507d62928126803b167410d801c83e7089408941d7845a1e720eac4df1405041e11d82390d75000e001810680cb000c032400b8006002a0d1c00307610626001851482db000c286415d861207c20acc54307d9054e1e88254825b027413680f78b7e07ba029c239104e284a027c13513d20412016c24709b226f42a181d50749008e1cd8247043609542b4854309e226f42b18303009d0086001804d13aa0bb42e280d101b2095c07b80450b9e14da004c385004209f420940078a7a16542df804506fe0e82001c5dd000e135c0018656800f000c328839106f2098412f828a8007014c0018315070e001c004839d00460f640a98471005a05b40c4812c805b00b40ac833482a70e740fc81ff09f62a841394023873a0c541c384db13de120c0fc81ff04e62a7c27d40078346196c309823900a6000c0038153004626f42b485cb112e08040ae40238ca20de40a98053073a08e40018315070e26dc07689eb14fa075c2e5856b139e044406a8327004604220ebc4870c0d0576243860282a713fc32a40098346196a003c21f044a121c302400380060024003821f02b90026001823902b9001e00180530ca20e441bc815d001201d40a983a10612001c0f980ed066626dc16989bd09a215a40eb865483e719441bc8003001201d40f98465022107ce0038053000605740d189cf0ad6075c32a84ad0cb5075e32884c30696) (q (ReplayFast.packedGroup 6 0xd0411483910fbe208c41a8239041a1ed41358161074100b60ac81df01361f2411c81cf103600dc01687aa81370d041a4809b0372092410687d1104a08e41c481ce81370a441708443011605ac28187c10f761f843cf831101362a542b1857103a60c0c4d041df83be20641a082a31045077e0ef823902d906a60d4810883bf1f241a082a30fa1056610d81df049609441548239039e20cc2a18037013605643d9425186961f240e0881a8437086c125c24b102e0d04410424b86960d1c406421b829e077c10d87b304470d2c3d5421b847e05b4154402d837200b2106c4b304b907de1a083470e55065e37a834b0e19054640886a906820d1c07a87ac826311140fb8150815f0514057810d026105260a480ae8087137412682ef045e06bc04c8043042209a2021c22f02f206bc04c80a7025e065c10b804300310826150853482ff0b2c50282d4814f05fc05382d9012201fa101c311142d010e054804283ef100419d405180a2033a088c22906f20442097c1af02f208bc09741ef84de202a0f5c34b06921fe20efc831069620620edc4530d8d074614882b483970dd410a41bf85c2284a0dac30b0dd9068e10f82270266095406a8017009301242b440f7831203dc0d1801f034611ec14f86c483471a6c23d8a1301e615220ccc26f0fc103de0c481990722090c0d187d1104219041bc821f04b603dc41141a3831206640d1801f036906f63fd8553101106d60c482430fbe1f741bb834b0f920d343dd8297035b0ae415241a38332062400f87dd0696121c3e441998d6a06240cc85070d3608dc36186c506f207043638a150d1e078c29f419f85861a920ccc48703271b0c1a586ac831b0c34350416182c214d20c4c1690e7906060f081ca82d305a433a820f0e9105b6148853482d3048423d876482cb09ac1d0815314d905860a98568809326f4024820682bf0c341d04121824219d40af820f0e95057e090867507220ddc2ff87490472088407bc0f7069626f44db811700ca05562a285c703dd019602680650221054e1c889bd0283150c142412b8ec60d1c3ad412389d605aa090c765090e098208ec099019d040e3dc8347068a1ef2079c07d0fbd03c617e81d081df0c3443840e5862207c206dc21f06f206b2068c0f10511027e1c28282802300443ec408f849612bc02fc0f90bd500463c78011001620aa018ca1704ea0b5c22082f4805b09241c44011843600442c78254802308e435e400d89b606bc13389c90152023a005c0110062002c02f847908f600341198099087a0b4404f826f0e8e1cec367802d0ea9027e34c86630d021aac016c23b0059017e006847708d608cc04c843d05a213b422f817d005611e423d8143001a08cc04c843d05a21af43ec878f023a204a018c01109da00340c6800a80231f64018800d04660044005847b013210f401f847905a213fc40a86c1023a1e4a008c03100161af410f800d0466026421e82d100221ec43af80d10b66017c1624011843e003401f85050466026421e82d105ba08340c180e50bfa1cfc172839903c6049c09182bf0ad215ac07689bd139e045c04f80110eaa0df418c811101b6000c5324011873a0042072c21f001a08cc04c843d05a2039402f82c501a103960068233013210f416880ee802300444f5403181e60034005847b007e11e427f86c10f260e6401880e481e703cc10f800d105e1afc0ea823902a61d7a079c00b0d7a003401f84c30a0a07543ae800d007e130c28281d5087a026410f80ef00be03440f486fc81df087c06881e70f1d030618882930a9d02e60df80e31505021e07f82f50b16076a006c00d0fb101de241814080c301dc18880ce801b1af405c87af001a20b439880c10f1e01840f1816480c31cc400680b90f5e20b4060878f01ea207c243881306fa0e6c11d815f043a193c2ab82bf10f615a407680f301de021c04185430136125419d80610889030616d882903ba08742ab856b139e163423c88128173057c124800d105a08ec398821d0d7a02e40dc847b071204ec414856904a21bf205cc6bd025620140af800d105a1cc43c781eb043a0304414839b04921f4c2a582bf0ad6112c07689cf030202e40a3858d0056120c40940c18736174c2a5856b0896273c2c68155102500360af8731043a04ac402800d0f5e1af40b482350fa604f441485690ad626f44e7818f103e0a6c081878f036a204a006c6bd025620140af8239027a20a4398821d01821e3c0f3824f0ad615b44e785550b1a204c09d86fd024200340b0416983ba078c3c7816588f620a20afc6bd0e621d7411b81cf053a1d72060c4850181056624a825c82ab06040a3805c82070e740aa80d502220d4c08a80ed0205055618a827b028311c413b410393d612d42418276818311cc0818181028e0302006c40503be003209ec4ff08ee04f42358103030200aa09ec3bb08ae0822030c15500e606c4030897a82570b74005412381a21d6208ec1650b1a145c39f40e58ec20aac40a40d187a20472052c2030087082c0de80428017002c402401f843e08e40a9400b8fb21af400f800b014a20ac068822102761ebc1a7846081c3037c07082c0814b002c1c0882b0eba02941f7400b8fb2007c072800b0d7a034610f86fd047620e439881230f5e03d40f0855701a2207a091c123035e03140c981e50f1d) (ReplayFast.packedGroup 6 0xe4405083790012005439a80e500ce057c391401580561c5c05380770e6e048c065872d0e3203641368723069a1cca004c0c70142005403b800900be208c072803080bf093418a839d0402034428387db09f211540bd827b01aa044417689cf0ad60592018c7f106f20e4409e88228013029c08c8347027e00240728311006220c43da8097095e017a004c13f068a0de405383910ff601ac3d28067095e023c1d0805f028a0c24073800880ef11e403b802300ea09d418885750599008e0358821069a1fc200ac0a7004603fc00a80e501b2208a09ec06702bd03fe01180a70232087c11c801500ea09d4188847901b20b2c16a882107a6106c0f381b103b1005601180a7023200543f887fd062a032c3d280ff0172051404f4015814e04641bc830d0029008e053811906f208e41a383450246008c03a827501ca0c4401882d51062020420b887b03ca1c1a011c7fd00461fea091c347024601d413a831108f20b2c16a883307a6032c20d813b0f65048e1a2834708f21fe208cc379072200ac09183a102321e3406c830d0f0904661a383450f2a1e1407284790f2d036603a82750622154c166828d0185031e05080d90cd60aec1bc8839044e1a9406a80c7034a1b12063c0c70d6a154c23c81038d4203c61a686c281b3028401586830cd603643528135139e03be2cb819e81b30de406c86c503ae040a06cc0c70d6a0de403b86c708f21b0c0f3834d00760a6435040c7868e11e436140bb8486028c186828a8143028405d87c900561a6c3bf82ab0e91028605d80a10f920de401580d9139e165c34d8391018d036607780f0814302ec3e480bb06f21a6c1c8802b0efe0aa42c681010a7a273c3ef89bd0b2e04f41d087e1048e0502041c0cb09b2087c1bc823907220ad42908569044e044c4de85430236036406b8083136e045c277832f014207fc51c40cb843e071c04d8568817702ec065815302321ca20a9c0bb0196046411c8827047226dc0768133044e0c3406a82070fd9046611c8240819700ac38b802b01961e2c11c834106961e343ca8053031208f40b68796819700ac3c5821f06f200ac0328798817700ac34186ad0b1a273c2b5866b0176032a032c06510c5040e2b580bb838e02ec332813b0d1d03c62c6871281df04d408887bf01ba1dda065c2b50ce9017e0a2824900be0062035c34700d5022e1c2837105b2027a035c3450ff1019611d838f09b2087c1b9822704aa0c742b485650a8603c2016c06b0fa100ae0168481038a00ac07b83410d5a022c0e2802b01ee0d040328169005a0e2c194871f090203bc06587c881df090c436880f056a089c03a856901aa26f43c840cb856a2744065408b838a00b401580f706821204394406588f600b60e2802b005a046407b402d86f2071401580f7068e01940b4802d065203bc08181d10115040e1a380530fc5022e081808b01ca1f0a077c1c5005603dc1a3806502d2090c016831b07161ce411680bd817a1182032c487005b071401580f706521aa40e2802b02d203dc194802d00a61f1a016c1c5005607dc07b402b805a1204016806506f2054c0b080ef0056056436486b701160e2c353807d0b2e0d141d0815d0d45056601680ef005601940574155868e1ae2077c06501de02bc36140ef82c2054c1bc8065005a03a40aa86c901161a9c2a981d7071a03bc351415580ca1a3c0a981550a0e00b410f8065024e09642b585c1091211d423081590d9505860a98155005a0194337866d02d600ac0b0416b86f220fc0db866682c30d1c334415580ca1a6a08cc3470d850196016848100c9031e15c83a0817b16fc2e289bd04ae064a032c02d038a02f4063848700ca087c18d811910620d1c411406586f2087c11c8391038a0c6c0b084e502aa01942df41618e5e0d1c39c40c7817a00b41c8848706f2031c1d0816b02060c240f882b8818f00b4243871d06f2165c2e088830fbd02f60e2802d01d20c6c243802b0372087c05e80c702330554065c37704720e440e7806580ca05c2063c239106220e41a681bc817b087c11c837902c226dc39a839104720c6c08c80b38ad215ac4e78064805706ec0748249028a03fc12e8147021212dc24480bd00de031c05980cb005600640d5842b00fd06e60e2802d090e0de41c8831b0e3a1f7c11588830b7e17144de82570f3e08fc0c9c11500cb26f426b8117023601920b5c7d5068e1f8a0b2c7b5024e20c20b0c9bd0ad20ab439c81270e3505661ce82ea82a7121c01640718f4603d41a087ce805b00b423d8070820f01cc218407180e21ccc1a5872881631ab41a086b480e300b423d8071032502be1a386b480e300b423d807081370e441bc826b074208e40a94071813608740588391005a08c426d8071102e206c10c834d03ea26dc3f687ab01da01d4057810880e3026c058802d0462136c1a5834103d620cc41081070f6606e407f813b015e01c429c410786f208e410e839102c9013e02787c0816300b423d809b0472041c40b8347101a053c14d87ab0162200a083c379005a11ec1c8834b0682208414d8807026a273c2cb828e813700b423d82a8805b00b4335809b041e00b438e409b8e6a00b601686c5005a1ab4016809b06960d0436181590d2e0a44083853482b3083414882090d35026e356819306820a8c35a402d86f200b40ac81df1032))) (q (q (ReplayFast.packedGroup 6 0x8c01f84dd049a00ec026809501d20bbc08580df00b60422026c6870cf2039409384eb005500ee01f8009040200ec1a3867e807f00240d78379009a08bc01d803f024e1a540e08692807f15a42b5854309ce01545378692807702540d780a1021602b401a4023803a121c341401d8d360de40f3834b004600ec283803f003a1ac40db868a80c306bc03a8099014e03cc02c8060803b008c01d8507007e003c057806b003900fe50a828102a900ee011837902361b1a011c009003e05e40d782710046075400ec68f003a067a011c505001208cc1a581e7044a071400f8179035e003c1bc86c70d5a08ec21a825900760e1c43d86b50d1e03544f7808104f204ec53f4021900e20c40f88101102d007e011810d01fe008400f800f0012072c40383410132205c07482a68047007c3ca801f00461f74010801f001e0de400480a3037e284c0e58845106215244038309139e10f42c68a5b04ea205a011c01f0ec50086361801f804200fc0118189003e1dfa042c0cf013a2702028c34b0cf900fe05e8021807e0214007802106960894004808f0366014405287c880a3090c007807506f203cc02881ac814b028c052408f869601d402f87c9011e0d1c05d831100d607c43ea40bb87220de402982b913ca2752047c009011e0264060408f80ea017c0474085801e00fc03a808506961d5c01f8749001e01d400481b301e60052042c74900bf08e4042403f801e19d434d834b0d5a0de411b88850ad6273c0ad80d50ade159c0f3887b01020a9c0cf4021817600840c4834701fe09bc3cc40218176031c02f87e10176031c1a3805f0a0a00240638379004200fc15c816f08a61d2202fc2250722003c03a81e700bd02ee05d80bd8d060d1c07b40bb817a1a6c05d827d0d8902ee05d80bd857a1a7c122867081771414004803f06f202ec1c682b9074216542a1869f09e2114c33840bb910a15bc2b3819e804309bc2fd80210e9902160f381ec809b1a1c0e0868880470d1c07f400f801e1fe40078085009a02ec35080230f760e441bc821f04721fec1a580bc80471a843dd834b044a00241268179035e08e40f380a5004607b404e81068177013400780850d420e440048179035e0de40ea800104e2005c1d0859d0a3a1dac3e987ba814b0e4411c8128810b003c3fc800f010a0d1c07f8784810b003c3a887bb0206014612182250722079c0518578804707f41a387ef04021fd2007c34d001e0e341bc813d1061003e1a6800f0046013c00480bb009a0e340bc81af06f208cc0008271010a0c4c0af828b0b2e02744e78a8d08ae0144040831903e61e02028c179035e01440c84023801202ec02681d50a0e2854011404f847e08e43d0400f809a002405d834d061a0e340d783790742165c007868500020292007c04d01760d34004838d06f20c341d0859d0a3a1a741a481c70d22075409d804f0a0e1084007828713ea26ca078c77f024e1dba06bc1c90f3d02ee078834d06f202ec3b1404f8d6e0804357404d809e1ff402787f90a0a013c06b800906f21eec350821f04b2070411d87a50ff6003402640d7809e1ff402787f9009e1d0c282800901ae0d1c07f804d868e18943dd8785004201343fd803f0fd5035e350804f809e035a090c38f06f2059a027c04f069a00241c783790fba1b0c10f815f0b2a09ac1b787b282371a6c0e086c482330034341404f809e035e1a68832809f0d343ee83790d86013c1868118811327543ef4085861e201a026c1f506f20d1c10f838f09b2079c2e9887b00760afc2bc8569010a022406b804d1472046c0ff4119844a0de444d409b801205e42af836f03f2139c3f187b7043e026a052c6c906be1a1202ac6cb06be1a22027c04f0311000626e81af049a02541778055021610bc21d80a50002271a063c239018d025604a812e82230ca407b410d838a0482082c183001103fe0e280f681f30e6c10c40d986f60692010c57d0041016603a827501b20b3402c82d481e70c4413a817e80e301c43eb40e790aa1392071c781068e1dea068c7cd06961f8a065c77906961e02063c24704861d3a05cc1890b1a1d12050c0f90171025e4e7807d0b1a1ac2048c30d0d5a0a9c35040538f8a08543a6404f848a0b1a015c2c30cf50026004802b009e014c3a4808f83961f02029c04f00560024050874900a60de43e8808b00d602ec3dd408b83321d22027c02b0722002405083790e3a013c1bc80a700a61f4406c80838f760d343ee830d0742165c23c80f280a70d1c1a287dd0f7611e407287de80571a6c004c0a1018e00241bc802b0e22014c39b8083042a1c9a041c37901061cb403580bb0e45020e1a383450e661c8c23c80e50e69014e13787108057028406380090056020c0458053011d022e0458097012201ac029875a812f0d34029837907221d8c18684790742019c3b2408b868a0ca404880e500a6022c095409180a61d42041c083011e061c0f7408f8ea6041409a4083870a023c041809701b209d4188809105b20bca04bc08f00ee0d3404b40838eb61e340418824812f014c0c487630eb61d9c13680cb0e81023e1a3834500ee03940298763011711e43b240778ffa09bc3a8406b80ea0c4413a82cd09ba0c541ce855301b20a34071810d0115002606380090029017e15f80ed035100c64da8132802b08e40d14009818e) (ReplayFast.packedGroup 6 0x340d7801d013204cc184801300ea0212009c20f001206bc0bc82710266029c04c8009035e087c1c88001101e09b4009807300da01bc07e813080270c2411c8084801b001c0068239043e089c12a80d50091003600380210265001600380010012004c18a8027035e05e400280990902029c0998309001a01cc036806f013e030c53080fd01a607ec0c8400d814e0c5406780a9013e030c07d4005804e004c0008007000a0c2400f8503001a005c03984170b72006c16982b109a9001600f80048027001c00f839f0012007404c8027035e029c108850300320c24009807500b2033a009c39f001202640d7821100320c240008481014e007c4fa801300e604ec44c87fd0fe203d43d240138026002404c821100320c24000847d00562264011878480570264108838500da01bc061813911a6065417381568047226401186e4804f002400e8099000e08e40998227004e03541534027800e008618680768033002404c82dd0472087c1c88379020a21141d0809d0b2a165c4de89cf136e0c644dc80ed00f60354012808d0212081c294852f00da01bc0648013000616b404988d3075a0ea403c8317005e10cc4aa4005801205e4000823907220de442283a1013a16542cb89bd139e26dc18c89b901da020406a8109040e01cc036806f090201f4010807f00320284002879680430d9c1ac81cc803b0054003400d802e01d411c8009035e07b400081b50046078418587a9018a1e22003c009000e06bc006869b001200040108137071a0072010c21f001202641bc838d057a0ecc363822700ca0354048400f80ea0c4413a820305ea0b2c236818a801b1a6c0048007035e0032003c69b000e0084013800902f209c43628099005601d418880cf001e02c434180950376042a015c38d00120de40c683a10b2e139c1178683012e165a013c00902f209c4362837901ca06340204021800e008403e80ee804300843628001001200f410f819f0d5a165c2ce89cf0a3a163408c82a10d1e094c0f0866501c21a0a010c6c5003f11e40004007800e1a6c1c680090002003409b801d8cea036c0c6800f0d8a1a0c07281110161003e362810101ca1ab2006c38d06f219d411b86a506160eca003c69b071a0024003809900020de410f82bd0cea076c363885d0a9613c42e689cf001a26e434180f701aa0d04048400d86f219d40ed86c710ba0c2422f817d0132011c36281dd03ca09c423c843d0d1e199410582050162050c04340078d360de433a81db0d8e217418586a4800b087c2ce80670a3a071c12981e50db5000600680010012007c0078005000e0b7418880430041001e00089b500021f74099801c800b00340008009003e06bc0078075000e0b7404c8311014e018406780a900420254002801903760544410402180421e52003c001003a00c40068001003a0e44004801f035e1f0c3f187e5000e0b0c04d8596804708e40f281ec801b0034004801f02f206bc1388001003a013c1c88379136a0e843ee801d0b2a26f41c8811501da165c4e7800f00ea11944dc400d8012007c0bc81af04e2000400e837903aa092413389b5013a048442287e4800300741c88009003e06bc1bc8001001a008c013822f00860ae41d0859709ce1f7a013c001004e008c00e800f0fbe0d2c015831103e21f22015c39106f20ae41d085970b3a170428e89d501e1009e011801f0012000400e800f000a009c1888061076d009e3bf837907220ae41d085970b820222011c01d0012007c0d7800f00ea08e40f681e303d2008c01c800f00ea0074004801f035e00aa011c00f00ea0074004801f035e08e40f681e900be00041c8813b000a009c09686d2801b000400680230fc200741bc800d0002008c3cf823f0012007c0d7800f00ea12640a68057013a0c2408e82b880470074004801f035e003c03a83790472017c0f681e303d2008c01cc0e10db1008e3b881c10ee50036000801d0012007c0bc81af001e01d4124813b000a003401180f305720e441bc83a10242165c3c189d70fcd008e05a802306961de2011c37905920342006c3790472017c0f681e90daa07043694001803a002400f8179035e0de41198271001a093400081d500760ae4011876901c608fc019839d0072070c075828a804700741bc8391003e002400681af02f209c401d82b90742165c2ad89cf03aa08cc11280228077002400f800d03aa003c0d78001003a01d4015c23900be07b40f1876e801b002400f8179035e09c4006801d07220de401582b9074216542a1879f14de1f82015c00f00ea0074004801f035e08e40f681e3001a00ec111400d807600ac00e83910012007c0d7800f00ea04ec0068267013a032c10f823903da045c0f480f9032d00ee01580090466007400f8387090e14144f7843700ba051c3cc877f03ea1dba015c009003e06bc00e800f00ea0d2c02f87c9001e01d4004801f035e007402f817904e208cc1c3850513de10dc02e8147044a0e441bc82b90742165c4e7855b0047044c0408191023e035a00ec6c30d360074004801f035e008c0158051045e001401d81270ad6139c424403b86961a2a002c22f02f206bc01a800504ca02b2015c01d0012007c0bc81af04e200ec0ea80010056066c33c403b80460074004801f0232087c34782590309008e00e8009003e05e40d7800f00ea)) (q (ReplayFast.packedGroup 5 0xaa003c01d000a00bc0ce801b0006005400682350062073a002c003002a003411a800b0026004400280070002008c110801d04aa005e00180150ad226f40c782a3003d004e0068003002a004c283833e800f0034003801d002200140198003002a006401184bf008a03540408029003605dc01280a30341001e0018015001e0784542814b000e0c1c4c94011838a0022000c01100020064011800d04420074001801507060d3c01b84e30042006c2178069005e02dc2b4802680030004051801c800300040ce80110016140c22f8397024a2674017801a80030674000400380120034011800306ba0042001c00d0046053c00e801f0472000c06680ed05c205d2001c023003a053c00f8395001a071400980170636000c0f4800f027600b2019c53d006326f4012402f835e0074011800d005b05cc00c4021847614fa00bc01d0472002c00b80d9004100ae00e801f002a00340c0800e804f009c00280e1006a003c0f08014804f071c0f280150276003a012ca130031008e0058020800300042fc400b8002002a010c0011055007e000881e803b000435e401b80021cc200cc0010eb9005e0008812802b00043d74013800220a2008c0011059003e00086fc801b00043ec400980020042003c44513210016000878e800708e41c1821f0fa602cc15f4001801a00240028179035e000c0038001013209c400780750622033c04e801300861f7c3e481010efd004e3ef87e105c2158a000c00d0006001c1c8837905720e842cb85c100021f7c11680e6800300040078075000e0e441bc800305720e842cb89cf001a00240028179035e08cc01e8013052a0254062879f00e200cc23781bb01da042c08480d5021e020410b82d1042605240b14013800e0e441bc800305720e842cb89cf0b2a150c0068009000a0dbc3e4879f0b1a00b403180e10efd003e0018889001b00040048013001a0264007400d8006001c1c88379001a0ae405540138006001c1c8837901050036001800108f21f7a002c0050006001c000800d0fbe06fc3a4400d801204dc04540058006003415c8003000e0e441bc83a10b2a165c4de89cf00090036001800700020de423c80530572012a002ca130171000e0038239000200240028015013204dc001804302660c240068549139e26e415680d50612004c2a7881901ba1e5a006c24d02f206bc11c8391136e045c076809d001a2a32009c30d0ff5000e0048001000a001c00a813705ba08e410f839106f2041411382550ad215ac4de89cf136e045c18c802500f60234294800300f2135c5098600801b033c039806d017e10c2002c0070472087c1c88009000a) (ReplayFast.packedGroup 1 0x18015000200140058023001200bc00d822b001a08d400380190362007400781e1034e093c00b85070fb6)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16643 : (runProg 6 (evenMask 217) (s16643,get4 s16643 0) p16643).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1479 := (m.upC 28 0 [24, 60] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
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
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4261 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4289 := (m.poolC true [19, 42] [16] 0 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 63] [60] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6487 := (m.poolC false [23, 58] [60] 0 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6611 := (m.poolC false [39, 53] [60] 0 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6671 := (m.poolC false [51, 63] [60] 0 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  intro h14 h24 h39 h44 h56 h64 h72 h76 h80 h83 h92 h103 h108 h120 h122
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u83 := posOk (f:=f) (i:=83) ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mpr h83)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u12 := (R u76 Z565 76)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u79 := (R u80 (R u76 (R u72 Z808 72) 76) 80)
  have u96 := (R u80 (R u76 (R u72 Z820 72) 76) 80)
  have u112 := (R u80 (R u76 (R u72 Z821 72) 76) 80)
  have u19 := (R u83 Z936 83)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u58 := (R u122 Z2946 122)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have u81 := (R u113 (R u83 (R u65 Z872 65) 83) 113)
  have good : Claims4 f s16643 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5787,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u93 Z1488 93),(R u113 (R u83 Z2616 83) 113),Z4413⟩,⟨⟨Z247,Z6102,Z247,Z247⟩,Z1762,(R u122 Z2988 122),(R (R Z5242 u79 79) u112 112)⟩,⟨⟨(R Z564 u79 79),(R Z6488 u24 24),(R Z564 u79 79),(R Z564 u79 79)⟩,(R u39 Z1984 39),(R (R Z3311 u112 112) u120 120),(R Z5410 u112 112)⟩,⟨⟨(R u93 Z1083 93),Z6840,(R u93 Z1083 93),(R u93 Z1083 93)⟩,(R u45 (R u14 Z2338 14) 45),Z3649,(R Z5605 u96 96)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5857 u56 56) u120 120),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u29 Z1504 29),(R Z2679 u120 120),Z4564⟩,⟨⟨Z317,(R Z6192 u92 92),Z317,Z317⟩,(R u44 Z1823 44),Z3020,(R (R (R Z5273 u56 56) u79 79) u120 120)⟩,⟨⟨Z894,(R (R Z6530 u64 64) u92 92),Z894,Z894⟩,(R u122 Z2170 122),Z3352,Z5464⟩,⟨⟨(R (R Z1169 u19 19) u24 24),(R (R Z7711 u64 64) u92 92),(R (R Z1169 u19 19) u24 24),(R (R Z1169 u19 19) u24 24)⟩,(R (R Z2459 u16 16) u64 64),Z3773,(R Z5660 u96 96)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5982 u24 24),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u29 Z1566 29),(R Z2782 u120 120),(R (R Z4677 u56 56) u120 120)⟩,⟨⟨(R u72 Z392 72),Z6260,(R u72 Z392 72),(R u72 Z392 72)⟩,Z1850,Z3049,(R (R Z5306 u79 79) u112 112)⟩,⟨⟨(R u83 Z970 83),Z6582,(R u83 Z970 83),(R u83 Z970 83)⟩,(R u44 Z2243 44),Z3454,(R (R Z5528 u56 56) u120 120)⟩,⟨(R u93 Z1293 93),(R u113 Z2518 113),Z3874,(R (R (R Z5721 u56 56) u96 96) u120 120)⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u12 12),Z6024,(R (R Z162 u8 8) u12 12),(R (R Z162 u8 8) u12 12)⟩,(R u49 (R u1 Z1679 1) 49),(R (R Z2838 u103 103) u120 120),Z4732⟩,⟨⟨(R u76 Z488 76),(R (R Z6450 u24 24) u92 92),(R u76 Z488 76),(R u76 Z488 76)⟩,Z1937,(R u109 (R u93 Z3151 93) 109),Z5375⟩,⟨⟨(R (R Z1011 u19 19) u24 24),Z6656,(R (R Z1011 u19 19) u24 24),(R (R Z1011 u19 19) u24 24)⟩,(R u109 Z2319 109),Z3585,(R Z5580 u112 112)⟩,⟨Z1418,(R u122 (R u113 Z2557 113) 122),(R Z4244 u79 79),(R (R (R Z5749 u56 56) u96 96) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5812 u56 56) u120 120),(R u1 Z16 1),(R u1 Z16 1)⟩,(R u93 Z1492 93),Z2648,Z4476⟩,⟨⟨(R u14 Z265 14),(R Z6126 u92 92),(R u14 Z265 14),(R u14 Z265 14)⟩,Z1789,(R u122 Z2992 122),(R Z5246 u79 79)⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),(R Z6496 u92 92),(R (R (R u76 Z615 76) u92 92) u108 108),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,Z2030,Z3317,(R (R Z5414 u56 56) u120 120)⟩,⟨⟨Z1133,(R Z6855 u64 64),Z1133,Z1133⟩,(R u109 Z2363 109),Z3730,(R (R Z5621 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z5863 u56 56) u112 112) u120 120),(R u1 Z42 1),(R u1 Z42 1)⟩,(R u29 (R u14 Z1508 14) 29),(R u113 Z2713 113),Z4579⟩,⟨⟨(R u72 Z332 72),Z6210,(R u72 Z332 72),(R u72 Z332 72)⟩,Z1828,Z3029,(R Z5292 u79 79)⟩,⟨⟨Z920,Z6540,Z920,Z920⟩,Z2189,Z3372,(R (R Z5490 u56 56) u120 120)⟩,⟨⟨(R u83 Z1193 83),(R Z7740 u64 64),(R u83 Z1193 83),(R u83 Z1193 83)⟩,(R u49 Z2494 49),Z3799,(R (R Z5676 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z5990,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u93 Z1590 93),(R Z2786 u120 120),Z4684⟩,⟨⟨(R u80 (R u72 Z397 72) 80),Z6288,(R u80 (R u72 Z397 72) 80),(R u80 (R u72 Z397 72) 80)⟩,Z1863,(R u44 Z3062 44),(R Z5310 u79 79)⟩,⟨⟨(R u83 Z981 83),Z6596,(R u83 Z981 83),(R u83 Z981 83)⟩,(R u44 Z2253 44),Z3462,(R (R (R Z5538 u56 56) u96 96) u120 120)⟩,⟨(R Z1329 u58 58),(R u49 Z2526 49),Z3880,(R (R (R Z5734 u56 56) u96 96) u120 120)⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u12 12),Z6036,(R (R Z166 u8 8) u12 12),(R (R Z166 u8 8) u12 12)⟩,(R u113 (R u65 Z1705 65) 113),(R u113 Z2939 113),(R Z5216 u79 79)⟩,⟨⟨(R u76 Z501 76),(R Z6458 u24 24),(R u76 Z501 76),(R u76 Z501 76)⟩,Z1962,(R u122 Z3195 122),Z5383⟩,⟨⟨(R u83 Z1021 83),(R Z6670 u64 64),(R u83 Z1021 83),(R u83 Z1021 83)⟩,(R u109 Z2323 109),Z3614,(R Z5587 u96 96)⟩,⟨Z1431,(R u49 Z2577 49),Z4263,Z5754⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5842,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u93 Z1496 93),(R Z2653 u56 56),(R Z4531 u96 96)⟩,⟨⟨(R u72 Z277 72),Z6146,(R u72 Z277 72),(R u72 Z277 72)⟩,(R Z1813 u103 103),(R u122 Z2997 122),(R Z5255 u79 79)⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),(R Z6504 u92 92),(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,(R u72 Z2069 72),Z3323,(R (R Z5427 u56 56) u120 120)⟩,⟨⟨Z1142,(R (R Z7634 u24 24) u92 92),Z1142,Z1142⟩,(R u45 Z2386 45),Z3741,(R Z5644 u112 112)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5869 u56 56) u120 120),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u93 Z1533 93),Z2754,Z4588⟩,⟨⟨(R u72 Z383 72),Z6218,(R u72 Z383 72),(R u72 Z383 72)⟩,(R u44 Z1833 44),Z3033,(R Z5296 u79 79)⟩,⟨⟨Z927,Z6552,Z927,Z927⟩,Z2209,Z3382,(R (R (R Z5499 u56 56) u112 112) u120 120)⟩,⟨⟨(R u72 Z1233 72),(R Z7775 u64 64),(R u72 Z1233 72),(R u72 Z1233 72)⟩,(R u49 Z2505 49),Z3830,(R Z5699 u112 112)⟩⟩,⟨⟨⟨(R u83 (R u65 Z117 65) 83),Z5998,(R u83 (R u65 Z117 65) 83),(R u83 (R u65 Z117 65) 83)⟩,(R (R Z1628 u24 24) u64 64),Z2805,(R (R (R Z4695 u56 56) u112 112) u120 120)⟩,⟨⟨(R u1 Z408 1),Z6362,(R u1 Z408 1),(R u1 Z408 1)⟩,(R Z1868 u108 108),Z3083,(R (R Z5348 u56 56) u120 120)⟩,⟨⟨(R u83 (R Z986 u81 81) 83),Z6608,(R u83 (R Z986 u81 81) 83),(R u83 (R Z986 u81 81) 83)⟩,(R u44 (R Z2267 u12 12) 44),Z3495,(R (R Z5547 u56 56) u120 120)⟩,⟨Z1360,(R u113 Z2549 113),Z3885,(R (R (R Z5739 u56 56) u96 96) u120 120)⟩⟩,⟨⟨⟨(R u76 Z182 76),(R Z6058 u92 92),(R u76 Z182 76),(R u76 Z182 76)⟩,Z1736,(R u122 Z2978 122),(R (R Z5224 u79 79) u96 96)⟩,⟨⟨Z525,(R Z6470 u24 24),Z525,Z525⟩,Z1971,(R Z3235 u64 64),Z5389⟩,⟨⟨Z1031,Z6676,Z1031,Z1031⟩,(R u109 Z2328 109),Z3619,Z5596⟩,⟨(R u29 Z1474 29),(R u113 Z2602 113),Z4289,(R (R Z5775 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),(R (R Z5848 u56 56) u120 120),(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,Z1500,(R Z2675 u120 120),(R Z4548 u96 96)⟩,⟨⟨(R u72 Z289 72),Z6162,(R u72 Z289 72),(R u72 Z289 72)⟩,Z1818,Z3006,(R (R (R Z5263 u79 79) u96 96) u112 112)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z6516 u92 92),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,(R u109 Z2122 109),Z3331,(R (R Z5450 u56 56) u120 120)⟩,⟨⟨Z1146,(R Z7644 u24 24),Z1146,Z1146⟩,(R u45 (R u39 Z2397 39) 45),Z3762,(R (R Z5649 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5958,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u29 Z1556 29),Z2770,Z4663⟩,⟨⟨(R u80 (R u72 Z388 72) 80),Z6238,(R u80 (R u72 Z388 72) 80),(R u80 (R u72 Z388 72) 80)⟩,(R u44 Z1838 44),Z3042,(R Z5301 u79 79)⟩,⟨⟨(R Z933 u81 81),(R Z6567 u64 64),(R Z933 u81 81),(R Z933 u81 81)⟩,(R Z2238 u108 108),Z3427,Z5506⟩,⟨(R u93 Z1281 93),(R u113 Z2509 113),Z3861,(R Z5711 u96 96)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z6010,(R u65 Z127 65),(R u65 Z127 65)⟩,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R Z2834 u103 103) u120 120),(R (R Z4716 u56 56) u120 120)⟩,⟨⟨(R u14 Z476 14),Z6382,(R u14 Z476 14),(R u14 Z476 14)⟩,(R u109 Z1906 109),(R u45 (R u29 Z3121 29) 45),(R (R Z5359 u56 56) u120 120)⟩,⟨⟨Z1004,Z6616,Z1004,Z1004⟩,(R u109 Z2315 109),Z3559,(R Z5572 u112 112)⟩,⟨(R u83 Z1406 83),(R u122 (R u113 Z2553 113) 122),(R Z4228 u79 79),(R (R (R (R Z5743 u56 56) u96 96) u112 112) u120 120)⟩⟩,⟨⟨⟨(R u76 Z187 76),Z6072,(R u76 Z187 76),(R u76 Z187 76)⟩,Z1753,(R u122 Z2984 122),(R Z5235 u79 79)⟩,⟨⟨(R u76 Z541 76),(R Z6478 u24 24),(R u76 Z541 76),(R u76 Z541 76)⟩,Z1975,Z3260,Z5406⟩,⟨⟨(R u93 Z1070 93),(R Z6712 u64 64),(R u93 Z1070 93),(R u93 Z1070 93)⟩,(R u45 (R u14 Z2333 14) 45),Z3639,(R Z5601 u96 96)⟩,⟨(R u93 Z1484 93),(R u113 Z2612 113),Z4336,(R (R Z5783 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5798 u56 56) u120 120),(R u1 Z7 1),(R u1 Z7 1)⟩,(R u93 Z1489 93),(R u113 (R u83 Z2617 83) 113),Z4423⟩,⟨⟨(R u14 Z255 14),Z6114,(R u14 Z255 14),(R u14 Z255 14)⟩,Z1763,(R u122 Z2989 122),(R (R (R Z5243 u56 56) u79 79) u120 120)⟩,⟨⟨(R u80 (R u76 Z592 76) 80),(R (R Z6490 u24 24) u64 64),(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,(R u39 Z1987 39),(R (R (R Z3314 u96 96) u112 112) u120 120),(R Z5411 u112 112)⟩,⟨⟨Z1095,(R Z6847 u64 64),Z1095,Z1095⟩,(R u45 (R u14 Z2339 14) 45),Z3651,(R Z5607 u96 96)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5858 u56 56) u120 120),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u29 Z1505 29),(R Z2680 u120 120),Z4568⟩,⟨⟨(R u39 Z320 39),Z6196,(R u39 Z320 39),(R u39 Z320 39)⟩,Z1825,Z3023,(R Z5274 u79 79)⟩,⟨⟨Z898,(R (R Z6532 u64 64) u92 92),Z898,Z898⟩,(R u122 Z2179 122),Z3355,(R (R Z5469 u56 56) u120 120)⟩,⟨⟨(R Z1172 u24 24),Z7733,(R Z1172 u24 24),(R Z1172 u24 24)⟩,(R u49 Z2490 49),Z3793,(R Z5662 u96 96)⟩⟩,⟨⟨⟨Z87,(R Z5984 u24 24),Z87,Z87⟩,(R u29 Z1567 29),(R Z2783 u120 120),(R (R Z4679 u56 56) u120 120)⟩,⟨⟨(R u80 (R u72 Z393 72) 80),Z6264,(R u80 (R u72 Z393 72) 80),(R u80 (R u72 Z393 72) 80)⟩,Z1856,Z3052,(R (R (R Z5307 u56 56) u79 79) u120 120)⟩,⟨⟨(R u83 Z971 83),Z6584,(R u83 Z971 83),(R u83 Z971 83)⟩,(R u44 Z2245 44),Z3456,(R Z5532 u96 96)⟩,⟨(R Z1304 u81 81),(R u113 (R Z2521 u81 81) 113),Z3875,(R Z5722 u96 96)⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),(R Z6026 u64 64),(R (R Z163 u8 8) u12 12),(R (R Z163 u8 8) u12 12)⟩,(R u113 (R u65 Z1695 65) 113),(R u49 Z2908 49),(R (R Z5203 u79 79) u112 112)⟩,⟨⟨(R u76 Z489 76),(R (R Z6452 u24 24) u92 92),(R u76 Z489 76),(R u76 Z489 76)⟩,Z1940,(R (R Z3179 u58 58) u64 64),Z5376⟩,⟨⟨(R u83 Z1016 83),Z6658,(R u83 Z1016 83),(R u83 Z1016 83)⟩,(R u109 Z2320 109),Z3589,(R (R Z5581 u56 56) u120 120)⟩,⟨Z1420,(R u113 Z2558 113),(R Z4248 u79 79),(R Z5750 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5813 u56 56) u120 120),(R u1 Z18 1),(R u1 Z18 1)⟩,(R u93 Z1493 93),(R Z2649 u56 56),Z4487⟩,⟨⟨(R u14 Z267 14),Z6130,(R u14 Z267 14),(R u14 Z267 14)⟩,Z1799,(R u122 Z2993 122),(R Z5251 u79 79)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z6498 u92 92),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,(R u39 Z2032 39),Z3318,Z5415⟩,⟨⟨Z1134,(R Z6862 u64 64),Z1134,Z1134⟩,(R u45 Z2383 45),Z3733,(R (R Z5634 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z5864 u56 56) u112 112) u120 120),(R u1 Z43 1),(R u1 Z43 1)⟩,(R u29 Z1509 29),(R u113 Z2719 113),Z4580⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z6212,(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,(R u44 Z1829 44),Z3030,(R (R Z5293 u79 79) u112 112)⟩,⟨⟨Z921,Z6546,Z921,Z921⟩,(R u44 Z2197 44),Z3373,Z5491⟩,⟨⟨Z1198,Z7742,Z1198,Z1198⟩,(R u49 Z2497 49),Z3813,(R (R Z5689 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5992,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u93 Z1592 93),Z2787,Z4688⟩,⟨⟨(R u72 Z398 72),(R Z6292 u64 64),(R u72 Z398 72),(R u72 Z398 72)⟩,(R Z1865 u108 108),(R u44 Z3072 44),(R Z5312 u79 79)⟩,⟨⟨(R u83 (R Z983 u81 81) 83),(R Z6599 u64 64),(R u83 (R Z983 u81 81) 83),(R u83 (R Z983 u81 81) 83)⟩,(R u44 Z2254 44),Z3464,(R Z5539 u96 96)⟩,⟨(R Z1330 u58 58),(R u49 Z2528 49),Z3881,(R Z5735 u96 96)⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u12 12),Z6038,(R (R Z167 u8 8) u12 12),(R (R Z167 u8 8) u12 12)⟩,Z1712,(R u122 Z2973 122),(R (R (R Z5218 u56 56) u79 79) u120 120)⟩,⟨⟨(R Z510 u78 78),(R Z6460 u24 24),(R Z510 u78 78),(R Z510 u78 78)⟩,Z1966,Z3208,Z5384⟩,⟨⟨(R u83 Z1022 83),(R Z6671 u64 64),(R u83 Z1022 83),(R u83 Z1022 83)⟩,(R u109 Z2324 109),Z3615,Z5588⟩,⟨(R Z1437 u12 12),(R u49 Z2578 49),Z4265,(R (R Z5757 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z5843 u56 56) u112 112) u120 120),(R u65 Z28 65),(R u65 Z28 65)⟩,(R u93 Z1497 93),(R Z2654 u56 56),(R (R (R Z4539 u56 56) u96 96) u120 120)⟩,⟨⟨Z283,Z6150,Z283,Z283⟩,(R Z1814 u103 103),(R u122 Z2998 122),(R Z5256 u79 79)⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),(R Z6510 u92 92),(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,(R (R (R Z2077 u103 103) u112 112) u120 120),Z3324,(R Z5432 u96 96)⟩,⟨⟨Z1143,(R (R Z7639 u24 24) u92 92),Z1143,Z1143⟩,(R u45 Z2394 45),Z3756,(R Z5646 u112 112)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5870 u56 56) u120 120),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u93 Z1535 93),(R Z2757 u56 56),Z4651⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z6220,(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,Z1834,Z3035,(R Z5297 u79 79)⟩,⟨⟨(R Z930 u81 81),Z6554,(R Z930 u81 81),(R Z930 u81 81)⟩,Z2235,Z3413,(R (R Z5503 u56 56) u120 120)⟩,⟨⟨(R u72 Z1239 72),(R Z7786 u64 64),(R u72 Z1239 72),(R u72 Z1239 72)⟩,(R u113 Z2506 113),Z3854,(R (R Z5702 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z6000,(R u65 Z118 65),(R u65 Z118 65)⟩,(R (R Z1629 u16 16) u64 64),(R u39 Z2807 39),(R (R (R Z4696 u56 56) u112 112) u120 120)⟩,⟨⟨Z455,Z6366,Z455,Z455⟩,(R Z1869 u108 108),(R u122 Z3089 122),Z5350⟩,⟨⟨(R u83 (R Z988 u81 81) 83),Z6610,(R u83 (R Z988 u81 81) 83),(R u83 (R Z988 u81 81) 83)⟩,(R u45 Z2297 45),Z3496,(R (R Z5555 u56 56) u120 120)⟩,⟨Z1370,(R u122 (R u113 Z2550 113) 122),Z3886,(R Z5740 u96 96)⟩⟩,⟨⟨⟨(R u76 (R u72 Z184 72) 76),(R Z6060 u92 92),(R u76 (R u72 Z184 72) 76),(R u76 (R u72 Z184 72) 76)⟩,Z1737,(R u122 Z2979 122),(R (R Z5230 u79 79) u112 112)⟩,⟨⟨Z529,(R Z6472 u24 24),Z529,Z529⟩,Z1972,Z3242,(R (R Z5399 u56 56) u120 120)⟩,⟨⟨Z1034,(R Z6688 u64 64),Z1034,Z1034⟩,(R u45 Z2330 45),Z3620,Z5597⟩,⟨(R u29 Z1476 29),(R u113 Z2603 113),Z4292,Z5776⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z5849 u56 56) u120 120),Z35,Z35⟩,(R u29 Z1501 29),(R Z2676 u120 120),(R Z4551 u96 96)⟩,⟨⟨(R Z298 u78 78),(R Z6186 u24 24),(R Z298 u78 78),(R Z298 u78 78)⟩,(R u44 Z1820 44),Z3012,(R (R (R (R Z5264 u56 56) u79 79) u96 96) u120 120)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z6518 u92 92),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,Z2136,Z3337,Z5452⟩,⟨⟨Z1147,(R Z7652 u24 24),Z1147,Z1147⟩,(R u45 Z2398 45),Z3763,(R Z5653 u96 96)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5962,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u29 Z1557 29),Z2778,Z4664⟩,⟨⟨(R u72 Z389 72),(R Z6246 u24 24),(R u72 Z389 72),(R u72 Z389 72)⟩,Z1845,Z3044,(R Z5302 u79 79)⟩,⟨⟨(R u83 Z967 83),(R Z6568 u64 64),(R u83 Z967 83),(R u83 Z967 83)⟩,(R Z2239 u108 108),Z3430,(R Z5516 u112 112)⟩,⟨(R u93 Z1286 93),(R u113 Z2511 113),Z3866,(R (R (R Z5713 u56 56) u96 96) u120 120)⟩⟩,⟨⟨⟨(R u83 (R u65 Z128 65) 83),Z6012,(R u83 (R u65 Z128 65) 83),(R u83 (R u65 Z128 65) 83)⟩,(R u49 (R u1 Z1669 1) 49),(R Z2835 u120 120),(R (R Z4719 u56 56) u120 120)⟩,⟨⟨(R u14 Z477 14),Z6386,(R u14 Z477 14),(R u14 Z477 14)⟩,(R u109 Z1917 109),(R u109 (R u93 Z3141 93) 109),Z5361⟩,⟨⟨Z1005,Z6624,Z1005,Z1005⟩,(R u109 Z2316 109),Z3564,(R (R Z5573 u56 56) u120 120)⟩,⟨(R Z1409 u92 92),(R u113 Z2554 113),(R Z4232 u79 79),(R (R Z5744 u96 96) u112 112)⟩⟩,⟨⟨⟨(R u1 Z195 1),Z6082,(R u1 Z195 1),(R u1 Z195 1)⟩,Z1755,(R u122 Z2985 122),(R Z5238 u79 79)⟩,⟨⟨(R u76 Z542 76),(R Z6480 u24 24),(R u76 Z542 76),(R u76 Z542 76)⟩,Z1976,Z3261,Z5407⟩,⟨⟨(R u93 Z1076 93),(R (R Z6818 u24 24) u92 92),(R u93 Z1076 93),(R u93 Z1076 93)⟩,(R u45 Z2335 45),Z3641,(R Z5602 u96 96)⟩,⟨(R u93 Z1485 93),(R u113 Z2613 113),(R Z4377 u96 96),(R (R Z5784 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R (R Z5807 u56 56) u112 112) u120 120),(R u1 Z9 1),(R u1 Z9 1)⟩,(R u93 Z1490 93),Z2628,(R Z4427 u96 96)⟩,⟨⟨(R u14 Z256 14),(R Z6122 u24 24),(R u14 Z256 14),(R u14 Z256 14)⟩,Z1765,(R u122 Z2990 122),(R Z5244 u79 79)⟩,⟨⟨(R u80 (R u76 Z596 76) 80),(R (R Z6492 u24 24) u64 64),(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,(R u39 Z1989 39),(R (R (R Z3315 u96 96) u112 112) u120 120),(R (R Z5412 u56 56) u120 120)⟩,⟨⟨Z1105,Z6848,Z1105,Z1105⟩,(R u109 Z2360 109),Z3726,(R (R Z5613 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5859 u56 56) u120 120),(R u1 Z40 1),(R u1 Z40 1)⟩,(R u29 (R u14 Z1506 14) 29),(R u49 Z2682 49),(R (R Z4573 u56 56) u120 120)⟩,⟨⟨(R Z321 u8 8),Z6198,(R Z321 u8 8),(R Z321 u8 8)⟩,(R u44 Z1826 44),Z3026,(R (R (R Z5281 u56 56) u79 79) u120 120)⟩,⟨⟨Z906,Z6534,Z906,Z906⟩,(R u122 Z2182 122),Z3357,Z5474⟩,⟨⟨(R u83 Z1180 83),Z7735,(R u83 Z1180 83),(R u83 Z1180 83)⟩,(R u49 Z2492 49),Z3794,(R (R Z5668 u56 56) u120 120)⟩⟩,⟨⟨⟨Z88,(R Z5986 u92 92),Z88,Z88⟩,(R u29 Z1568 29),(R Z2784 u120 120),(R (R Z4680 u56 56) u120 120)⟩,⟨⟨(R u72 Z395 72),Z6272,(R u72 Z395 72),(R u72 Z395 72)⟩,Z1857,(R u44 Z3060 44),(R (R (R Z5308 u56 56) u79 79) u120 120)⟩,⟨⟨(R u83 Z979 83),Z6586,(R u83 Z979 83),(R u83 Z979 83)⟩,(R u44 Z2247 44),Z3458,(R Z5535 u96 96)⟩,⟨Z1307,(R u49 Z2523 49),Z3878,(R Z5723 u96 96)⟩⟩,⟨⟨⟨(R Z164 u8 8),(R Z6027 u64 64),(R Z164 u8 8),(R Z164 u8 8)⟩,(R u113 (R u65 Z1701 65) 113),(R u122 (R u113 Z2921 113) 122),(R (R (R Z5204 u56 56) u79 79) u120 120)⟩,⟨⟨(R u76 Z499 76),(R Z6454 u24 24),(R u76 Z499 76),(R u76 Z499 76)⟩,Z1943,(R (R Z3181 u58 58) u64 64),(R (R Z5378 u56 56) u120 120)⟩,⟨⟨(R u83 Z1018 83),Z6660,(R u83 Z1018 83),(R u83 Z1018 83)⟩,(R u109 Z2321 109),Z3591,(R (R Z5582 u56 56) u120 120)⟩,⟨Z1424,Z2575,(R Z4252 u79 79),(R Z5751 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5839 u56 56) u120 120),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u93 Z1494 93),(R Z2651 u56 56),Z4508⟩,⟨⟨(R Z270 u8 8),Z6132,(R Z270 u8 8),(R Z270 u8 8)⟩,Z1800,(R u122 Z2994 122),(R (R Z5253 u79 79) u112 112)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z6500 u92 92),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,(R u39 Z2035 39),Z3319,Z5416⟩,⟨⟨Z1137,(R (R Z7107 u24 24) u92 92),Z1137,Z1137⟩,(R u45 (R u39 Z2384 39) 45),Z3735,(R (R Z5639 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z5865 u56 56) u112 112) u120 120),(R u1 Z44 1),(R u1 Z44 1)⟩,(R u29 (R u14 Z1510 14) 29),Z2731,Z4584⟩,⟨⟨(R u72 Z380 72),Z6214,(R u72 Z380 72),(R u72 Z380 72)⟩,Z1830,Z3031,(R (R (R Z5294 u56 56) u79 79) u120 120)⟩,⟨⟨Z922,Z6548,Z922,Z922⟩,(R u44 Z2198 44),Z3375,(R (R Z5495 u56 56) u120 120)⟩,⟨⟨Z1228,(R Z7747 u64 64),Z1228,Z1228⟩,(R u49 Z2501 49),Z3816,Z5690⟩⟩,⟨⟨⟨(R u1 Z99 1),Z5994,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u93 Z1594 93),(R u39 Z2801 39),Z4691⟩,⟨⟨(R u80 (R u72 Z399 72) 80),(R Z6354 u24 24),(R u80 (R u72 Z399 72) 80),(R u80 (R u72 Z399 72) 80)⟩,(R Z1866 u108 108),(R u122 Z3079 122),Z5318⟩,⟨⟨(R u83 (R Z984 u81 81) 83),(R Z6600 u64 64),(R u83 (R Z984 u81 81) 83),(R u83 (R Z984 u81 81) 83)⟩,(R u44 Z2259 44),Z3465,(R Z5540 u96 96)⟩,⟨(R u122 Z1353 122),(R u49 Z2529 49),Z3882,(R Z5736 u96 96)⟩⟩,⟨⟨⟨(R u76 (R u72 Z172 72) 76),Z6046,(R u76 (R u72 Z172 72) 76),(R u76 (R u72 Z172 72) 76)⟩,Z1734,(R u122 Z2975 122),(R Z5219 u79 79)⟩,⟨⟨Z512,(R Z6462 u24 24),Z512,Z512⟩,Z1967,Z3211,(R (R Z5386 u56 56) u120 120)⟩,⟨⟨(R u83 Z1025 83),(R Z6672 u64 64),(R u83 Z1025 83),(R u83 Z1025 83)⟩,(R u109 Z2325 109),Z3617,(R Z5593 u112 112)⟩,⟨(R Z1438 u12 12),(R u49 Z2586 49),Z4276,(R (R Z5770 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5846 u112 112),(R u65 Z30 65),(R u65 Z30 65)⟩,(R u93 Z1498 93),Z2662,(R (R (R Z4540 u56 56) u96 96) u120 120)⟩,⟨⟨(R u72 Z285 72),Z6154,(R u72 Z285 72),(R u72 Z285 72)⟩,Z1815,Z2999,(R Z5257 u79 79)⟩,⟨⟨(R (R Z747 u13 13) u16 16),(R Z6512 u92 92),(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,(R u109 Z2110 109),Z3325,Z5434⟩,⟨⟨Z1144,(R (R (R Z7642 u24 24) u64 64) u92 92),Z1144,Z1144⟩,(R u45 Z2395 45),Z3758,(R (R Z5647 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5871 u56 56) u120 120),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u29 Z1554 29),Z2768,Z4652⟩,⟨⟨(R u72 Z386 72),Z6228,(R u72 Z386 72),(R u72 Z386 72)⟩,(R u44 Z1835 44),Z3037,(R (R (R Z5299 u56 56) u79 79) u120 120)⟩,⟨⟨(R Z931 u81 81),Z6556,(R Z931 u81 81),(R Z931 u81 81)⟩,(R Z2236 u108 108),Z3417,(R (R Z5504 u56 56) u120 120)⟩,⟨(R u29 Z1255 29),(R u113 Z2507 113),Z3856,(R (R Z5703 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z6006,(R u65 Z125 65),(R u65 Z125 65)⟩,(R (R (R Z1630 u16 16) u24 24) u64 64),Z2828,(R (R Z4711 u56 56) u120 120)⟩,⟨⟨Z459,Z6368,Z459,Z459⟩,(R Z1870 u108 108),(R (R Z3103 u92 92) u108 108),Z5351⟩,⟨⟨Z989,Z6611,Z989,Z989⟩,(R u45 (R Z2312 u13 13) 45),Z3512,(R Z5567 u112 112)⟩,⟨Z1376,(R u113 Z2551 113),(R (R Z4211 u79 79) u96 96),(R Z5741 u96 96)⟩⟩,⟨⟨⟨(R u76 (R u72 Z185 72) 76),Z6064,(R u76 (R u72 Z185 72) 76),(R u76 (R u72 Z185 72) 76)⟩,Z1749,(R u122 Z2982 122),(R (R (R Z5231 u56 56) u79 79) u120 120)⟩,⟨⟨Z531,(R Z6474 u24 24),Z531,Z531⟩,Z1973,Z3258,Z5402⟩,⟨⟨(R Z1041 u92 92),Z6694,(R Z1041 u92 92),(R Z1041 u92 92)⟩,(R u45 Z2331 45),Z3633,(R Z5598 u96 96)⟩,⟨(R u29 Z1479 29),(R u113 Z2604 113),(R (R Z4300 u56 56) u120 120),Z5777⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z5851,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u29 Z1502 29),(R Z2677 u120 120),Z4556⟩,⟨⟨Z300,(R Z6188 u24 24),Z300,Z300⟩,Z1821,Z3017,(R (R Z5265 u79 79) u96 96)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z6520 u92 92),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,(R u44 Z2140 44),Z3339,(R (R (R Z5460 u56 56) u96 96) u120 120)⟩,⟨⟨Z1148,(R (R Z7684 u24 24) u64 64),Z1148,Z1148⟩,(R u109 Z2420 109),Z3764,(R (R Z5658 u96 96) u112 112)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5964,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u29 Z1564 29),Z2780,Z4668⟩,⟨⟨(R u80 (R u72 Z390 72) 80),(R Z6248 u24 24),(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,Z1847,Z3046,(R (R (R (R Z5303 u56 56) u79 79) u112 112) u120 120)⟩,⟨⟨(R u83 Z968 83),Z6572,(R u83 Z968 83),(R u83 Z968 83)⟩,(R Z2240 u108 108),Z3451,(R (R Z5517 u56 56) u120 120)⟩,⟨(R u93 Z1287 93),(R u113 Z2513 113),Z3868,(R Z5714 u96 96)⟩⟩,⟨⟨⟨(R u83 (R u65 Z130 65) 83),Z6014,(R u83 (R u65 Z130 65) 83),(R u83 (R u65 Z130 65) 83)⟩,(R u49 (R u1 Z1675 1) 49),(R (R Z2836 u103 103) u120 120),Z4724⟩,⟨⟨(R u14 Z478 14),(R Z6398 u64 64),(R u14 Z478 14),(R u14 Z478 14)⟩,Z1924,(R u109 (R u93 Z3147 93) 109),(R (R (R Z5369 u56 56) u96 96) u120 120)⟩,⟨⟨Z1009,(R Z6628 u64 64),Z1009,Z1009⟩,(R u109 Z2317 109),Z3566,(R (R (R Z5577 u56 56) u112 112) u120 120)⟩,⟨Z1414,(R u113 Z2555 113),(R (R (R Z4239 u56 56) u79 79) u120 120),(R (R (R Z5747 u56 56) u96 96) u120 120)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z6088,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1756,(R u122 Z2986 122),(R Z5240 u79 79)⟩,⟨⟨(R u76 Z547 76),(R Z6486 u24 24),(R u76 Z547 76),(R u76 Z547 76)⟩,(R u39 Z1980 39),Z3263,(R (R (R Z5408 u56 56) u112 112) u120 120)⟩,⟨⟨(R u93 Z1077 93),(R Z6819 u24 24),(R u93 Z1077 93),(R u93 Z1077 93)⟩,(R u45 (R u14 Z2336 14) 45),Z3642,(R (R Z5603 u96 96) u112 112)⟩,⟨(R u93 Z1486 93),(R u113 (R u83 Z2614 83) 113),(R Z4401 u112 112),(R (R Z5785 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R Z5811 u56 56) u120 120),(R u1 Z11 1),(R u1 Z11 1)⟩,(R u93 Z1491 93),Z2644,(R (R Z4455 u56 56) u120 120)⟩,⟨⟨(R u14 Z264 14),(R Z6124 u24 24),(R u14 Z264 14),(R u14 Z264 14)⟩,(R u39 Z1770 39),(R u122 Z2991 122),(R Z5245 u79 79)⟩,⟨⟨(R u80 (R u76 Z602 76) 80),(R Z6494 u92 92),(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,(R u39 Z1996 39),(R (R (R Z3316 u96 96) u112 112) u120 120),(R (R Z5413 u56 56) u120 120)⟩,⟨⟨Z1114,Z6850,Z1114,Z1114⟩,(R u109 Z2361 109),Z3729,Z5614⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5861,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u29 Z1507 29),(R u113 Z2708 113),(R (R Z4576 u56 56) u120 120)⟩,⟨⟨(R u72 Z329 72),Z6204,(R u72 Z329 72),(R u72 Z329 72)⟩,(R u44 Z1827 44),Z3028,(R Z5282 u79 79)⟩,⟨⟨Z907,Z6536,Z907,Z907⟩,(R Z2184 u108 108),Z3359,(R (R Z5477 u56 56) u120 120)⟩,⟨⟨(R u83 Z1181 83),Z7737,(R u83 Z1181 83),(R u83 Z1181 83)⟩,(R u49 Z2493 49),Z3797,Z5669⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z5988 u92 92),(R u1 Z89 1),(R u1 Z89 1)⟩,(R u29 Z1569 29),Z2785,Z4683⟩,⟨⟨(R u80 (R u72 Z396 72) 80),Z6278,(R u80 (R u72 Z396 72) 80),(R u80 (R u72 Z396 72) 80)⟩,Z1860,Z3061,(R (R (R Z5309 u56 56) u79 79) u120 120)⟩,⟨⟨(R u83 Z980 83),Z6588,(R u83 Z980 83),(R u83 Z980 83)⟩,(R u44 Z2248 44),Z3460,(R (R Z5537 u96 96) u112 112)⟩,⟨Z1321,(R u49 Z2525 49),Z3879,(R Z5732 u96 96)⟩⟩,⟨⟨⟨(R Z165 u12 12),(R Z6028 u64 64),(R Z165 u12 12),(R Z165 u12 12)⟩,(R u113 (R u65 Z1704 65) 113),(R u122 (R u113 Z2927 113) 122),(R Z5210 u79 79)⟩,⟨⟨(R u76 Z500 76),(R Z6456 u24 24),(R u76 Z500 76),(R u76 Z500 76)⟩,Z1956,(R Z3182 u64 64),Z5379⟩,⟨⟨(R u83 Z1019 83),Z6668,(R u83 Z1019 83),(R u83 Z1019 83)⟩,(R u109 Z2322 109),Z3613,(R (R Z5583 u56 56) u120 120)⟩,⟨Z1426,(R u49 Z2576 49),Z4261,(R Z5752 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5841,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u93 Z1495 93),Z2652,(R Z4527 u96 96)⟩,⟨⟨(R u72 Z276 72),Z6134,(R u72 Z276 72),(R u72 Z276 72)⟩,(R Z1812 u103 103),(R u122 Z2995 122),(R (R (R Z5254 u56 56) u79 79) u120 120)⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),(R Z6502 u92 92),(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,Z2041,Z3320,Z5417⟩,⟨⟨Z1140,Z7128,Z1140,Z1140⟩,(R u45 Z2385 45),Z3739,(R (R (R Z5643 u56 56) u112 112) u120 120)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5867 u112 112),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u93 Z1531 93),Z2734,Z4587⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z6216,(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,(R u44 Z1832 44),Z3032,(R Z5295 u79 79)⟩,⟨⟨Z926,Z6550,Z926,Z926⟩,(R u44 Z2199 44),Z3378,Z5497⟩,⟨⟨(R u72 Z1230 72),Z7770,(R u72 Z1230 72),(R u72 Z1230 72)⟩,(R u49 Z2502 49),Z3823,(R (R (R Z5698 u56 56) u112 112) u120 120)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z5996,(R u1 Z103 1),(R u1 Z103 1)⟩,(R (R Z1627 u16 16) u24 24),Z2802,(R (R (R Z4693 u56 56) u112 112) u120 120)⟩,⟨⟨(R u72 Z402 72),(R Z6358 u92 92),(R u72 Z402 72),(R u72 Z402 72)⟩,Z1867,(R u122 Z3080 122),(R Z5335 u112 112)⟩,⟨⟨(R u83 (R Z985 u81 81) 83),Z6606,(R u83 (R Z985 u81 81) 83),(R u83 (R Z985 u81 81) 83)⟩,(R u44 (R Z2266 u12 12) 44),Z3489,(R Z5541 u96 96)⟩,⟨(R Z1354 u92 92),(R u49 Z2532 49),Z3884,(R Z5737 u96 96)⟩⟩,⟨⟨⟨(R u76 (R u72 Z178 72) 76),(R Z6054 u24 24),(R u76 (R u72 Z178 72) 76),(R u76 (R u72 Z178 72) 76)⟩,Z1735,(R u122 Z2976 122),(R Z5220 u79 79)⟩,⟨⟨Z524,(R Z6464 u24 24),Z524,Z524⟩,Z1969,(R Z3234 u64 64),Z5388⟩,⟨⟨Z1027,Z6674,Z1027,Z1027⟩,(R u109 Z2326 109),Z3618,(R (R Z5594 u56 56) u120 120)⟩,⟨(R u29 Z1468 29),(R u49 Z2589 49),Z4288,Z5772⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z5847 u56 56) u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u93 Z1499 93),Z2674,(R Z4543 u96 96)⟩,⟨⟨(R u72 Z286 72),Z6156,(R u72 Z286 72),(R u72 Z286 72)⟩,(R Z1817 u103 103),Z3005,(R (R Z5262 u79 79) u96 96)⟩,⟨⟨(R (R Z748 u13 13) u16 16),(R Z6514 u92 92),(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,(R u109 Z2116 109),Z3328,(R (R Z5439 u56 56) u120 120)⟩,⟨⟨Z1145,(R Z7643 u24 24),Z1145,Z1145⟩,(R u45 (R u39 Z2396 39) 45),Z3759,(R (R Z5648 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5956,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u29 Z1555 29),Z2769,(R (R Z4660 u56 56) u120 120)⟩,⟨⟨(R u80 (R u72 Z387 72) 80),(R Z6232 u64 64),(R u80 (R u72 Z387 72) 80),(R u80 (R u72 Z387 72) 80)⟩,(R u44 Z1836 44),Z3041,(R Z5300 u79 79)⟩,⟨⟨(R Z932 u81 81),Z6564,(R Z932 u81 81),(R Z932 u81 81)⟩,(R Z2237 u108 108),Z3424,(R (R Z5505 u56 56) u120 120)⟩,⟨Z1278,(R u113 Z2508 113),Z3857,Z5705⟩⟩,⟨⟨⟨(R u83 (R u65 Z126 65) 83),Z6008,(R u83 (R u65 Z126 65) 83),(R u83 (R u65 Z126 65) 83)⟩,(R (R (R Z1631 u16 16) u24 24) u64 64),Z2831,(R (R Z4715 u56 56) u120 120)⟩,⟨⟨(R u14 Z465 14),Z6378,(R u14 Z465 14),(R u14 Z465 14)⟩,(R u109 Z1905 109),(R u45 (R u29 Z3115 29) 45),(R Z5358 u112 112)⟩,⟨⟨Z1003,Z6612,Z1003,Z1003⟩,(R u109 Z2313 109),Z3540,(R (R Z5568 u56 56) u120 120)⟩,⟨(R Z1382 u19 19),(R u113 Z2552 113),(R Z4216 u79 79),(R Z5742 u96 96)⟩⟩,⟨⟨⟨(R u72 Z186 72),Z6068,(R u72 Z186 72),(R u72 Z186 72)⟩,Z1751,(R u122 Z2983 122),(R Z5234 u79 79)⟩,⟨⟨(R Z536 u12 12),(R Z6476 u24 24),(R Z536 u12 12),(R Z536 u12 12)⟩,Z1974,Z3259,Z5405⟩,⟨⟨(R u29 Z1044 29),(R Z6700 u64 64),(R u29 Z1044 29),(R u29 Z1044 29)⟩,(R u45 Z2332 45),Z3635,(R Z5599 u96 96)⟩,⟨(R u29 (R Z1483 u13 13) 29),(R u113 (R u83 Z2605 83) 113),Z4308,(R (R (R Z5779 u56 56) u112 112) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R (R Z5853 u56 56) u112 112) u120 120),(R u1 Z37 1),(R u1 Z37 1)⟩,(R u29 (R u14 Z1503 14) 29),Z2678,Z4563⟩,⟨⟨(R u39 Z315 39),(R Z6190 u92 92),(R u39 Z315 39),(R u39 Z315 39)⟩,Z1822,Z3018,(R (R Z5267 u79 79) u96 96)⟩,⟨⟨Z883,(R Z6528 u92 92),Z883,Z883⟩,(R u44 Z2151 44),Z3351,(R Z5462 u96 96)⟩,⟨⟨Z1164,(R Z7688 u92 92),Z1164,Z1164⟩,(R (R (R Z2433 u79 79) u103 103) u112 112),Z3765,(R (R (R Z5659 u56 56) u96 96) u120 120)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5974,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u29 Z1565 29),(R Z2781 u120 120),Z4671⟩,⟨⟨(R u72 Z391 72),Z6256,(R u72 Z391 72),(R u72 Z391 72)⟩,Z1848,Z3047,(R (R Z5304 u79 79) u112 112)⟩,⟨⟨(R u83 Z969 83),Z6580,(R u83 Z969 83),(R u83 Z969 83)⟩,Z2241,Z3452,(R Z5527 u112 112)⟩,⟨(R u93 Z1292 93),(R u113 Z2516 113),Z3873,(R Z5718 u96 96)⟩⟩,⟨⟨⟨Z141,Z6016,Z141,Z141⟩,(R u49 (R u1 Z1678 1) 49),(R (R Z2837 u103 103) u120 120),Z4727⟩,⟨⟨(R Z483 u12 12),(R Z6400 u64 64),(R Z483 u12 12),(R Z483 u12 12)⟩,Z1936,(R u109 (R u93 Z3150 93) 109),Z5373⟩,⟨⟨(R (R Z1010 u19 19) u24 24),Z6654,(R (R Z1010 u19 19) u24 24),(R (R Z1010 u19 19) u24 24)⟩,(R u109 Z2318 109),Z3572,(R Z5578 u112 112)⟩,⟨Z1417,(R u122 (R u113 Z2556 113) 122),(R (R (R Z4240 u56 56) u79 79) u120 120),(R (R (R Z5748 u56 56) u96 96) u120 120)⟩⟩,⟨⟨⟨Z244,(R Z6100 u64 64),Z244,Z244⟩,Z1761,(R u122 Z2987 122),(R Z5241 u79 79)⟩,⟨⟨(R u76 Z548 76),(R Z6487 u24 24),(R u76 Z548 76),(R u76 Z548 76)⟩,(R u39 Z1983 39),Z3291,(R Z5409 u112 112)⟩,⟨⟨(R u93 Z1082 93),Z6839,(R u93 Z1082 93),(R u93 Z1082 93)⟩,(R u45 Z2337 45),Z3647,(R (R (R Z5604 u56 56) u96 96) u120 120)⟩,⟨(R u93 Z1487 93),(R u113 Z2615 113),(R (R Z4405 u56 56) u120 120),Z5786⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16643 ok16643)
