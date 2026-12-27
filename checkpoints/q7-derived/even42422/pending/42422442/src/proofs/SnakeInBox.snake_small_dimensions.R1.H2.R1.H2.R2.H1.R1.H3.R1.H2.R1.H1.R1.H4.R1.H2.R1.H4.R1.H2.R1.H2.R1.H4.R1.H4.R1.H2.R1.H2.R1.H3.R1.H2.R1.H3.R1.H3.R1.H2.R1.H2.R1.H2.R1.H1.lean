import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1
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
private def s30582 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 107214061027358) (lf 57349) (lf 57349)) (node (lf 92487031301390908245950482) (lf 117653516058654) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1531270608053633044) (lf 1135043453861691488) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 136905775308983) (lf 130851414065166) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 5033271307) (lf 95668450885678) (lf 5033271307) (lf 5033271307)) (node (lf 1515701) (lf 7527172396562072010796) (lf 1515701) (lf 1515701)) (node (lf 942187) (lf 936833944576983060) (lf 942187) (lf 942187)) (node (lf 14093884496544902529086) (lf 130855172161606) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 30238650327059) (lf 10939383872) (lf 30238650327059) (lf 30238650327059)) (node (lf 46734412161093) (lf 9372080992216517935150) (lf 46734412161093) (lf 46734412161093)) (node (lf 136904835915977) (lf 936856485035114564) (lf 136904835915977) (lf 136904835915977)) (lf 3227941)) (node (node (lf 100617059360903) (lf 1117010363385823299) (lf 100617059360903) (lf 100617059360903)) (node (lf 1679437) (lf 954873077803057216) (lf 1679437) (lf 1679437)) (node (lf 860241) (lf 1099008061853302892) (lf 860241) (lf 860241)) (lf 3391835))) (node (node (node (lf 1335443) (lf 116553870237726) (lf 1335443) (lf 1335443)) (node (lf 93091568025198314593337380) (lf 1135019264605519902) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 65426780905495) (lf 127553751547912) (lf 65426780905495) (lf 65426780905495)) (node (lf 66528440295481) (lf 1153055655092715542) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 11610988677) (lf 1135002774548742190) (lf 11610988677) (lf 11610988677)) (node (lf 1564843) (lf 1116987273641721900) (lf 1564843) (lf 1564843)) (node (lf 1990819) (lf 1130534358420930582) (lf 1990819) (lf 1990819)) (node (lf 3162371) (lf 135255768875116) (lf 3162371) (lf 3162371))) (node (node (lf 12416376981) (lf 136350381572160) (lf 12416376981) (lf 12416376981)) (node (lf 1630279) (lf 1135006070465888308) (lf 1630279) (lf 1630279)) (node (lf 16040943787) (lf 1130517868967493702) (lf 16040943787) (lf 16040943787)) (lf 3391797)) (node (node (lf 90068884478223274941366282) (lf 783720896249823262) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 130306155323533) (lf 136347495546944) (lf 130306155323533) (lf 130306155323533)) (node (lf 68727597867061) (lf 140747017928712) (lf 68727597867061) (lf 68727597867061)) (lf 3178857))) (node (node (node (lf 13221601413) (lf 783720904101576748) (lf 13221601413) (lf 13221601413)) (node (lf 34638441930791) (lf 1135043453861691422) (lf 34638441930791) (lf 34638441930791)) (node (lf 190223699558474) (lf 10403020812) (lf 190223699558474) (lf 190223699558474)) (node (lf 141303956185273) (lf 17181229094) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 11745222791) (lf 98962489376803) (lf 11745222791) (lf 11745222791)) (node (lf 8389107765) (lf 9371765740242601426990) (lf 8389107765) (lf 8389107765)) (node (lf 15638241445) (lf 1130504672680280102) (lf 15638241445) (lf 15638241445)) (lf 3211529)) (node (node (lf 303139) (lf 109964249792584) (lf 303139) (lf 303139)) (node (lf 1035945575395639430) (lf 9298276004821570879540) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 139104127590573) (lf 1044949473161969744) (lf 139104127590573) (lf 139104127590573)) (lf 3473729)) (node (node (lf 130304812884133) (lf 900815587817930782) (lf 130304812884133) (lf 130304812884133)) (node (lf 12322920481182758551622) (lf 1144050653250650176) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 139104933028021) (lf 1071964470836232200) (lf 139104933028021) (lf 139104933028021)) (lf 3342711))) (node (node (node (lf 10134610055) (lf 954870334929666092) (lf 10134610055) (lf 10134610055)) (node (lf 9076653869361651925142) (lf 7527082324569524437036) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14832804045) (lf 882790748645785614) (lf 14832804045) (lf 14832804045)) (node (lf 1711436586065756220) (lf 9002902928456405270596) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 1220629) (lf 954870335600754742) (lf 1220629) (lf 1220629)) (node (lf 8523341871) (lf 918829987938271278) (lf 8523341871) (lf 8523341871)) (node (lf 16040927463) (lf 882806692436803640) (lf 16040927463) (lf 16040927463)) (lf 3277079)) (node (node (lf 15369412773) (lf 13087014990) (lf 15369412773) (lf 15369412773)) (node (lf 128107132035271) (lf 9371846809433940754486) (lf 128107132035271) (lf 128107132035271)) (node (lf 69826438291535) (lf 16846274670) (lf 69826438291535) (lf 69826438291535)) (lf 3391821)) (node (node (lf 91277957943849737030778894) (lf 1116991671687872542) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 14027423944) (lf 1117004865827766348) (lf 14027423944) (lf 14027423944)) (node (lf 69827109511223) (lf 140753461166088) (lf 69827109511223) (lf 69827109511223)) (lf 3383707)))) (node (node (node (node (lf 548871) (lf 107214463729694) (lf 548871) (lf 548871)) (node (lf 12282388627) (lf 139646432968734) (lf 12282388627) (lf 12282388627)) (node (lf 121510330671253) (lf 130852286586990) (lf 121510330671253) (lf 121510330671253)) (node (lf 140204310323415) (lf 108861583835156) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 13624270987) (lf 900815587818102830) (lf 13624270987) (lf 13624270987)) (node (lf 516157) (lf 7822338316140471222316) (lf 516157) (lf 516157)) (node (lf 1925349) (lf 1098963531162615828) (lf 1925349) (lf 1925349)) (node (lf 140204310388959) (lf 1153051260267364422) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 47830836371463) (lf 116559171977280) (lf 47830836371463) (lf 47830836371463)) (node (lf 97926681115941660810297348) (lf 819754093462863924) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16712016101) (lf 1044942876092203076) (lf 16712016101) (lf 16712016101)) (lf 3211559)) (node (node (lf 8486322024707295297670) (lf 1144031966183538774) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 59928820162573) (lf 1135017065582231616) (lf 59928820162573) (lf 59928820162573)) (node (lf 7986896979) (lf 140754334613612) (lf 7986896979) (lf 7986896979)) (lf 3318163))) (node (node (node (lf 872488965) (lf 117660831105054) (lf 872488965) (lf 872488965)) (node (lf 101716973625493) (lf 136347495546910) (lf 101716973625493) (lf 101716973625493)) (node (lf 12618104419007622332438) (lf 138004682096648) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 1693419988264583224) (lf 9076680879959936892964) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 918828891447050372) (lf 819754099167117364) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1466523) (lf 9372080991117006307372) (lf 1466523) (lf 1466523)) (node (lf 7852597349) (lf 828752501791981604) (lf 7852597349) (lf 7852597349)) (node (lf 3227907) (lf 17181884534) (lf 3227907) (lf 3227907))) (node (node (lf 1269907) (lf 138549404860480) (lf 1269907) (lf 1269907)) (node (lf 56630687948871) (lf 9150485879449511854132) (lf 56630687948871) (lf 56630687948871)) (node (lf 7315742797) (lf 1044943975603830854) (lf 7315742797) (lf 7315742797)) (lf 3424567)) (node (node (lf 11745452171) (lf 900814488306286622) (lf 11745452171) (lf 11745452171)) (node (lf 8117504253868195217548) (lf 116554675683392) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 112434676557187077582389332) (lf 10066509832) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (lf 3391851))) (node (node (node (lf 882795696851353733) (lf 819749693805658147) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 65424633258007) (lf 6715398563727063498796) (lf 65424633258007) (lf 65424633258007)) (node (lf 2056413) (lf 1071941932861472780) (lf 2056413) (lf 2056413)) (node (lf 1121531563521933496) (lf 108863999754296) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1712271) (lf 1116991674574110772) (lf 1712271) (lf 1712271)) (node (lf 12685058221) (lf 954858784151830574) (lf 12685058221) (lf 12685058221)) (node (lf 16443547845) (lf 936839992360697894) (lf 16443547845) (lf 16443547845)) (lf 3326217)) (node (node (lf 1351843) (lf 112163272900684) (lf 1351843) (lf 1351843)) (node (lf 40136939708425) (lf 100060793143350) (lf 40136939708425) (lf 40136939708425)) (node (lf 1067481769849749676) (lf 1098992668690514000) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 3178821)) (node (node (lf 1062952877763674276) (lf 963865983540641822) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1712209) (lf 9371864833728054919240) (lf 1712209) (lf 1712209)) (node (lf 139104664461525) (lf 140750776483848) (lf 139104664461525) (lf 139104664461525)) (lf 3506553))) (node (node (node (lf 13355901063) (lf 94568939520044) (lf 13355901063) (lf 13355901063)) (node (lf 35737953558581) (lf 819749694476828716) (lf 35737953558581) (lf 35737953558581)) (node (lf 17114587351) (lf 1044920335231418382) (lf 17114587351) (lf 17114587351)) (node (lf 141304224719037) (lf 127556503011396) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 5704425477) (lf 100062001127478) (lf 5704425477) (lf 5704425477)) (node (lf 17114325167) (lf 95663954706478) (lf 17114325167) (lf 17114325167)) (node (lf 16577847527) (lf 936849887965347896) (lf 16577847527) (lf 16577847527)) (lf 3440925)) (node (node (lf 125905692565637) (lf 963886881576763476) (lf 125905692565637) (lf 125905692565637)) (node (lf 127556839325892) (lf 1116992771199713334) (lf 127556839325892) (lf 127556839325892)) (node (lf 139654017663206) (lf 16510050422) (lf 139654017663206) (lf 139654017663206)) (lf 3359055)) (node (node (lf 1071961176664260774) (lf 900819985864507422) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 14430150867) (lf 117654187327566) (lf 14430150867) (lf 14430150867)) (node (lf 113039213253971786519593046) (lf 1153011673955860492) (lf 113039213253971786519593046) (lf 113039213253971786519593046)) (lf 3506559)))) (node (node (node (node (lf 1106053) (lf 4295254046) (lf 1106053) (lf 1106053)) (node (lf 1482805) (lf 109957605818398) (lf 1482805) (lf 1482805)) (node (lf 1098999269653364884) (lf 138001863180296) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 9372063017957968363702) (lf 1153051256911921172) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 5167489035) (lf 963877534318641198) (lf 5167489035) (lf 5167489035)) (node (lf 417835) (lf 954857684640317484) (lf 417835) (lf 417835)) (node (lf 1925351) (lf 882790749182656534) (lf 1925351) (lf 1925351)) (node (lf 9445881521099733975230) (lf 129756331606096) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 10256777044239291965446) (lf 117658683621440) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 125908377215173) (lf 9371765743541136310324) (lf 125908377215173) (lf 125908377215173)) (node (lf 1925227) (lf 1130534361507938372) (lf 1925227) (lf 1925227)) (lf 3162411)) (node (node (lf 15637880997) (lf 138549404860512) (lf 15637880997) (lf 15637880997)) (node (lf 12249124497688531386380) (lf 963882476215304256) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 16309182643) (lf 1130538762373087342) (lf 16309182643) (lf 16309182643)) (lf 3473761))) (node (node (node (lf 1409392645) (lf 136350381572126) (lf 1409392645) (lf 1409392645)) (node (lf 9002857885867424759972) (lf 1117009263874179102) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1108007568553951430) (lf 698136016963354636) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 136905775554793) (lf 129753378816036) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 43433863536651) (lf 98960543318068) (lf 43433863536651) (lf 43433863536651)) (node (lf 2056347) (lf 819750793988456494) (lf 2056347) (lf 2056347)) (node (lf 7315693637) (lf 11007123492) (lf 7315693637) (lf 7315693637)) (lf 3326211)) (node (node (lf 19059408916) (lf 139648916504640) (lf 19059408916) (lf 19059408916)) (node (lf 98531217821732469624815622) (lf 9150503893848021368884) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 8389501005) (lf 1071965573368102982) (lf 8389501005) (lf 8389501005)) (lf 3359035)) (node (node (lf 3020251173) (lf 963864884028997662) (lf 3020251173) (lf 3020251173)) (node (lf 8707854109071898083468) (lf 117654187327552) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 112434676557187076642734132) (lf 891803990382395400) (lf 112434676557187076642734132) (lf 112434676557187076642734132)) (lf 3457393))) (node (node (node (lf 2617319431) (lf 107213926957100) (lf 2617319431) (lf 2617319431)) (node (lf 93696104730988573316399126) (lf 783720898397323308) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 2056415) (lf 1130538755796418572) (lf 2056415) (lf 2056415)) (node (lf 1040507) (lf 135252279214136) (lf 1040507) (lf 1040507))) (node (node (lf 1543675923) (lf 1144013272338382900) (lf 1543675923) (lf 1543675923)) (node (lf 4362592311) (lf 1135002771931004974) (lf 4362592311) (lf 4362592311)) (node (lf 7986815079) (lf 1062940781927301158) (lf 7986815079) (lf 7986815079)) (lf 3162383)) (node (node (lf 1351717) (lf 112161125564492) (lf 1351717) (lf 1351717)) (node (lf 44535120437257) (lf 1116992771199598646) (lf 44535120437257) (lf 44535120437257)) (node (lf 1957999) (lf 15570526312) (lf 1957999) (lf 1957999)) (lf 3342661)) (node (node (lf 1062952877763625100) (lf 1144009971319816222) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 53331750412361) (lf 1117002666804510792) (lf 53331750412361) (lf 53331750412361)) (node (lf 9298276040563618513076) (lf 140751447654408) (lf 9298276040563618513076) (lf 9298276040563618513076)) (lf 3375485))) (node (node (node (lf 1188989884648439812) (lf 1116987273641484332) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 1405189058262908980) (lf 918828887084367916) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 23623114832) (lf 1098963530759962638) (lf 23623114832) (lf 23623114832)) (node (lf 9445872513900345131196) (lf 135253084520516) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 14295408787) (lf 1116999922186387510) (lf 14295408787) (lf 14295408787)) (node (lf 581699) (lf 9298113871936450363438) (lf 581699) (lf 581699)) (node (lf 16577781927) (lf 1062950677531951160) (lf 16577781927) (lf 16577781927)) (lf 3359007)) (node (node (lf 10847144907794593103878) (lf 1117009266760155220) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 5302231115) (lf 9371909859828724056118) (lf 5302231115) (lf 5302231115)) (node (lf 139654017630382) (lf 2097403) (lf 139654017630382) (lf 139654017630382)) (lf 3375445)) (node (node (lf 8781505959233624260750) (lf 100062001020958) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14430134419) (lf 1135043453861691470) (lf 14430134419) (lf 14430134419)) (node (lf 140204444672243) (lf 17181016076) (lf 140204444672243) (lf 140204444672243)) (lf 98966985793588)))) (node (node (node (node (lf 1335431) (lf 109964249595934) (lf 1335431) (lf 1335431)) (node (lf 64325255864341) (lf 112155421147166) (lf 64325255864341) (lf 64325255864341)) (node (lf 1761367) (lf 114357464334344) (lf 1761367) (lf 1761367)) (node (lf 9372058511608756486326) (lf 1153030366324899862) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 9887797121270128132100) (lf 1116988373152940067) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 1548459) (lf 9371900847131911159852) (lf 1548459) (lf 1548459)) (node (lf 1990891) (lf 10403102742) (lf 1990891) (lf 1990891)) (node (lf 141304291885304) (lf 8781695128555888640080) (lf 141304291885304) (lf 141304291885304))) (node (node (lf 14429642887) (lf 10939531328) (lf 14429642887) (lf 14429642887)) (node (lf 8412670172896167502018) (lf 954862082686713908) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16040960235) (lf 1130538759554515012) (lf 16040960235) (lf 16040960235)) (lf 3244337)) (node (node (lf 15570763942) (lf 139651063988320) (lf 15570763942) (lf 15570763942)) (node (lf 130305886871749) (lf 1144026463994478656) (lf 130305886871749) (lf 130305886871749)) (node (lf 66528306159701) (lf 140753864188020) (lf 66528306159701) (lf 66528306159701)) (lf 3162467))) (node (node (node (lf 4630683653) (lf 138546787147806) (lf 4630683653) (lf 4630683653)) (node (lf 9002857885867424645268) (lf 1135024762163740702) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1108007568553853078) (lf 828747552983023628) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 136905775456441) (lf 1153029267886997542) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 43433863667727) (lf 107214463942708) (lf 43433863667727) (lf 43433863667727)) (node (lf 532541) (lf 7896026214343152943150) (lf 532541) (lf 532541)) (node (lf 6778560549) (lf 1098968479434702884) (lf 6778560549) (lf 6778560549)) (lf 3514795)) (node (node (lf 157234323775510) (lf 918844288233209928) (lf 157234323775510) (lf 157234323775510)) (node (lf 1035945575462789314) (lf 963869282746941492) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 139104127639757) (lf 1130538759688732742) (lf 139104127639757) (lf 139104127639757)) (lf 3350935)) (node (node (lf 7315234853) (lf 1144008871808172062) (lf 7315234853) (lf 7315234853)) (node (lf 61028197556295) (lf 136347495694400) (lf 61028197556295) (lf 61028197556295)) (node (lf 139104664576213) (lf 1071957873766367240) (lf 139104664576213) (lf 139104664576213)) (lf 3211639))) (node (node (node (lf 4764852231) (lf 918841537910636588) (lf 4764852231) (lf 4764852231)) (node (lf 135801968418967) (lf 9150368781461153497132) (lf 135801968418967) (lf 135801968418967)) (node (lf 1728667) (lf 698140415144149006) (lf 1728667) (lf 1728667)) (node (lf 2089211) (lf 1153055657374416952) (lf 2089211) (lf 2089211))) (node (node (lf 10134659219) (lf 100060054945846) (lf 10134659219) (lf 10134659219)) (node (lf 4228309039) (lf 9150485876150976970798) (lf 4228309039) (lf 4228309039)) (node (lf 7449927719) (lf 1107976778201088038) (lf 7449927719) (lf 7449927719)) (lf 3195157)) (node (node (lf 12148121765) (lf 1135019269370642508) (lf 12148121765) (lf 12148121765)) (node (lf 12101532530700077023240) (lf 900819986267308086) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 7449927759) (lf 15838699628) (lf 7449927759) (lf 7449927759)) (lf 3293511)) (node (node (lf 3154436111) (lf 918833285130780702) (lf 3154436111) (lf 3154436111)) (node (lf 5436448841) (lf 112156629123148) (lf 5436448841) (lf 5436448841)) (node (lf 9298276040562678857908) (lf 16375513096) (lf 9298276040562678857908) (lf 9298276040562678857908)) (lf 3473789))) (node (node (node (lf 145140366778372) (lf 878300895061114926) (lf 145140366778372) (lf 145140366778372)) (node (lf 136901614297269) (lf 94564442964012) (lf 136901614297269) (lf 136901614297269)) (node (lf 827459) (lf 747682760227078164) (lf 827459) (lf 827459)) (node (lf 2089087) (lf 114362497499206) (lf 2089087) (lf 2089087))) (node (node (lf 14295670933) (lf 112155286831139) (lf 14295670933) (lf 14295670933)) (node (lf 1630403) (lf 1135002771931267118) (lf 1630403) (lf 1630403)) (node (lf 8121032807) (lf 1130538758749208632) (lf 8121032807) (lf 8121032807)) (lf 3490079)) (node (node (lf 15503581351) (lf 1144030866671910996) (lf 15503581351) (lf 15503581351)) (node (lf 15772262603) (lf 9298276005921082507318) (lf 15772262603) (lf 15772262603)) (node (lf 909417) (lf 1108013062084804712) (lf 909417) (lf 909417)) (lf 3359063)) (node (node (lf 532525) (lf 109955995140126) (lf 532525) (lf 532525)) (node (lf 46734814781461) (lf 1144030862041153620) (lf 46734814781461) (lf 46734814781461)) (node (lf 140204444672215) (lf 1153029266276384782) (lf 140204444672215) (lf 140204444672215)) (lf 94560953065502))))) (node (node (node (node (node (lf 90117) (lf 98959536447518) (lf 90117) (lf 90117)) (node (lf 12282405043) (lf 6442975262) (lf 12282405043) (lf 12282405043)) (node (lf 1531287650685304852) (lf 1144050653250650208) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 140204310421719) (lf 17181032462) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 2885804043) (lf 107214061174830) (lf 2885804043) (lf 2885804043)) (node (lf 16711622837) (lf 7822320301741961707564) (lf 16711622837) (lf 16711622837)) (node (lf 942147) (lf 10403086356) (lf 942147) (lf 942147)) (node (lf 141304358953199) (lf 134153707094086) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 47830836371475) (lf 5235040320) (lf 47830836371475) (lf 47830836371475)) (node (lf 55531042086981) (lf 819754092523339828) (lf 55531042086981) (lf 55531042086981)) (node (lf 16712016103) (lf 13154607172) (lf 16712016103) (lf 16712016103)) (lf 3260709)) (node (node (lf 127005875364007) (lf 1117010368419266646) (lf 127005875364007) (lf 127005875364007)) (node (lf 59928551710733) (lf 963880277192015936) (lf 59928551710733) (lf 59928551710733)) (node (lf 1657385143260479568) (lf 1130537662727225452) (lf 1657385143260479568) (lf 1657385143260479568)) (lf 3473755))) (node (node (node (lf 1597587) (lf 116561319460894) (lf 1597587) (lf 1597587)) (node (lf 93091568025198314593337364) (lf 1144026463994478622) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1540295949585891398) (lf 138004279394312) (lf 1540295949585891398) (lf 1540295949585891398)) (node (lf 66528306077753) (lf 107763145932836) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 13758472325) (lf 1135014320159031342) (lf 13758472325) (lf 13758472325)) (node (lf 1564827) (lf 1135001672419639340) (lf 1564827) (lf 1564827)) (node (lf 8929278100447367282850) (lf 1130538756467507222) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3187075) (lf 17181802604) (lf 3187075) (lf 3187075))) (node (node (lf 1515671) (lf 136347495456832) (lf 1515671) (lf 1515671)) (node (lf 47834058006599) (lf 1144013269854847028) (lf 47834058006599) (lf 47834058006599)) (node (lf 9224444023324234301610) (lf 13288824902) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3424565)) (node (node (lf 11745468587) (lf 810742494416699422) (lf 11745468587) (lf 11745468587)) (node (lf 130306960629957) (lf 138546787237952) (lf 130306960629957) (lf 130306960629957)) (node (lf 66528306044981) (lf 9932275720) (lf 66528306044981) (lf 66528306044981)) (lf 3211625))) (node (node (node (lf 11074183301) (lf 878297596391964716) (lf 11074183301) (lf 11074183301)) (node (lf 31339772698647) (lf 1144050653250650142) (lf 31339772698647) (lf 31339772698647)) (node (lf 1827037) (lf 16845471756) (lf 1827037) (lf 1827037)) (node (lf 1153058410315284712) (lf 107764488110136) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 95667109314694) (lf 98966986031156) (lf 95667109314694) (lf 95667109314694)) (node (lf 499757) (lf 900815587818078254) (lf 499757) (lf 499757)) (node (lf 16443613413) (lf 882796796832153638) (lf 16443613413) (lf 16443613413)) (lf 3227913)) (node (node (lf 319523) (lf 1117002671837872200) (lf 319523) (lf 319523)) (node (lf 1646665) (lf 9372062981116543303732) (lf 1646665) (lf 1646665)) (node (lf 139104127393965) (lf 1062963871671484496) (lf 139104127393965) (lf 139104127393965)) (lf 3506497)) (node (node (lf 130303739076749) (lf 918829986595848222) (lf 130303739076749) (lf 130303739076749)) (node (lf 12322785372643846045710) (lf 1144052852273938496) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 136905641205973) (lf 1098986069003108360) (lf 136905641205973) (lf 136905641205973)) (lf 3408249))) (node (node (node (lf 11208351879) (lf 963864889196724268) (lf 11208351879) (lf 11208351879)) (node (lf 9076626847213796245654) (lf 810742496161595436) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 16980353237) (lf 891797947900542990) (lf 16980353237) (lf 16980353237)) (node (lf 1711436586065690684) (lf 1153030369411907652) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 3556941843) (lf 963870381587324982) (lf 3556941843) (lf 3556941843)) (node (lf 8523341855) (lf 9150503890549486485550) (lf 8523341855) (lf 8523341855)) (node (lf 16577798375) (lf 1130511270958104632) (lf 16577798375) (lf 16577798375)) (lf 3293463)) (node (node (lf 15369281669) (lf 136352529055822) (lf 15369281669) (lf 15369281669)) (node (lf 128107132035269) (lf 918834385984782390) (lf 128107132035269) (lf 128107132035269)) (node (lf 69826438094895) (lf 16375832692) (lf 69826438094895) (lf 69826438094895)) (lf 3457357)) (node (node (lf 131403384971431) (lf 1135006070465789982) (lf 131403384971431) (lf 131403384971431)) (node (lf 1728595) (lf 1135019264605683788) (lf 1728595) (lf 1728595)) (node (lf 66528440279095) (lf 1108019656671526920) (lf 66528440279095) (lf 66528440279095)) (lf 3408255)))) (node (node (node (node (lf 155659) (lf 100066497314846) (lf 155659) (lf 155659)) (node (lf 16308953267) (lf 918844280247222302) (lf 16308953267) (lf 16308953267)) (node (lf 134704470204565) (lf 85221546491912) (lf 134704470204565) (lf 134704470204565)) (node (lf 140204310323383) (lf 129752305074196) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 7453250302387237781643) (lf 900827139535339566) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 499763) (lf 918828888426643500) (lf 499763) (lf 499763)) (node (lf 1990885) (lf 747682760361295894) (lf 1990885) (lf 1990885)) (node (lf 140204310388927) (lf 1153052359779008582) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 47832447049751) (lf 116553870237760) (lf 47832447049751) (lf 47832447049751)) (node (lf 97926681115943859833552900) (lf 7822239241346715402292) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15638241481) (lf 1062957274601717828) (lf 15638241481) (lf 15638241481)) (lf 3260711)) (node (node (lf 12416508069) (lf 136350381572192) (lf 12416508069) (lf 12416508069)) (node (lf 59928551661581) (lf 1144024264971190336) (lf 59928551661581) (lf 59928551661581)) (node (lf 16577896691) (lf 1099009161364930670) (lf 16577896691) (lf 16577896691)) (lf 3375457))) (node (node (node (lf 1409359877) (lf 10939531294) (lf 1409359877) (lf 1409359877)) (node (lf 134702591025317) (lf 138546787237918) (lf 134702591025317) (lf 134702591025317)) (node (lf 135804653068487) (lf 134148673929224) (lf 135804653068487) (lf 135804653068487)) (node (lf 1693419988264484920) (lf 1153029267752779812) (lf 1693419988264484920) (lf 1693419988264484920))) (node (node (lf 1171471) (lf 819754092724666420) (lf 1171471) (lf 1171471)) (node (lf 2056371) (lf 810743594733699118) (lf 2056371) (lf 2056371)) (node (lf 7047258181) (lf 882795697320525860) (lf 7047258181) (lf 7047258181)) (node (lf 3260675) (lf 1153052362060709992) (lf 3260675) (lf 3260675))) (node (node (lf 1269899) (lf 138546787147840) (lf 1269899) (lf 1269899)) (node (lf 47834057990151) (lf 9298059832039456702516) (lf 47834057990151) (lf 47834057990151)) (node (lf 7315742765) (lf 1130531063107223622) (lf 7315742765) (lf 7315742765)) (lf 3178809)) (node (node (lf 15772016811) (lf 918828887084204062) (lf 15772016811) (lf 15772016811)) (node (lf 8707800064226900869260) (lf 1117009263874179136) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 112434676557187077582389300) (lf 140747554865160) (lf 112434676557187077582389300) (lf 112434676557187077582389300)) (lf 3285391))) (node (node (node (lf 1105927) (lf 878301994438541356) (lf 1105927) (lf 1105927)) (node (lf 65424633159703) (lf 783720897457799212) (lf 65424633159703) (lf 65424633159703)) (node (lf 1810587) (lf 1130534357749841932) (lf 1810587) (lf 1810587)) (node (lf 1153058410315186360) (lf 1153030368606601272) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 1712269) (lf 1116991671687995444) (lf 1712269) (lf 1712269)) (node (lf 16980091061) (lf 963865983540789294) (lf 16980091061) (lf 16980091061)) (node (lf 16443547813) (lf 11141341222) (lf 16443547813) (lf 16443547813)) (lf 3178765)) (node (node (lf 1368227) (lf 954875284275494988) (lf 1368227) (lf 1368227)) (node (lf 44535120453641) (lf 954863182198341686) (lf 44535120453641) (lf 44535120453641)) (node (lf 1135037413930401964) (lf 1107999867945271376) (lf 1135037413930401964) (lf 1135037413930401964)) (lf 3195205)) (node (node (lf 1062944631225090188) (lf 95663954444318) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 44535523156041) (lf 109957605867592) (lf 44535523156041) (lf 44535523156041)) (node (lf 139104664461493) (lf 13959299080) (lf 139104664461493) (lf 139104664461493)) (lf 3539321))) (node (node (node (lf 13356032135) (lf 94564442988588) (lf 13356032135) (lf 13356032135)) (node (lf 66524279136309) (lf 819749696624312364) (lf 66524279136309) (lf 66524279136309)) (node (lf 23623114832) (lf 1062934733740933134) (lf 23623114832) (lf 23623114832)) (node (lf 141304224653533) (lf 129755526299716) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 5704687637) (lf 107214598307894) (lf 5704687637) (lf 5704687637)) (node (lf 1441187619047702584) (lf 1116988373153202222) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 16040911047) (lf 12349300792) (lf 16040911047) (lf 16040911047)) (lf 3473693)) (node (node (lf 8412526040113556504708) (lf 116559172075604) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 127557309112518) (lf 1135007169977630774) (lf 127557309112518) (lf 127557309112518)) (node (lf 1144045712696983726) (lf 16846340214) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 3457359)) (node (node (lf 1071952929991475342) (lf 918834384642424862) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 16309199059) (lf 136347495694414) (lf 16309199059) (lf 16309199059)) (node (lf 113039213253971786519593014) (lf 1153012773467504652) (lf 113039213253971786519593014) (lf 113039213253971786519593014)) (lf 3539327)))) (node (node (node (node (lf 1335429) (lf 10939269150) (lf 1335429) (lf 1335429)) (node (lf 64324987412501) (lf 1117002666804314142) (lf 64324987412501) (lf 64324987412501)) (node (lf 1098995421161226388) (lf 108862053597192) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 9372063017957968232630) (lf 1153055654958497812) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 3020005381) (lf 95663954444323) (lf 3020005381) (lf 3020005381)) (node (lf 11585104751533025017898) (lf 94564443078700) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 1990887) (lf 1130511268676403222) (lf 1990887) (lf 1990887)) (node (lf 9445881521099197104318) (lf 130855843250256) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 12282159251) (lf 117653516083264) (lf 12282159251) (lf 12282159251)) (node (lf 117111478853765) (lf 900818886352961588) (lf 117111478853765) (lf 117111478853765)) (node (lf 7315742795) (lf 1098986071620747332) (lf 7315742795) (lf 7315742795)) (lf 3244331)) (node (node (lf 12349391012) (lf 138546787385411) (lf 12349391012) (lf 12349391012)) (node (lf 12249124496039062568972) (lf 112156629106752) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 9224480056519836713138) (lf 140753461534830) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3490145))) (node (node (node (lf 2483134469) (lf 136347495456798) (lf 2483134469) (lf 2483134469)) (node (lf 9002857885867424759956) (lf 1135023662652096542) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 999917328870719638) (lf 698139315498287116) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 136905775554745) (lf 17181212708) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 25840603750407) (lf 107214463828020) (lf 25840603750407) (lf 25840603750407)) (node (lf 9224227824150015983770) (lf 7379517380278345973806) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 7315693605) (lf 1044925283906158628) (lf 7315693605) (lf 7315693605)) (lf 3416479)) (node (node (lf 19059408908) (lf 139646432993344) (lf 19059408908) (lf 19059408908)) (node (lf 98531217821735768159698950) (lf 98962489589812) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 8389500973) (lf 1130534361642156102) (lf 8389500973) (lf 8389500973)) (lf 3391803)) (node (node (lf 3020251149) (lf 94564442800158) (lf 3020251149) (lf 3020251149)) (node (lf 61028331806791) (lf 1117010363385823296) (lf 61028331806791) (lf 61028331806791)) (node (lf 139104933028083) (lf 11140382728) (lf 139104933028083) (lf 139104933028083)) (lf 3482023))) (node (node (node (lf 4764803079) (lf 900814494413422636) (lf 4764803079) (lf 4764803079)) (node (lf 135802102669479) (lf 7822203208151649861676) (lf 135802102669479) (lf 135802102669479)) (node (lf 1826971) (lf 140747891376140) (lf 1826971) (lf 1826971)) (node (lf 1007731) (lf 17181376568) (lf 1007731) (lf 1007731))) (node (node (lf 3422724115) (lf 1144013269854871604) (lf 3422724115) (lf 3422724115)) (node (lf 4362592303) (lf 1144009971319963694) (lf 4362592303) (lf 4362592303)) (node (lf 7047274567) (lf 1071947981182058534) (lf 7047274567) (lf 7047274567)) (lf 3244303)) (node (node (lf 10773132750418740527108) (lf 112156629106755) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 57729259970569) (lf 1135007169977516086) (lf 57729259970569) (lf 57729259970569)) (node (lf 8523735147) (lf 15570264168) (lf 8523735147) (lf 8523735147)) (lf 3162439)) (node (node (lf 1433647) (lf 819754091852234782) (lf 1433647) (lf 1433647)) (node (lf 5436465225) (lf 1135017065582428232) (lf 5436465225) (lf 5436465225)) (node (lf 9298276040563618382004) (lf 15570108424) (lf 9298276040563618382004) (lf 9298276040563618382004)) (lf 3391869))) (node (node (node (lf 1188989884648439812) (lf 1116999921515298860) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 1405189058732695604) (lf 94563235004460) (lf 1405189058732695604) (lf 1405189058732695604)) (node (lf 23623114832) (lf 140747891392526) (lf 23623114832) (lf 23623114832)) (node (lf 9445872513900345000124) (lf 17181474884) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 117110136283283) (lf 1144021519950659638) (lf 117110136283283) (lf 117110136283283)) (node (lf 614467) (lf 963865984212058158) (lf 614467) (lf 614467)) (node (lf 15503777959) (lf 1071957876786708536) (lf 15503777959) (lf 15503777959)) (lf 3408159)) (node (node (lf 10847144912192639614982) (lf 1117009263874179139) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 7181279307) (lf 1116992771199860790) (lf 7181279307) (lf 7181279307)) (node (lf 7449976937) (lf 1062977065811017832) (lf 7449976937) (lf 7449976937)) (lf 3391829)) (node (node (lf 4362461229) (lf 1116992771199516702) (lf 4362461229) (lf 4362461229)) (node (lf 16309182611) (lf 963886874932985940) (lf 16309182611) (lf 16309182611)) (node (lf 136905775538391) (lf 1153055654421626892) (lf 136905775538391) (lf 136905775538391)) (lf 13086867491)))) (node (node (node (node (lf 1597575) (lf 5235040286) (lf 1597575) (lf 1597575)) (node (lf 64325524299813) (lf 954875276826345502) (lf 64325524299813) (lf 64325524299813)) (node (lf 65426781003847) (lf 1269768) (lf 65426781003847) (lf 65426781003847)) (node (lf 2039929) (lf 135249997512726) (lf 2039929) (lf 2039929))) (node (node (lf 11610988683) (lf 1116988376039227438) (lf 11610988683) (lf 11610988683)) (node (lf 1548443) (lf 963864884700430380) (lf 1548443) (lf 1548443)) (node (lf 1925315) (lf 16845553686) (lf 1925315) (lf 1925315)) (node (lf 17249059068) (lf 1153051260938453072) (lf 17249059068) (lf 17249059068))) (node (node (lf 14429905047) (lf 6442999872) (lf 14429905047) (lf 14429905047)) (node (lf 8412634141899923931268) (lf 963869282075672628) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15906726091) (lf 140750642962500) (lf 15906726091) (lf 15906726091)) (lf 3195187)) (node (node (lf 15570763940) (lf 1135043456478969976) (lf 15570763940) (lf 15570763940)) (node (lf 121510062301381) (lf 116553870327872) (lf 121510062301381) (lf 121510062301381)) (node (lf 66528306159669) (lf 140754334679156) (lf 66528306159669) (lf 66528306159669)) (lf 3195235))) (node (node (node (lf 4630814725) (lf 139646432993310) (lf 4630814725) (lf 4630814725)) (node (lf 1499191) (lf 136347495694366) (lf 1499191) (lf 1499191)) (node (lf 9076798001593970114710) (lf 882790748511567884) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 141303956283625) (lf 108862791794726) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 9961448981879698046982) (lf 954862087988478004) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 8389140541) (lf 819750796135940142) (lf 8389140541) (lf 8389140541)) (node (lf 15906709733) (lf 140748495478820) (lf 15906709733) (lf 15906709733)) (lf 3547567)) (node (node (lf 157234323775502) (lf 109964249645128) (lf 157234323775502) (lf 157234323775502)) (node (lf 963880284776317062) (lf 1116991671688233012) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 139104127639725) (lf 140750777180230) (lf 139104127639725) (lf 139104127639725)) (lf 3375425)) (node (node (lf 7315234829) (lf 810743593928343582) (lf 7315234829) (lf 7315234829)) (node (lf 43435743043599) (lf 138546787385408) (lf 43435743043599) (lf 43435743043599)) (node (lf 139104664576181) (lf 936856480001851400) (lf 139104664576181) (lf 139104664576181)) (lf 3252619))) (node (node (node (lf 2617434119) (lf 94568939372588) (lf 2617434119) (lf 2617434119)) (node (lf 135801968320663) (lf 9297942734051098345516) (lf 135801968320663) (lf 135801968320663)) (node (lf 2056395) (lf 738675560569667598) (lf 2056395) (lf 2056395)) (node (lf 2056435) (lf 108864805060676) (lf 2056435) (lf 2056435))) (node (node (lf 14161207443) (lf 107214598045750) (lf 14161207443) (lf 14161207443)) (node (lf 4228309023) (lf 9298059828740921819182) (lf 4228309023) (lf 4228309023)) (node (lf 7986798663) (lf 1130538757541249062) (lf 7986798663) (lf 7986798663)) (lf 3277077)) (node (node (lf 11611185285) (lf 116561319460942) (lf 11611185285) (lf 11611185285)) (node (lf 12101532530700077006856) (lf 900819987475267638) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 8523735119) (lf 16846258284) (lf 8523735119) (lf 8523735119)) (lf 3342663)) (node (node (lf 7449468967) (lf 98961281417246) (lf 7449468967) (lf 7449468967)) (node (lf 6510223437) (lf 1117004865827618892) (lf 6510223437) (lf 6510223437)) (node (lf 2023543) (lf 16509747208) (lf 2023543) (lf 2023543)) (lf 3506557))) (node (node (node (lf 1138699) (lf 819750800632234030) (lf 1138699) (lf 1138699)) (node (lf 1515703) (lf 1116987273641459756) (lf 1515703) (lf 1515703)) (node (lf 827427) (lf 882790749048438804) (lf 827427) (lf 827427)) (node (lf 1720444884832141422) (lf 1153035867104346182) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 117110136283269) (lf 112161125400640) (lf 117110136283269) (lf 117110136283269)) (node (lf 1663171) (lf 1144009971320225838) (lf 1663171) (lf 1663171)) (node (lf 7047274569) (lf 140749837656120) (lf 7047274569) (lf 7047274569)) (lf 3522847)) (node (node (lf 12282290311) (lf 117658683703382) (lf 12282290311) (lf 12282290311)) (node (lf 13758980235) (lf 9372062982216054931510) (lf 13758980235) (lf 13758980235)) (node (lf 909393) (lf 1108013059937321064) (lf 909393) (lf 909393)) (lf 3424599)) (node (node (lf 167130062766124) (lf 112155286831134) (lf 167130062766124) (lf 167130062766124)) (node (lf 64327135158293) (lf 1117010363385905238) (lf 64327135158293) (lf 64327135158293)) (node (lf 140204444672183) (lf 1153030365788028942) (lf 140204444672183) (lf 140204444672183)) (lf 94568939094046))))) (node (node (node (node (node (lf 548869) (lf 98966985670686) (lf 548869) (lf 548869)) (node (lf 12148170899) (lf 136347495432222) (lf 12148170899) (lf 12148170899)) (node (lf 12544308434414017740820) (lf 1144052852273938528) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 140204310421687) (lf 107762072190996) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 5033287691) (lf 900815587817930787) (lf 5033287691) (lf 5033287691)) (node (lf 16711622837) (lf 900814489917128748) (lf 16711622837) (lf 16711622837)) (node (lf 106994141370981130044981282) (lf 1044920335634071572) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 141304358953183) (lf 135253218738246) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 47832446984211) (lf 13086867520) (lf 47832446984211) (lf 47832446984211)) (node (lf 97926090784102505085681668) (lf 7379517383576880857140) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15638257865) (lf 13154345028) (lf 15638257865) (lf 15638257865)) (lf 3309861)) (node (node (lf 127005338427527) (lf 1135024766928781398) (lf 127005338427527) (lf 127005338427527)) (node (lf 59928820162629) (lf 109957605818432) (lf 59928820162629) (lf 59928820162629)) (node (lf 1990771) (lf 1108015261108060268) (lf 1990771) (lf 1990771)) (lf 3490139))) (node (node (node (lf 7158066364012550996100) (lf 117658683621406) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 93091568025196665124454420) (lf 116553870327838) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1540278906820018198) (lf 129752774836232) (lf 1540278906820018198) (lf 1540278906820018198)) (node (lf 1693419988264583272) (lf 8781532974780047196196) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 13758734477) (lf 1144021519413788718) (lf 13758734477) (lf 13758734477)) (node (lf 2056383) (lf 1144008871808598060) (lf 2056383) (lf 2056383)) (node (lf 1876069) (lf 140747891458070) (lf 1876069) (lf 1876069)) (node (lf 3195139) (lf 135256305746036) (lf 3195139) (lf 3195139))) (node (node (lf 1515669) (lf 136352529055808) (lf 1515669) (lf 1515669)) (node (lf 56630151028807) (lf 7527172400960118521908) (lf 56630151028807) (lf 56630151028807)) (node (lf 1941613) (lf 13288562758) (lf 1941613) (lf 1941613)) (lf 3522869)) (node (node (lf 11611234443) (lf 819749693805658142) (lf 11611234443) (lf 11611234443)) (node (lf 130305886822541) (lf 139646433083456) (lf 130305886822541) (lf 130305886822541)) (node (lf 66528305913909) (lf 747680004065902600) (lf 66528305913909) (lf 66528305913909)) (lf 3309929))) (node (node (node (lf 13221666949) (lf 810742494416699427) (lf 13221666949) (lf 13221666949)) (node (lf 65424767508519) (lf 1144052852273938462) (lf 65424767508519) (lf 65424767508519)) (node (lf 1810643) (lf 1044920335097200652) (lf 1810643) (lf 1810643)) (node (lf 9445854497302812360888) (lf 1153029269094957112) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1171597) (lf 98962489499700) (lf 1171597) (lf 1171597)) (node (lf 8389107757) (lf 918829986595995694) (lf 8389107757) (lf 8389107757)) (node (lf 15906676933) (lf 891803996086911014) (lf 15906676933) (lf 15906676933)) (lf 3260681)) (node (node (lf 352291) (lf 1135017070347386952) (lf 352291) (lf 352291)) (node (lf 44535120453701) (lf 900819985864589366) (lf 44535120453701) (lf 44535120453701)) (node (lf 1135037413930598604) (lf 1071971070926241872) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 3522881)) (node (node (lf 130304812884109) (lf 95662746484766) (lf 130304812884109) (lf 130304812884109)) (node (lf 12322920481182758551566) (lf 918844280381472840) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 136905641205941) (lf 140750642249736) (lf 136905641205941) (lf 136905641205941)) (lf 3424633))) (node (node (node (lf 13355835527) (lf 963877534184423468) (lf 13355835527) (lf 13355835527)) (node (lf 9076653869361651826838) (lf 810742497369554988) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16980353229) (lf 936833944174329870) (lf 16980353229) (lf 16980353229)) (node (lf 141304224719085) (lf 114362363281476) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 5704425491) (lf 963877534855512118) (lf 5704425491) (lf 5704425491)) (node (lf 12819292335) (lf 9298077843139431333934) (lf 12819292335) (lf 12819292335)) (node (lf 15638257863) (lf 891813891691561016) (lf 15638257863) (lf 15638257863)) (lf 3375389)) (node (node (lf 99517413499013) (lf 139651063988302) (lf 99517413499013) (lf 99517413499013)) (node (lf 114362699792580) (lf 9150503894947532996662) (lf 114362699792580) (lf 114362699792580)) (node (lf 140203773485231) (lf 16375570548) (lf 140203773485231) (lf 140203773485231)) (lf 3490125)) (node (node (lf 131403384938639) (lf 1144013269854748702) (lf 131403384938639) (lf 131403384938639)) (node (lf 5839167571) (lf 1144026463994642508) (lf 5839167571) (lf 5839167571)) (node (lf 66528440148023) (lf 1153003977374351372) (lf 66528440148023) (lf 66528440148023)) (lf 3441023)))) (node (node (node (node (lf 548883) (lf 100060054863902) (lf 548883) (lf 548883)) (node (lf 16308920467) (lf 109956397858846) (lf 16308920467) (lf 16308920467)) (node (lf 1098999269653364932) (lf 137999849668616) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 140204310192311) (lf 134150351650836) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1155085) (lf 918841538044854318) (lf 1155085) (lf 1155085)) (node (lf 1007677) (lf 9150503889449974857772) (lf 1007677) (lf 1007677)) (node (lf 1876163) (lf 1130494776001740822) (lf 1876163) (lf 1876163)) (node (lf 9445881521099734106334) (lf 1153055658313941062) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 10256632915856606773254) (lf 116561319460928) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 117111747322053) (lf 819754094670823476) (lf 117111747322053) (lf 117111747322053)) (node (lf 16712016073) (lf 1130533261996294212) (lf 16712016073) (lf 16712016073)) (lf 3309863)) (node (node (lf 15637733541) (lf 136347495694403) (lf 15637733541) (lf 15637733541)) (node (lf 12249124497688531386436) (lf 112155421147200) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 16443662515) (lf 1130537662861443182) (lf 16443662515) (lf 16443662515)) (lf 3408225))) (node (node (node (lf 2483101701) (lf 6442999838) (lf 2483101701) (lf 2483101701)) (node (lf 134702322458773) (lf 139646433083422) (lf 134702322458773) (lf 134702322458773)) (node (lf 135804653068439) (lf 138005219033096) (lf 135804653068439) (lf 135804653068439)) (node (lf 1693419988130267192) (lf 108862657576996) (lf 1693419988130267192) (lf 1693419988130267192))) (node (node (lf 25840603750411) (lf 98960341893155) (lf 25840603750411) (lf 25840603750411)) (node (lf 1400987) (lf 810743596881182766) (lf 1400987) (lf 1400987)) (node (lf 7047258149) (lf 891802896575283236) (lf 7047258149) (lf 7047258149)) (lf 3293443)) (node (node (lf 156134677839884) (lf 138551552344128) (lf 156134677839884) (lf 156134677839884)) (node (lf 98530627489893313900199942) (lf 9371846808334429126708) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 8389501029) (lf 1062958374113345606) (lf 8389501029) (lf 8389501029)) (lf 3211577)) (node (node (lf 8633859947400709554314) (lf 94563234840606) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8707854109071898132620) (lf 1135023662652096576) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 112434676557187077582258228) (lf 11006148616) (lf 112434676557187077582258228) (lf 112434676557187077582258228)) (lf 3375473))) (node (node (node (lf 1006706695) (lf 94562295316515) (lf 1006706695) (lf 1006706695)) (node (lf 93696104730989123407855654) (lf 7379481350381815316524) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1827027) (lf 1098963530625744908) (lf 1827027) (lf 1827027)) (node (lf 1153058410180968632) (lf 114361557975096) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 13959807116) (lf 1135006073083625524) (lf 13959807116) (lf 13959807116)) (node (lf 16980091053) (lf 95663954591790) (lf 16980091053) (lf 16980091053)) (node (lf 15369543845) (lf 16845684774) (lf 15369543845) (lf 15369543845)) (lf 3195149)) (node (node (lf 1400995) (lf 963882483530252364) (lf 1400995) (lf 1400995)) (node (lf 57729259986953) (lf 963870381587300406) (lf 57729259986953) (lf 57729259986953)) (node (lf 9298226494919463764140) (lf 1130538760359821392) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3227973)) (node (node (lf 1062952877763674252) (lf 1116988373152940062) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 53331750412365) (lf 1117002666804363336) (lf 53331750412365) (lf 53331750412365)) (node (lf 139104664330421) (lf 1071971067906097160) (lf 139104664330421) (lf 139104664330421)) (lf 3187075))) (node (node (node (lf 891803995751956615) (lf 107213927219244) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 66524816023607) (lf 9150404810258172526636) (lf 66524816023607) (lf 66524816023607)) (node (lf 23623114832) (lf 1071941932995690510) (lf 23623114832) (lf 23623114832)) (node (lf 139104664527069) (lf 130855037943876) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 10182981059645083369476) (lf 1116992771199516707) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1597507) (lf 1135002771931119662) (lf 1597507) (lf 1597507)) (node (lf 16040911015) (lf 12349038648) (lf 16040911015) (lf 16040911015)) (lf 3490077)) (node (node (lf 1368103) (lf 116554675683395) (lf 1368103) (lf 1368103)) (node (lf 127557309112516) (lf 954863183003811894) (lf 127557309112516) (lf 127557309112516)) (node (lf 131407344877742) (lf 2097307) (lf 131407344877742) (lf 131407344877742)) (lf 3277139)) (node (node (lf 1071961176664260750) (lf 100060793061406) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 14295916691) (lf 138546787385422) (lf 14295916691) (lf 14295916691)) (node (lf 113038991888536552793096246) (lf 1153030365653811212) (lf 113038991888536552793096246) (lf 113038991888536552793096246)) (lf 107213926793251)))) (node (node (node (node (lf 1597573) (lf 4496818206) (lf 1597573) (lf 1597573)) (node (lf 31339638464533) (lf 1135017065582231582) (lf 31339638464533) (lf 31339638464533)) (node (lf 9003002017000365523092) (lf 138001997414408) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 9150697582724241866934) (lf 7305658333195195957270) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 5167489029) (lf 95663954616366) (lf 5167489029) (lf 5167489029)) (node (lf 1564861) (lf 1135001672419491884) (lf 1564861) (lf 1564861)) (node (lf 1892547) (lf 891797948437413910) (lf 1892547) (lf 1892547)) (node (lf 9408965512754617893054) (lf 135253889826896) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 14429642899) (lf 117660831105088) (lf 14429642899) (lf 14429642899)) (node (lf 125908377247941) (lf 918833285130879028) (lf 125908377247941) (lf 125908377247941)) (node (lf 7449960491) (lf 1130537660042870852) (lf 7449960491) (lf 7449960491)) (lf 3359023)) (node (node (lf 15570616484) (lf 138551552344160) (lf 15570616484) (lf 15570616484)) (node (lf 12249124497688531337228) (lf 1117004865827602496) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 2007157) (lf 140754334629998) (lf 2007157) (lf 2007157)) (lf 3514795))) (node (node (node (lf 4630618117) (lf 136352529055774) (lf 4630618117) (lf 4630618117)) (node (lf 9002839869819446395028) (lf 1144030862041055262) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1108007568553951382) (lf 738675560435449868) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 141303956300009) (lf 1153056755543883812) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 43432789794823) (lf 900827139937992756) (lf 43432789794823) (lf 43432789794823)) (node (lf 4362575925) (lf 819750794927980590) (lf 4362575925) (lf 4362575925)) (node (lf 7852564549) (lf 1062939682415673380) (lf 7852564549) (lf 7852564549)) (lf 3449251)) (node (node (lf 34636696838159) (lf 139651063988288) (lf 34636696838159) (lf 34636696838159)) (node (lf 127008023060679) (lf 1116991671688085556) (lf 127008023060679) (lf 127008023060679)) (node (lf 7315497005) (lf 1098987171132375110) (lf 7315497005) (lf 7315497005)) (lf 3440955)) (node (node (lf 59926403964941) (lf 1116987273641295902) (lf 59926403964941) (lf 59926403964941)) (node (lf 44535523106831) (lf 1135024762163740736) (lf 44535523106831) (lf 44535523106831)) (node (lf 136905641320661) (lf 140748628738056) (lf 136905641320661) (lf 136905641320661)) (lf 3195253))) (node (node (node (lf 1543626759) (lf 900827139401121836) (lf 1543626759) (lf 1543626759)) (node (lf 135802102669463) (lf 7895990184446622285868) (lf 135802102669463) (lf 135802102669463)) (node (lf 1728715) (lf 140754333827084) (lf 1728715) (lf 1728715)) (node (lf 1007723) (lf 1153051259327840312) (lf 1007723) (lf 1007723))) (node (node (lf 3422740499) (lf 100059853537315) (lf 3422740499) (lf 3422740499)) (node (lf 4362592287) (lf 7527172397661583638574) (lf 4362592287) (lf 4362592287)) (node (lf 7047274535) (lf 1130534359494672422) (lf 7047274535) (lf 7047274535)) (lf 3260687)) (node (node (lf 10773348923200854310916) (lf 112163273048140) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 57729796874249) (lf 1144014369366474806) (lf 57729796874249) (lf 57729796874249)) (node (lf 7449960527) (lf 16846225512) (lf 7449960527) (lf 7449960527)) (lf 3211591)) (node (node (lf 3154468903) (lf 98960341893150) (lf 3154468903) (lf 3154468903)) (node (lf 6510223439) (lf 9298276015816687157320) (lf 6510223439) (lf 6510223439)) (node (lf 9150688575524852891828) (lf 15838576648) (lf 9150688575524852891828) (lf 9150688575524852891828)) (lf 3416479))) (node (node (node (lf 1188989884648439812) (lf 1135001675037114412) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 12416639157) (lf 954857684640202796) (lf 12416639157) (lf 12416639157)) (node (lf 843877) (lf 140754333843470) (lf 843877) (lf 843877)) (node (lf 9445872513899808129212) (lf 1153051260133146692) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 12147925125) (lf 109955995140131) (lf 12147925125) (lf 12147925125)) (node (lf 680003) (lf 9298122879135705120814) (lf 680003) (lf 680003)) (node (lf 9076870068535266164902) (lf 1130534360702631992) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3440927)) (node (node (lf 12282355879) (lf 1135023665269669972) (lf 12282355879) (lf 12282355879)) (node (lf 5302214667) (lf 1135007169977778230) (lf 5302214667) (lf 5302214667)) (node (lf 7449976913) (lf 1071984265065775208) (lf 7449976913) (lf 7449976913)) (lf 3424597)) (node (node (lf 385069) (lf 1135007169977434142) (lf 385069) (lf 385069)) (node (lf 1744981) (lf 1117009263874277460) (lf 1744981) (lf 1744981)) (node (lf 136905775538359) (lf 101164599672846) (lf 136905775538359) (lf 136905775538359)) (lf 117660831105059)))) (node (node (node (node (lf 1204363) (lf 13086867486) (lf 1204363) (lf 1204363)) (node (lf 64324987297813) (lf 112156629106718) (lf 64324987297813) (lf 64324987297813)) (node (lf 47834326425623) (lf 1007624) (lf 47834326425623) (lf 47834326425623)) (node (lf 66528440393833) (lf 17181098006) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 13758472331) (lf 1116999921649516590) (lf 13758472331) (lf 13758472331)) (node (lf 2056381) (lf 9298122878036193493036) (lf 2056381) (lf 2056381)) (node (lf 1925283) (lf 1044920335768289302) (lf 1925283) (lf 1925283)) (node (lf 17249059064) (lf 1153055658985029712) (lf 17249059064) (lf 17249059064))) (node (node (lf 963870385950048390) (lf 13087014976) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 8412670170696942895236) (lf 98962489475124) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15906726059) (lf 140754334285892) (lf 15906726059) (lf 15906726059)) (lf 3309875)) (node (node (lf 1400875) (lf 1144050653250650179) (lf 1400875) (lf 1400875)) (node (lf 130306155323589) (lf 117653516173376) (lf 130306155323589) (lf 130306155323589)) (node (lf 68727329415253) (lf 140753998405750) (lf 68727329415253) (lf 68727329415253)) (lf 3309923))) (node (node (node (lf 10000375941) (lf 139651063988254) (lf 10000375941) (lf 10000375941)) (node (lf 31339772796967) (lf 138546787385374) (lf 31339772796967) (lf 31339772796967)) (node (lf 680011) (lf 891797947766325260) (lf 680011) (lf 680011)) (node (lf 141303956283577) (lf 1153030367398641702) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 9961593105863866925062) (lf 954862082686738484) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 4094074925) (lf 9150404811357684154414) (lf 4094074925) (lf 4094074925)) (node (lf 16443580645) (lf 140754334023716) (lf 16443580645) (lf 16443580645)) (lf 3383707)) (node (node (lf 1288063580368977934) (lf 954873085252239432) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 1035937878814244998) (lf 1135006070466150452) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 130307900154029) (lf 140754334302278) (lf 130307900154029) (lf 130307900154029)) (lf 3408193)) (node (node (lf 59926403915789) (lf 819750793317302302) (lf 59926403915789) (lf 59926403915789)) (node (lf 61028197556239) (lf 139646433230912) (lf 61028197556239) (lf 61028197556239)) (node (lf 139104933028069) (lf 13153894408) (lf 139104933028069) (lf 139104933028069)) (lf 3277175))) (node (node (node (lf 4764917767) (lf 107213927071788) (lf 4764917767) (lf 4764917767)) (node (lf 7010591510958326464662) (lf 9371729710346070769708) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1663131) (lf 747682759824424974) (lf 1663131) (lf 1663131)) (node (lf 2056427) (lf 8707755023276515573828) (lf 2056427) (lf 2056427))) (node (node (lf 14161436819) (lf 900827140072210486) (lf 14161436819) (lf 14161436819)) (node (lf 8523341879) (lf 9371846805035894243374) (lf 8523341879) (lf 8523341879)) (node (lf 7986798631) (lf 140748629696550) (lf 7986798631) (lf 7986798631)) (lf 3293461)) (node (node (lf 15369347237) (lf 117660831105102) (lf 15369347237) (lf 15369347237)) (node (lf 114912455614661) (lf 9150485880549023481910) (lf 114912455614661) (lf 114912455614661)) (node (lf 8523735087) (lf 15973179502) (lf 8523735087) (lf 8523735087)) (lf 3457353)) (node (node (lf 7449468943) (lf 954862082686615582) (lf 7449468943) (lf 7449468943)) (node (lf 6510223433) (lf 954875277631717452) (lf 6510223433) (lf 6510223433)) (node (lf 69827109511283) (lf 2097160) (lf 69827109511283) (lf 69827109511283)) (lf 3539325))) (node (node (node (lf 1006739467) (lf 878301994572759086) (lf 1006739467) (lf 1006739467)) (node (lf 16711622839) (lf 1135001672419377196) (lf 16711622839) (lf 16711622839)) (node (lf 942183) (lf 1130511268542185492) (lf 942183) (lf 942183)) (node (lf 1720444884832141374) (lf 127556637229126) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 954862087049461892) (lf 112163272884288) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1728707) (lf 9298276001523035996206) (lf 1728707) (lf 1728707)) (node (lf 8121032777) (lf 891820488761327684) (lf 8121032777) (lf 8121032777)) (lf 3178789)) (node (node (lf 15503646887) (lf 117654187327555) (lf 15503646887) (lf 15503646887)) (node (lf 15772246155) (lf 918844280247222336) (lf 15772246155) (lf 15772246155)) (node (lf 893033) (lf 1071986464089030764) (lf 893033) (lf 893033)) (lf 3539287)) (node (node (lf 1466419) (lf 5235015710) (lf 1466419) (lf 1466419)) (node (lf 64327135043605) (lf 1135024762163822678) (lf 64327135043605) (lf 64327135043605)) (node (lf 136905775440087) (lf 114358739402766) (lf 136905775440087) (lf 136905775440087)) (lf 107213926793246))))) (node (node (node (node (node (lf 90119) (lf 98960543219742) (lf 90119) (lf 90119)) (node (lf 16308936883) (lf 138546787123230) (lf 16308936883) (lf 16308936883)) (node (lf 117112149942421) (lf 90170356359204) (lf 117112149942421) (lf 117112149942421)) (node (lf 135805995245751) (lf 1153029266679037972) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 9597722763) (lf 900815593925050414) (lf 9597722763) (lf 9597722763)) (node (lf 2039993) (lf 918828887218683948) (lf 2039993) (lf 2039993)) (node (lf 1892581) (lf 1071941933398343700) (lf 1892581) (lf 1892581)) (node (lf 141304358887647) (lf 17181491270) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 30238650327047) (lf 116553870213155) (lf 30238650327047) (lf 30238650327047)) (node (lf 97926681079912863791333380) (lf 7527091336166825705524) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 136904835899593) (lf 16845930564) (lf 136904835899593) (lf 136904835899593)) (lf 3162407)) (node (node (lf 127005875298439) (lf 1144031961552699459) (lf 127005875298439) (lf 127005875298439)) (node (lf 44535388872717) (lf 1117002666804314176) (lf 44535388872717) (lf 44535388872717)) (node (lf 7986913395) (lf 140753327317100) (lf 7986913395) (lf 7986913395)) (lf 3539291))) (node (node (node (lf 1089541) (lf 117653516083230) (lf 1089541) (lf 1089541)) (node (lf 134702322573477) (lf 6443089950) (lf 134702322573477) (lf 134702322573477)) (node (lf 1540295949585891350) (lf 130852286480392) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 13872496543863466164280) (lf 9002893903664964468772) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 112711552835717) (lf 819754091852234787) (lf 112711552835717) (lf 112711552835717)) (node (lf 1466539) (lf 9298276000423524368428) (lf 1466539) (lf 1466539)) (node (lf 7315726437) (lf 747687708499165220) (lf 7315726437) (lf 7315726437)) (node (lf 3219847) (lf 17181868148) (lf 3219847) (lf 3219847))) (node (node (lf 12349259924) (lf 138546787123235) (lf 12349259924) (lf 12349259924)) (node (lf 56630687899719) (lf 900818887963639860) (lf 56630687899719) (lf 56630687899719)) (node (lf 8389501035) (lf 16845946950) (lf 8389501035) (lf 8389501035)) (lf 3359031)) (node (node (lf 15772000427) (lf 94562295316510) (lf 15772000427) (lf 15772000427)) (node (lf 8707854109071898132676) (lf 963886874261880896) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 68727329169461) (lf 891795194289242120) (lf 68727329169461) (lf 68727329169461)) (lf 3359083))) (node (node (node (lf 13221798021) (lf 810742501865848876) (lf 13221798021) (lf 13221798021)) (node (lf 65424767508503) (lf 6641611587432091074604) (lf 65424767508503) (lf 65424767508503)) (node (lf 1810635) (lf 1062934733606715404) (lf 1810635) (lf 1810635)) (node (lf 1153058410315284664) (lf 7674737348549831868472) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 14026924173) (lf 107214464090164) (lf 14026924173) (lf 14026924173)) (node (lf 1024061) (lf 95662746632238) (lf 1024061) (lf 1024061)) (node (lf 15906676901) (lf 1130512369261789222) (lf 15906676901) (lf 15906676901)) (lf 3293449)) (node (node (lf 417827) (lf 1144024269602144328) (lf 417827) (lf 417827)) (node (lf 57729259987013) (lf 918834384642506806) (lf 57729259987013) (lf 57729259987013)) (node (lf 1135037413930598572) (lf 1130534362313244752) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3547567)) (node (node (lf 846771849111306380) (lf 954858784151683102) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 12322920481182758518798) (lf 9150503904843137646664) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 136905641074869) (lf 13288128520) (lf 136905641074869) (lf 136905641074869)) (lf 3449251))) (node (node (node (lf 11208417415) (lf 94564442800163) (lf 11208417415) (lf 11208417415)) (node (lf 1515577) (lf 9297969755648862617644) (lf 1515577) (lf 1515577)) (node (lf 138553297895628) (lf 10403037198) (lf 138553297895628) (lf 138553297895628)) (node (lf 141304224719069) (lf 1153035866970128452) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 3556941829) (lf 100066497658934) (lf 3556941829) (lf 3556941829)) (node (lf 17114325175) (lf 9371864819434403758126) (lf 17114325175) (lf 17114325175)) (node (lf 15638257831) (lf 1130512370469748792) (lf 15638257831) (lf 15638257831)) (lf 3391773)) (node (node (lf 125906229502117) (lf 963886874261880899) (lf 125906229502117) (lf 125906229502117)) (node (lf 1044949476249747652) (lf 100062001217590) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 140203773452463) (lf 16846323828) (lf 140203773452463) (lf 140203773452463)) (lf 3539277)) (node (node (lf 855780147877691534) (lf 100059853537310) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 102158438002440724053245970) (lf 116554675683406) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 69826975031351) (lf 7674584201973245181964) (lf 69826975031351) (lf 69826975031351)) (lf 3473791)))) (node (node (node (node (lf 77978150488493595035746308) (lf 107214597963806) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8929043885775664726162) (lf 954873077803057182) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 990909030104334484) (lf 107762541953032) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 9372063017957968363734) (lf 17181081620) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 3020005387) (lf 107214061289518) (lf 3020005387) (lf 3020005387)) (node (lf 1007679) (lf 9298077842039919706156) (lf 1007679) (lf 1007679)) (node (lf 1876131) (lf 1130504671606538262) (lf 1876131) (lf 1876131)) (node (lf 9445881521099734106302) (lf 127557308317776) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 10256777044238822162438) (lf 117653516058659) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 112713432342661) (lf 9297978767246163886132) (lf 112713432342661) (lf 112713432342661)) (node (lf 1117020816129425608) (lf 1071964473856475204) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3326247)) (node (node (lf 15637880999) (lf 136352529055840) (lf 15637880999) (lf 15637880999)) (node (lf 12248998395249496195084) (lf 954875276826345536) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 16577880243) (lf 1108016360619688046) (lf 16577880243) (lf 16577880243)) (lf 3440993))) (node (node (node (lf 4630585349) (lf 13087014942) (lf 4630585349) (lf 4630585349)) (node (lf 6936804533563976614036) (lf 116554675683358) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 135804116066455) (lf 17181138952) (lf 135804116066455) (lf 135804116066455)) (node (lf 141303956300021) (lf 114360215797796) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 43432789794827) (lf 98966985769012) (lf 43432789794827) (lf 43432789794827)) (node (lf 2056363) (lf 9297969756748374245422) (lf 2056363) (lf 2056363)) (node (lf 7852630117) (lf 1130512369127571492) (lf 7852630117) (lf 7852630117)) (lf 3318163)) (node (node (lf 19059081228) (lf 139646432968739) (lf 19059081228) (lf 19059081228)) (node (lf 98531217785703672605851654) (lf 918833286473154612) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7315693645) (lf 1130533262130511942) (lf 7315693645) (lf 7315693645)) (lf 3277113)) (node (node (lf 1417261) (lf 954857684640038942) (lf 1417261) (lf 1417261)) (node (lf 8707854107422429315212) (lf 1144030862041055296) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 112434528969722038816768052) (lf 828753594659684360) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (lf 3408241))) (node (node (node (lf 1543577607) (lf 94568939257900) (lf 1543577607) (lf 1543577607)) (node (lf 93696104730989123407855638) (lf 7527055302971760164908) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1827019) (lf 1130537656284774412) (lf 1827019) (lf 1827019)) (node (lf 1024123) (lf 134152767569976) (lf 1024123) (lf 1024123))) (node (node (lf 1204243) (lf 1135014320561684532) (lf 1204243) (lf 1204243)) (node (lf 1564735) (lf 1116988373153087534) (lf 1564735) (lf 1564735)) (node (lf 1892455) (lf 1044926383417786406) (lf 1892455) (lf 1892455)) (lf 3244301)) (node (node (lf 1466531) (lf 112156629106723) (lf 1466531) (lf 1466531)) (node (lf 57729796874309) (lf 100062001102902) (lf 57729796874309) (lf 57729796874309)) (node (lf 1135037413527748780) (lf 140751448268880) (lf 1135037413527748780) (lf 1135037413527748780)) (lf 3293509)) (node (node (lf 8707709974640019669132) (lf 1135002771930857502) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5436465229) (lf 9150548940839411433544) (lf 5436465229) (lf 5436465229)) (node (lf 9298276040563618513108) (lf 1107999865461932040) (lf 9298276040563618513108) (lf 9298276040563618513108)) (lf 3219847))) (node (node (node (lf 145136138895364) (lf 1116987276527599660) (lf 145136138895364) (lf 145136138895364)) (node (lf 66524816023605) (lf 9297978762848117375020) (lf 66524816023605) (lf 66524816023605)) (node (lf 2883681) (lf 1130534357884059662) (lf 2883681) (lf 2883681)) (node (lf 9445872513900345131228) (lf 134153572876356) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 12147925139) (lf 1116992774085738550) (lf 12147925139) (lf 12147925139)) (node (lf 565315) (lf 954858784957300782) (lf 565315) (lf 565315)) (node (lf 16577781959) (lf 16845832248) (lf 16577781959) (lf 16577781959)) (lf 3522845)) (node (node (lf 10846928735012479320070) (lf 116561319559252) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1663051) (lf 9150539923744552026166) (lf 1663051) (lf 1663051)) (node (lf 139654017663150) (lf 2097275) (lf 139654017663150) (lf 139654017663150)) (lf 3342675)) (node (node (lf 1071961176664227982) (lf 954863182198259742) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16309215443) (lf 139646433230926) (lf 16309215443) (lf 16309215443)) (node (lf 113039213249465437307715638) (lf 129751768203276) (lf 113039213249465437307715638) (lf 113039213249465437307715638)) (lf 107214463729699)))) (node (node (node (node (lf 1204359) (lf 13086752798) (lf 1204359) (lf 1204359)) (node (lf 64325255864357) (lf 1144024264971190302) (lf 64325255864357) (lf 64325255864357)) (node (lf 1098999269653250196) (lf 114359611817992) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 9372063017957162926262) (lf 1153022669743390742) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 5167751181) (lf 107214061436974) (lf 5167751181) (lf 5167751181)) (node (lf 1548467) (lf 954857685445673004) (lf 1548467) (lf 1548467)) (node (lf 1892515) (lf 936833944711200790) (lf 1892515) (lf 1892515)) (node (lf 141304359002361) (lf 17181573200) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 12282159239) (lf 6442975267) (lf 12282159239) (lf 12282159239)) (node (lf 117111747289221) (lf 98961281515572) (lf 117111747289221) (lf 117111747289221)) (node (lf 109412288176133265261412394) (lf 1107993270875504708) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3211569)) (node (node (lf 127555698213028) (lf 139646433230915) (lf 127555698213028) (lf 127555698213028)) (node (lf 114912724082885) (lf 1135019264605519936) (lf 114912724082885) (lf 114912724082885)) (node (lf 68727597867123) (lf 1108019659154571380) (lf 68727597867123) (lf 68727597867123)) (lf 3539297))) (node (node (node (lf 2483200005) (lf 138549404860446) (lf 2483200005) (lf 2483200005)) (node (lf 9002857884217955877012) (lf 117654187327518) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1108003719927611542) (lf 747682759690207244) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 141303956299961) (lf 107763280150566) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 43433863536647) (lf 918841538447507508) (lf 43433863536647) (lf 43433863536647)) (node (lf 4362575917) (lf 7822239238048180518958) (lf 4362575917) (lf 4362575917)) (node (lf 7852564517) (lf 1071946881670430756) (lf 7852564517) (lf 7852564517)) (lf 3482023)) (node (node (lf 157232243326990) (lf 918844280247222307) (lf 157232243326990) (lf 157232243326990)) (node (lf 118210990497927) (lf 954862083492184116) (lf 118210990497927) (lf 118210990497927)) (node (lf 68726792233005) (lf 1107994370387132486) (lf 68726792233005) (lf 68726792233005)) (lf 3522875)) (node (node (lf 3020201997) (lf 1135001672419213342) (lf 3020201997) (lf 3020201997)) (node (lf 61028331806735) (lf 1144031961552699456) (lf 61028331806735) (lf 61028331806735)) (node (lf 136905641320629) (lf 12348489736) (lf 136905641320629) (lf 136905641320629)) (lf 3277173))) (node (node (node (lf 2617368583) (lf 918828892922937388) (lf 2617368583) (lf 2617368583)) (node (lf 100617327796375) (lf 783720899605282860) (lf 100617327796375) (lf 100617327796375)) (node (lf 2056403) (lf 698139315632504846) (lf 2056403) (lf 2056403)) (node (lf 2072827) (lf 1153052358839484472) (lf 2072827) (lf 2072827))) (node (node (lf 5570224147) (lf 100066497396790) (lf 5570224147) (lf 5570224147)) (node (lf 8523358271) (lf 900815589428756526) (lf 8523358271) (lf 8523358271)) (node (lf 7449927751) (lf 1098969578946330662) (lf 7449927751) (lf 7449927751)) (lf 3178773)) (node (node (lf 10773348927598900822020) (lf 1117004870861127756) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 12101532530700077023300) (lf 7527172402059630149686) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 7449960495) (lf 15838961772) (lf 7449960495) (lf 7449960495)) (lf 3227975)) (node (node (lf 7449468971) (lf 900818886352863262) (lf 7449468971) (lf 7449468971)) (node (lf 53331750395977) (lf 9372062992111659581512) (lf 53331750395977) (lf 53331750395977)) (node (lf 9298262528114529304756) (lf 15972810760) (lf 9298262528114529304756) (lf 9298262528114529304756)) (lf 3441021))) (node (node (node (lf 145140366778374) (lf 1135014320024813612) (lf 145140366778374) (lf 145140366778374)) (node (lf 12416639157) (lf 963864884029161516) (lf 12416639157) (lf 12416639157)) (node (lf 942181) (lf 738675560972320788) (lf 942181) (lf 942181)) (node (lf 9335178535360133824700) (lf 1153055658179723332) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 14295408773) (lf 109964249595968) (lf 14295408773) (lf 14295408773)) (node (lf 1614019) (lf 1116988373153349678) (lf 1614019) (lf 1614019)) (node (lf 1908841) (lf 1107986673805738040) (lf 1908841) (lf 1908841)) (lf 3473695)) (node (node (lf 11745419399) (lf 1144030862041055299) (lf 11745419399) (lf 11745419399)) (node (lf 99740291179273090748661770) (lf 1144014369366736950) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 909421) (lf 1099005862830047336) (lf 909421) (lf 909421)) (lf 3539285)) (node (node (lf 532527) (lf 1144014369366392862) (lf 532527) (lf 532527)) (node (lf 64327135158341) (lf 1135023662652194900) (lf 64327135158341) (lf 64327135158341)) (node (lf 140204444672231) (lf 8707745986390446866446) (lf 140204444672231) (lf 140204444672231)) (lf 139651063988259)))) (node (node (node (node (lf 1597579) (lf 116559171977246) (lf 1597579) (lf 1597579)) (node (lf 93089501971846011145191444) (lf 1117004865827602462) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 65426781003799) (lf 2056200) (lf 65426781003799) (lf 65426781003799)) (node (lf 66528440393785) (lf 1153051257046138902) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 112711552835723) (lf 1135002771930857507) (lf 112711552835723) (lf 112711552835723)) (node (lf 1564851) (lf 9371909854331165917228) (lf 1564851) (lf 1564851)) (node (lf 1990851) (lf 1071941933532561430) (lf 1990851) (lf 1990851)) (node (lf 17249042680) (lf 134156257230956) (lf 17249042680) (lf 17249042680))) (node (node (lf 1237141) (lf 136347495432227) (lf 1237141) (lf 1237141)) (node (lf 8412670172895966150788) (lf 1116991671687970868) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16040943819) (lf 936857584546742342) (lf 16040943819) (lf 16040943819)) (lf 3375413)) (node (node (lf 7181033515) (lf 1144050657881211000) (lf 7181033515) (lf 7181033515)) (node (lf 114912724033677) (lf 6443089984) (lf 114912724033677) (lf 114912724033677)) (node (lf 68727597867093) (lf 140746883694600) (lf 68727597867093) (lf 68727597867093)) (lf 3342691))) (node (node (node (lf 11074117765) (lf 783720896249823267) (lf 11074117765) (lf 11074117765)) (node (lf 31339772796951) (lf 139646433230878) (lf 31339772796951) (lf 31339772796951)) (node (lf 1007691) (lf 936833944040112140) (lf 1007691) (lf 1007691)) (node (lf 136905641238713) (lf 114360350015526) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 11745222795) (lf 963869282075697204) (lf 11745222795) (lf 11745222795)) (node (lf 499765) (lf 9297978763947629002798) (lf 499765) (lf 499765)) (node (lf 15638241477) (lf 828753601303609382) (lf 15638241477) (lf 15638241477)) (lf 3178761)) (node (node (lf 1335331) (lf 963880284506996808) (lf 1335331) (lf 1335331)) (node (lf 8486466154191170060422) (lf 1144013269855109172) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 139104127590605) (lf 13959913552) (lf 139104127590605) (lf 139104127590605)) (lf 3440961)) (node (node (lf 130303739125925) (lf 95661806960670) (lf 130303739125925) (lf 130303739125925)) (node (lf 61028197523471) (lf 1135043453861691456) (lf 61028197523471) (lf 61028197523471)) (node (lf 139104933028053) (lf 1062957271447273480) (lf 139104933028053) (lf 139104933028053)) (lf 3309943))) (node (node (node (lf 4765048839) (lf 954857689941966892) (lf 4765048839) (lf 4765048839)) (node (lf 9076653869361651925158) (lf 810742495222071340) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9224371956932425629850) (lf 828747553117241358) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 2072701) (lf 8781541999571487998020) (lf 2072701) (lf 2072701))) (node (node (lf 7748434236364146507923) (lf 954863182198366262) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4228243487) (lf 918829986730311726) (lf 4228243487) (lf 4228243487)) (node (lf 6912794663) (lf 140754334040102) (lf 6912794663) (lf 6912794663)) (lf 3211543)) (node (node (lf 12148056197) (lf 6443089987) (lf 12148056197) (lf 12148056197)) (node (lf 128106595147973) (lf 9298059833138968330294) (lf 128106595147973) (lf 128106595147973)) (node (lf 7449731119) (lf 15972917358) (lf 7449731119) (lf 7449731119)) (lf 3293515)) (node (node (lf 61026049777679) (lf 98962489376798) (lf 61026049777679) (lf 61026049777679)) (node (lf 14027432137) (lf 963882476886474828) (lf 14027432137) (lf 14027432137)) (node (lf 69827109511255) (lf 140753326931976) (lf 69827109511255) (lf 69827109511255)) (lf 3359103))) (node (node (node (lf 2885787659) (lf 95661806960675) (lf 2885787659) (lf 2885787659)) (node (lf 16711622839) (lf 1144008871808335916) (lf 16711622839) (lf 16711622839)) (node (lf 843843) (lf 891797948303196180) (lf 843843) (lf 843843)) (node (lf 1720444884832075838) (lf 129755660517446) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 1237015) (lf 5235015715) (lf 1237015) (lf 1237015)) (node (lf 1613893) (lf 9372062977818008420398) (lf 1613893) (lf 1613893)) (node (lf 13282196222757368004680) (lf 1130512371275055172) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3195173)) (node (node (lf 15503515783) (lf 117660831187030) (lf 15503515783) (lf 15503515783)) (node (lf 1053954476615417994) (lf 109956397858880) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 893009) (lf 1130534364192292972) (lf 893009) (lf 893009)) (lf 3359067)) (node (node (lf 3691421747) (lf 116553870213150) (lf 3691421747) (lf 3691421747)) (node (lf 1531287650685304900) (lf 1144031961552781398) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 136905775440055) (lf 129751902421006) (lf 136905775440055) (lf 136905775440055)) (lf 95660598911006))))))
set_option maxRecDepth 524288 in
private def p30582 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d2203c409080d0c26177830882e7050c0b94ffb8d06183a7e1c4c31f853ece0a18fb29ff313547dd4ff780ca0d027fac5190d0615a278ec06b1e393fce28c86650a893fc67bf806e867b139417c833c885f0be4034842f067d3fbe2308410867b0d0c19e45ed80a2137430f85ec9fdb086430f8f6f848a3dbc03c46d18f9a1b42398c7e10e620a4a7e5c4e51f953eee0a18fba9fd7162c3074fe9805601d27f3c4bb00ed3f9610c83fd01d93f8e26b83bf065d3f8624c856c8f83090c7de45ed80f2161c2f687c10e1d105e30082628827104c22284169fbf180421b431d85ee0c727eec0bd0eaf1b4c3ab4fdb891215b223dc47b08ea090c0b94fd385ee01047e94079828601e27ecc2f104963eac7de8fb59f6a1d627ebc05100e91d2e3a587cf1f993f5617c84bb00820d7c7e9c3a506353f2e25f8fca8e0f1c1c3e686bf00013f462f884a29f9f163415947c18e721f022f7c4db05e23eac21087590bde1e243df4fcd8d8201c27c5c14300a201e626e8f8a80ef14642a4400180ee000403c4fcb86be143a7e4c2ef005e0c227e3c5190ad93f16270856c9f87162c33285ce9f831b9c3794f7b9ef61d2a7dfc14309ba092c0b94fbd8286137c0b944398286090c0b984390e0d3eee0ec81709f73074c0614fb78d7a04ea7dac7890e19129e25384fe9f67076c0b84fb18a8e12642e744398f9a1afc03b4437886e113421c4f2980d63ca27d7c3e908693eb62c584c909453b2617b8ec89f47092c7d14de7805a00a46f34fab89b610841984fa99f32014c3d286c780ea09963c486c684c7098c14f82649f47050c7d146d38f761b4a7d3c14302e23e967bf80749f47135402d81728c67162c319861486730be419c4fa18f561b823cdc065067908e60af80fb046b08e414b82348bd312142f4879b0f9e1ee27cfc363097e143a7cecf9d16420b1452f4f9d85760ad415b8a668bb3112422182e70d21174e2fd86dc8a9f176424585d28a97153c244854a9f3716842d28bac9f33134c27f4f97899a05aa203c40708bd3e562c585d08c2f0b9412e4155828200cc0de81548c27184c24986168e6f1fac14987470e6d3e4e12787e50e531f1c3944f9189d21a0c308425b8c22183c12d84329f1f0fac2c947b58f9e1ed27c6c14d034a00923e9c0530fa53e2e12281729f1300642514ea589be0cbe178832e9ca33a943118e509f0f0bc402f83308f6f1eac3db4f8584060aca7c1c29b055a071a7c0c14b09da128a7bfc5710d7d3df603986ff8dfe3dee3e786c08e331eec38c47d385e20cbc3a9c0730ea61f3435f47758f8e1dd2359c7d30d661f163c6846e8d6b1ad43e2430785de0c1a7bcc7cd0ea53dde225845d07513dd60a081549ee7079c2b64f7189c2143a7b7c2710e0e1f343954f6d8b9a19ca7b5c371071d3da6230830d07513d9e32c84690c1a1a427b2c2df017204ea7b1c5c90b72128a7b0c2c50a6e198a7afc7930f2a1d0a7aec65708c616fc33b4f5b884e3d663bd86f48ceb119433a4f578cae19cc33a858b0986128a353c6c10d4b003c35386a49eab19642f88691089a164a7a9c4710cfe3d4675c878a9e9f0ba434a4f4d897e0c627a5c4ad02a91b76173868e8d5f1abc36e4f4984160aca7a3c5c70c913d16101825e9e87393474786211d293d0679c872c8d2b196434a472f8f561cba79fc2f70292011c0124f3d86be3c2236cc7cf0db131be6378c6d08bd3cee266804706353ce63e786fe9e6f0d84784c4e51e69022e095808a8de33c24378433b85f20cea79ac2f906793ca617c8f289e67089c265858d0bad3cc60ad80249e4f3c9c3784f2f8aa207b2796c6b70ded1af635e86f09e571c943e84f2989e60cf20c4c14b03113c9e3f0878a9e4b03c407b80249e47068c0f64f2188c2103a3b4c3c30d7a1da21a0c2f906813c7e78584709e3b0be427983409e37052c27981889e331a5c5dd4f1787d2105278ac74d0d9f1eec36747258fc21da236dc7ab0db51aee35d87249e27195c33a4f118f9e1d2a787c78b0ef31f843bc476b8dce1e3235bc6b70ed51af635e8f0d8f1611c2785cec50f193c263f087d08ef71ad43bd474f8e9e1e243824f0788ca0eba782c7230f8e1ba2781c1a31db91a3e32c868e8f471d2c3e787a29e030b5c1708ac29dff14642a34efd8e461f1c3eb4efb834607a277cc4e30a1d3bde24984990ad13bd624384890ad13bce35c87da9de302342928ee68fbf13a430847ad8fbe1f843d64eef85c627a23d8c6b70f613b4e1618ed29ddb3ae43e84eeb8ca2156c33d4ee3857e3b8a774c14d029e0aca773c1a303993b9632b82cd0a8619da330c64f0cc13b8e32785a10cc13b8676682ea9dbf1cf4373c7d50dcd1c4616481a302b23b741d081c88d471a8c38881a09dbb056416481c68e431f543904edb85f60bf422f4ed987ca100a76bc3e5084d3b56070859508213b4e29986629da3080c767c1a305920aca766cec50e793b2e0ff824e9d93132418e45718f9a1c1a2b7c56f092215c23a2c6bb0e891e66351879909091c563f087149d8f0fa42084ec58faa1f4a75fc6511d7d3b0e39d8ec18fc21bc275fc55b05c619fc75ec13b1d771fa437cc7950df13ae63f087de9d6f02340e64eb585920722376c7df0fc21cea35cc6b90dd93ace1ea84709d630ae40984eaf85aa04e2756c379074d2f6e1ea83db17b5) (ReplayFast.packedGroup 6 0x1f2623587650f9143460ac8205045d026e050809aa19f068c17481eca19b0b8c85350cb840643260ac822ea18f157433f409b81360092862c0c10239430e0ac8192a1831ccc3ed50bf84461aec3bb50bd8bb603fc13150bb8a620dc433187398e720e3285cc371071942de07c84108f5b1eb42c150b583fe3bf2859c16d04993bf61608efd0cc142c616d810b0bca04f412790af8e521bd2856ceb90cfd037e1f680dea15703040f350a98dde1dda853c55b0cfd42962ef867ca1470b1c2928662a143056484e909f8cca072284ec1590461426e1f48432a133169431442258e46089284bc595046542561b883c4a127018c01250918eca11aa847c0a50399423679683c49d7b0b8c75e867c89df13bc19c508b82a2071a844c08d0a4a07322b1c5630cfd3bf677e8222a10f1f8c842cec51dc5420e15381c8a1030fa4206507f8b3e198283ec59f1ecd0e5604b8394a0f7179c33e507985ba178433e4395860241e43758394a0f30af404b80eb02591bae3b186ea8e731ce43ed50778fb21d8c1c85075838e38560d385449b6301143e04da781fe176c1304da582ea079a02dce1500b6017c02e8da480b738546d8805b1b4d3856027805100a63852839c4b920353d0681882171e8141c6026806ea087410c80c506f807a03f2836c4df02e141ae1a69044a0d3018c7fc5067805a3df482a5043a0861c12832c065200d418e82284fe8da70ff4369506180fa05bc82fc0bb02021a9282ec6bf0ae21ea27f0c4931fc1416e10a8152a09b13348265059896e087403786ff02ad415e2c6820ea0ab12b480d5053899a011c18f5051893212242ea504f80520134039504d808e0c72825c0750d823ce480d504987020c1a823c35d073d41163d2904384ca0002820c4bf06c60e7a764c0451d910e7e020839e8ebf0c2418383e507221d8c3af5027897e409a7d9c4d91f6540fe35f806ea07b01ac79e503b89b21e7a818c217206140e625e863b0a1d40de132806e9e1301a47845035870240ce25c83068f3713943cd5031896e055a3eac4b90fa940be26b802907661f4a816c0f9046540ae1bc8522a053080c1304f419e8209c23cdc3610f35409e1af831aa04b00a4811c04d0ea63f8a810c6a1203f1b2c04c501d87020f8280dc033036e3dd280cc039042a055a80bc05b048605ca80ac20305ca0982809c443086940461648ee6a01f02941d5500d81f23b1a801c11501bd0ec625c8f750e9e0c221d5c3ab088e0ec27fcc1e509da0622086c0d102193fb62d984a29fd71bbc0994fdd88de3f6638e878c9f8701647f181dd1fb93ed6101822e9f5b06ac2514f15896201f401a81bb01323c541834fab8c763ec23dec0570f7918de31b90029f5314643ce4f6f81e6037a311c4a90c4613fa369c4b5061102f636980bc9edb138c3188fea9ed711d418346d38da61aa27b0c4611e97103c22a83a89da701f43524ec988163b225e7cbcf02162d72752c37b011532be6568caf08bd1f86356870c8fab0e1c18347cf80ae3fe23e6c4d502e11f1e7da8fbc8e1f1c3c75247c1898a0c6a3ded00909be0764387475b9dea3dc2387c75b0e1e05c23ddc6db001d0cfe279833e84b713c412d47b3869a3ea23d5c0511edd17be02e85ee873f0bdc1cf47a9809a3fe22f6c2450bd91e9e0288fec8f3f01447dd447b80b611ea3cec2f71f591e5602f8fd88f270bc47d5478980be1f023c3c1411e951e163278f608f07195c7b64781879a3daa0a9c14102a5055e0a08156860b0bbc182430b85de0c2a0b7c14302dd0cc6178833082e3050c0b846818ca21a0233ec6510cf919ee328867a8e8f193c769432d85e20cb2199c2f10665198e32786628cff194433f462f8c5e3f0a37dc7470df51bbe3a386ee8e671e5439947658f2a1e4a39cc7950ec91ac639c86b08d931ce436443778f120dda356c7890d591d663c487588dc71e2437147638f661d8a3aec7b30eb91c8e3e387228edf1f543b7471d8faa1c72389c7d50e251d863ea87608a2f1f8428b47358fc21cd2393c7e10e4d1c6e3d5871a8eff1eac3de41a18f760682355c7cf0d551b363e786cc8d431f3435045178f4e145a3b7c7a90a2d12163cf84848edb1e7424244418f0e11023afc78308811cd63bf84408e671e14220471d8f0211021f3c76f07cd1c6e3b683e686ef1d7c1bb42938e6a0a4a389c7330525080638e82008d571c6c10041a18e260682007c6ab001d1aa6354800e8d431a8400746ad8d5a003a358c6b1001d3ec633284c31f61402e24c8546a013137c02f83b5065d3f8e02c8fe29f7b017c7de479b85f21e6a7cbc1491f2d3e3e32d8f8e82ab12cc0aa4ea580be3a9233ac6570ce93d3617b8f4c81bf04a406f45938cb6164a0d6c14d03591a3632c868c8d23196434846938cb21a4a1bfc2fb06fd05ae0a4816a863f0bdc18f45238cba148a339c6570ce519c632b86708cdf195c337433f85f20cfa107c14f041d19de32b86769ecf0b1c330431b85ee0c6a18cc2f7063110be277842e9e770b9c7b34f1b80d63c6a772c2f71e751b862328ee4873f0e7c18d46d5854e0a8412f41d187d210c20e5c1cb05320742088c11101761b843d586d4a00f13ac79a50058a3215127e9c4c51fa53b461728ed08e1f1ce438750038d06184a7fdc4e91ff540062348f4e9fff0ffc7fec78d0ee71f543b94409805e)) (q (ReplayFast.packedGroup 6 0x13404c838907590e16259901b0e0a099438086cf0376412c827800701320e241c28c651a3e0d7c8324a8d81f600d479b84b320361c1413280271a46299e029806e8e970264003806e8963348c1a58d3e875b31948328d1e81f722340dd8035004e0a6c15681cd08ba04a42258459025632d407d8f3f008613040af8191075e12c41d6838b19c2330c028806f0d7e15c403c8d170b1618c420785d4875b29842258459075a320a258c44b08ba0ebc14d84590cee10542588a61151e2a242d380eb191112c61c58ce11a2631ec10c853114cd03ee0dd802705360ab40e6844b08b2329c0c98051096219dc65c80fb07020e2c6858cab0a1a01142088f4c81f7138422e844b0e9603ec1d78f9f0c8232ea07dca8f197619045468f9f0b42167c0248a6101f62a22258c4bd0c7e342c258874b8afe38ba258c4e11f3e143c655834309621d2c1834d0b89c20e2c1c48cab1f3e38ba65ac88d031a32d4668c12b03ca030a65ac1bb006a009c62d80cd00fa32d436086cd01320e2c6558363203932d60139070988f0e2c78a4c259e721c5a446c5771ab9216e0618c6e875b03ac2078a88806b04a40958035075a052479f802510b622340dd912e911b112c22e83af055a0a8c6238d7d184a07a466881db012e2232612c18d0af235ca42dc29b055a07341d6812b0252112c22e8f3f075e00d415187fb10b6311c6be8d0b070e350c612913118d703240f64c2583ba0324635485b85360ab40e6844b08ba04ac09483ad1e7e0ebc0a4802502a200d4151913503d230921d6c03505360ab40e68129054604ac1d68d810ff63ee40f681e90296009417b885b196944be2bb8c48996b311c8998cb49f733604094812b22623ee46128d7d196a076c668814b22660092612d1310256030c094812b1a5a052c01282f718493ee6898812b189207740618c309b0336048978c46875b00d414d82ad039a117409482a3089604ac1d782f7004a052c0f486c71a5a44c46c083ad188d36060db81bb196934b669681dd03b2334a696c45d08a6112c22c8c5d03b631ba363c12b01850eb661b8c31186a07640dc9130806b00d414d82ad039a1b1c094812b075a06e40dd8c35029200940dd82f9187a04ac09481b9186a3cfc61d8c371a5a017c26f8c0b005e0d242974d2d89361254678c2ad05463dca297c12b0186074c7d343ad85360ab40e686c7006a0eb4225845d075e14bc3fd885b81920e1242bc2d505d51fee094812b10ae216401243858ff60e241c28c3a8ff730fc1c58d008a5f0ab409482a30256079c8988c25004a216c3fd852f10ad309642e88590ffa14be05c8c61071630c21d6c03505360ab40e686c708ba04a4225812b05ee3cfc012849710b6309489d83ad10ae361c1a1852f079e30fc60b8e2f1a3e025489c4c2585360ab40e6812b02520bdc012848f0d8e1174225831b075a04ac09482f7004a127424b8863855a0a8c2b680c903cd00d614d82ad039a1b1c0948453054604ac6238cd1006a00940a4848f092e127465a81b719e2342c6c38d2d10b63ee44298323184a218c3848f3920aa406c6b984b70a1e36042b485f90c761a427dcc14905360ab40e6845d08963ee442b83ad22770d8c0ca4fb9829206541b183cf1a85361e79a8d8586be0652678c29b055a07346688149196a311c0db845d08960bfc83983af0dfa215c2b883871a8630946968f370329309609584df00be33c201ac29b055a07343638c4719a20be4696805f09be0bdc6858035025630941a480730d7e15c4678cfbb02e23ee463546c7825204ac0a584ed004a0bdc17c849b0d8e311c6858d2d006a44cc65a818b031a33c46128d7306a6014c26984ab00e609943d284ff0c4215a46c386831b0944ce17b8d0b097200d417c8d2d184a0d2489c46c78896117417b83af226a06e442c913b2266112c22e82f7075e06e442c913b187600ec17c8c3d096613b414d853118a621dc33b903906863dd4605870500a61b1a89dc1b909660be417b84ed0536112c019838b19fa15f468485311a3621dc33b90390686303c89cc053209544d617b9135037621641c58cab031a44de2be8d08a26b30d40c691338afa3112898c1290256210c4208024a25f06e461a478388c60b2c3c1512d812e04ca895c17504f60662894c0f9224f0a04093512585fa0be421951239dc2198a890c7290e7d447e32e851f08bd44760a6814b03cd446e328871ca2330fa42075117835207b288ac5bb0b96128a889d07922233d4423744938926121c2ea510f86da0d942728340a21b1dac238444f88aa113c21a510b82764426793846ea1ef193c87b5107850e440a855c299052a05dc855510589ee1922881c1770325440613d817b032543fe17481ef8bf211a434841eb83de0a840f550fd88d217e421a50fb87ca1cd287cc17504c543de8608662a1d718348754b05a1ee2ca41368b04a1ef09bc1348b5ca1eb176c34850f382ea1b540f450f1898205aa84cc26f213143be2ef8ed6a1db0ba434950eb82360982874c2e30cfd439e3918220a12f038484b47378ca217840ff87370cf942c605c90b09e5f02ac79750e58bf61a42871c55d0d0143860ba81e8a1bf07fc1358220a1bb3ae48534291852206c41104efd8b4e3bf286dc371072143660c08616a1af16547b350d585ae19f285ac5a12169434e16085a70cc1) (ReplayFast.packedGroup 6 0x309e2d9859291170cf4445488f9a060d4469f488b9882309c79e86c70092222c68080010d823ce4839818d1c5d222e2bd8d5c8d8f0124363800709760be422e8129089604ac44785191116052479f8025075231360ad85489117001c363888f0a32012425d845d055a0a6c22581c711160ea42a4488f911e309e0248c17151b15ec613488f80921b1c00384bb05f2117415681290536112c095888f186e01446358c4d0752095403986bf0ae23ecc5468c48989b31ac4478c3700a21b1c094812b1e7e0d7c6268f15189231c60398f7f1f6531ae4478c37009230fc094812b06860d4461d8f3f189a3c545238c48911f1b1c19e888e989b01244314c39808a3202523c0511fe23eca447c0490d8e001c25d82f908ba0ab4094829b089604ac44783a9148e2a3628c8549038e05247984a4d8b66164c31a8672948f00a4665805100e61afc2b88fb31ab91f56839874f0fa9223e79e86c691170d7c431d06501991b1e024834f025204ac6228c211a82333c3638d091e7e0652363c05100520e1c1a880730d821afc7888571060e11d43cf81711b0231a2024c34f1aa2012460d4433986e334c6628d7318b9012643180c908660ab415181ed025604a414d8049038e05240d7815b02b2063400080251a5a1b0c4008879111e222c38c82bf0a1a07ec44b889d05aa09bc175863f9ebe3aca219c12b02520a6c1568049038e3cfc0a48cb518250e560f486c684ab00a40178c3a8093218c15682a318d601243638863000e2a3460d83df1e6e09546098a4c84ab07dc0fa8a73134e157c05c8c6c8093001c54684bb025204ac2a4849b093a009402480070a96112c14d82550ce604ac09484bb0a92126c24e8025004e12445468c1b10c60f2429282ad05460aa422c8433031a010c0af81e9082a18fc28786350192097c6968a4d148e292c5628aab072a2b22523c1f9149e29245238a5304d20c046704a4d949a07e4561463f86860d8436380010d823c4461c8c3b0c7e313261ccc390c7e343c67e902518c130e669a8d8b204a31c231fc6d3190510ce0038255025604a425d8549093612740128027151a306c31f8343086632c231fc29b04aa001c546812b025212ec2a4849b093a00942a5844b0ce6124443182ad0546143c0c98635019207b4691443386c210cc00086c11e7240c46899073189909560648254886730e46728ce11952014c12dc4b92095095631f836110c60a8c22980070a961994349812b025212ec2a4849b093a00942488499151a112c22c850d1b1e18447b6825b086609540c9804302be44642ea4d8f855a218c15181ed0c7e0d84003812b025212ec2a4849b093a00942488a8d08a60aa422c84311b1e01260c881250091363e691825f0326047402181269a470a8c154818d0312363c024463f800e152c332812b025212ec2a4849b093a00940138491151a218c15682a30552143c318863f1a46063402480c903da06246c7c11f04c1348e0038a8d1836218c0648d931b1e334c63684dd1a45364e66e84d918e6348e026879f0e1a099479b8c1300e52a3625d844b08b20e741b18db1063215242a58491151a3e7a431c0070a32218c6c98d229e2b00b40148c349b2712ec03b8d930a8d215642a81f911ed364e270829b08a60a8c225856907be143c34b86730c621a42691c34f1aa1218e1a788631aa132d617c8f3090c7001c14d82ad038e063428c84e110c5304e68183491a450d3e00382ad02520a6c0958cb51b260d3c6098f3f038e350a609c343200e304c6f3c3531a05304e6098347181d0d3e60d812b025232d41a78f3f1b260d0c1aa834d187e379c7178d1f20aa41943828c651b3b0994838434f869e0d4c1aa8d00869f305c1a78c0e9b3315e46874d978d8201ba65accb51b2715e46ae4d7d8af234c265ac007183635f46c98d97025604a479f8d03095613dc69184eb200e3fd465a8d6919d6134431090629b2f1464263814908a60a8c69182f909d6128c1a085690c061a426c9cd7d025604a479f8d031836364c6be8c410052014c03986c11e220c8409581291e7e13dc255830707020da41f04d7d9afa31026a1c4c51a8535f660d8d7d1961364e2c08d3e9b03074c3634d7da0ce15e4028804d1aba332c6688c669ae701f41df8fc2996b001c26381490a3204a422582a908b204ac65c8369004a13ac02184a31fea103c2c9863d1969350e1ce807699f733ec27684e919b133ee6c784f119a533de6798cf71fea33ea317c62f1b16365c7fa8d988c5f130c3178d8f1fe63672317c4c30b1618bc6c98cdd1a1714647c04cbb9a6e34ec3178d3499730bdc17c8368988f13146234cb58cca0ab414d8fb10a9e32260b281c6988f0e7418d4a8d8b7e1042003c0071aad2986027806e911b0a6c1548a8901d62984140822e875b01f404c40079836001c62040fb80a604ac06181e5186e00d626f852e800f223401a8027000e03ec1d68053151a15f463486c703a6079466784df02e214bc38483491e7234240aa804719652a3602980270afa2a34684804719660554547d0370e092a361a48c46875b0eb42be8d28875b13ac79a834306ba0eb4064857d18d10eb66239136870b0d0c1aa90651a5103ee003857f0afa3502003c88d006a009c07d84b320361c141328a8d14ce12cc80d870504ca1c0436781bb004e0e141a1806f000e))) (q (q (ReplayFast.packedGroup 6 0x33f46a18d7c98630d346a84c1798b63f8c65b47a9877e1f4a12dc00700d6096c0ca439586ba311a12dc2a3000e0194156806b03ce01a40258d570332305c363825b072a31b42bc8c68872b0e5435f857118421ea481d8d749843333c2bc8cd290bf0d74544425b9aae0d0c54482551842096c1a98cc319221ea4386826514c1096e6108255188a3274667825b10bd3086634835318c1305e0038c0f80ca033242fc07d10bd218e6328c97187e33241ca802900fa218a605cfc71aad0e56039904f07292a3678f866295130e747724a83825204ac24d849d00492a06274856c90bf217c81f4a4d83b2090c8388f7f02dd255e094812b029601ac0124937897200ec7be8f74916f10844ae488d811a0332431c6bf03b2217e0a186d10ae205c40b780bb08fe0404350438586960e1242dcd451f663322429c2c70cc51fee7b287d59d860baa3ddc3b3076e0ed469843b388ba114c225845918ca31bc1d98c628ea73fd47ab47198f7603b2363c4eb1f8d1b0e2fc8430872b00ac0928c32870f15e4624434f88ba114c2258459187a06dc657425b98d207646674165994e076462d40fb8a323f12024c6970ce500d615682a30729001e15682a302560124003803503d2030c0664035809203ec60b86c71a3e014c1c38c3f069e0594094812b029600d471781b7031e33a438c86c3004a0bdc680834904b51b0e02986c3008a0d24680471999d23204547905a8d8706dc039904b0d8212e479c8d0120b630e201ac049069e1b1c0c68164800f1b0c0038519069e0124363816509c215b407d8c171a3e014c1c382ad05461c640f3803519911c66003834f00921b1c0b282ad05361c640c681c68e33146425d8fe70a8e29347bb46c380921b1c07d84b1182d054e67e805307660ed46878c610a3213842b681e5006a330a07dc1530d860e1c1e780fa870f04a40958f151e7e095207dc6c30d8e0e1c61e834b00921f4c26b8c4901f603321c3c34f00921b1c0b28153070e1c641c08007055a04a414d812b0af60f6c6878fe7038e05244b08f308e331b0c014804902a60e041a786c702ca001c1568129053604ac79f81c71fce15ec1ec8cb71a62014c3e9847520951b0e0a98381069e01243638165000e0ab4094829b0256302c1c38c0f1e7e071c7f38a8c82a7054c60d430f8502064a0a9c0490d8e12c4024834f0d8e05940a98c3d00a604a4095830f186a3cfc12a8c3b00e61b0478883070af611d462487d3076a03ec618430f80a6001c25d82ad0536054401681c700e61b0435f8f111ef240cc61d857b189214647f38547149a30dc80484df0a5e30c20a9c34f00921b1c0b2800708ba0ab414d844b00521b0c0a887d5038e054c1d48cfd1fce40bc68741538092218c361829b055a05440e386c702a61fec54080cd008a0c4c544888d0e3231fa0a9c2f705360ab40a881c70092001c1a786c702ca12ec22e81290256054c012814b093a214c0c980cd1ed2217c2a3830f024a1c62187c029198a34ec0288665209612dc69a415385360ab40a881c7005201243638045061e0c5c54180cd0e3231fc07580010dfe054a38cc0290256014c817904b00e611d43608f3902a6030c29780eb18f2321c0ba8ff88d8701241a786c702ca001c22e82ad0536114c22584590d86071c6578053005212ec8178073196e1afc28c8fe71ef2151c7bb8a4d126d1b0e43180290092001c1a786c702ca1174094844b02563cfc1d48753031a06446628ce500a201cc36086bf0d861b342b88719075a3ecc42d47538052014c3a9805308ba0124225812b02523cfc1d4886300520d3c3638165000e3084039902f0d821b0c3668719075a216e0c68149025204ac42d851909c23f9c2b6815b02b2074c01288b703f624e4137850d12ad30860148c2090b7117415684530546112c22c812b03d2216a610c053031a064465f900909be14bc62f493780a63132431c0010d7e3de42b886c1036e06bc0148049000e0d3c36381650976218c49b902f184232dc28c8fe70a8e3ddc5268c4d994e402426f852f18b5293617b84e102520a6c22582a908b204ac0a58f81004a0c3c526850e984340bc78881af005211740948453089611640958f3f07523f9c687830708ea1f4c1da8c6f0a5e06346694937836e06bc22e8129089604ac6568f3f07523f9c445cd311f660634662486380920d3c363816500a60144662818d19590d9e014807082cb1174094844b025631146108d411a5200a41a582f100a6218c0b281b71966052479f83a906ce342449b8939011e00940218c851f9a3c4435280e5060905966228c211a8234a44318053069600a422e8129089604ac4458cb302923cfc1d483671a122a0449c8025008605946428b2501d601c47bd83049117218c029834b005204ac8178073209635d436084750d9a0eb4634852f01860794667486380a60d2c014812902560e1c6848f3f1966412c23a83cf0fa51b1e024834f11163504363857b1ae91b1e024834f111630846a08c45025604a417c86c702960094013800708ba112c43183a91a121f546598519098e31323eac3510fa9218e0038519025604a417c86c70296009402482ad0536131479f81c70a920c3c431488b825604a417c86c7029600940248007055a0a6c15484590976222c28c8f81031a071c2a485471eee0c3c7e5833f0be6) (ReplayFast.packedGroup 6 0x304c38780351a5a1d4c35f85711f6605c426f8d308ea7009c03a470f8022001c0098015097618be28c84e1094614be317852e8c6f137c387462f8a32004c00a858b8536112c2b4833d8ea618ba0bfc05102da01cc35f85711ef23ecc42d90091a610006008800700ee355c000816d067a0144272803f007a01040138013002200546ab84bb111e05fc2c58c7700e624dc36086bf035e3c442b890331f660e047f38c868b1701044478051007e009c6ab8fe90d821afc78885711f66162c1838cb11aba0e0449b81af1fcd162e01f8d5708ea12e40b88cb703a6004c00a84bb0536112c28c84a30ad618dc297c545014e151a0bfc88f00a2355c63d8cab1fd2291c82c86bf1a1e344c2b885190946162c68b84dd0f3e14bc630400180ee004479b80770022001c01f817f19960104000818f1a0632c467583958972410a1c3c4b9203100060bf8011000e00fc01e8c77008231ec25c8c81004e01dc6ab80010d823c4479c90331eea0e040d78fe70022001c01e857b190d0cf62728011000e00fc25d83610a1e0a1c0c9417f80220cf403bcd5702fe01dc1a18fd31bce35421c2c3811ed501de03b8d5084a70ed43e94165897200bc0958073126e1b040d78f11209202a203bc17f1aae04ac1c282f90b0201dc013802f005a00ac4ab8707070e02a41ca879480ef16041c2817f1aae0594129875f180e094c6ab870705f2255c6688041007a00fc6308c7b1956013403986c120b23ce403b8d128ebf05fc1c2816505f21d7c4ab80411b310e56262904684a7355c008804b00d60194129839500e6330c82e8c6082cb16041c2817f1aae0ab4151812b0f9e1e74008804b00ca079c12983a10d8e02a40d781c300e624dc0b28a8884a7094c664479d8f9e16041c2817f1aae1e74603cc09199201446034c09855a0a8c36380c703cd301e26a8c0684a7094c6324c079aae0ab415186c70a5e079a3cec7cf0ebf16040bf879d1a5a1d7c026807315131afc2b887cd18411f3e0bf838505f2255c01e8c83070a0be44ab817f007e16046ab80010d823c4479c87cf0da62a246ab8cb11ac601de3c384c3035e01da544c2f912ae00fc15682a30f3a07b478d827b03351e76055875f8af21174229844b08b231bc0638d44870f32ac63d84c7038605ac1148198870b05fc1c28387004e00bc01685811aae04ac38380a9038632c21c3c581070e355c3af805300e61b04788879d0f9f0e0463487068f3b014c03986c11e72355c09580a9035e070c3c38cb08ebf355c0958d1f0742031c0548c63035e070c0268cad00e61bfc3c344ad809a031463143879aae146405080a3007e00f4020808d070e1b0400043879aae3ce41c38c7b195612b40ab8549043a130c68943879e22355c1c38c7f0da634d42618548870f12ac177805309a601cc3e986bf1ef20cc43af86530caa301c0a08798870b05fc1c38d7d011a355c095805309a61f4c03986c10d7e3c4479c8f79066215e4604879d0ebe343c1c283a50f0e06bc054475f895616043af83068f3b30240468041007e343c65b84ab206616043afc3710ebd1e560e18e2e8e0f0e841d28d00870f355c013802f005a15e41c2434f88ba114c2258459025632bc1a78cfc870b04ac687834f196d0d560958c6118b60d3e1d2825b838602a2129d05d00e505fe003817f00c6094c610800702fe018c1298d5704b60d3c1aa838500520e1a1c2c007009601cc35f85710f9a076c6ae4355800e012c6228ccf1aea00a4638434f986630c41a78d2884a705fc0648d570a32001c0bf806100c6096c1298355070a34a46678c9d0f2a2a046bc438584b605fc129870704b605fc12983551aae1464003806100c62a041c28cc5192a3e8c69b4385800e05fc03080630b02332464b87951a950d5600380630096074c1aa8d29198a1c1c3e64355800e012c1aa8c45199e00a426f8fa686ab001c0258581187e33240148fa50f99094e1c28d41069a347a0bfc25b02fe094c1aa8d288c6f18bc61d8f568c5f114c15182a908b2164c332869086ab318c61e8d57069e413c35f85710f9e33140038c351af90d3e1aa8d1f06860d4c5448cfc84a705fc003804b18720d342698c6b188200a403987d30d821afc1328f111ef21e941a782530af231b2129c06718b215442c08252869f001c0338d57076a0efc1298c35193d094e269804b066210640b68d57098e006400d829b08961e4c67d862f04a635746818d690a320e741a7425382da33ec2698d571a0235146a585190f3a35243118ce904a618dc6a7462f82da33ec2698d57003612ac183830907020fd4317818b19ed18be67d8d570c4618ba635cc6b00523102635cc67069a001c02580730d7e15c43e78cca98d312ac1834c39800e012c6228c69005230c403986bf0ae230e464e8067199e313626f879e987331a4622800704b603fc61c806c98771464341856a9873355c6188d731aea30d62768519181705dc2b6434f8ea615120bfc25b000e012c6ab82ad05463c5461980730d823ce41a7817f02ee079a1a7cd29069e1e1c656417f800e06540bf804b1e2a355c12d8c3300e61afc7bc8c351816305c8338386986b001c0ca817f00ce012c78a8d5704b630cc03986bf1ef21b0479c8019196631146348c9d20e6412c6b987931a1212dc6ba8d791f5235da619cf83186234a41aa83531a3e)) (q (ReplayFast.packedGroup 6 0xd8e221844d06c3171c85b435f8b8219c21aac2a7052e05640e4408783d207b40439092869f0b24841909c867b0aec83f432f8bf2191a196c5430ce90c1e2fb8fd0860b00fc0e1816a84b70e641d1845e84ab130c685425380a21f3210ec4eb0ad105fe268861d09fd059610e81568023004479a41538ad217e427740c78b7e19ca054c39d0a8900060008c1a80ef02942a2404b80be18da001c03b09723dd2000cd570002000c0258077182600d4258404b8152001c03280cd05f200044ab8ccb00ee000c17c800112ae02a4003806900ca355c15182ad03ce096c0bf84bb09ca0d0c28780c70096114c22c81530c7210d419c41539932293467540c798ba291c63640a980060d0c6ab8fd30196223a001c0011aae01dc25d82ad02520a8c095815302fe000c17c84e512ae0d843cd81e70a1e1b1c6968887004a012c03480cb05460ab40f38d2d110a222415480730d821afc2b886d101523ecc61b8c5d19163374297864104ba2aca054c45d08a6112c22c8c4919a631bc8308c9e8007355c03b800102a605fc01a8003097633f405480070036006402580730d821afc7888571018e018c6628fb31a6214642708569094615b419e81d30a8a0e140b840c788a6000c225845d08b2355c03b800102a600d467e80a9187a05fc003804b00e61b0479c9073195e1afc2b88433111502a66ab812b0742031c0548c63038601340b28cac82a7000c12a8d1f02a609540018d5700ee094c182818d195a139c0a58001097614641838cfd05ee0e94251858b0a890c1e2568164860b000c12a82530002355c03b812b198a0144196815103860d3c0c880a9005e33941c080730d821afc7888571060a0c1c03c83f5096a32ea196c2550006331402882531aae01dc656802d00e61afc2b88fb31a62146427080c519e1095612980c505f200044ab825500a2013462e425585460be40008957055a079c0958129065a00940a48a8304a601dc6ab8fd509ca15b412a432d84a601dc6ab8fd505f200044ab82ad054604ac025806900ca079c12d8d2d04aa070c0c880a907020cbc01780730d821afc7888571060a0c1c19683f508ea3eac0b88cdc865f32446618d0f19c2136421c432d805e0c1c23a84b502e2335a12dc4e51f8d095612a857b1a02216c0178fa484ab04ac65b8d0f005a24dc03981af0d8202a4788903484a7001c60780010006001c12d82530096006400d8d5700ee12ec61e802900e61afc2b880cd00c633147d98d310a32138412a425b8096006c68f8c3f12ae01a403280291992325c4318c65149a33a2129c00704a6303c003800300ee355c1b1815284a73ddc003804b000601dc6ab835f187a00a403986bf0ae2054c270843300c601846628c951a763fd47df8d3682a715ec698400382a600a46208d5700ee00040a9817f005a00bc00184bb04a638bc65582f7074a03141aa87bd076a3f0c6538cb70296139c28c82558ad2151419e84a284a7355c03b800102a600bc09581c3031a02a41d2870719861ef40628c6082ff00b4017812b006a095465583a104b5054e029800100ee355c095838702a605fc01a83a1018e02a40d781c300e61afc7bc8c17126e31847f18d0e82ff054c1c380530642000403b817f031a031403986bf1ef2305c12983b30f763f8c6a2425380a601cc3608f111aae04ac3e9832f09ae06bc0548381074a40cc687417f818a0e5419087d307661eec0bf8cc882a70e1c6ab80770976146427081530a8a151c1c083a1074a06bc0e182531aae0e941d084e10a3215b40e9832d02ee1d4a196cd57074a014c03989370d7e330c2b8906c84a7014c7178cab00e61b0435f8f110ae20c1c23a87d3076a15b462d81d303ca41b4653415380ee13846ab8519070e014c00084bb055a0a8c095858b0c5e01cc3608f110ada03140f38f810ebe02a40c683810742054c819830718b638bc23a825282a70bdc02980730d7e3de46ab84bb0a32138431783211a02054c3e9832d1276136c20c850d1a2e3fec68d475f9aae0e1c0d781c301960bdc19080770ea6316c71783b506ca24ea3a9c05300e61b0479c83211aae3dd449b84751a02054c3e9462f80363e222c5c4e10a32127c250858a867b146414d844b06790e1e0038d5700ee0e1c219806100c6138428c805300e61afc7bc85710ada15a40e9906d19161e4c66c868319b910ce2708519055a0a8c2198f728a5f01f482f443389c214646058006870f014c03986bf1ef215c403b8433070e14bc23a84d71892412c0c68c168a5f1f4c6ae83bf18cd10ce02980730d7e15c400380631aba3ecc665439589ae137c6694387864210cc696906c86c7006400d84bb0a321384251850f0ad2114c15182a908b217c434890390b2500d61b18c4680030044003803f007a01040138077000200d4297862f0ea6063c1ca80530ebe1e543ce8075070e1afc7bc8c168f3b343c8118c608f2b0044003803d004e321c8118c568ebf33cc8118c5e870f3df41c3439599fa31fc656839519c90cbe36086bf1e723de4197847509ae3dd465b475380221c3e06280068c5f00440038041182514be03b803509ce004400380151aae12ec28c852f1f0100d638780010022001c00980151aae01dc25d862f0022001c0208cc3198a0d240138cd3006a135c3d48c5c8e1f00040088007008201dc6ab816d00a2) (ReplayFast.packedGroup 6 0x3e0e17887e09eff09bc5b941b5836a1cc2149d0e705253de62328f789efb16fc3234f7b85ba09ac0ff84b91d7a1cdc3f280ab033a1ca485981e69ef314fc2de866e996b0b9c65a4f7788ca19d433985390a7e3fb2242c59b0b461212111c0eb0b4a088a7b9c4e509453db66c78a969ed716fc33741e382ea0e140f582a703c51f8602f87e10da53d6e28681989e7b3cf41c24f538b2a3b1a62bc13701fe43e421c868318ad3d364ef826913e13cf615384389e6f13740b84f3184d22dda6b4c2c71ad13cbe10484389e2b0fb41f5820e9e0b02ac1c24efd8bb642ca778c2dd0bce3e4c38c4eef81c6039c3584e518302079a12bc25703cd393e10482b29bcf16d47c74db19d823ae464082a718f536967718eed2149366626081ca8aeb15d43314d379a6e11547b44d938b2a191a2e1c5c30b6a304a6c7c2bf01d604c26c5c0eb1df9360639e8d7d85a20baa6bcc2c70dce3b146bc4c7b85c631ea49bc2db126d35e63838ef10cc535de84390789aeb0b748534d738dce04c210fc723043d35a63738ec5026208647b3424f8216093c85781389ac73c141114d098b86128a2d8c2fd05ee103201ec03f007a08ba2d6cd090e7511de2d884770b59357616b90a69827159460944ed89da15a2648c15f192110ce16e84330dc9355e17181389aa30b2c2e684630ced353e17184329a970b8c09d4d4988c20ebc22a84149a8b26642ad89609a83130425e82349a7f154405581ea8933126424886149a770fa469bc30d1e4134d6876868f08d213c430a4c8b991619fa0f1c68303c534c60a6814b03d134b675d867c9a53131c2a341e383c6097a691c3e908c20c342064d1f8c3a093266cc4910a8d092675c8cd90ca20b6c7608eb9027609240558731033a07b268dc55b1525345e15381ec84930b7425c82490271012616585c1009125464a88955004932061718ec11d723202689c2e721c9343e11784cb046506b60d682b29a133ae425c4d01898e3bfa64ac0f5192933f68538a9299f717ec1304cf79d9a3d9a679c60d20511a9e101879c80eb1a9c03a4ccf89c2333a678cedf05d50d3e0ac8281069d33ae2f283e5076533a615c8132995f045c86c4227854e089c0e4431f85b232ba020c31f20a601040e34ce5892a126c2b44ce18592172c2a08670990b176c07f8c8499b3154487446a9858e04c22dbc3ef0be616dc61d41a183421aa266bc55b173d320e1718c8321d1334e16e90dc99770b8c65d4c77858e31da668c20304b932fe0468cbe98f30b1c63c46858c2a1a1484d4ccf89c61a52665c2e30e32042c6414cc985c24292662c55f17dd330e0708126997f1ae43834c6f858e31ba65dc1a303ce3bec0558551197604ea128d0af04a132ee75d90e898630ba461843898712198a656c20318d63b4432d8cac996f0aec3304cb58c1a1a52659c0ff027132c68538a26995f17848714cad84063b44172865d10c5117622e85229957171c654c0f90469329e0ac81ca993f159c7a74c318ace159461845d98d2e17ec2ec8672993b17140b08234993313f43164c978596428264ac15f0469324607a822e99172acc3f54c8782320cdc21b4c858972320e75d8138990312e46d3813898ff111422a83ae98cf0b5c6334c7ba1d23cbc09d4c798cc63bcc3834c779d8a1b9c383866318e30234292901098df3b1437382c909621c1c33182a7211131b632e81a7056531ae16481670b8a08c2633c7d10fba31962198ab298c7176c8824c6189ee066262fc1670b8a08d262ec129040a3b3a62cc2c718b204c262dc5070b8a192262ccef31ecd315e15381e8989303fc0934c4785a60b544e54c458a320722621c4871fb531061538299055a306a61fc2a7053208c261ec50d0c9930ee103859290d321a443684a2987314cc5454c37840e16dc7aa4c358bf24002619c205004930c61648ecf1dd2081c25143a788c20c341d3840c981f3b0409d436b8c16303a1a0c34106d506b61bc837b0359308617486590c16181460dcee91f5a0aca60bc1fd054e09340b681f090b70b5416889f0846f216c11b4c138ace128a607c6050945302e1f5840c9813069c8154c0785a23b82559c74505d52a267b38a8381c216542094a4d85aa04ea4abc565205524de0858138874f11541d3488f8a62198a445c0f9082522260b0819a910f0c342094863894617fc0c1825e90b70a9c0e745ff8bea17fc25147d382b2066a3e7c1a303911f3601b90588f7b19447a947bb80a229323d4c2bb22450a4615e82908f3f0b84863417f895205fa0b2c4b702c91e7617390ea8f2b00ac5304793859242723b7c03720b50ec601d83b08cab015c7dd45178caa145a38dc2f50e350f9e17a83e68403051c100475f8caa1dba355c1470d551a8e0a286a2834305140d0437785e60dda3a9c2c322591c6616e907a86bf0b2c1af4707858e04ca369c05f20d91b4601c86d2867f394430e86211c9d0c16263830480d701ac19f46c7808e3e5a31bd0cd1ea23aca317c2e90ace05e477d461787b611c22c5c2eb1dbe44b2297cee51fa6071a26bc13b09a3077487444b985c619f2258c2c70dce3b1409890971ecd12b616580f90b9a08ca21cc1750c2d10ce7608eb90272091c33e43b59886310422f43b39eb604e21d1c2a1052a07221d0c07d00621c621ccc2dd1ddd0e5623783879ea219f21c2c2e51b49)))) (q (q (q (ReplayFast.packedGroup 6 0x40f46f5406fa08218d431c8343001610bc6f28c530c6237cc62a861b048600cc01380471e8237a2019c0330a1218c4271831d06360e6c1cb840722e100ce21584ee8017186c31a86310a1218e401990410e0239040288df100523fc43808635208237c430d86310a1218e40198e4100a201bc005823b0bf63ef40b9816f09b2074c2b78e8a80df00a472080511d4e0d0c8268e3300c32a3c818400b8e0218d48208df10052186c31885090c7200cc720874b073a0e5c1c080511d4e138c1fa831702aa01bc36086c50d9a1b6479c87b50e5e40c4719800b042205ac0d782ad075a026403d81710da61e2470e8e0303a60184061417180a234f452384070d123bdc30c856f085a074c70c824302dd002e005817108ea11f42d7400b84e2090411e81d5001505561fa86350c623a9c31c8e0f00a200a4751806f04320554360400b88ee09cc32782bb03e60264005873101da1b94098474b9d4e0d0c18d8ee5004e38cc818870504ca009c028806e8e0318d46ee4155806206ec36686d901da002c04c4035875a420a019d041068606347198ea70f9a011418d8035070200cc01690310e021c14367826514ce00b46f681b70e9500ce6cf8ddf02aa06dc01987011e821b3c11d83ad1b4241a42bb8de08f9b37747438e0f00a61f32523ce3d148e3a2a8becddd1d0e0d2c74b5173a2e63a1a8bdc02f1c821eec70e51799bba39cc1a88e96a2ef00b47a051759bba0d2473951739ce60d1474b51719d8e0ce231cc6350c72394a7c3c4df1f0d405e2d7847d202d000e0dc80028e9f00ec3a7516fa27243528b6d10d1d613d462388f51097145ae1a48e22a2d31154223840ca2cf11842065165814a072a3a7c74f0615458e2358f0b1ecd458615d846f072a1e343cb8ec50e8a32dc30f82eaa05b080c13b902ca2bf170489d515d8f621e42848d0910e85456e174868ea05714e481551598a7e172433b515785c642928aac2b51f2d423605c908ca26b0afc098504985c604f261ec28718793cbe15c9134992b0b34824495784f63cba2b1c28119290fce0d5895682cb0b842b14037806e0592106c20d07e50ab615680010a4a0a6c0e64d31805a38ba043cd31010d43de15d90f68e6f0b7439b515385ba2ac2678c2b919e13f360948fcca2a3180421850ada15a11ba8a7c2c302653f7e08d8fdea26b0b0c89a4cab850a32aa8a6ca7f222629a28a5c75314d133c6678813287e303bc1f84ef39de61e128a4c6e70e0e023416481cd054e12c275bc4b10e0e0a9c75b514785c60e528a2c78d08e1425e84b8470a28713cc251514194d2332c53b512f9cfa36f48978dd2a27f11542238410a27b0b0c098513b859619da89cd0910fd10e1e1c38470a15b42b43c55133829244ca89bc2d70f7944d61638a7c9edf0fb47b7458b8586162a801c08d19d139f68018e69069239f2899c14d039144c68018dbd225f0d1c6e35003869a0d4c72d43f187e2400a896c267024d334608d8cd0a24712f42608230a24317842f38bb2844f0b241135105840a0472875c2cb222a19da873c2b910ad439607f9092a15f052485746bd8d7a04da871c31b0026128a86ec0a300493dbe1028f6ea007081480150d9a21204da863c77307fd42de5ca875314f542ce5a98937176942be0a58192a1431b9c3a944c5898a0c62302c2e70c0a3f5284ec10b2125425e7938138a127442409c406380c2018c6685089959624dc5584c339dd230cc159508780c2049a187c159061d3b8619e82bb1dc1420e16a8fb6a0f70b44126506d8faa04ea833c9a504da26d2831c2d52215185624f84950c2931ee75c8ec103460b9463d4fc584fe140c7e24fc19b1e3f0449b4d098b6a34227b5c4631ed5418616b82d5147d417e2318f630ce53fce16386e71d8a1c1c331808d1fe5358e2d28d62a0bb3bb4331505b822e060413150598976130c3224fc582fa06622c6cfc50b193bfe25d8efe9feb132c2e84b37966e3fd459e4b378b422cda82ac27d02ea1b541c2505380ce06227dccfb9167932761418c9ca09f09a459e504b88d21a4a824c5410b7a19c2823c46921d9057e140815f0325410e2c7820e849f0b6c127503f88c6103281dc3011ccd3cbe0898f2ea06f171c8164ef182163bc281ac5951ac536c61728db0966f167c59b503383fe358a817caad04d22aea812c2bb0cc5408e2ed8628a0370b6c1718b76990b0b940ba82e30872321412f4c3998722f8c29a8aa2987314c461c432d859a0cb22c6c58d182540660ff82d11afa44841265009859a16cc3395001859a0aca6b1c2bf1ac6363a7fdc6e10a861a0c3048c091ec50226044837e9ff317e47d7477f8efe17aa7fac5a517ed3fce29281ca9fdb18347d74fe99af21cf27f1c59107e2083a7bfcf7f163a3e245864f7f9fc63e247bf4fe3977209ac5a74fd58416097a65dc17505ca32ea110c1ff04413f4e49b8bfc9fa305d41728efa99170b5c64543f387e6164a7e6c65b041a0aca7e2c49f0046083a7e1cec11d7231ea7dfc2b51f3d3eee2df86e09ea704c47b380e11ea53ee61348b749f5b0b044474fab9b1e3bcc8694ab3858e1f8c3f58d6915653ea6300864a818f118c0634cc59f4e331457d4d6381d6358a053c15b014e072a7d3c55d0ab62ba27d2c20904c13e7e16b8f9784de0baa7c9c73b1d7242927bdc5e11ef53e26134826d1675) (ReplayFast.packedGroup 6 0x14c21684d30c4633ba008c011199900ae1a386d08023307c0ed801100561c24788812103aa076c01585710f4201cc1a681210afa1c34132805106ce197432b827100b605fc62781c31b05016e0ed802b0ae21e84039834d1f32186c02880110af215f4386826506ce1d647c384190cb2016c10e861309d209d41cd83051895087632e86571d4231440e1c1c31a51016e32e86590ad2016c6c841218022076c015870d04ca15c43d08073069a04843ac8f87083201441b3857d08b611442248457043a08a46ad8305076908a630d839d0642076c00881910cb209d40ac82ab0c26187427a85811d42350c6a6421d83b63e642548d668243196c32b822b1fea18f46b8407380561c3413281db0022048410e807307390486090821d80a2077c68341d58cb6195c11584cb0bae3fd41fa863d1a3a05ce25583531f91048632d865702e608ac7fa863d024105ce0b9885f1a4d05ce0b9835d0afa34ba0b9c4cd055e0a742248457209a0e7c20881cd045101ce2c08d2109d610aa015c05103b600ac1a9834d00e50486203821d1a7901ce7d984088057076c008865b0cae090c015822b1fea18f468e802f047900ae02881db048605cc3d2826503be014400881db04861e941328fb304a6074c0ea8fa319260484039802b18f90756688865d0cb20e5c68c417384e201447d984d502e608ec12981d30afa13fc30d830902fe0c6c01782ef04a607dc0ea80511f6613540b981431fae1b041328f1118d20a947e4431b8cb6196468c87df1a210c2632c856f1b190a9632b86590b3e16643b683730ebe1f8c18f8bc2847b12ac32d86570456132c2eb8ff507ea186c18487a30479090e02881db1f66090c152831a8557133432e8657045605646c18c4f074a1532152c1db04a6074c1bc424380a23ecc1ce81db0022064412184e91ac1090e2be80511f660e7415284eb04850a961ce84f510be35fa121c39d04a6074c32c856f09e908a611486c683b700440c88d54802300440cc405b8cb619643078611083208ec0ed40118022140c02d4079960a2d14589826b170d016e6b8804b8cae196434c40118292130426c807919de016c32e865b073a128c0088cff005e11d432d86590096090c31a8d3c8097331c69c8f8b0e1a09947eb401188a20a9432c82ab08ae341c1a4801104be012c199850d128e23742f38431127d0cce15582a504be19641998ccc88f7250c2f088dc8667091447988f10bbe076a025c2af054a196466d84cf03d2012c6c840118022196c32c82438c1e046c30841db8f8e3e1a03ccc6119de052461184c109b2305403c839d0486304203ccc0d09be017c15782a50cb20aac28184e309c2097c61681e9185201e412281db0e1a11ec56087590832156c199424389b2197432d84a3182a303432e865909de11f412144ef85fe11d226cc65d0cb60be47b9442f89ca0662025c1db085e012a267c65919c911f615782a50cb215440ed804b03d210be2ad88a4885b1e9413281de843b197432c821c8813349c6838d6109d60e72121c5691851077e1a9840880b70aac152825d08a2115c0a48199098210bc12184cf0a061384272843b1ad6016c15282ab04ba10b40ef82af054a07a432c8cc71a66091423e41df855e0a940f4865903be323466a8247084211ec2ae8b7083bf196403c82450e1a1d640ef8ca108fb076c23dcabd1572177c56041df848a196421081df16e2156c6b0442d855e0a940f482ab04ba33046478ce719ea092c210842c8487052415582a504ba0664260842f0cba196c1ce8243094511de47988e50bbe23c2121c2f905560a9412e847508ee14346778ccd05f2114422b843b1936196412188f311ca23c42ef8d6a88ef114422b82f908760aac152825d0cb2237449f89470bce33e466d8243194511d660f8d270692341a217c65d0cb6114432c84e30c324494251442d83b62ae2215c5791a8d101e2bc8d94873b197432d814905ee1334251439b8af235fa1cbc4e90ad50de632c856e863b15e4699431b8b02351a025c1db009509c625584a91a29095e0dc8f7484830f6c2988a8c847b135427f41df80ba108419941cf8c623e520dec2a704ad05c616b916082ab15743de4153858a14cc546407b8cb230c2037c7430eca11ba019c26d1af9009e221909a801718d40058027005345d474340278c6a18c431c83430016009c8ba917900521e6c0198f291b6900ce0178e031d4e3904838818d0d8238cc79c9030805339dc71c8dc51cc606343cd8e2b1bf200b483886ff2061009e31a86390016009c0b683431ce63a5c8ba8ddd1d0e10bc3cd917b1c05009e1e49178801718d400580271c8240f48be4027801618d48be86351ada18d431880111d4e009c1a1842f1c3a18e428484e30c3638cc0a4904d1dca0fd401982191c1e0ce417b85f3085600a42514033848609c439580330ae211ea013c6390c6a0d0c2178e1d0486142430d8217096e009c18e83f504e200ce396872b0f6a15c480b402986f2101a013c0271e81004631a8d7080170bdc1a1850909c618d4820800b0f3601bc00882a5053a196c157865d18ea054c25190e31b2a05240a5839d039e32f466f81f11b1206f40ef8840802301bc005879b068610bc31c863500223294639903d19ba30bc01487ba80230d0c005803300160d0c271801080df002c820863500de)) (q (ReplayFast.packedGroup 6 0x186c0ef83c91bb2371c60e822909360bf41cb83810736376c218843708d203fc2b48dd71a8a02144ad855b12f102162c384db096a0fdc17680850fee17a42aa8964810b0bb42ad855308d61fcc40e876d0f163b0439a9049010a0dda1cdc2f705f244c46e98343091a12540a1439786860f821c4c48d092a0d0c17b82f92262374c287849b05fa0c6c206844308c615146ea8389001610c21c8d03900510e264a6853113090e0e17c82fd123a25fc0fc843110da11a434d86e107c109c6234827086f3156c6eb41df85f20bdc0ef8dbd1b8e0d146e541df85f20bdc0ef82f905ee39941a48e7886cf0b6c84b431d85f20bf48a84035863a075401a834506a20be46e34035863a00d40ea82f91cf20d246e5431d85ee00d473282f905ee396c0ea834b04530bdc6de41df86a20d2c72d403583be00d44b78229063a2552114c229006a0d9c4c7849b092a123424f837910a61e14771852510d2231c0658ca686f3077c01a896f058e126c24a848d093e1f6c3ee86b90e8a1d4c434882f123a215c019826f11d6231c164902c845300d41b3898f03be25bc163865f0936125424680230036005424f801f0b2a17447b380f905021f443ed87dd1d821ae43a28229123a2544019875311d621a410182c921910d9e1b386a90dde1f740ef803512de0b1c011801b002a007c18e888f12a10d9e0ef803512de03841b385951ece1f447608287024e03fc4178eaf12390d9e07082f708250d4e7798752869b09dc668403583aa0d0c1f08035069a1e3476288530a4a077c06581d505f60bdc1d784610886256c1a18495091a0be417b82fd1cb644c473483230a1e002c2188968869b0f2423840358792054c01a43339d8a1d1a01ac1df03aa0d0c1f080cb079245141c082f70dce3b1435487071ece214c07080390b2a12d42928d4906161d343678823006a2432182c145028e1c4a0efc3c9058e3eac0ef84730f1a3b1483f83051d8a214c292896311720a143a3914910b90c161e481df08e61e3437386a91d8a3d9c1fd80e50f163eac327873506e20dd418283c908e61e3476288530a4a1b9c38386a9006206ec04682ed01321b2c1a6901110121fbc19988b2869b0bb43fe87ed10a20cce35080b520c50c161e481df08e61e3476288530a4a0b1c83f8fab060a21e444e82852292054c42143058792077c239878b1d823d9411ec1f7102d077e0ef8fab0792126c24a848d0046006c00a849f003e231c065823d12a225841b882530a4a14dc653886884a71ce4429423d8192032c1e481d50cbe126c24a848d05f2127c17b8961047a21a42a385330e8e36fc72e8df70fb20d341df87b10b0508f64b0849509360f240ea82f905ee1c440ac8ca7112e15b47f985250abe397c3d78583069a37020efcfab0792075418081df0de61e3423988c712aa08a64b0849f091a125424d882f123a3d940fc88970e2221a20eac1d5047a08a4129830512de077c3d7821d0cbe126c24682f90046006c00a801f07be03244a889610a8a32e42988e7f09ee37fc18fc3bf0b050c1600a8023003e006c129831d12a208f4163865f09361254246849f05ee0c144b083710a8a223c29887d90fb61d8c35c83910d521d4c04680e110d2104c65385d0863b0bdc17e8f2103b60c6a182c30903a909c617c82fd0d85094e11e847104e2094c0ea82f70f1a1b9c762870710a6023429282ab87be0eaa138c22904e21e343738ec50e0e0e2c4294271847a11c2129c23d08e208a417b878d03be0aaa114c305047a075417b827104521e34238825284e309c418283df03a90c6e23085b086130be417b850d06d109c6138865f05ee119c6838d031db509c611e864f05f60bdc221827108e21e2c3c686e71d8a1aa43838f6710a6023429283af06120fec39a83831292126c24a82f905ee39cc72d83b91cda1a1c2b4430985f60bdc11e844304e211c43c68ec510a614943738707011a0ebc11482a512950c1611e82f71cc90aae114894a854b0b1c120429d9e3e214a138c23d03aa0be417b836504a7258416380230036005400f83df2176254211ec23d03a9090e16b82ea847b0f2410e422b858e1b9c76283890e0d08a63738ec515121aa210ec2f705f20d920eac941043a11c416382f70f161e343738ec50d523d9c0708595082624f483f81d5128508764a087c507920b1c17b86e71d8a1c1c429808d071214941d5893883bf1b9c76286a907fa3d9a0edc59501c231620eacfab116a0a14760881911ee070e6248eae82ff023463c41738a3214740f641438016143a090c5cd205902a61ed83d5178901ce3c68eb280b7195c32c869a8097050c7c140118022063402580731a56016c18e4073802206340a48073098e13cc32e86591aaa15f42bc85691afd01ce32e865b05f2450a025c04b00220634611865d0cb215e42768c288097012c008818d1aa9016e32e865909d9012e008865d0cb6134c1a6804b05ee13341ce8f8109e2016c83580730c4235aa039c65d0cae129c2c085791a8e02a46bf405b8022012c32e865b099a0bdc7c0818b0af233d2025c05b00e60484255802f0f66186c0258d9a824312ac01780530cb6195c26581df0f661b0430d8f110b9e0fd40b9407380b6345426580110cb619642be8d0d0af234446728d0a80b70d3426980110316016c67190450c45016e008818b069a) (ReplayFast.packedGroup 6 0x1254065839689a7087401488f719ca00a4005893b07aa095c75987970e8a1e343738495091a143c00582570052250c01a82b91d62251401980e111ba0ed449e8d8f1d2e22d434182771e85133e2328546896f0f6c3de44b581fe0d9a259c2bb111d0dde13e90f8847b08f44004271a21a363a12bc27106ee00a412b83091279095e138825700520bdc18488f708de39cc3c686e71b1e3ac445a83fd0b823a9a138c03504e1095e01a80290d2e095a255c035114512a634b832c885709fc21544a78ec61e4224fd0a10f1911f61e6847088eb15441e24379879e0dc483b431b8b4a3b620eacd8f2152100a00ac3cf21b5002e005898f123a0ae40ea849b092a123424f81f703f2225c43481310dce1cf4019801511d609bc0ba830f118d005642b882e8017002c4cc891d05720754098847d0dc9002e005891d006a26540ea82f70d2e381c24d8495091a008c00d8015093e007c0fc8869059a0cb4063895112de0c041bc400b923a00d44ca82870572075424d848d08ea170409886e5063611f44cc869700920d7c22185490f2630f43e9829f1282002c348447d9d7235744b0431b8b820c6a23ac023002a0bdc17e80fd0b7e40fa233cecd10ad101e16b840688a3119402444498b8210b616582328857080c1738cfa881316548114407856a3e4c7cf424f83fe09ac2f2824e87ef0bec17b8543014a3c1a0eac02907ee07544ca43f7805225040708657076a25bc07583f70612263a1fbc3f7105e231c014894105f2006c17b891d05720b541b2812707be001c07f895502721bcc76086e70e761d4c0fb803310da225c76888ea87ef0a0446343b585ee0bf41d2c463081d0e7e76f8130873b0a0c1cdc15904690e5e773856c87230b84856438385ae0e521bcc30912810c7634d864684e300a412bc309128909162e3888a8453247401a892d08ca23f41ed8463121a00a447b844305f20bdc17e8229124a24141b88257122a11ac218878b0f1a1e3c2ed86e70d6a09c4122862509ee0da2122c3f70e6a0a346b782450cd63562138c035125a118c4868229124a247423288fd07b62414235878d0ec20dc417b838d071e39cc2928535011a199c4288e6f0b4a329c4594257806a24b423288fd123a0f6c482837108c6243417b83e504ae11ac33586670f161e343738735051a35646b28d05048b0e2c1fe812c8453247401a892d08ca23f41ed8463121a08a448a83e508d61e3412b8697126a091488d4257923a00d4496846511fa0f6c235878b08c624341f28d6f0e6a09161b889048453247401a892d08ca23f41ed844305f20bf41388431063a24d42ed88db05ba0e1a003c0cb000d085e01a894483c73bb419e41df806a24b208fc1b7023e41ca0a1c4b304ad047e61281fa810b0b9c0f1402985ee0be40428e7d06861254246850f0c360e6c1148397207218d40148679023e06340a181df042e3a0c1a48e6e83bf021417c82f722d638b20a1c2f705f2021473e848d092a0d0c287861b073608a41cb90390c6a00a433c811f031a1a5c0ef8035125a233c0fc8c3f10ee032c76e411f810a0be417b81431d0a3a0c71d85871f16091426e811e82870d247388e6f1c6e136c2c38f8b048a047e3bf870a80530bdc17c80851cfa123424a83430a1e0e5c01483770d3500a617b82f9010a39f424684950686143c1cb863520720e6c11480290c361a6c32f811f028600bc1a48e851d06161c1bc8e2d031a38ec0288ff11f15050e17b82f9010a39f40ef83c91cb639c4737858706f2388c0c681431c6e086412285ed11c2106c2358ffd08010de60169031096e085c38187b70b55047e17b82f9010a39f424684950686143c1cb863520720e6c114861b04760de4737811f22ee388a08fc2f71cde123424a850f0c36063413181430432047c702437984760bdc17c80851cfa123424a83430a1e0e5c31a9039073608a430d802f06923a147418f411c5a06341318e3b0f4e047c70441439ce21eac71b4029891a0bdc17c80851cfa12541a1850f028600a4114c08505f20bdc72483491c85050e042822905ee050c24a82f91cfa0d0c0ef839720720de41c14143810a123424a82f705f239f41a181428453123417b82f9010a39f424a83430a1e002c17b82f9010a39f424a834304520e44741422985f23a1404282f71cb6123424a8e7d0686143c0ef859504520ddc48e896f0602255418dc6e103f221b2114c595091a126c17c899504520c6c4b785a7118e0e742a3886d0a6639fa1cec267092a0be400d87930e22080c0c488eb048a38ea114c49b091a0be42a282291cfd0e6e17b82f9010a39f41a1848d092a143c014c64100510e5e17b82f900510e26234845e86ef16fc1bb40858686125417c82f7010a44c41c88dd286f30c8c4b0422992aa14c44ca408585f2371c042822906460de418d895a86f30d0c1f081de86ef0bdc17e903e84530bdc17c80291bb208a41fe8da30686123424a82f705f244c46e9850f010a18d46ed82f91b8e108408f8da8810b08a417b82f90686125424691311b8e37646e984b50a1e0e24042896907ee0ddc4ae83250cf225fc3fa861b03be0f2417b82f92262374c60e82ed0052002c23586971bb61e2c3c68915130a161c2f487351d8a0aec289866286ef262424d849512ba15a41bc40858712123424a834305ee0be48988dd30a1e))) (q (q (ReplayFast.packedGroup 6 0x9c40947ab9b0e426a013c2670296004c0a4827b0502048c09288d7032a22bc0ff824f1ac6244448483e908263fbc2089027004d1e9e15a82b7108d1e9623486108f4718ac3e587450066215c40547a19062168440247898f12266c46685a512e91e263c488bb0b3e23223c4c5a10b4e25c23c2c543059a44ca3bfc8af1f5a23ea3afc287215d1d661348ff31b011d360ff8d8a8e9709f439cc50d0c911cb607f8d56882f046c20b472b8b7e3b1a388c4691ff1183e24b814b0942053c12e826305ce183a386c69d1e251c2e43788470b4221d236ec36b0db91c2613490328e070f3c84a470182b6064a37fc5cd20191bb62728ff68da305d47a246cf825204ac012870f22391b360f6851303cd1b0e085826b0bca0b6c76546ab8faa04e2344c2451dca32aa333c20304ee08ca320c64f0e3918f619183c68bff17fc3724623835640aa310cec31ec91876304860305f918660468edc88db1bb4121440387ca11b47fe84028153068c79181e71dce02a40e3439f85720e7c12146158dce3b147a944a7894e0e32309c6e71d8a1aa476a86608bff3b047b245eda11a3d920eac0eb03a906fe0df81c1056517a6339844308961a4477483068b9f0b348048c951e2614ec17e430989d23c4c28c830880cb019419d423f8a3213ac17e40d581aa08fc35586df021d170e3e887db1d821ae409d83a18d520e843834007800e43aa2d8c007186516be003905e8b33001c6844587800e3fea2bcc0071eed15ae0038c128ad3001c2e1407b800e01ea2a9c007183515360038c408a93001c656436b800e0daa29bc0071841021e0038086860f001c1834513800e342a12ac00704a913be003886289db001c2ff44d5800e3c92255c0072229026e003809a8947001c7c64495800e3e0223dc0071ec50c260038f5685fb001c2514025800e009217dc4690bf21a3217cc74504af09a46be4063942a275c7d58a0e80b7016c6b8403d800e0b940d182031da2317409582ad007a00940318e50847b0a9c14c822e83bf001c04e90dc8153001c2638d0a80530f74054400b800e1814609400780161e5c3a28006801711bc00540078052001c0fc87fd04ae077c15c8033047a3f4440740298016001c16a825705f60ae4237906305f200cc175878d015603fc133826f0dce3ac4070830900520bf40fc8f3d10950bf600381f9108500a601481df219e12ac16682fc861307dc00342fd90fa432c43c42fb80de002a12bc007001600a412b82fb03ee227217dc00b0052095c00381f910e6258c005802904ae20d400382d503be0f5423990cf0f1602ac607428b85160baa17cc00b000e087616a9092806b038475840298612087401a82fd0bb60be4014847a85f30bec17c811b086d0fde0b28ebb1ec90e5e13b901485f7087417d802910310bee17d830985fa002c1c1800685f70bec0058035000e0bf4237878b1d720e5c11d81f90f3e125443242fb8016001c831803505fa177c1cb800b043a250c00382d705f60f4405c8473113a1e2c3cb8c7b0e8a21cc15b82eb04ce36c217dc03505fa258c2ef895c843b002c00382fd043a0f24238878b1d823ae4277800705fa0b5c005821d079211c43c58ec11d72435417d813b1d5e44dc01a869d05f23a1c1df88b685f700d417e88350bbe20a201ac30909da1e2c3728029000e002c15c8035026611c44a2808d079213541fb82fa89db002c00382fd1d8213b475780ff08de1e343cb86e70e8a3ac4061824289db00a41848818892b224463d88e485fb001c15c800b107a0b5417bd09308de03fc3c687970dce1d1475888570187038489640238e8a007e15c80328037177c86a40078046006c00582f7126a095c00f800708d2245440b80c311b6185408e82298216386a061c00b102e24140ef846f0f163b047b288831fa2144c005846f0f1a1b9c4288495229e0f7c04682fa800f030c17b89350cb2006c11480071db5030e10e8512803f241417b89350016095c49285db05fa24542f288db05ce077c40b801b003e09ec8798883018602e42af8e0085fb0bdc49a82f905fa11a421842f7902e19e417b878b1d7213b487442f78a26002c17c82f706ca0f7c30b88fc8a2700a447b44ff8bb63b5a27ac69d065913ce2378f5f048513c61ee815489df0b5c17c90d50bb610dc07f8eaf214e2072121c2b9048513b649a855b12090556170815489bf44e483c44d981c204c2246cfc31e1911de2d0916285f70bec17b83a9091a0eaa1cbc39708ee267c2f3898289ab13544a483d7127513561e683d11271134e7338e7b06923742267c2dd0f79126e82e90e8892b21443a988fc891b126c24684cf0a910e5e23b85e10bca2622176c2e32159085e070808d025d077e24d84950ad2134c1e4800b0052154412b82ed0d3e077c10b83df197213dc01a800b08e21e443d8878d0dce0bdc4ac82b90b0604cc1c58e7285db134c01482ed07be0fdc42a42ed8016134c06580c9093612542b682e904ae0f8465c839709a60f8424d84950ada0bb448281f910b90e5e16681a3038e06340f342ed89a632e427b800b07921544759878b0f1a1e443cb87250dce1ec43a285830a4a0ed41cb82ec876b0b0c0dd813285db074c17682f710a2216443987ed05723ac41b880330266038401883c1109602441c583b502ea218407287e11c6d0e5e16684d30936) (ReplayFast.packedGroup 6 0x14940bf8f688fbf0aec42b47d59aae04e416a89328f9f14c4429477d85ea0bc408584250efa1bec49b43b38bca0b6c08583b28bb31bcc7b244d1859617042ec442d9d823ae426841b3840610b20d0c145036606823e6c2e521e51eb62308c591ece03843ed8cbf1e95146e59b8b3b17ea169c60041d985d23bea0b7c3cf1aba156c3d6405783b2015c0b740a98986146c17e4013802602a2094c0130251052e009814a829b004c0a646dd80261b7211fc013047d1876009861c8613004c18445cf8026173a01ec0130079077e00981de8017004c00540078026001a2d7c0130b5d166600985988a8b004c2a24579802615e22b5c0130ad515a60098568893b004c24e436b80260daa183c013060d13be00984ee89db004c27644d580261352255c0130955026e009809a88f7004c23d42fd80260bf2012c01300491f2e7e7867288ef0f4423b47bb8546114c34947b38a621ea23d5ceb91d821eac09c47af9e3e434a3d5d0bd09711e9e0ae87ce8f4b119433b47a381a2015435040bd80aa01f405e47898bea082c1304475815611d2094c12901360ab23c2c70b196519760d18384892b0b9432d86591e4619740d181e71dea1252054c2e50346079c0c08657059a02a404d81291c9d02a6166865705ca068c1568f4901511dfe23485f90d2e0ba4348475f84de1eda395c285089118ee234863a8e171bcc7608ec50f1640942bf8470896f0ad425b41bf802206fa114c2db04510c6e075831a837b0a7c0de463b82363fb22ebc50b092d16360288fb28b0f118c3954121859604822a6c46522b1073e25e81ce838b0a840e2453d8a7a30222a4c29f182d13be17284ee829f053c2c645458b0e0cb225bc269203112861748d34893b09e42a4449785022222247c285206d0e0e13f8fa8855f0a0464841c5855e15320d8c6831f5d05362348f4f0c4618720a5c4690c3a1a420a4c697018d01de6d8873a80330b342a1908e8027004c00c814d029201dc89981cb1d6a0b343bf8383011a052c16981c482970524450870b0e0e21ec37781b10fba3b8c44d4077802600640a68149029601dc14a82cf038e02340e2c63b19e101de2928001029a053c03b81258cae400203bc07705920e0c0fb814911421c2c092887a8297004c00c848f038a22042928001029605340a78149092e195c3c282b311f60b3c0ca89190bae13dc1ed81dd0b06457430b4497811a149463c8928891f149400c849d091e05340a481c7059a0b2449488af10a63eac3ed89090d721aa40708545092e123c0a584a102921d7c0ca850f0ba2221a009c0190292004c25b878512523fcc3c689011d66246225bc77f093a123c0a6814911f61e240a6877f0a4a00040a5814f011a071463c89290cae0acc16782e9126203140f589190aa212da3bfc149029a44cc0e58eb5059a023405289290e0e1bbc3ee877e8027004c00c475985d20aca009c013024a1d623d0c0c5038d1d6631d87b305721d643c289910f8e20da3acc49d091e05340a48759011a072c3c4c1c7059a15123acc7b319e118ee13390ae802705240a6814b0cbe3fcc03b86f3052a0b240f3801301561c2c09287b30c751c2e15c87588c6718cc42b44d189a2352a03bc49d091e05340a481c700ee44ca31dc13b1015183e0ff8ef08baf204c48c88fb02763c9c30b45c38cea19dc31d869c882f0c841ac4383802622ba0ddc27f082d06c613f90ae827f3ac407ec0ff198500862bd847080271d7c46688c900261e8c45482d10375004e00983f51186233401087a105aa04fc13380fd21ca183a09fc01307ea233401087a105aa06ea07ec8c9029e099c30f83830f3a2342010c7f1027e316465b87d11d82201416a813b1d5e015406885c280271d7c3c48013118623343598cb680271d7c010801301fa1e2424784a10bae1c2c3d289750362207a3d2c0eb1c191c2e4cd88c91f5625c20ddc2b902920bac01387a919e21cf40dd8ff30e151e8e137826d11511b4613a86d08d0b08c40ed822e8c671cec7608eb90ba9119e13482b78576301c33041b1857609bc2338ee2824b09ec8574019a15e00643af886f04f6248415b826711de0b443dd402799ee0baa00cc027215e123c250861b00320a042e84019a15e09ec09281b1004e42bc24b8633003108a60858cea80330ae40108019023a1ecc133814b0292065427b8229101620942f287a2845318444bd822911cd184615c87c68453179411441258c36009c09290ae8bab352c69f90e8824b125c247814b003212840a4827b0502048c09285d508c60fa42078d87092e128484d87a5086d06c630d8027215e125c247814b003212840a4884f10260b0c13d82810246049446b88af0baa0654127846312220fa42078685036211a43d541b191ae186c24b84a1029224c430885e10e6e06c471a46858c36125c247850f092e052c25081491b0a1a743428436804f009c3af90af04ce09ec14081250f4e1ecc3d787bb90621f1c4c547af8f661ebc3d987a70f761edc46147bb8f661eec3db88e68f771eec3db882a8f7707fc1278d630f7625ac3e3c2eb19e21cec3a1808d1d821d9409d847101560f2406647bb88c610441f4897b0f6f01bc17547b385aa0b4440547af8f4e0bac39e8ec50f5e211c77188748f5f0bac3a187650f5e11bc4c847af85d61cf437383b50f51009e3af90af1242)) (q (ReplayFast.packedGroup 6 0x30a002c1b303e20edc4098377000a0fd40f88813051a11bc3c686e702620384147909301fe1e2c3bc81b30cbe0edc24182f508fe11e4178877d084617ac3dc87b50b5200344918393a25a2002006c5bf1ac900160f88813051a11bc3c686e702621dcc3c587790366197c1db848305ea11fc17883930efa108c2f587b90db21ed40028d8f12ee203c4b9400589060bbc006800505ea11e407685ab07fd0e4e1db8377930e203c4c041b383e20bbc17a84d7102611bc146878d0f2e1b9c3b9874502620384290839306ee244c4b3880100660ffc13388e30b2a06ca1c9c1f110260a34237878d0dce04c4070828f212603fc3cb87450ee61e2c3bc82f505e21df421185db0726242c46f88011f2e0b9c133902911790e4e0f882ef05ea1ff41c983ff11b222c42ca858b8596199a290c1f1076e24cc404898689af07c426b891305720b5440b87c689af0fd40f882f505e21df423788130f161e343cb828f051a1de43738745084604c426b88d905d63e5c30f88ab0fe2173461544d783e2204c147828d08de1e34373813101c2424c07f846d84f6049a1dbc46d03e20bd4179911b0f1a11c437987e3102a43a46a583b7120511b60f882f505e6446c3c684710fc60b5c220c57b0cfd10a6231847b0cdd100607091348417082c613437792ce22fc11bcd8f01d61ba43ba8400843317f42f982fc83e320b448d81f1132e0bcc17a86510e661fa486a85db08821bec39a873b0432263412182370faa352c44a8247015641544744219923607c44cb821904ce090c39d8eb921aa178413d88e8843307c44cb8219112a20b41fb895e846f246c0f8899705ae194417a82f30e6611043f486fb09ad086610c88e9105a05d448d81f1132e0ae464286330406202a10cc91b03e2265c13685e108da43520f8c91b046e25b40f8897d0432264c17782f5057220b416a8377131a08a447482e707262314165820304ee10a4372877102620ffc07085950ccd10a617a82f11d821de409c8da708450e4e17a81d486ef20b416a823712da08644c98697072623a426888c512be363c3728ec102723d941bb889487270e4c10c89930d2e07c44be882d046e25b47e088c50b820a14323439383e225f441682f505e2176c2fd842911d108de10c8993046e263448d8393029108de41682191326246c11b81f112fa0b54290822711d1148610c89930a420484462452192be08644c9891b046e0afc16a82eb0e763b047b2813b112a02ac0098818888f118c339866f052e14fc29c836b0dba3e3c2b5423784de09b4462812111d1089e15c810b0d5507c623481f1123608dc7a78226846f08644c982370b2a111c2e485cb0a41111e11b84470b2a08644c985b90b7614864b688c510561ddc3778d8e846f08dc4164447923615ac1134237888e08644c9823712360ae434b898d0d4e0b5442b873d0dce14844b68d8f19e22314046858a8b4b0fbc61d458b83f207dc4358f031129148639e87610432264c48d82ef05e6118c33b852503f221ac370895312be0f3c1c644478432264c48d8393859a206211bc1f108d21a4448d82e9044f07dc44a41f183e20ae448d41f183e203fc30688e90bf2263448d86a7105a0b4435541f18c1a23a42fc898d0c06182410c899305de0bcc0f8896d046e3e44113861d088e23141658ce109562094435867108ca0b0c2928953012e0e4c7f58766888f0afc0ff85a504d603ac85f882a844f3e444b688e9131a089c462840583fe09ac6b142278aca225429085190d1608644c9865905962094338844b0566089c0fa886a846f07c44b6860d11d217e44c682191326246c15c86a705a21014223846512a6007c678858b0e7a023443586e71b1e04c446280e1046e069c29d8522846f0b34304861d095615040b38236880b08644c9891b0bf2263435381f112da18344748609080a1874168801f0e7a1b9c6c788c5000e14fc2a08830880b0b4410c8993003e1cf43738d8f118a0b2c20285950cee14ec29c883190d6162c4a9440585de0bd439e8773080a038489341f18c1a23a410c899308d2246c16885f9131a1a9c23183e90c06182441681f1104a3e4414d82cd223e21ac23d861d0b1619bc29f895283e3176c30688e90432264c48d85f9131a1a9c15c88570e763b04168846312be3d9409d889501560ba437f90cf118a21ac25b858b02da254c0f8814d05321532417c5410ced0866416895f12360b1c32782f505e61cd438e86e50e761f443798ce90d523d940468895196e215c33182190a4a0ed4462901110d50dde17480ff03de25f408588e90bf60dda415c2ef05ea03ac202482987be34da214c10b126e3d6421448258d060c22411c30d07be45a41d4481f8de624da15bc5a1056d2076221869088030bbc17a84008d4f099c136826f11d21a9c462481983f221aa40bc26d04de238c09088be90270bd41798fdc901f1a5c6b7480b84de2312404c9770ffb0bbc17a846f0ffa20043c6861f218d200617a82f308de20043c5828d0e6920163598ee28817150c370840b201d200617a82f30f6e0a3c7ee47fd85ea0bc42118f0f08dd1fde667850e8feb13540128317081d1fce0528543194d1fc60068009000a03b436c8d968fdf15ec87447ed8aa2433a3f0c53b0c391eb62ad8c8a83ab16940ea479d840609dc3ce43a7861a1eb42ca83a722d2) (ReplayFast.packedGroup 6 0x1b6c00748bf8d2e0bea178c2df05e1008e0118796867b0cf445ecf0b08f922ee04d8edc8b8b16dc2e282fc91730afc7ce48b79e5e04ca356c78d1d8a1ab245ac3d502a91ab685186ac872315741c848b1916215b2297cee50a5e0722459c4e70f310c562308315081d22c60d38c44887711a4341843a8733283450b8399214d0e2632c8388874b0fa41d248af89763662455c469196922a611e8edc8f831f0476486768c0f0a9c0d382610c0e0bf23eac1590fa922967ed8f7091473ca4217884b90960662450c19309823dc20cac15d0329227610c8646912b130c44a488b8c96222c32642b388b20aca44dc119024d225e2bb857d1d31225683a81ca9123056461f8edc86d30cd41b4488b8996086222bc1cd098e071a159c4571fc60aca443c55d1459220e78d863509ce414c21b48818bfe363a35dc6bb0f2d21f61ed815490f71894123862c8dff118c37f487988d214ec2a0807b0c3a3d3a04fc2af013d01a61f4843100d23eba43bc2d705a227da43ac4e5086d21ce232800690e31b9c039486f86e20f341e1460d88d21832432c56b029918363068865196921b634f8f3a90d7348c0ed8d3a90d30e6c4f24865886e154419083c690c71a14365486188263b940e5485d93fe363c4ea48599b1e2c5a42ac435086204648034851975e363c591484f9702363c589484b8a1e211e2608192905f1e343cb87450ecd206e16685bd105d027e40d809f0049210e3cc87a690772a047e3883a8eb319640d1875890830b548aa483d839a072c02184a29077069c0e6483980f6021a044c51f011120de5678ab104d62aaa41ac835163e2efc2d38baa906b3e6c590859f1631129e1b884a690673f7c79481ba90630b5c3c58c650f2d20b622290129037206c012444f8b821b821bec08b089e0df410c482b85ae0b848a945078a02141c17e482787de10d22ccc3e90b320864410c31522cd206e2518ea4903309f40c9481787de164a40acba120f22d221cbc11b072d204e14081592205095e15a82568ffb04643fe480f856a11c47af8f96824b0824092480d972e2e3c8698b1490170b443db4809a2262d4a403c39b13b520060d181c686c30fa423083608ffb045401247f1838e072c25d8e148fab08f484f82348f8f056476e81cb0cca30fa3d5c17d0f551efe27081ea8f7305d413d8fd4818f0b3406347b5992a0c1a2fbc30722b5173e34b8c950b9e40242b585f722b51e8e34b85ce821f043c7d0800e8f33150429d82fc8efb157c38145ad8b5a007a3bbc79705f30ad417c4771976e44845a6476d85ca43823b3c2bb1ad2215a399c2bf02651bee245900a8de3149463f46e3862e104a1c7c301071d1b7e7b28b9c8d6317ac31946ad8dce3ada353cee30de23d920d0c65b1e91001600281a08d4b00143d140bd800a02f21d0c005074101d60028074890b001424246a1800a3bba007c005001d1a2e00286b08d0b00143504633800a1db22fec0050f3117ae00286ac8b57001435245a985aa0b4c4e4456189fa18aa26dc5610cf6136c1e0458b8aa2322a160c2c1048115ce6bc878c8a4305d404280ab18ad135e2ed855104f61f32264c55f01723d947968702898b0bfc209449f850a317a241c2c902b2080c342447f83463f441c2855101561c0a219c6b320fd0ede14e8577226d0e6e1ea855b226d0e4e1ea815285eb02bc3c682ef8dce3b1417742f385be0f54178c0b91f6d0bbe00282c70d5204cc44780d100624082146c20304ea321211bc6e50fa20ed442941f1893e185a086c2e319e210cc6744009800a168402a8ee318b21f6c06880e70d72043c3838ed30dbd001600281f105ea0bcc0048827046e20e43278fdc8013001440a82b9076e20ec0f8848300120bd423f82f105e611bc7ee88010f161e343cb828f04ce1de43738745084a108c75880ff0bb6091c406810d05ce40a437188070f7e3e5c2f5423783e208dc2378005102a0edc41d878d0f2e1b9c3a28eb101c2161c419801f0c76203211bc005102a0edc41d81f105de0bd44108237100e0b2c146869710660e4c239878d0f2e1b9c3b987451d620ffc00f80e10b2a199c4064393800a07c41ea881a851b00144108237100e0b2c0f8846f000a20541db883b1e7620341688237100e0ae417782f50f1a1e5c37387730e8a3ac41ff82eb003e03842ca8267106608cc14f81ee800b07c4409864f000a24ac0f88813051a11bc3c686e702620384147909301fe0e4a002c39b000a07c4409828d08de1e34373813101c2161c1db84c9133a1e5c3a2828f07d2118c20885cd098a234a264c39b000a07c4409828d08de1e34373813101c2161c147909301fe0fa423182ef05e211a46b78d251a0a10447d78fcb0cca1a0c6a98d590ae6357a262cf9712650e6e0f884c507360a3440944c583e20a3c409439b83e211bc3c686e7026203843cb8745212603fc262800509921a5c1cd84d7121620040198f9704ce237c45e82e719e5135e0f88813046e135c40088b1050233b226bc1f108de1e3413386e701fa04c223cc7970e8a1e34373878b1d8211e21cdc1f108de1e34373813101c21dcc17782f512e6248c11b83ff03f22004465859510e2099c1cd44c983e20edc1c98932898b07c46b7881288f30ae416a837785d600360068eae86330b341968319098a132433841b38b82162a006ceb101fe))))) (q (q (q (q (ReplayFast.packedGroup 6 0x244c48c88b1034e14ec22e408985aa08cc16686570aaa0ba40d181a1128633c4873808d0e7a1d0477382ad038e115c37387610f62149433586650a761d6475880e10eaa11a441c861d1fc6117c7a7836f0aa202240f3818b019a0f241c6858305fe0e9419f87ea8eab1d541e787de9287068c7bf8c5d1277204c45d47df86e2068c17482d5059a0ae467890e70d56023439d873d0e7e3b9c15684571d821c9437387610d6a1d6409d8eb10156038486786cd0aa201ec2c883c1122a1f7c3f5893508422c3484c8b6c8343068c17482cd00260314060870f1dce115c0d087990ad6060c0ec455585aa08cc0d782b90aaa250423484f90992224c57b8abb003e09b439e8cf10d561b9c04a809101fe041c0808eb10d0a038437e87870a2e2ab23c3caf7003e1cfc35a873d0e4209b415c82111276118c1f48faf0822176c2ca86270f0e08824a0c75509921e54579475597d62fa449a8b668aab08cc27c84c915ee1524133826f11222ab22a4c2b90aa913e60fb8ae884b309ec79e423384660964337854921fe13e2337c9b3002a289a2a9c56b21d915262a481f5002a2ba22a4ca930992295a27cc1f913662a4c54d84c914ae0ba41058a6b126e089c13486f314ca1b9c0248c371d62110c07090ed193a15aa12cc23305720a8c0fc82591366219c54984191e7611a416a837109920f3c5358a57003e09b417490470e761cfc67886ab0d22154439286b5012a024408381010bb60f042d5875509f218aa151caa1002a2faa12cc1f913662a4c5508a9b099214a412c8a5684671a5c15c81f913662a4c55082d50992295c15184690cde29ac00f826d0e761cf439f86ab1d821c9c37386b501fe04ec75880ab01c225042028a650a920a04119454988d20f3c7a78551086108ce16582e90cae176c34186090c06152468782330c3a07142a9866508b9250654b846307d224e67d78409082119be31d879d152e24e453242a383f226cc54984c914ae1a5c5508a9b0a5209663378a650596080c13b912b0d9e10e41579123022e0a8c12c466f857209bc2aad0e70d561cf407f86e71d620384236444d8ab21554242420b9a2617ec2e9827f089a110c2b3856504160bf42de90590cdd24fe7988b3e89db13b40fb8a56927b095c39e86e71d62363c070858717f122a60ac8281115124ee57b89cb15de2ab449cc26f1b1e3b7c873466d926e3f043798b3f0dce170475880e107391116222853b0f3219b43da859291fb16ac3608a608f2b2aec57b89351395155e6018a3f126a2dda294caa1136624d453541d583aa2ea228bc2cd0502085a1b9c10711fa1e520cfc3730aae14a40cf8516926b09b4113493190ae0bac16989ca9123244c10181a7192d07561f281d48fd72cec0758bf4828f05140a387308fbf2fcc6c78b3889db07d40fc8acc87970f94860907e83c70b5c0f190a4871f0dc41e5838e84fb0b940ba827d09da3f52375cfe90fbd0a2e16a85e104da3af486a80ab0fca1fac0f587290e8a05b4145824c8c270b1c309423d994e076c29282670f51076e0ac8edd1122076c11e4535999224c2032c0650671005629a80970ea61bac00a4737857e1cda10bc7c7042e1f52499c269044d24c66ab8d4b0972034405985e1021d1e9e19083c08b5b17842d644eb859a15043d3406580ca13aa496c66518161e62092c1a305ca0492275c4eb1e5207aa272c36d09ca0d92495c17d218524a646186a889f313e427e8330924b03441d049238b4209bc01345378576319c259425984b214da358c2d111a50ca6194832b0d6115d637286e70dde3ae43c687dd21d215d42384921958a05945c6491d96920c8c5a2491b83f2268248cc2cd1231245623185250cca245485c4919840631b4489491585fe10520b1c1630ad517a616486590d2e17041af8c950a7617a2178c3cd05e1244e10182e704ea1e4c255860b02fa3d12480c1a9120124461538299046512760ac8891042e08d2158d1210bbe2d4213cc49d056209e2486c2d105aa27aa485c0ab0cb9002677187d11d82355c0048d4a92133d3c77e81ea920b1ccc89a890381ce038c05e490185ca3e1247ec6850d7d23ee05f88f781820092479c27d02ea3d6a13cc279007921e614a8d7890870ba423490ed0aca052c34886030ace0b344214839859a0ba40d18c5d1072112c00082ad0a4a028475a8677010e059c2dd856a90730ba40d1887920223ad40508167107123c6055889691df0c4420948eb8a620a7233dd1390cf523a61ea8a1891cf1dac23e48e588fa157c3c58725112d10c63928ec106e20f041908431086e0f8c07f8735051e04e244ac1590136329c44a889091c7026c3cc81cd0396069c251816905f9238627e81dd0b05237e3a989b88f8327142ad89d0808b01143e0422785b6089a411c461104500e601c8fe4912f0f3484a48778afe225a3dac6970f691ee617287b88dc70b2486840f781ee1b8a368c2d510ed082e2fa820a8d9f0b943684615858e18522f4c6970bd1009e15c80268d570b5435542a385461b3a01ec2c9007923761ee8bc891b70f745e348d985a60b544e148d785a60b5c16a89d091a70ae43db48d191a22e341e88b7c91a30f5c1e68b7e919f1d4c53948cd859612ac33948cb87aa0f6c5c648c98ea629fa463c637158d231655f842b155d230e06880bc86ff06940d3837e8db7) (ReplayFast.packedGroup 6 0x3b9c066885f1b91005653c8015173d059e06b8a03159a13245cf4145998644d2086c2b905ae19441218c8b0e7a156c182847481af002c06b82a3047a059c1d0810d13be27c412b82690e760e7c75c80e101d61c645178587146d04361d08287047a13ac16681d3067e0434665808d1dce2004292853b028a2ccc59c816f043213dc32486651115051615c82690f5a051219fc33f16cd051615c82d70ca2095c13481ff0e7a11d40a2871287431704409823307420e7223ac2b905ae090c67886ab073e1cec04a80d11d8202f409d423f87e208ca0b3c23d02ce28ec4f8801f0e763ae46ae8a2682cf0ae411e81a3047e2fac0b38b66847f0ae46ae855b0fc6322c373823f1efd0e8600e800e85470a8c143828b03f22a4c19fcd5d0ab61f8c64186e7027d0a8e15c828b03f20a8c549855b1d7e320c64580ab01fe099c1368f3d14d50a2e0fc89b282cf0a2c136858a81af002c33c856f09da059c14382cd0ca207dc06b8ae913960dc46ae83cf0ab60ae43f187e71906322c373871d0d6e085c1e0902f064210747ef8af282cf19e42b7869d01af19440fb889315d2272c1b88d5d0ab63afc3f18c831bc202d405786e70e3a33a406b809511f905763be8f2b1f59021e284815d033501ee34b833e800f0b340d181c91dce0ba432c8c5d02ce021c2b3856500f6112c0034223857e088a105c697041508f60ba89570cba09ec11e423f8c3233a20b1c27f0bf6416c82a817512ae064c3dc87cd017e058c012423d818202fc38080248467068c49d418b886e20b411f8f1281eb182c425408981721df201cc5ab1b2d003e07780f50049002e044800b1776280c48b8b9f06e213241e78acd00722d3c16d82c70a62193c4478c7904a61f443ed809501223b0439a86b9126e04e409d86a90202041c1fc800f07421c6c0ff8481000a1cc201ccbbb002a29e4163888f047a1f42005c0890072062c51e8a3f144e14c425981f70fa21f744e587250e8a002c23f885a8017068c63c808d0f52099c76e89df04ae27c489581751fa222bc005418b85aa062c264823308ea301429884b30f521f443ed82671d82155223ac37108ea13e40d185490aae1bcc3738ec519d212cc0468edd1679155e2ab826705d219640d182d5027602ac0f3858f059231740bb88948b1f0b5409c80ff167a2c34298893721ee2ce41f190fc8aaf0b5415c82eb19e21cec39e808d1d821b9c76282ad02763ac425980ab01c22cf4867849f00f5152616a854904ce09a45ba84b31ad21f6c37985558d7204fc09c454985aa0ae417586ab0e761cf407f8ec10dce3b146c784b317ee2dd43888fd289f30ba432c81a305aa0ae434f894305d633c439d873d011a3b04762813b096602ac6008b75219e079c49a856502da2ff4234814b0d22115c2ed82c9096e2cf223ac2d50cba02ac09d86f70d6e11fa11ec72508fd08ce16a8af90a6212cc3e887db18f21ea476086b9011a04e4758823d01fe0384236902e83172fb45f7853118f21ea40fb808d04ce2ba411e8b33124609a45f58b67225605d47e88509001500e661c84ed0cde0b540c58371002a0f3c5518867096643dc3e887db18f21ea41298ec10d7202540488267027204ec75880ff01ae02ac05a86a507f23cf436b83a114d600e4233418b83f22a4a044c08914062ef45cf84c9002a2b3453c81a1059a2d3c0c58bb90d2e05240df90ff17522c747e08bb08317195c0c58b1d10722ec449b82290de62ea437385170f05062e16d8405049e2ea45d883e908d2210c06386e51d8204e409d812581fe02ac21a8683219d031e23182bf059a44d409980e1011a10443328ee68113022451f8bef0992005457d8aa5024a03145bb818b167e17041428233192a031c1af8bf90a7619b444e8bfe84670054552818b167e0a142648afb04662ffc1f887c7218605dc04d4233850a0b343368bf901f21f520c5c269044e24f45ff4125802a2a941668a3f09922bec0d183cf20c20ae460180c516ee155c136801f17fe33c439e808d0dce1c843b08ee7038e3ac4292815101c242e417f812511522cfa092c40504422fe42ca84631e2d031616681a30026031406080bf0e1e071c092815b004902261198089144e062c34b833f08bb07dc4e541bf8d2e0d7c2e082850a761ed4323418b879e0dc416682b90cae28ec0fb89cb05d2068c0d0894310b627c41758cf10e761cf404687250e4e1b9c3b08ee7038e0ab475881bf01c207f40c58a3710720acc4ef8d8f10862454517418b83460ba42f2907b02da076423a81e6811308cc044869703160cfe17485cf088643b434885650f69062e34b80c703160cfc45f846903de17e42a8829f09f213241e78aef08621b947588d8f01c21cac556433f8d2e031c22e84c915e62aec57789371f821bcc19f8aac88bb1a5c0638be916ce2f9c49b8fc10de62ccc19fc6e70bd20a14758829f01c211220c5c6971a2617ec2e9827f08861e8c270864a811308cc32b808903160ba40d0894303460ba416a82cd0cae33c4873808d0e763b9c0e38457055a3b040df813b01561b342c7881d0f95062e16a8233035e0ae40c5833f128211a427c84c911262aec00f826d0e7a33c435586e7011a025404880ff020e0404758868501c21bf43c388a915590cfe5f584c915ed062e16682e709f2132457b854904ce09bc55681591256)) (q (ReplayFast.packedGroup 6 0x5bc6538f88843f0ae4005832d0d3a0b3405285431dce0e0442d81af03ee2ba44498abb0f2a09b400f833f0d561cec39e80ff1d821b9c09d80af043e2bbc674813101d20926352901e843f11a42a28fae818b087c00582cd002a113c2a1832d1eba1a5c51f8b3f018a093210fc21f0016300c0d081f715ed0826455879d0c76082210fc01500160cb430d869d03421174005832d0c361a740d086e10b2a150c05281f7194e0b5405282b9155a09bc498873b0e7e3b0435a813b0c5a02ac27e844715ad082624990510ad907561ef840b1a6d05160a28bbc833702fc88b40df841203c406f414587ee2e7a051cb1d03aa2ec2019c2990611002e0198a79001600cc501400b814610a4005846500660a040a285c10902457c5de85390a7e0a345a78ccb176205ae2db8528828b0a04005846500662ee40a28bbd0d3a17241468539169e23342f081791d7a066405587be828b0a04165865708ea0ba42a68b4f176208a45d485cd01f208e4256825b054e0aa405f80c10b61028e0198a03052210a40198b1d057a00cc0058481177a119458e80a3169e05ac10f90ab05320a540ff828709022ef4171819b03261424281816d049205145d48f7d1ed6176c29c85991762042c1288936828b07fc1718d8f0dca051476081391a9602ac0f685510d02176c12390350c8d092614c8295052e12045de86690c6a332c1248bb10dca205c6c782fd1752188c2c381e503bd05ae019800b01462d3c2408bbd08ca2c740b5821f82a21b1c6658bb1043e2ea42df9080843f07fc0758d8f0dca1ba46a7821e82d70a1c0058481177a1194883819b0a12140c2e185790cca14e431a82fd199608345d8881707de0a7c15382490dca363c5d485870fea02fc0ef40a3850e11940ba912b1f8a064c28486c702d6028c13e86230a32147c1d7427d84fa0bf2148c033140610a4019800b163a2ee429b8b4f1efe093c2028bb1173e2ea4148814d87d213e4234814d10ca180c2dc855485232ee415e8465177a1a7439b90cd1ef61f8c14a87210ce616541484537801600cc13d8537177a32142e58b9e8a6f09ec0ba819303321304302858f0ad60fcc29b444787be0332214c033082b07d4566439f8852111c29c853f0b7215ac36e403383f2105453584ed073e2a2c23282b9136600cc5528ccb1536346c645826704d209b45328aa10b9217042db85390a7e14a617e82190a061922019ca6b09022a84294803315361cf42a686e714ca15247b6441589da07e44d98415154a09ec5498c850b973afc1538f04882b07e4276839f1516105423a8a64882b07e41cf8a8b09da120455082b9136609bc35580ff08291726165915f0e19144e16583091e26144c7a244f787a618f223ac46504ee13dc89d84750d9d13de16582e90b9613da2d2c67d17d2179c5b3404f809e00e22c7c53f08ea1ee413d856b0f9910a61f98447085217242b386dc8b171a5c7bc81490b7e3dac14b82951eaa14e418382fd0d1e1384321455781d202f22aacd2310a915362a685390a7e219430e85bb0b491536232913b07e621cc2e585670299152626c83e908ca104418a85b910c913e62e48820821f039408744f78b7613dc2b58f450c46060c255441584f613e212dc2e9059612b468b854d08ca195c2b28567104a15ac2d7847b07d63e3c34387a5082a0aa412d453786d61f3227cc439052e05d487c81990326130427bc465104a188c1b54491815e02b4574448185d21a5c7bc84810af20a5c248856b0c460bf2248c6970b663d52240c4910ace17da0efc0f109aa077c75244758a7214fc1b543a18a7e21ca1cfc38100150cfe579816f17d10a2e4128690834b44040d2800e83631c246c781b11575093657d8bf911022fba0d8c5ff16cd05be310893082cf0a7c06bc2a7040e1b3203bc07705d503563288eb90e6212e42ee80d48017002c00a8a1d17262f8c06b816717ca05bc5b1824d165e0b240fb8ccb15c22f7c0d886ea82cf035c32c828b165e059c151c2e904673174119428b97c6035c126c16f16c606bc5c981ff04d20b5415d864f129e095c355873b0e7a041c760873105de020c09d416f847a059e0b78b92802b002c50e800b172600545f282b903ee2b840fc8a8b047a2d8c6658bdf02ce06c6134823f165d059e645855b17b10056005816717260b5432b82b902de0ba40d0807b16c62f844a18033126a1aac39d8bdf01fe3b043938843107204ec59780ab002905be0fb8ae082cf002c06bcb9303f22a2a00ac469080a07fc5ee81b11211002e06b8a030016005406b8bbb058e14c466b849a81df0a0407740d780160b5c00a80d7147a14c414587a918f2099c04681f7139608f40ed8f4c81af002c00a80d702ce068c0e98cbb021a05bc3f186f31aba12e46ab824716cd05be15c86e71d8a04cc259808d16ea3b7482740ef846603bc371416783a607e40868aa304ce12cc29b87d11b6229aa06bc00b002a0ae416b81f715f2224c29884b318f2126c3e887db012a156c76086b91aae24a409d40158016035c5018167002a05bc14383a1163a05148668b9e828b1f8c3f486e70df21cb40a2416f847a2d3c16681d305c6245c33c869d177217846658ebd09722ec405587e30fca1fa411f86e70e521be458e8f7f1aae1cdc0ff8405226a038c3998083049a2ea40708031011a012c1d283731002) (ReplayFast.packedGroup 6 0x9f457343338b821a5c02485e906be3254221829f0a761114183864509c21a32181c44f158a185c3c58ec1093a1704142869709a20cbc84442b1889e170414289c304fb185c158878c806b00141238035081505ae67480e901ca02f201ac27d060600d410b816b066608c62e082cb050a080c30081bb046206343244333857207e45278a4914ba20c430b416b8b820b2c3d2853f0a7205aa01ac2d508de0abc3c681b30dce00d20b5c28502d50c0e16a85c1050a1a5c268832f055e085a176c1f914a50abe849810b06a909f615784510939091e48d89be835b11bc199878c81ab01544928130800b001406a846f0f1a1b9c0d682c70266091c09841ad88de1e3476287470dce197c214883f0576418c10e813300aa043e03e82ee81ab26fc4e683ef13420b2421f89bd040609dc25887c4813f0b0c8a7808f00df04c4018810e800b001404f806f15fa2b4457a82d5126a11bc4698abf0f1a07e413386e714b63ac4164815901c23ed2037c1ad00de11bc3c686e701a901be23781f90f1a1dcc373878b0ef23ae410e80ff20c60b54165821704fa296441f810300363ac467488d300de297407080310122099c101812105ce199c68780bd14a640a42ca837107ca176c1b5871d07fe108c288865306060ca213ec217057211bc831821d0f1a07e408481030dce20fc0998eb1006208be1d6807d10c501be037845a842f07e452a41ad959e2b2c237878b0f1a3b0475c86e70ee624dc8ab8ab115a6080c13b812115920f940d6822f042e2b12117c891065906b6558812115920b9c13b82030596292c15782c3229e1194098808d01c2199c68785950b760ffc17f83b5000206b41d78fb10a72144c36e421787b608ba051c3db0805027e4df846f0f1a1b9c7588ce901c20234454891a800b028c0028afd15a20fc404f8ae50c2e1e34373840b05920a040ac87d319d202343f8409f85aa234c831826704da07e40558abf14b6080c861817b0592027a002c21704fa11bc3c686e70f163b040028899159e2b8c57f90631d5e3ac467480950c6e230a002c21704fa1bfc237878d0dce1064002849d01ab3ac41238ce8800b11bc3c686e70f163b0415782d520c63abc0fc80550572234c7588ce914ba293c52980d501a203a404882ed0a2a0012157cac503e2292a13ec2170d3a0b2c232827d0cea19cc29c84ab093a0abc16a846f0f161e5c3a281f908b6297413b87aa893b231c56940c381863ac210bc46f0f1a1b9c10b8acf03f23ac46748a59048f038404688a8842f1e7423787970e8a1e34373821708b605be1408517093a430c3e9816f0b7622ca10bcac70dfe085c3ce8ab105b6424c88580ab158a07c45258ac908de1e343b086e709b2132c12385170bae05bc3f08ea889b32b141f08ac3111a0e3a265c2810a2e394a1dfc0a50199085e3ce8217158e2bac55a82d50525085e16583d508e61e343cb86e70e8a0efc56781f921ce2964133821706590efe1ea84730f2e1d142658ab105b60efa265c7f308b5124e0528ca688b7007c1aa43bf87aa11cc3c58ec1027602bc09c87910f621d743c686e7077e292c28b832c877f21fc02a86e70586453c09880930d4a1afc2298ac309fa0ed48388583077e0d62229c34307be112e0388dca855f07e452c40a387e226fc4e689cf0596112c4e183db08e61e5c3a2801f137a080c3ce82af0d3a07e44d08ce102b2028c88088ba889726fc225827d1235112e3ce89bd087f0b44149442995a21016359840488172b440fc8a5a880b1d1c525435586aa2ac2201c10b06cd0fbe1c989c4878b0b0c26c439d87aa27121aac1f91491083e2c8820e867f0c8c73c430981f2171c1ce42d98f0603e416482810fa90ac6373849c85531c1c429808d0de10a661588770835b116c0d6429384da234a079cb0107362bb206dcf6f01e6036c7f7429187b60a36848801e85170f7c1d3427d88ca150c2e4425b8bbe0e52128cf1f096508be0ac82c9045e1e4c0708595080509362348c350bf215a42aa424b8b4218a484287c2843f07140f441b58c9e08dc3d481b519e1082623087f483c3044c7d241b184fe049a0d3c0af00aa0bba0c3c51b1cb105f615081a7029505be6708159059a3c4c33883550746110c22585bb18da1a4c34884e905f904a632b80131da20304094413d8896114c14587ba818b0a84153827b04b9028e150827702360fc41a68607030e128a00ac1170226026a005c0a3018a005400586e10b7a16cc16680a50a863b9c33c856f0a7a0bf47ae844f1f8a002c3708595059a02942a18ee710563e9c33f87e30dce04f40fb89cb155a06c4577413d9752363c58e40c5814619e400584f50029028e05180c51779028e05180c50016197c78c832d0029028e00a80c5177a002c0528543194e002c1668543014a3b9c56680a3169e0b645cf855f17721b842ca8f7f163a0afc0ff8a03216202e45d884690032072c0ce82a1034e054426582210526187438f843f0d2a3b0438a8725078a15b409e81e10b02333c1258d7a8147002c2a180a5194e002c1668543014a3b9c3708209177200640e581a709960dac051847b04f605f436a40c5818a002c166816f002a113c05285430dc20cb47ae8ee70b2a1a5c5fc8a3f03622cfa0b7c0c5002a002c16680a50a863b9c22e82b900160b3405285431dce087c5b98beb15ee))) (q (q (ReplayFast.packedGroup 6 0x8d209ac46f0f1a1b9c3c58ec101020c7c09a90b7176611d449b8b50826b1e34373913d01ca453c04780930ea61e3c35a87910eba1e2c3bc840305b611041e3828f05b611041f28fdd08ea23545a483d5026a436408483b70b560d0c1ef86c1089511065c884751699100e3c58ec1027204ec3c686e7227a453c04687530f1e1ad43c8875d0ef20ca411483c708ea2d241ea83b70156111a1dbc3b7078f15b45a343b781fe038423a8b45123a13f41ab83fd225a18b2194c78b1d8204e409d805501561e34373913d01ca453c049808d0ea6074c5c8890f017a027c1ea81ad088e2e0a18fc78d0dce44f407087530f163b043ce854d168e0b6c09c80ff224d06b63c686e7229e024c89e80e5011e0dcc18f4081835a100c4d789a7136e02044dc82d7076e44442204081936e0b1c3fc8433048226d44d68eb307aa1e2c3c6829d0e4a1de43738ec50a5a149c09881331ece038407480e507f616742a28641136202041948099084a1b2c35285fd0ab20f1a201c517035a043c28b82c70a0a06b40e98a7f109a29d42ba8403221204cc07480e50a21145628488888a0b145c0d68505021f0b54163864f08de418c849878d00aa1b9c182810f0265141628b82c7035a11bc3c5878d0ef21b9c76281310266198433180e1006212bc282884d14ea1514293823101ca16741fd8a7714d2190421580810a29145e0d68a7d0a2e2aa41cd8a948a2f06b453e82d51e5e14f4553851720c514f623790930f161e3407f8ec10dce10ac0988a6f01c224dc2a28a9c8a2f424c3db80ab01fe099c1368f3d14dd06b60d6853d035a14fa1dac78d0dce3b141da8662877719441824135826a0eec21241ad835a145a18fc78d0dce1e443d8875d09fa0d641da831e8a2f145c237878d0dce453c049913d0f163b040e980e50a9207e42aa869f08de1e2c3bc8bbf1746155c5da822916a615b613b84388aaf0f54237878d0dce1d4c5cb8927227a453c04780930f221ec43ce904716a6154416d83672216015435286bf08a62e2427e83b50b051526237878d0dce44f4072914f01261e2c76081d30a9207e42aacbc3124e14422a4c46f0f1a1b9c89e80e10a8a07e4237878b0ef23b045d18bb507ca24dc5a9842b01fe109484990d9051e0eec7ee4545850a16dc2fc8c350ace15942b585c51a82192229fc1f9140d14f60fc853782d6054a18ec31d01fa435a294cbc30c6e2e8a28fc3931735145e0fc8bac8a2b29cc07f83290849144e2db85f9186a316c2b544d182ea0d321b5c46f0f1a193c1638433060a0daa21cc2030d9e134421c45118c6e355c05e8d4a8a0b29d483e8a7a85332d5414c914689f30b6c84e44f5840632bc007812b120107b60f681e70aca06341838648843f15ac10f41c5831a071226cc8c91731116e23783e51ffd01b6036800e839b19641748c5d059202940e682ad0eb1073616481a3014a027421481cd08ae116c01244d181fe13fa265c55b13590bd605a82f488070b1c20144ab8c6e2d22249d0ad0ab627f20c2c6f30dce44f2036c18500d902760d480bf06f60274045448987be3da222dc0c101ad0e862438489074111466b9878c86bf1a5c1af417982f2140c0cc41c583d6079c27081c4889f2e6c2ad8bae888b141428582fc83d315ac0f4443f983a3f72214c1a305923222128c3db04a1102e1ee8b88880b035409c44038aea04c21ffca45116a28aa1f7ca41148a444c4fa43778abe221a1b5c2c72216424c237876b01a90d567b28ba2866702e45d1430990ea1922181c3db11d10bde0fc89ac81fb1f443ed8ec10d7204e407e86a8855f0b7c849910b08de0154056878d1d8a0bda0b7c005055e05bc0fb800505be0bcc849910b08de0154056878d1d8a2e8c47f82f78e8e0bba0b7c16f056307dc002416f800a0abc158816f00090bb604a80e9025d05be237878d0dce0e441798b8d174a05bc46742b185e607d43f98a72855f001415781f7140e0b1c15882d9848227ea158c16b03ea0a744d3852509250abe00281f7000a0e4450482170fe627ec1ed84730f1a1b9c0b7427d87aa0f74506421783ee07d44d3416b87aa27f2037c78b0f1a1e5c76086e70e8a0dda002c005155626ec01ac2d505720bda010c2b905aa11bc0b590630f6e424c3c680b5015e09b4373806f026500160028021042e00d2123c0a503b508c616d846f2126442c3c681070dce0bbc03e8706845f026c0ed4217850a0b24356846e806b091c0028021006a127488881f914ba1fbc1db4035806a101416a82170f0a44a210bc035080a0b54176822f042e0abc872842a845f10143ce82bb03f2090441f8a49045e3acc528403587de2682010c005006a0084568823101e505ae16a878b0f1a3b04373816a8463001418489cf05aa0014578823115ea424c07f810b118908c60d7879d0bf22afc1188ae507b60d9c07f84371e360c3a118c89f070208bc7598aec845f0b543c5878d1d821b9c757813b1d6233a402a810101d208ba081c8630759008616c82850666113c2e082b1060608c413e81030366038475886e50dce3ae43c6802121d1040e1cd846f0ca20ae416a878b0f1a20c476086e7060a2adc55c8eaf02763ac467481030aad08c61428333089e1704118827d0ca20ae416a839b06aa1e2c3c688311d821b9c1828ab702d73abc09d816b1d610d5630b8ade84fb) (ReplayFast.packedGroup 6 0xe6c4d289b9068226d477189b7047308e41cf43419d8a1b9c230858b0bf626dc0f08613062e0aa2194c2df01720f447db42bd86aa2b4211bc6df159508d64d381f5137d03960728237009208d415e8ac905970bcc5cd42bd88de1e3437380491b1e081600282f3162d039611b80e5040a29d40f88b8e840b012416586e70f1a08120dbc2bd04d606dc11042dd84f61482165c2cb05b906b631b8b2281d3213c4388b7e81cb08dc024846f0f1a1b9c0728b190e660234223823701ca012411a846f0f1a1b9c58c873303a644d407189070f163b0453a80930a2221445cd83d51d8a1d1c5d684811756023c42784fd01d22d2c0ba912b04f622840f540e9920e11bc3c786b50f221d743c58ec104d624dc1b3862b174e03fc1b985db082e10da072c237009208d4237878d1d8a1b9c3c58ec103a6363c52f88ad0e8e44f48a78b2101ca03a4047851110a2120458b83d5035a0d0c1ef8dfd1b9602d403a41ad88de1e343738d8f162e2c7c4568b1306522c6c0d68b03023609620d6c3d5035a11ba194cb13162e10641f283b3064601945818e87047309ec042413f857207fc09f4237806a08dc11c8d8f0dce1e340fc8eb313590c7e10b891a85db0b2c53a82dd9b1e297a165c753227a2e3c0758b148307060c4d341ad86ce0b6c0d6910a846b275411a86e70f1a0a460b5846a84bb1e343738d8f047307e44d74237809208a211acd8f13fd044602a8110845307e44d141e184fe416c17281e1004907ee4678b8c836b118422f837b0411058613585e50ac104fe13481b48243363c37387c4820b09ec87c410199a61f4207cc3d50ab619ea06dc3d51521035e16e87190cfe156c5ce4049842205bc02480d71956058407c85c7227e0a144888105020244a40af81fb023a036c344850d187a3d1c34d854b060e17c42b58522820b0a1407c81210dfe112489481fb2209035e09f810501ae057c83386b1134904fe0fc810581ae01244d382c3027e281c1da846e81af012408282850b8e44a40af80ff02f207ec06b8eaf1d821e2c080811d01b61a24238850d07920d02080c5c701f21bfc1b085450d121a6c61e40d7809204140fd912902be32ac0b0828501f2171c114810101ae047406d81b3040b232c23841fb850a03e42e38911018205dc85581e7053e123a06bcd5108920a7c10290c501ad040689480ff0dfe07ec08084708453012489480ff02be29a416d909283f70d8446541358fa21f6c76086b90269035637380d483872ed427c8b5283533b0411b413582720356760864f0276051c06a4105809203e41408105027e057c0fd81f9026a070a0afc281040605d44ab8caf02be009405f81a9070907ee0cd846f03671e340808ec50e8e2ed40858b52833729a427c8a76827f0a0407c85cd0f06354425682391952244434e829f040e08140b0856b0d9a066c47b41058502012407c8235024e03fc08241359d821cec3858aa7003e29ba082c0490dfe11bc080c78b0f1a3b047628eaf02720b6c5a9874714d1028e27c8b54810329a453880a314ed01764048bbe8093040402e8105137226bc0408049136a269c09a89b108de1e2c3cb87790e8a007c2b689a4826b1e742a689a5052226aa082c05d020202040828135134a0b7426590ac820b017408089af136a11bc889878b134a1de413b8235087226c2080c46f0f161e3476086e702020a14082813f1d5d041604081010092017453f863714e50406237847908de1e2c3bc805d020204140d9820304ee0b946408a9908722a7a0d9d14114fd041602e810114f608d48a6410188de1e2c3bc805d14ea29ec0808a77045215b453441018102153402e8a710f3a29a416d909308de1e2c760813b0f1a1b9c53a81d302020154176884d14e602bc04fc5ab0e2e07ea02ec1f900ba027c040813513ce0124082418383e227ea082ca0905ba124a02ec1f9013e020402e8105141211bc3c5878d0ef21b9c3a989ff140a0b9413b820305961a744fd867508ca14e4466818304ba0d3407f90ef14010416040809f00ba28245028071a226279a02ec9ff140a07c44fd854d140211bc3c5878d0dce453c0b589fd0126023c02e847513cd01763bc83e510221794211842700ba0c8c08289f90b560f7c36080711b9e30646e8868321f60ee46e64135850a0b2c32b84f50365027e0fc8135013e2ebc184c63717350a6606885108433141c324409f810204d404f8285058611bc3c686e7229e44f404980e101ca11240d9820708de1e2c760878d03a6086432882e3060a144210cc46f0f1a1b9c3c58ec10b820a1416584d916aa0e843d282db126e14e48498bb705fa086407f8308813f11bc3c686e7227a03948a780930f163b0409a81d3013e2f0448f8510813f11bc3c58779026a027c18f8299040609dc1728c8108722eda18fc46f0f163b0416d89370651027e0e98419063e027c16782e309a22d5204fc46f0f1a1b9c161910b2126015404f83bb125d0c7e237878d0dce44f4072914f011e024c3c58eb905b641e48859093125e136402a86a5017a1afc1ea81ad08a62e2a11ac2e509a104d60fc8081026a08d2024c2e90d2e0a142e0804909020d7c22186931fce193211ac46f0f1a1b9c3a98b8f0a9a11d45d384f9169504d61748081026a1a5c14285c1009212041af8c370886232c34984710ad61e3426386e7078a)) (q (ReplayFast.packedGroup 6 0x82c3b38d8f04ae455406d84611ec20c5c01283ed0226104453785bf14d9082e1ea8a6280970974019804904520c7c05581d305ee3acc3c5878d0f2e1c943738ec50e8a3ac4674825701ce038c0fc89ab0ff22694259886f112e02441cd89b70aa226e410588ab136a26c4137832b009600e413d81751b5d044e08980de84bb00cc12e831e867f27943cf800484bb02ac02480bf018207e44d189ad07363acc4dc878b0f1a1e3c3cb825d0e4a1b9c35a874509aa33a412b808d134a20a40b1863b135226d44d8826f09ee135c2b04337905e11f2193c3a7174504fe168813e85bb2e5c1788ad084932e8c56883291711077626c8b9911ce2e920dbcad317160ca45d240f9a106077489b40e593b211f44ed408187a20cfa019c0e5010203e401981b714e2292c2648a728473238427e838b06ae108419384850c4906de0f881f51589060e0fa8ad081cb0e0404080f900660394237878d0dce01244268a5f14961ccc89a82df0062442c84980ad0491039607c846f0f1a1b9c07280810066012489e914f01c20234414818308de1e347628747040a01542c58ad105e62e8a02ac46f0f1a1b9c89e80e10f1e1ad43c58ec108c206dc11c823707d218ec208859500aa0b7c179909316fe2d2427e887a80ab0b0c43f8ac315622b1c27e8054847307d40db846f0f1a1b9c89e80e30586453c04780310f221d7443f8ac3158e13f412f82dc836f2b3c0dac2f31741060e07c8183010200cc0cdcad305e62e920c1c46f072208e2040c19b036a03e4237878d0dce00cc0728049030629c452f83db058244d453e80e108c606dc85b80810c7629dc0fd846f0f1a1b9c0248a5f0e66024489a80e301ce21340e9809f84be027a040c04914be29c4237878f0d6a1e34373808122960fa4234826b06ce104407f8336836f1dfc1058080830711bc3c786b50f1a3b14373878b1d8207c489e8747162a03845cb8463036e2e541a08b470c762e440f8846f0f163b043c68ec50e8e2e5c0db88cb171a060c12f81f1172a11bc3c686e7227a038c47c914f011e024c3c8875d16fa13f416ec32305b90d0616d893704d604e45c880ff07d211a449c4337881210d20dbc77f04162e4449b8b46833706d407c846f0f1a3b143c58ec10066039402481b7109a297c0888a7d1dc608c453d816314d104460a68111033506de0da80f908de1e3476287210dce00cc0728049227a453c3a380e105222c840d98bb507d218ec0f58fef16a62efc2ca81b6836711bc3c686e7227a3b143a3804905222c840718927174603848a7808d10522e24161808f01261e443ae84190646097c0d98163177e13f416ec03906b10a46237878d0dce44f4070914f011a20a4161878b1d82162c0a6825905222e0c5ce890f176613f402a811116990156237878d0dce44f4071914f011e024c3c786b50f221ec416d836704d63edc02a887b0c561a842f585a30b36178c22686330a56160a161c3dd07aa2dfa148c46f0f1a1b9c89e80e30b1603848a7808d1052023c049878b1d820444237878b1d8224dc3c8875d16a22d245a2891d11aa13f41ac803904bf02d408490d884b3053458d893702222c0a0dac0f908de1e34373878b1d82074c0198049036a136431b8d571a9608e4426890514bd08e63c58ec11aae1e3437382c3227a453c0498258836b039401980f903a611bc02481b511721e3437388b7026200c4762878b035614a40718747047109660688234836b11bc3c686e70f16074c02481ab036a0afc399913501ce038c11cc23514fd06d602481ab013a11bc3c8875d0f1a1b9c3c581d3058644f48a780e10062023404780e301ee1a7411a8ba5125e2f041ea8829171606d427e8bb7074a380c17f80b500720d6a0dacba507aa2f0423787910eba1e2c39386c3036a06b211acec10ca20b8c0a38510836b2e2c5d2892f178213f41918359007205d40288e4081ef3ae476085bf0b0e03dc7f783ed004a045c0d680d7126e2eda08bc27f022e049a0d6c4ab16a906ae0d68b1683070e140ba827b225606ac302844482230e7c17482dc81f300cc0728183046a269c02489d50a6e281c07c82910f1a1e3c37386b5227a453c070808d022220a44fc4111829a28042408a0502c208e44f340f9934e14dc503809d08de1e2c3c68eb90dce453c04789fd1412074c6ba80f913ce176c0da8a050d3a177c500811b1c06044470e41b583c216fc07b40f187be0c341b2865907d211a469d8103066e03c4095c12b036909360fb8a5d0c6e294210ec6171d662a1a0f5c3e90499040e18683df1a760d9419b84d4810b07dc4e64033806600d418f403382060394019846f0f1a1b9c16a909301fe418c1fa81f906be0ad406187b68067012411481f913560f6c239878d0f2e1b9c76287450966095c4db89a508c60b9410e88df04b209ec0ba8385010a06f40f5803304bd087612b89a505ae42b41ca84f30aa2176c13387cc820703941a0836107020fd4831821d08de01543c686e703f20d7c7588ce903ee039c071807d107e040a1b0c31f068303941a0838107ea11bc3cb87450f1a1b9c16a909301fe418c0fc835f04ae3ac467480e700fa0eb436586a504b221221afc055009221147588ce900620344076807d0db50d06072834107aa0bda1aac08d10510d06239809d03f21e5c3a2878d1d8a01244d189ad04ae) (ReplayFast.packedGroup 6 0x8d414c801f06ce24dc43d892f176e165411f8231178508fe166867308c608fc428429996aa0b546748eb122aa023407088a9162108d605e81fb847a00ca07cc033141211cc3cb8745003e08f44fb401b806602f40e9801b07ba11c43c5878d0f2e3b0475c86e70e8a01748668c7b01f2353c8738eb9006631ec40a40f99aae2d444768ce91d6200c414c405d940a0e6c514401b806602f41ee84df08d61e2c3c687971d723b143a280f900ba006c1718c7b219a0dac5b5401b803600ca07cc69d0066068c00c83e11d2d01162318411008a103205ec0f903f603e405e823515a62f0c49782af141108d615888d702df09bc46940f9817a05bc07c84f1159d03e617682b107ba03e20b7c46f0f1605bc002842d067d05be23787970e8a1e347628fbf1dc613c456840bd817a05bc0fdcbc103ee2bfa0b7c0330d3a0cb405e8235059a11cc3c687910f2e1b9c3d8874503f62b4c50480371f6e23842928f1308c62144027816e83f70a8c15840bd80661a7419680bd068207ec0aa800483f711c43c686e70f160afc1768733226a00c407181fa86830f5c46d42ed810a281205ec46f0f161e34373833f006e424c88580bd0722001205eceb9097243a47608651057e04843999135028e01f401880e30a6a0bb405e433f88de1e5c3a2878b1d720d04151816f067d0d061c889be86772d7c0b88b44865727e40b88a1481f303e4238882f15f90c9e5208c7713c10bde5228c7713c9006e00d8a0718ee275200dc01b22de05c451c85db13c60e5c1f742ed877a02d405787350d16107c2c483e680bb3b8c02e8bc31082291202ec0331f7e017463d8a06859f2e641c78bae8547235c8aa405d9f7e017214dc9211731003e140800f0dc50a4613b803c85130f5c2358301094d097632c82a284b3029476e400785021f4a000c65905d2028462e800711f614942a0816700023b3a104c3dd0f5d046632c846907d21c4408a8119025704ac104424d8a020da20e2c4c1038908d61ed88dc806f0b5401b40a1814210a209ec29b027908a60028aac843b06bc019420f842205ba06ec0dd041d085e274883a8417196c3e540099aee00220fdc1550469040e186810306ca1bb41b64131945621c4098416187ba1f240b041f19dda1e7a0f4c3770f8107767358e0b07fa3a7a0d9cf29225d06165058a1710fa27020c1cb25000a21f4596415388a211ba0a6c4c30ba1028e0518bb682230b4c4e7410594420f3451540f78f221d743c587790846318c1ab40df87ba11ca049cb1b09f22c0a047c121175901565e18baf1f562c8a027c121175d012e4ea89ff1f56281a024cfb708e20b7c3c686e701b500de17182df15a500ce025803301560124027803711963edc23886bd051e0b8c16d878b0f1a077439286e703f60bb402a8a7114d20dc4437863b0e3a107453b4055809600dc02780330156232c7db828908e21e34373813101c21af407f82db0ea611b45a34037806e024c027804b006602ac024808f018a015407a8fb708e2037c16d82df0f1a29f45348a4b1d8a3b8c0b18a7a81eb0f2416183d5064d037e02580370092023c06280550126013c01980ab1f6e054c16d818316a618ec0d98bb4818b363c7d586e700e62e8a047ca5f162e0e4c5904055975a147c53a40378126012c0198049006e0f2416183d500aa2e6c186836506da03c4376405582422c5a01bc4650126013c0258033015601247db84710d7a0b3c14482db05be1e3407f86e7026604c404680e100aa0f7c41480db011e00dc52f408f9b1e2d2c0ba827b22561814062850b03d100de01980ab1f6e0a2402584710f1a1b9c099808f026200c435e80d1011a1e2c39280ff05b60a3c02488ad162e2c6458180370c1a2c6a01bc04904be43ec2f5836f0e0a0ea417f86c708b600dc71740db800a363c5644055809e00cc0558fb7009611c43c686e70f163b0416f80930092015452f8a4b1b1e044453a4055809e012c238878b1d82024c02480db0b16037c148805481bf096410240db809e00cc0558fb7009611c43c686e70d7a03fc16f82db0126012442780db1b1e2b245a5848102ea09ec07a810481b711c43c5872501561af407f8fb705b6081458b8b03018203243068b1716360cec0404093809e024c0258033015601240d585291f56036c1e482c307aa0e9c5cd40db82a63edc1718a7e8127013c0258033015601240d5809305860f545398ba51a961bcc0c286e701c203ac8a783551735024e027804b006602ac0248fb708e21af417182db05be1e2c3c680ff14fe2d5456986e7017e03048a7885109aa023406f80f71052009434e8317074a02ac7db82e317160b7c56980c106760324269404f809600cc055804913aa20444d3816b13fa14dc0f88471140e27ec3c5878d0f223ae439287790dce1d7442e914f227a0234049808f01c2038c10b8829137e27e405f80c101b628242c5814d140a280427e83230ed20d6421e804f0849036e2ad8d7509ee279c500811307d20822025c0330156012c06d82d502763b043c581f90439036e0fc820b05aa02ac09d8ec10e761bcc158876722aa08a406d81f714b108a60fb8a5a81b7082c05582d502761bcc37390830562363c06d858b0499082e05582d502761bcc3738eb101c23b0439d90e704ce421c84180bf03f21b9c674808d1d6203841e482d50092)))) (q (q (q (ReplayFast.packedGroup 6 0x48c10b8db8817b048415f8009003611bc3c5878d0e4a1b9c3999135011a038408880bd13fa05ac40889ff0abe20a44fd88e506e202dc1e081831bba375c21f86830836376a088c46f0f1a1b9c89a80e10e6602343cb874502420afc00d89bf073a1ffc4e3826f0ebe061441488d904f639346db80c9030601346fa40f3824226fc4e280370c7e0612074c46b0d76088a05ec2d30ebd01f603e8a0713fa27ec45e8ee280fb0b4c05e8923145611f45104037939218ec4e3400981e60024002820f03ee06aa004c0f3006e03a40cd80f3006e01f4074869d006600dc004832d021f232c3de855d093901f6079803702de01f2079c0f300df00140fb806e81e703cc08788d7022103ce08780f3022326fc5048a0703e23b8a079c10f12460ffc079410f821e235c50482e1137d043e34e8033065a043c46584710f163ae4504867f0aba26fa087d1550e761d0c75c8765021e3acc516410f83d219fa042cad317320bc45d24009810a0fdc47f80091745021643f800915a101f601b825b22162b4c05c8ba480f3278c0b889e480df083c4ea401b8066006c037807d00f2284c5e6808517aa0b1c7598241178e0734594882f170d0216019807d00de01e4509801b05d2068c16681a1000200645ae802905b60d9c7db80ff02222f3a03cc06f00fa006c03c808481f335e4039408581f200cc1748085021e2e245bf8b131d660b242b9410f843a043c02d803304662caa042c0f9010a058616a80e984de184203cc01b00de01f407c803303460b340d08001003214bc01484710f1a1e5c373874500f2439c0748b13168a44d427c80e1074a2e0a07cc033141a3acc3c687971d8a1d1407c8a151dc635e416489d681f306844f4801f13f101f6037807d01f22b641798bcc81f301f403780f9000a0ac40cf40f980fa01bc07c8161033f0bcc5bf416180fa0b7c0b740f9857e221456182d5108209bc39e87430d5633c483686e70eca44d4759890281ab035439e4085900a2e2203ec06f13f207dc4e0406f81f2021410e816102a601f40cf82b907ba01bc238419f82a62e8448f8bbf16a20f74759836705ea3eda03ec08501f205840a9803300fa006c0d1800100320d041f0846f1f6e1e3405586e7019a02346748733163d054e16d82d516a103e600d803300fa021451483d108e21e3407c89e100020c9a07cc07d010a00cc51483d108e21e5c3a28a0504ae08f44f9408581f2006c03e82e90066016c10e808502a605840cf823304632c8445682311605067e23787970e8a00cc10e810f003e08cc587416183f601f20a9c01b00fa03e4042869f08de1e5c3a2878f0d6a1e3476282e900663b8c42084fd047a2d4c0e1826b08d243d431541118156210c15990cf03ce3ca421d40f9806601f407c8085047a0f7408684730f1a1e5c6bc87450592275400f89d2821b281c14689f481f301f404281fb01be11dc2d089fd08ce27b206fc2bf140e27d4137880a810b006c019807d034600641ee83e109fa18bc275850f1d1d01f604280df00fa03e4567407d8562021416a82b901be0874237906302a6424c3c680e70dce1ccc0fb807d011a02ac44c86a50d96033480e8098810b037c50280df010903e61948ba081bf083c08680df022203e400288ad055e2c8206fc0df0f1a3b140b089d51dc6281a0b0c0bd056104360b08111040a04340b0811100360f7427e812108de1e3c35a823506520b7c5a48b9b212613e413580ff173a067c315423588de1e3c35a878d0dce1e2c7608ab1106e036c27c83670c5608dc07f819f8bb611a47d74161821a00cc16680df0f1a1e3c3cb86e70d6a1d140c289d510ba279c27e826b02c218b4500859507d21b840224185803e07dc4de410d80360434088820507ba11bc3c686e7226a1ccc01881210f1e1ad43c887b10eba1e2c760821d030a0ca416f88ff1736442c849863b00fa02cc35282370d421b2c04c819f04710616237878d0dce44d40718733006202343c8875d0f161c94760803310fe2b1c06d84fd0c7608dc191825f06ae0d6417f8183158a150c783836f078601f401c418381c600c40488038822311bc3cb87450572215c13782b0821b006c08689bf1022275409083dd09fa27fc239863b0f161e343c889fd14021c94373875d0abe0c8c399913509ee0d6401880e3016202dc01c410d856209bc019810d0dc21654237878f0d6a3262086c26f0242006c1ee83e108e61e2c3c787970d6a1d148aa828f05a623644e289c709fa0dc431d862b04f61cd42d488a30836391a07cc46f0f1a3b147718248817b1e5c3a2878d1d8a3b8c0889154803700cc05e801b01f22e2c5eb8a1705aa08f4308826d16c103e600d80f9170e0e6c5e640f9803600cc05e81a301f218dc0fd810d00320cec2d68b7e821b04342d685e111a23d42086c63716ae0f6c17183870bc22d6207cc9f90736283205ec01b017a2e2c0fb8adc817b006c05e8ad903ee2e1a05ec01b1e021a7401980bd04b6083c07c832d021a23d45898009171104360b881f715b503e6107818301f205540fb88d081f32b0c56a826f021902f634e801b00660614196832a8037006c01980bd01f22f0452183dd08e21e343cb86e70e8a08f46748eb121ce2dec04680e104d222a45a140f98d3a006c01980bd043a0f7427e80f908e61e2c3c6878f0f2e3b0437386b50e8a) (ReplayFast.packedGroup 6 0x4e42b2856701fe01c4039802b163d01ce6c78b6f04ae2eaa038c2cd0346118c2d7847b0cee14942a0892d0d9a0bfc1f580c7166a42e4598405d804200cc00481a30032003600e801f02a62f6c238878b1d7200345e090a717410036006801e8057030c3084021806600240d18019003a007c0d082e500262f6c055848d21062f0200ec033001203bc00e869f00ba0084015801b00de0b1c219807107be0e9c2a7883517360f5474e4071919611c43c68ec51dc6214c2988b1480df1a7c00482e9003e006c5a98b211746070c0478eb307aa11a482580f10f160d9c2a88b970e4a03fc1b887a7213501760108009006600ac00e801f03a6006c008869f1e7601741ef814b0a9e20d4753405d9196017459088eb1629017646584710f1a3b1410e8ee3172e249c5d1809f1769008600e8033001200f4077801b003e002416a861104da058415c81d300de229c587802104822c2c1458b06809f2f0c1528b98805700cc02e82c9003a00f40158009009e2f0c07c8ba480bb007401e802b003e006c0d684f9009e2c8c5e18055176e0afc120886b1731013e00f803d003a00ac0d682db0066178475e838701560f241df88ca8057007c019800905aa0584308826d01de2c3c0b88b1080470b940d18113017e030200ec01f006600240d182cd0032007417480010342008c465802b1606024c16d836708d2210c15981251f6d00ae00f8009006600740d180190046232c23887910f621e343b087210dce1e2c39381a100020ba416682bf02421ccc89a808d01c20ab40e38ee70eb2054429281fd01ba00ac16d826b21be3edc05590cf03ce15440b68d1f0b0500ae5a48b47169642e423182ff081d008e0198009003a068400d800105d219e40d18019059a007c1a182d502c218441368b09114e2c1c75983d506e213ac3c5878d0f22420c76087250dce1d843d880ab016a02bc7578ce91d62433c046809501a215442b582ad1dce1a9403a83c10b0a3f343ac85250e9217bc82190572172160c0158de2803b00cc0048023007a03bc027400f803a003a027c01f03560b54308826d162218dc584403d806608f40044023803e04840b080230612013a011c0330012007c0b081a300320b34231869d0ce6165411e82bf119611c43c686e70e4204cc04681c702a2437c0d6401f8066002400f8a29004600f4108832700e500f600f80231482281415c801b13c23eac518828b0482287a011c01f006600240118a29140a00040d089e11d661ddc4f94023803e290c02e801f80660024058801f13aa008c50382c7007a073416c403d8066002400f8023140e02c44ea82c9141208f44f390791af21f8a011c033001202c400f89d5000204a40388a08803f02c40198009057201e401180e300fa0b240e68011007a007c39e8d79020a043201ec9ef13ea27b419e89ea80230b240d18277007a00443d08494804702c401980090346006407181a10002039401189d281c700cc004823d0da20a4c06fc9f7073627b203cc0b10066002400d80df00f2196417481fb0466278c4e9828b003e3d7c0724079806601e416480e301d2007c4fb817113e903a639d873d1d7235e417b907913e9038e050811304ee23ec24a803c81bf0fd405880330012068c00c80df0002039407189d881bf1a743c1880713c902c610880b101be012c05889fd01be281c77187db0eca006c145847d13f5037e0588211006600240d182cd003227ec06f81a11196279c13581ff01d227fc23181110c2e1e3437380c708b23c543ac411183420ba416681a3027a3c4c3398759041615040a784a103b1037e0198009016228240d1801913f6185c3c58eb920f208f44f340b1801209bc09080b103f6037c51982b713dd037e00480b103f600cc00d812301be04440a5c0a5013a040c2234123801202c40fd801b07be037c088c90d1246288206fc009016207ec15f824101bd03ce82385650295030606681e70302026a05fc0c1017e135408988fb0626443c209836d023644640e7882c816300cc00481a3003202c40d0830301e6243440740f3824211bc071c0090066068c00c830303420b343c687970dce1d843a28ce91d62007c04680e113da27bc77383710c5e149429d838d08f61312058c0330012068c00c80b1143202f61cd8a228163185c3c587970e4a1d147df9155145a11fc36840098162002405e81f7036902f6058800915d62b3c16a8eb3001b1e2c3c68ec10dce003430840b180120bb2037c4f906d62c3a004c06f0012083c1028009056101f64f1843313b901be037800980fa02f400d80090242058416580b10066038c05281d481c7058416f88cb08e23edc3c5878d015602e476086e702721ccc89a80ff011a0384066812704f62d2427c8b9d08d2426c1ae83a4817b006c03e812102c202f45688ac905820a2c56240bd80660b3400d800900fa048415f8211043a0584563887f15923acc231878d0dce1c843999135011a03841568829158a027c56583e90c760e242088ab1106e0dfc2ca908b0441027e759878d0dce1ccc048913501c6039c04f40b785ba2e8a058c2df100a0ccc885407d8012006c1a18033024202f407981f7140227f40b5881113fe11a4078863b0abe3acc4fd807d13ce1e2c3c688e506e20b3413587250dce02dc05883c10e6644d4190808d012a038c84d81d100ea)) (q (ReplayFast.packedGroup 6 0x14a43c581191d8208f485940098066006c46884710f1a1b9c7628009000a006c46884710f1a1b9c0008033003a0f840068ba30c6e00ac419801e80572e245d1806501022ed2006c689034601ec00680e1226a06aa00ec02b003a006c0028001006e11bc3c5803d1d820af201bc0330952066c01b846e807b0b1c327878b0f1a1b9c06d82df028e0aba01bc78b0f1a3ae437390e90aba036a015c033003a0294000801100660004002801d1f76118400d824900821e2c01580371d8224dc01e4041806600047dd801b006900de23080a50f161e3476086e71d8a184c35484550552038418b8036806b03d4238402b8f161e347608615046d007600d8005000200740158085006a02dc46582c70c9e006c002821d08e201243c5878d1d821b9c06d82df015a02cc09c814705dd00d601981bf119611c43c5878d1d821b9c06d8f6510b20b2a00ec01d003600140008033005600d405b88cb0002006c002803308e21e2c3c68ec10dce3b1435487071ece03840468595227e104c189819b006e00f41b3893701fe1c4411b403d96920bcc5584037822606c408b80ff004a128c09b80ab011500d61668149033500ae00d800505c619e40874029975a09c4590401f97862d4c25a871080133fcc00486a8803b006c00288d108e21e2c3c68ec10dce007406d8f65173609c41078b16803b001400d88d108e21e3476286e7000200cc00e8249058e3d9c33186a90e0e165429280e1011a218200ec8d108e21e2c75c878d059a16fc0a48045036e0a6c1f190e9223615741b88ac6803700d4002401398de1bca008c3df061a208c24483ab09ca16d40544005806600140d1801102d6004c0528019140e11c414e878d0a4a1b9c808802110b9004e00889fb00360044019800513f627f40b5800100f628242ad8471099e1e2c4f3872511e2004a008c033000a068c0088019003a00a40158a251f56007a015c0290066068c00c801d070200ac75983df0066029406680010f1a3b14429823d050e3d6c286906910ed00ae3278033043a09f4238878d0f221b9c7628d790eba33a47588f6710a60b2401884af00c600ac4ee88030b3a0fec1fe85271fba0dd404c86cb0bfa13ec192835680571e5c3a280331f56095c11e89ee805300cc0d18019003a0a2c13e91450043118404e86e71d8a35e47f9861307da0aa48558f3e803b00cc515839b1d6629143cb81cd0e8a00844f14011857200cc00280010022007401582b91d661e346bc82c900523eac12889d88053090450d401d85720074014878d1d6600ae1208a188053197c01981a30dce3b146bc8ff31d623d9c0e080e10b2a104c89f8311050e143461e86490d360c1c3418522803b00a48a280330dce3b147f980091d61004615c803300220074519813101d603bc4f1401d8066007450c8a250c2e1e343738d8f003f03bc4ed401d800200cc03d8eb3003a1e343738d8f01de21a2008c011057200cc000801f14563acc1cd81310f1a1e5c52280e10dce1d1432c82e919d2023401089e305920284247849f2022317447d8166804300cc12b823d13e9007e000803300f616fc00f8a19145a0f6c8b785db050e1ce200fc00100660b347ae852508c6206c2df807b03463acc3c687970dce1d843a28ce91d62023407081c70826104402382ff07da0fac47d86cd0026033414f80df0792123c12b90b913b1004601980010052004400f8a2b144228545198eb3051209c43c6852513c61b9c8019010803f00a41f0803303460004166807b0a5e11c43c687970dce1d14674808d003e28645168a0d144a0c0412182711cce099c3e389da803f00cc1668029000201ec238878d0dce33a40468ee70a4a1e2c75c801d047a0e6414480bc803b0e6c51a401180520f8401981a300220034070916c802328ac1cd8a45002217e42348c3507d22152008ca15145601940408a38801b0b342df852f082500267b38ee5150500160008033001200140b589bf13fa003405284a9140e00444fc847105161e3400e804a802300cc2548a07002227fc104846b13aa1e3400ec28518dd004601984a9140e157c08c846114020c8c23591630f161e342ca87251d8a0f04429836f087a14941d7828700210036004800513f6003400dc2a5140d0036004800513fa27ec1b8816b000200cc1668697029232544ff800d003628042fc88bf02fa321c7f080410316093408a88e280370f942358d6f1fb100364ff89fb07c227e418c903a800b07dc019800d014a0004002839d138a11c43c687970dce3b143a28eb11b1e095c07089c7137a1184414858b04fe00dc4e089cf0646184c7b383e305521654008c2ff01ed0036000803303ee00141ce89c308e20b043c689cf0dce0b346c78149138d0026004816b137e0554504400983ee27141cd89d08003000400e801f0066002400d800d002202941ef81cd02960334055802a802300cc00480ef003a007c006803d02a600040088b95163e0b04037401197b611c43c68ec500422cc42598b40801b000400e801f0066002400d800d014a0f7c0a580cd015600ac0088153221500ae0158b1f018a2eaa015c2d5210604ec1ea870b17e100360198009047a0032010c61104d22da45b2833716f1000601980090346006400e801f0042054c02e82e900022f6c2388fb70f161e343cb80ab1d821b9c3b08745219e) (ReplayFast.packedGroup 6 0x2b345d88a03163a2e7c000855f017213247b28b930de61bdc37386b71b1e13dc5d4801f1709012e0088032804700045de8bbb1b4a2ee2008c0010046002c025804f167a2ff451e801112662dd2008c00100160174008816315f10046000800b167a2fb4000800b0abe02e42648f6517c61bcc37b80a50dce1adc6c784f717ee00445e9405d8002002c0fc8aa2809f00040258023009e017459c89df161a07e411381f7126e299413382290de618bc0438ec51af23fcc3e78f67038242ac0ad8b2f0b2a0fcc04e82fd060e0834012405d8002012c02e82e9009e216c03781a300e2099c13489f11f5635a45b686f3027604e407e80ab01fe1f3c0f3812716c605dc0ef4071800201bc0d7885b0576009c4f881ff1b1628bc17587a90e7a14c40108a1c80df000442d806f04d207e4535406f800207e44d980278576193c8738cf1004e1ea439d873d0a4e14c437386a901ce084c398807f01321b2c0fb86a280bb000402a81af009e216c032805d03ee40ba02ec0010576193c873873b028e07dc02e8af280cb000422e404f80020194027406d834e04e2032c04b0046058c025802300aa06bc17385fb03ee0004623827f13962bcc4498fab15de01746b486f3027604e407e80ab01fe1f3c1308263024e2b84153817b03bd017600082bb0d56439c084873b0e7a0bbc76084910275015600084ec80970004005804b17fa301451e81f700ba2be40fc823d1545012e000804b00ca015459f406580024184559806300ca429c2d2406580022ffc4998b7680970004025804f83f207dc0278a648097012c0009061156607e411e800119fa2a92031c001196228fa025c00120c233140fb8afb0096272a02ec001167a00d43078b7480ab000459c89df19962c32025cab321d1008e0fc8022808b00046238922804700040118bfb0002008c02580548047000402a804104de008c02e8bfc804700040208023154628f449a8b7503ee08f457c402380aa011402080010b4209bc77187d10fae1f7439287750d6a1d1418d8c9903ee439c50889b3147e272c513802307920f7c50e853106e243dc03183c3078202ac3f640638836092a011c00104de3b8c3ee874521ce289c0fb89cb1366284451787d70e46168415a8023029627c450e90df0a620dc41e783b104a5017677187dd0e8a439c51b405580022cec0008b390002277c0008a65126a07dc586804f847a08a2024c2d50572439c35580d50e7501160008041008a01245fd8041008a0124000804b94762a8449981f716e608f457b40498002101c5fe82d712450116022804780022cea022c00100820b5c59c88c1167a177c85281e30fc61fa437386f913be0b1c16b84051d790106000800a807b00042a78186806f00045c28b2704de2f4201ac0011f7100ce0008acd028a280a015cfad101900a632783ca803b00045a78bb9049e280a00dc00117dd00662738262801b17e4325400985d209146558c3706c613342a9400584c61e241308255052e0a9c79981c880030024019801d0346006c002800d014a006401483df019a02ac01581cd006a00041ea8b9b1f562c5a000c005003600240198001003a00340d18019014a00a41ef80cd015600ac0e6803508e21af43c680ff0dce1aa40708287024d00d65d680c5164100ae015803507aa2e9201ad1091a9500a6019801d0346003400c8001013a002400d8005043a0b0c238878d0dce3b1401581cd00523fcc6bc8f67209a0a5c0e0859505520fcc01a803704e208c201bc4710f1a3b147b386e70d520b1c327878b120e2c645a5821305b60d9c08387311f6e020c177403584fe17ec0f0859302d213ba015c4710f1a14a40158c7700a900ae0d18471091a21e43c6400d801200cc00e801b000a000446584710f161e347608ec5001a00dc015803500662eb40628b2104f20a1428990b2805700dc00d802b009d00de000800d000a006c46584710f1a1b9c0048033003a068c166807b005621440508279050a06b405183670b6e0fc407f88fb024e0384097808d08ae3b9c1be8799066a01b2015c0050036232c238878d0dce0024019801d05c61ef42278d8f01de06aa006c01b119611c43c68ec5001200cc00e8001001a01ec01580359af20b243e7880c805711c43c68761175a2e5c5d18b8904e20c043c0828918e22c82006c01b119611c43c687610dce0024019801d001a2e945c58baf059e2e644288c7105110036002801b119611c43c58eb91d8200cc00e82e3070e17546ab8c7b0bb63ca407f81ad086e035a004c00100660024006801f814a0042006c009000200cc00e81a300360014006865f119611c43c686e71d8a35e47f986a91ece0a540e080e10b2a123489f8413009e0c44143850d1eb607b432481e50a460c1a006c009003a006c00280010066232c238878b0f1a3b04373800d174614a431b802b003e42ca015c27f04f217ec5908023226a038409380c9219e06f42b285691bce0862006c01b119611c43c687610dce00740008033059a01ec7ae85bf0a4a00345cc8ba521720bfc122841308022c8a006c00100660b347ae801d00f60014238878b1d723b0400481a300360b8c1c3848d18f6355c2ed829f035a03fc6f380d7086e0cd43cc4009806600740d1801b0012006400680210f1a00d2006c033003a068c00480190002006c002840b08e2))) (q (q (ReplayFast.packedGroup 6 0x3e605e805b01d503de16a80f681d7010409940df816e031408382270181036e0fc80b481970d0c198403787a600da053c351006d026e1a58036810f0d2401b4081868e00da03cc345006d01de27e8036803f0a0400f4069800a21b201ac2830a29003e00b800e80570b8c03b400d87be040a002c00502c60014020800d005607ac0e78079000a00ac0f5803500d23eac134811080f30524002802b013a00340f48035186a11a4074812901b6027c0fc80d700f235f413380fd010e214c2b585250102029c3fe402b801a07a401a8005186a154423485f900560fd40e883210136052406580e901aa04d425940cb8292032c09280f703aa04fc01340cb89661f443ee82f901bd026e06880ad01c60f3c1b88fad1e560f02015c035001a07a400281d30082026c06880ad0242038c087802b03fe0f3c1b885310b4e03ac12981c90fae047c112409b806a001461a8551001a11a42fc809b03aa12cc3e880df04d203a4065809e81bf02bc07a80cb879e10c204dc149006a003404d8069829200d40fc802700d1026e3d980d480d3032c07a406581a204843a6810e806b010404c8071001a033415a81b7006a215c355873d01fe1b9c3888108800b01040da800d035a0194020800500d200040d7809b0452052c013406580ca01a2065c00d01d209a40ff8d8b022500162fc82e71156046c13f863b106600143a5409b83ee01a600684690bf2196403480e6812b05bc073406981a202a405680b902ba038c034810f0386434a039c04f04510036142800d0082151404a807300e102560068545008206c4039c3f1035a226c117400d808217e4070800d0a260fc46438073036231642ca873880e701040738071015207d40b780b70de60b2404d8ec5214620f2006c469001a01cc61a85650b8a16dc2b585f90a121922006c0370bf20034324822d1d9206cc0cb400d801a1e74441807d861e06b2006c4690bf20bec87f807d001a03ec1f0832f10aa3b240658c7e80fb07bc17d8037008217e4325864709c23b242e291730a323c2403e882d1d5a04c2034c3e900d23ebc08a812a810317cc413405587b200da012c0c100821a6c0d38055050e05e428a82d50422010405f8081013a02547b390250b2a14942b183f3060e0bf42db8207041a05f401286f3215612c204ac28701f9020616a81ed02a602f40e6885280ff042c082407d82b20a7c15083a318d6079a03dc323006f00dc06f407983f21cec39e8ec100db0b540368a4c80b709d4241403780b6010404a81f700fa01ec09181f900f200dc14881fa80fb07dc03d81f900f201f4134808080fb010404a80f905aa07e403c80270dd60b2403e4037808201fc04a803700f603e416a8923010303bc03e40378102010403f809505760b4c01b81e1024609b40fe403785a6010404a82bb006e07f63fd80f883c30204020809504ee0b2410184b10bb203e2086c3710bd9013e02280a3000205141088fab021a09fc32f81e1009d07ee419804e808b011405441cd839a04d20f8c0e10629062e0c5807083db0aec16280b683d30afc15c80d083cf096480241e385d2087a0f0c6010c760c720efc533016504266c7810883b31944327808a83ab038c06a82690249073e068810f1f5601c204bc0970391073625987d90ec614c41e790b906e21f6c35c8eb107f243da0dec041037a02620e4c53106f21f3a0e1c7d11d8205ba0e0c1670ade3aaa0dfc14901520b7c07341bd816204cc264813c80df01bc32641b78082058c0dac071036307dc09e41ad835a051c0fb80b6835b07d40fc80a8835735d4090413182a6152c1f08e9b07a60f64098410182021d1a0d3c041018506962438cd8834701340298dfa8343030c2cf80b2833f17d43dc4015802a007a0cdc6af0401062e0718353016d061e020869e830b0194073403d8d3e053c01e418381321f3c07b41818a6202aa0bec15f01de041c49b80c480d70ce4035842e82e303bc01a416f81523d94056416b820a24dc09040018002311a0b4c001127d059e0008cc482c3000428d415b800241820aac0012035054e0008c38829f00047bf414b800240ba0a4c00110b5051e0008a56828b00044e5413d80022be209bc001180104ce0008be2826300045ec412f80022f82094c001161904960008b62824700045ad412180022d3a08cc00116e9045e0008b7682270004517411180022db2087c001175104360008aee821300045fb410780022a6a082c001176103e60008a1081ef000450e40f5800227c2074c00113bd039e0008a0281cb000451d40e380022e4a06fc001170903760008bb881b7000446040d78002299206ac001165d03460008b1c819b000459e40c780022cfa062c00114d5030e0008aa2818300044d940bf80022a4a05ec001151502de0008a78816b000454b40b380022a82058c00117d902be0008b66815b00045cf40ab80022b82054c0011599028e0008af681430004513409f80022cca04cc001147902560008bd2812700045de408f800228fa045c001180902160008afa81070004552408180022f2a03fc00117a101f60008b2680f7000456b407980022a1203ac2830fa501ce3048c9e80e300045dd406f8c72364c65b401f82b20b2476e81a51f69002e00080110016105453c400b80022b34501801f00022e7c58e800b17761a9c5dc401f8002) (ReplayFast.packedGroup 6 0x97417480b70006140c0128c3703c5016600c804100e2004412e805c80af0ba40794055808206940208d011a521bec28e81e30eda0062018c4692135006600780190576010434d8031035a15bc0b381f7010a051424d85250afa06048b281c102b206440a58e5680630064018800f03f20154047808301de031c0b4802680ab00640fc805500821a6c018800f00ae018c06087e301de3b140748f6704d235dc2ca80e5050e01ba02bc01903f200c4007804103b2015c05f80ef01aa009c04f4057857643343f187e9060a1be40364055801e006401880f5015e045c86681f9018a03bc5598128809b07e4062802b81de004200cc12101ce0064082810b006204e400c810501d6024c0188d2c8033024c0078019021e003c16380e7012602b4090804d0ab604043f1849b016e3b14292866121a616541a780d0803302b41f4801908c2013430987e2803302b401d80e2801f0104038808b00aa09ec02b804100e20044066808b00aa0ae404c80b1003204dc1fb826f0056003a00cc019008223cc0224057808201c4045805500ae069c0f9815f0279015e0208071011601540208099016206c44858ebe80ab0ae402080b103f2156c0d880c302e2322a027c0ad219a024a00ec01d020901366ae81aa8087064c0cc804321e10116034869b1e7600ce0d68033036207dc027805b045100664198187023620cc022827b00060062022c833008a01dc07b80dd03ee028a022cf3b2256070200cc0450032143a022c0031df10056039801480770b1c44787d90f621d8c3e887251d7214c43278371219a0f3c2ad81c91dd6136c0b2870321721cd42c183c10122020420d805901761d5c0654017806e000c1748ef9002e1a3201bc0030fed00c60aa815b01cd00be09e80450451005e27088a4800700dc00184bf0a1600c47948078802b03e47334003897e12ec285850900623ca400181870075000e25d84c10a160f848b280311e52005425f84bd0a12000c01780171cc2370c713805300a100be020869f1c89005e2848041002e130425f861f005e030c0dc8e2b1c5215dc34c86831c4900be2848017002a130425e85330b42167c05a8ca901ad005e0ef8136800712ec260850b07c245941c0804100623ca425f84bd0a12129400b8003005e36b2001c1b903421d3c0014031802a211a017c0871c59006e0168060802f39bc74180871bb1005601884a50976013402a80151baa00bc00b830b0ea21b2483840178062142c25e84bb0982006c02680151baa00bc25f8057002e38c202bcd9d0e09005e1fa802f090e3cd400b84a520e6055c10881dd20de37ba026c509030e37742608e33002a01340284015802a006c3cd8509030e380a028c02d151e050a018c4bf097614240c38e750a1212fc26080150036061c3cd8dc51c5600b40a1870504ca41c46fc401b8082006c284869e8037142c25d84bf0982005400d80310076398c6e28e2b005a050c37e80c90ae231346fc4031831e38da00dc50b0036021c0c784c1097614240188e3b1c5a000c02886fd0ae216347408e870eb6310c34181d31e6e3a1200dcdc7031e015c00d8db280af1bf426084bb1b5a000c6ea401b80be15c43698fb303a6310c6eb4015898200dc25f801b1c5e063c25d850b0a12122c6e580791c7e3a440a186fd0ae2163474990651bfa015c32a823b09ba3a547c8801480f339946e580871cf101561408037097e12f42848055008201e404d841302c1026e020809a80f3010401b8055097a142403c809b8d3e3a7203cc509097600dc02a84c11c5e03840208381013614c40a980cd043601e204dc0410d3e3a6a03cc0410702099c457808d025a1b9c377873d0fba3eb40c190e700e10156285901c806300c46ea40378a160f2426084bf097601e402a83ab22ca023463c80370a6602fa02ac50b00aa142407181f9017901e62858037008202c2039c07300f2026c6e240739b92029c731403b9bbe3a240438e748063021c73f401b9c5e34c401d8dba802b39cc74b80a71bb9004e058805b0002056c05080b10036027c55990e902ce32ec00d400f80e604f2006c05b018d000600680ab0002010405480150476004c007809d063e00c409e8353028d00c60f981a7017e248c7b286f3006208ac0eb810c801f02ac054827b01720c3c00781bd02f608ba05cc041001a01a400840ab808201a4055800c8153003402080a900d202ae0af80108153010400680a9014a01a400f80108153003405481f7028d02a60fc800c813b028c0f980b2802702ac0f980bc801b010400a801301a201a4005800d047a02da006c04100d2041406e80711dc61f5c3ba831b021e02b4173809701c605d413d912b013a03dc3028193001a0712009c15f002602b2018c2c70c9e1b9c76287130d521c1c7b3907d0062034c07685970335004e07380a905be010403880b9002602dc05480e705be01c40d4813a802709dc009813a8113010403887cf0fa21c9404480ac80430b1c762888f0e8e038c01080b6802b058c002827f001610ac00a81ac81f705fc0ed40f99ba2021c73d40bd81c602f409740f784f605d4895884b09c613843e6401d803a0342022c045014503ae04985e70241035604f80af04d202b205ec0bd01d603dc09280d504da0b4415d82eb0e7a05647f940d581aa168423340f781d603dc07c892301a9)) (q (ReplayFast.packedGroup 5 0x2c00880e7020a024c06882e30045002e020823d00890026001800a800b000c002827f002e00041c18009001744ac0d64009801e000c004801101ce013c3f18ec51ece16543264009800601d2002c0050012000c00580750359002602c800901ce00ac02f80c08013005402c804100120044010401b811a02940184009802a00641748059000601d401a802d003607e40128107126e30dc00486f50ad6036c3bd84ff22b5006e0018075007900560268120800b001400c4003800601040008033000605d400a4003802a063400d80031c65006e021803f003a061c02c805f016e00940084003803a00fc016801900860ba400a818f0006010478e80291b56385c70c80530036014471080391c3d00b601681f901ce01fc090402d8182031408581068053005401f8f1d003a01040148dc9005a377c0a981b90afe041c05f8dd107be01ea016c01900860ba4001801d00823bfc2a38de102e615ec0648dd08053005401f801900863c74174818f0006007402080291c96014c0288e551dfe151c3478639093100a600a804302ee00fc08e80d9019e00641748003003a010401680530052006c0288e111c2600e677f85470d1e18c424c402d802a00fc00c80431e3a007401681a303ca3a2c2bd80c91cf500b617480150082006c0288e8d00963a22014c215005a0504020805314ce00e436086c50db23ce439780ed0ede3cbc0fc8059020a02b413983750051012e77f86fb0d1e18c42504043803a06b201fc003003a006401b81ac807b017c05b401d802a063c00e801904ba0054001818d006e004402c80e7024204147f9881e806f00140c3805680630724071401d802a139c78d818900ce00640208037000a00c401e801d036900de005805d003b31bc07d82470de606040fb8094802f0104000869a802b007400b804104fe06ec000869b0a1a206401b806b035a0b940af819f0d8e07140648014803b005c00e80378002003c020805b047a0114025401d802e010400e800304f6064c01b800b00221b1c87880f700aa062c01f82aa806f005c0af81ac803b010402282e5069a046c13d8043024d005e0308187006e06fc00c8041003a11a403681af00d2005c0a7802f00de03c40c281bd017a1ecc044406f808207dc0e7406d806e06b200ec061003a01a601b807c80c300dc00c800500fa002a02ec041036900de00c805d00c2097401b806380b2017c06f80b3016e09b40624037830e0ba423480570bae00da030c05d030e006400e800300ad0076008801c80bb0064020800500b2017c02e801101ce0484010c105039e24dc01086f280bf1d1c3e88ec103f205ac073405d8032) (q (ReplayFast.packedGroup 3 0x2c0fb802e801700140d78001000e053c00481490016010409b80e5004e011a005c001003200140038009002211a40c382e90d22176c01b80030082002c08c80cd096e05b40ca400b829200140a781af0016248c074400b804e3b840244009800e053c0f48019030e010403880e70242037405680d10036019432782db0b423b8c0ff90b50fa21f5c39880e10e4e1c8c35a819d0d86437c082815108d2072c0e382950d221a4c2ed86090c063f1c313856b029a23bc03b40078006001a000c0050002003c004800b0422003400581af0002003c0208015002600ec05e80a5003d005600780ad0036007a005c0010082) (ReplayFast.packedGroup 2 0x28001000e000c06e81f90165000e0208019035a000c0a78009006e002c0a481f90186030401380d6801701040388121016e02b40688065012e0fa485a81f101c5000e0d68019001200dc00184968013018c0d640078002001402080070012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30582 : (runProg 6 (evenMask 217) (s30582,get4 s30582 0) p30582).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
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
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3914 := (m.poolC true [21] [16, 32] 0 1 (by decide))
  have Z3922 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3942 := (m.poolC true [38] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [16, 32] 0 1 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5899 := (m.poolC false [17] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [60] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 57] [60] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6507 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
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
  have Z6575 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6631 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6635 := (m.poolC false [43, 53] [60] 0 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6639 := (m.poolC false [43, 54] [60] 0 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6643 := (m.poolC false [43, 57] [60] 0 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6667 := (m.poolC false [51, 58] [60] 0 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h8 h14 h24 h44 h46 h47 h56 h64 h72 h76 h80 h84 h103 h108 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u68 := (R u84 (R u76 (R u72 Z184 72) 76) 84)
  have u12 := (R u76 Z565 76)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u79 := (R u80 (R u76 (R u72 Z808 72) 76) 80)
  have u96 := (R u80 (R u76 (R u72 Z820 72) 76) 80)
  have u112 := (R u80 (R u76 (R u72 Z821 72) 76) 80)
  have u20 := (R u84 Z989 84)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s30582 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4200 u79 79),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1278,(R (R Z5262 u79 79) u96 96),Z1278,Z1278⟩,⟨(R (R Z2158 u44 44) u46 46),(R Z5866 u112 112),(R (R Z2158 u44 44) u46 46),(R (R Z2158 u44 44) u46 46)⟩,⟨Z3035,(R (R Z7154 u44 44) u108 108),Z3035,Z3035⟩⟩,⟨⟨(R u1 Z201 1),(R Z4378 u96 96),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u84 (R u76 Z1453 76) 84),Z5464,(R u84 (R u76 Z1453 76) 84),(R u84 (R u76 Z1453 76) 84)⟩,⟨(R u49 Z2499 49),Z6202,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨(R Z3237 u47 47),(R (R Z7778 u44 44) u108 108),(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨Z524,(R (R Z4522 u96 96) u103 103),Z524,Z524⟩,⟨Z1723,Z5586,Z1723,Z1723⟩,⟨Z2662,Z6538,Z2662,Z2662⟩,Z3491⟩,⟨⟨Z979,Z4683,Z979,Z979⟩,⟨Z1924,(R Z5710 u96 96),Z1924,Z1924⟩,⟨(R u56 (R u24 Z2859 24) 56),Z6678,(R u56 (R u24 Z2859 24) 56),(R u56 (R u24 Z2859 24) 56)⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4227 u79 79),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1329,(R Z5283 u79 79),Z1329,Z1329⟩,⟨Z2209,(R Z6006 u68 68),Z2209,Z2209⟩,⟨Z3061,(R Z7396 u64 64),Z3061,Z3061⟩⟩,⟨⟨(R u72 Z285 72),Z4414,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R u93 Z1490 93),(R Z5500 u112 112),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2519 113),Z6280,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3317,(R (R Z7825 u44 44) u108 108),Z3317,Z3317⟩⟩,⟨⟨(R u76 Z594 76),(R Z4542 u96 96),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1765,(R Z5606 u96 96),Z1765,Z1765⟩,⟨(R u113 Z2720 113),Z6572,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3564⟩,⟨⟨Z1065,(R Z5208 u79 79),Z1065,Z1065⟩,⟨Z1966,(R (R Z5729 u96 96) u103 103),Z1966,Z1966⟩,⟨Z2959,(R (R Z6747 u64 64) u68 68),Z2959,Z2959⟩,Z3793⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4314,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1365,(R Z5310 u79 79),Z1365,Z1365⟩,⟨(R (R (R u45 (R Z2312 u13 13) 45) u46 46) u47 47),(R (R Z6074 u44 44) u108 108),(R (R (R u45 (R Z2312 u13 13) 45) u46 46) u47 47),(R (R (R u45 (R Z2312 u13 13) 45) u46 46) u47 47)⟩,⟨Z3096,(R (R (R Z7617 u44 44) u64 64) u108 108),Z3096,Z3096⟩⟩,⟨⟨(R u72 Z332 72),(R Z4449 u112 112),(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R u29 Z1507 29),Z5531,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2552 113),Z6408,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3352⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4572 u112 112),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1817 u103 103),Z5650,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2778,Z6606,Z2778,Z2778⟩,Z3617⟩,⟨⟨Z1139,(R Z5225 u79 79),Z1139,Z1139⟩,⟨(R Z1998 u47 47),(R Z5751 u96 96),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨Z2985,(R Z6844 u68 68),Z2985,Z2985⟩,Z3857⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4344,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1409,Z5434,Z1409,Z1409⟩,⟨(R u109 Z2360 109),Z6130,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R (R Z3181 u46 46) u64 64),Z7738,(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨Z459,Z4488,Z459,Z459⟩,⟨(R u29 Z1568 29),(R Z5554 u112 112),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2602 113),Z6494,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3427⟩,⟨⟨(R u84 Z924 84),(R (R Z4632 u103 103) u112 112),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1850,Z5671,Z1850,Z1850⟩,⟨Z2804,(R (R Z6640 u44 44) u108 108),Z2804,Z2804⟩,Z3672⟩,⟨⟨Z1174,(R Z5244 u79 79),Z1174,Z1174⟩,⟨(R (R (R Z2077 u103 103) u112 112) u120 120),(R Z5808 u112 112),(R (R (R Z2077 u103 103) u112 112) u120 120),(R (R (R Z2077 u103 103) u112 112) u120 120)⟩,⟨Z3006,(R (R Z6880 u64 64) u68 68),Z3006,Z3006⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4204 u79 79),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u93 Z1292 93),(R (R Z5267 u79 79) u96 96),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2180,Z5939,Z2180,Z2180⟩,⟨Z3042,(R (R Z7258 u44 44) u108 108),Z3042,Z3042⟩⟩,⟨⟨(R u65 Z233 65),Z4383,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u29 Z1468 29),Z5474,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u113 Z2507 113),Z6222,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3254,(R Z7790 u64 64),Z3254,Z3254⟩⟩,⟨⟨Z530,(R Z4526 u96 96),Z530,Z530⟩,⟨Z1736,(R Z5590 u103 103),Z1736,Z1736⟩,⟨(R u84 Z2669 84),Z6546,(R u84 Z2669 84),(R u84 Z2669 84)⟩,Z3500⟩,⟨⟨Z988,Z4692,Z988,Z988⟩,⟨Z1940,(R Z5715 u96 96),Z1940,Z1940⟩,⟨(R u49 Z2907 49),(R Z6688 u64 64),(R u49 Z2907 49),(R u49 Z2907 49)⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4232 u79 79),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1347,(R (R Z5289 u79 79) u103 103),Z1347,Z1347⟩,⟨(R Z2215 u47 47),(R Z6016 u68 68),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R (R Z3075 u44 44) u64 64),Z7529,(R (R Z3075 u44 44) u64 64),(R (R Z3075 u44 44) u64 64)⟩⟩,⟨⟨(R Z298 u78 78),Z4422,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u93 Z1494 93),Z5508,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u49 Z2524 49),Z6358,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3321,(R (R (R Z7832 u44 44) u64 64) u108 108),Z3321,Z3321⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4546 u96 96),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1782,Z5614,Z1782,Z1782⟩,⟨(R u56 Z2737 56),Z6578,(R u56 Z2737 56),(R u56 Z2737 56)⟩,Z3575⟩,⟨⟨(R u93 Z1082 93),(R Z5212 u79 79),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1972,(R (R Z5733 u96 96) u112 112),Z1972,Z1972⟩,⟨Z2967,(R (R (R Z6772 u44 44) u68 68) u108 108),Z2967,Z2967⟩,Z3803⟩⟩,⟨⟨⟨(R Z87 u68 68),Z4321,(R Z87 u68 68),(R Z87 u68 68)⟩,⟨Z1376,Z5419,Z1376,Z1376⟩,⟨(R u109 Z2316 109),Z6086,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3102 u108 108),(R (R Z7698 u44 44) u108 108),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨(R u80 (R u72 Z388 72) 80),Z4458,(R u80 (R u72 Z388 72) 80),(R u80 (R u72 Z388 72) 80)⟩,⟨(R u93 Z1531 93),(R Z5535 u96 96),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2556 113),Z6418,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3359⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4592 u103 103),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1822,(R (R Z5655 u96 96) u103 103),Z1822,Z1822⟩,⟨(R Z2783 u120 120),Z6618,(R Z2783 u120 120),(R Z2783 u120 120)⟩,Z3632⟩,⟨⟨(R Z1143 u88 88),(R Z5229 u79 79),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2030,Z5760,Z2030,Z2030⟩,⟨Z2989,(R (R Z6855 u64 64) u68 68),Z2989,Z2989⟩,Z3863⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4350 u112 112),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1414,(R Z5443 u96 96),Z1414,Z1414⟩,⟨(R u109 Z2420 109),Z6146,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3197,(R (R Z7748 u44 44) u108 108),Z3197,Z3197⟩⟩,⟨⟨(R u14 Z477 14),(R Z4495 u112 112),(R u14 Z477 14),(R u14 Z477 14)⟩,⟨(R u93 Z1594 93),(R (R Z5561 u103 103) u112 112),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2612 113),Z6502,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3454⟩,⟨⟨Z928,Z4652,Z928,Z928⟩,⟨(R (R Z1868 u68 68) u108 108),(R Z5684 u103 103),(R (R Z1868 u68 68) u108 108),(R (R Z1868 u68 68) u108 108)⟩,⟨(R (R Z2834 u103 103) u120 120),(R (R Z6646 u44 44) u108 108),(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩,Z3680⟩,⟨⟨(R Z1196 u88 88),(R Z5248 u79 79),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u109 Z2110 109),(R (R Z5823 u103 103) u112 112),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z3020,(R Z6958 u64 64),Z3020,Z3020⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4209 u79 79) u96 96),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1307,(R (R Z5272 u79 79) u112 112),Z1307,Z1307⟩,⟨(R Z2185 u108 108),(R Z5992 u68 68),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3047,(R Z7286 u64 64),Z3047,Z3047⟩⟩,⟨⟨(R u14 Z256 14),Z4400,(R u14 Z256 14),(R u14 Z256 14)⟩,⟨(R u29 Z1477 29),(R Z5481 u103 103),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u113 Z2511 113),Z6254,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3260,(R (R Z7798 u44 44) u108 108),Z3260,Z3260⟩⟩,⟨⟨(R Z537 u12 12),(R Z4530 u96 96),(R Z537 u12 12),(R Z537 u12 12)⟩,⟨Z1752,Z5597,Z1752,Z1752⟩,⟨Z2681,Z6556,Z2681,Z2681⟩,Z3517⟩,⟨⟨(R u84 Z1030 84),(R Z4702 u112 112),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R Z1948 u46 46),(R Z5719 u96 96),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u113 Z2939 113),Z6696,(R u113 Z2939 113),(R u113 Z2939 113)⟩,Z3761⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4242 u79 79),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1355,(R Z5295 u79 79),Z1355,Z1355⟩,⟨(R Z2236 u108 108),Z6030,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3080,(R (R Z7547 u44 44) u108 108),Z3080,Z3080⟩⟩,⟨⟨Z316,(R Z4427 u96 96),Z316,Z316⟩,⟨(R u93 Z1498 93),(R Z5521 u96 96),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u49 Z2528 49),(R (R Z6374 u44 44) u108 108),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3327⟩,⟨⟨(R (R (R u14 (R Z694 u13 13) 14) u16 16) u46 46),(R Z4550 u96 96),(R (R (R u14 (R Z694 u13 13) 14) u16 16) u46 46),(R (R (R u14 (R Z694 u13 13) 14) u16 16) u46 46)⟩,⟨Z1789,Z5622,Z1789,Z1789⟩,⟨(R u56 Z2748 56),Z6586,(R u56 Z2748 56),(R u56 Z2748 56)⟩,Z3589⟩,⟨⟨(R u24 Z1096 24),(R Z5216 u79 79),(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z1976,(R (R Z5738 u96 96) u112 112),Z1976,Z1976⟩,⟨Z2972,(R Z6809 u68 68),Z2972,Z2972⟩,Z3829⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4328 u96 96),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1386,(R Z5423 u103 103),Z1386,Z1386⟩,⟨(R u109 Z2320 109),Z6096,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R Z7716 u44 44) u108 108),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u1 Z408 1),Z4466,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 Z1554 29),(R Z5540 u96 96),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2577 49),Z6430,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3382⟩,⟨⟨Z883,(R Z4602 u112 112),Z883,Z883⟩,⟨Z1831,(R Z5660 u96 96),Z1831,Z1831⟩,⟨Z2787,(R (R Z6630 u44 44) u108 108),Z2787,Z2787⟩,Z3641⟩,⟨⟨(R Z1147 u88 88),(R Z5234 u79 79),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2035,(R Z5780 u112 112),Z2035,Z2035⟩,⟨Z2994,(R (R Z6862 u64 64) u68 68),Z2994,Z2994⟩,Z3873⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),Z4359,(R (R Z163 u8 8) u12 12),(R (R Z163 u8 8) u12 12)⟩,⟨(R (R Z1437 u12 12) u20 20),(R Z5455 u96 96),(R (R Z1437 u12 12) u20 20),(R (R Z1437 u12 12) u20 20)⟩,⟨(R (R (R (R Z2459 u16 16) u46 46) u47 47) u64 64),Z6158,(R (R (R (R Z2459 u16 16) u46 46) u47 47) u64 64),(R (R (R (R Z2459 u16 16) u46 46) u47 47) u64 64)⟩,⟨Z3206,(R (R Z7752 u44 44) u108 108),Z3206,Z3206⟩⟩,⟨⟨(R u76 Z489 76),Z4504,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5570,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2616 113),Z6514,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3460⟩,⟨⟨(R Z959 u20 20),Z4662,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u45 Z1873 45),Z5697,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R (R Z2838 u103 103) u120 120),(R (R (R Z6652 u44 44) u64 64) u108 108),(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩,Z3707⟩,⟨⟨Z1200,(R (R Z5253 u79 79) u112 112),Z1200,Z1200⟩,⟨(R u109 Z2122 109),(R Z5835 u103 103),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z3026,(R (R (R Z7021 u44 44) u64 64) u108 108),Z3026,Z3026⟩,Z3923⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4216 u79 79),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1323,(R (R Z5277 u79 79) u103 103),Z1323,Z1323⟩,⟨Z2189,(R Z5999 u68 68),Z2189,Z2189⟩,⟨Z3051,(R Z7369 u64 64),Z3051,Z3051⟩⟩,⟨⟨(R Z270 u8 8),Z4409,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u93 Z1486 93),Z5493,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2515 113),(R (R Z6266 u44 44) u108 108),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R (R Z3311 u112 112) u120 120),Z7804,(R (R Z3311 u112 112) u120 120),(R (R Z3311 u112 112) u120 120)⟩⟩,⟨⟨(R u76 Z547 76),(R (R Z4534 u96 96) u112 112),(R u76 Z547 76),(R u76 Z547 76)⟩,⟨Z1759,(R Z5601 u96 96),Z1759,Z1759⟩,⟨(R u113 Z2708 113),Z6564,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3547⟩,⟨⟨(R (R u84 (R Z1040 u68 68) 84) u88 88),(R Z4708 u112 112),(R (R u84 (R Z1040 u68 68) 84) u88 88),(R (R u84 (R Z1040 u68 68) 84) u88 88)⟩,⟨Z1956,(R Z5724 u96 96),Z1956,Z1956⟩,⟨Z2949,(R Z6706 u64 64),Z2949,Z2949⟩,Z3765⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4247 u79 79),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1359,(R Z5301 u79 79),Z1359,Z1359⟩,⟨(R Z2240 u108 108),Z6058,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3087,(R Z7596 u64 64),Z3087,Z3087⟩⟩,⟨⟨Z320,(R Z4440 u103 103),Z320,Z320⟩,⟨(R u29 (R u14 Z1503 14) 29),Z5526,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u49 Z2532 49),Z6390,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3337⟩,⟨⟨(R (R (R Z747 u13 13) u16 16) u47 47),Z4556,(R (R (R Z747 u13 13) u16 16) u47 47),(R (R (R Z747 u13 13) u16 16) u47 47)⟩,⟨(R Z1812 u103 103),(R Z5638 u112 112),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2768,Z6596,Z2768,Z2768⟩,Z3613⟩,⟨⟨(R u24 Z1108 24),(R Z5221 u79 79),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1989,(R (R Z5744 u96 96) u112 112),Z1989,Z1989⟩,⟨Z2978,(R Z6835 u68 68),Z2978,Z2978⟩,Z3852⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4336,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1402,Z5428,Z1402,Z1402⟩,⟨(R u109 Z2324 109),Z6106,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7731 u64 64),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4471 u96 96),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1564 29),Z5548,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2588 49),Z6442,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3413⟩,⟨⟨(R u84 Z920 84),Z4616,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R Z1843 u44 44),(R Z5664 u103 103),(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R u56 Z2793 56),(R (R Z6635 u44 44) u108 108),(R u56 Z2793 56),(R u56 Z2793 56)⟩,Z3649⟩,⟨⟨(R u24 Z1154 24),(R Z5238 u79 79),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u56 Z2042 56),(R (R Z5791 u103 103) u112 112),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨Z2998,(R (R (R Z6866 u44 44) u68 68) u108 108),Z2998,Z2998⟩,Z3877⟩⟩,⟨⟨⟨(R (R (R Z167 u8 8) u12 12) u20 20),Z4372,(R (R (R Z167 u8 8) u12 12) u20 20),(R (R (R Z167 u8 8) u12 12) u20 20)⟩,⟨Z1443,(R (R Z5459 u96 96) u112 112),Z1443,Z1443⟩,⟨(R u49 Z2493 49),Z6182,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3211,(R (R Z7769 u44 44) u108 108),Z3211,Z3211⟩⟩,⟨⟨(R u76 Z501 76),(R Z4517 u96 96),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5579 u112 112),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u56 Z2633 56),Z6528,(R u56 Z2633 56),(R u56 Z2633 56)⟩,Z3465⟩,⟨⟨(R u84 Z969 84),Z4672,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R u109 Z1905 109),Z5705,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u56 (R u24 Z2847 24) 56),Z6666,(R u56 (R u24 Z2847 24) 56),(R u56 (R u24 Z2847 24) 56)⟩,Z3716⟩,⟨⟨(R u56 (R u24 Z1216 24) 56),(R (R Z5258 u79 79) u96 96),(R u56 (R u24 Z1216 24) 56),(R u56 (R u24 Z1216 24) 56)⟩,⟨Z2145,(R Z5846 u112 112),Z2145,Z2145⟩,⟨Z3031,(R Z7136 u64 64),Z3031,Z3031⟩,(R Z4193 u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4201 u79 79),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u93 Z1281 93),(R (R (R Z5263 u79 79) u96 96) u112 112),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R (R Z2159 u44 44) u46 46),(R Z5867 u112 112),(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨Z3037,(R (R (R Z7157 u44 44) u64 64) u108 108),Z3037,Z3037⟩⟩,⟨⟨(R u1 Z206 1),(R Z4380 u96 96),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u84 Z1454 84),Z5466,(R u84 Z1454 84),(R u84 Z1454 84)⟩,⟨(R u49 Z2502 49),(R (R Z6206 u44 44) u108 108),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3242,(R (R Z7779 u44 44) u108 108),Z3242,Z3242⟩⟩,⟨⟨Z525,(R (R Z4523 u96 96) u103 103),Z525,Z525⟩,⟨Z1729,(R Z5587 u96 96),Z1729,Z1729⟩,⟨(R u84 Z2663 84),(R (R Z6542 u44 44) u108 108),(R u84 Z2663 84),(R u84 Z2663 84)⟩,Z3493⟩,⟨⟨Z980,Z4684,Z980,Z980⟩,⟨Z1934,(R Z5711 u96 96),Z1934,Z1934⟩,⟨(R (R u56 Z2861 56) u64 64),Z6680,(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩,Z3738⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4228 u79 79),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1330,(R Z5284 u79 79),Z1330,Z1330⟩,⟨(R (R Z2210 u44 44) u47 47),(R Z6008 u68 68),(R (R Z2210 u44 44) u47 47),(R (R Z2210 u44 44) u47 47)⟩,⟨Z3067,(R (R Z7524 u44 44) u108 108),Z3067,Z3067⟩⟩,⟨⟨(R u72 Z286 72),Z4416,(R u72 Z286 72),(R u72 Z286 72)⟩,⟨(R u93 Z1491 93),(R Z5501 u112 112),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2521 113),Z6288,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3318,(R (R (R Z7826 u44 44) u64 64) u108 108),Z3318,Z3318⟩⟩,⟨⟨(R u80 (R u76 Z597 76) 80),(R Z4543 u96 96),(R u80 (R u76 Z597 76) 80),(R u80 (R u76 Z597 76) 80)⟩,⟨Z1770,(R Z5607 u96 96),Z1770,Z1770⟩,⟨Z2731,(R (R Z6574 u44 44) u108 108),Z2731,Z2731⟩,Z3566⟩,⟨⟨(R u93 Z1070 93),(R Z5209 u79 79),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1967,(R (R Z5730 u96 96) u103 103),Z1967,Z1967⟩,⟨Z2961,(R (R (R Z6757 u44 44) u68 68) u108 108),Z2961,Z2961⟩,Z3794⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4316,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1368,(R Z5311 u79 79),Z1368,Z1368⟩,⟨(R u109 Z2313 109),(R (R Z6076 u44 44) u108 108),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z3099 u108 108),(R (R Z7690 u44 44) u108 108),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R Z4450 u112 112),(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨(R u29 (R u14 Z1508 14) 29),(R Z5532 u96 96),(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u113 Z2553 113),Z6410,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3353⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4580,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1818,Z5651,Z1818,Z1818⟩,⟨Z2780,Z6610,Z2780,Z2780⟩,Z3618⟩,⟨⟨Z1140,(R Z5226 u79 79),Z1140,Z1140⟩,⟨(R Z1999 u47 47),(R Z5752 u96 96),(R Z1999 u47 47),(R Z1999 u47 47)⟩,⟨Z2986,(R Z6845 u68 68),Z2986,Z2986⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4346,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1410,(R Z5435 u103 103),Z1410,Z1410⟩,⟨(R u109 Z2361 109),Z6134,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R (R Z3182 u46 46) u64 64),(R Z7740 u64 64),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R u14 Z465 14),Z4491,(R u14 Z465 14),(R u14 Z465 14)⟩,⟨(R u29 Z1569 29),Z5556,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2603 113),Z6496,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3428⟩,⟨⟨(R u84 Z925 84),(R Z4640 u103 103),(R u84 Z925 84),(R u84 Z925 84)⟩,⟨Z1856,(R Z5675 u112 112),Z1856,Z1856⟩,⟨Z2807,(R (R Z6642 u44 44) u108 108),Z2807,Z2807⟩,Z3675⟩,⟨⟨Z1187,(R Z5245 u79 79),Z1187,Z1187⟩,⟨Z2083,(R Z5809 u112 112),Z2083,Z2083⟩,⟨Z3008,(R Z6881 u68 68),Z3008,Z3008⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4206 u79 79),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u93 Z1293 93),(R Z5268 u79 79),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2182,(R Z5954 u68 68),Z2182,Z2182⟩,⟨Z3043,(R (R Z7273 u44 44) u108 108),Z3043,Z3043⟩⟩,⟨⟨Z244,Z4384,Z244,Z244⟩,⟨(R u29 Z1469 29),(R Z5476 u112 112),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u113 Z2508 113),Z6242,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3255,(R Z7793 u64 64),Z3255,Z3255⟩⟩,⟨⟨Z531,(R Z4527 u96 96),Z531,Z531⟩,⟨Z1737,Z5591,Z1737,Z1737⟩,⟨(R u84 Z2670 84),Z6550,(R u84 Z2670 84),(R u84 Z2670 84)⟩,Z3503⟩,⟨⟨(R u84 Z1017 84),(R Z4698 u112 112),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1943,(R Z5716 u96 96),Z1943,Z1943⟩,⟨(R u113 Z2921 113),Z6690,(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z3758⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4234 u79 79) u112 112),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1348,(R (R Z5290 u79 79) u103 103),Z1348,Z1348⟩,⟨Z2232,(R Z6019 u68 68),Z2232,Z2232⟩,⟨(R (R Z3077 u44 44) u64 64),(R Z7530 u64 64),(R (R Z3077 u44 44) u64 64),(R (R Z3077 u44 44) u64 64)⟩⟩,⟨⟨Z300,Z4423,Z300,Z300⟩,⟨(R u93 Z1495 93),(R Z5510 u96 96),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2525 49),Z6362,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3323,(R Z7839 u64 64),Z3323,Z3323⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4547 u96 96),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1783,Z5615,Z1783,Z1783⟩,⟨(R u56 Z2738 56),Z6580,(R u56 Z2738 56),(R u56 Z2738 56)⟩,Z3581⟩,⟨⟨(R u93 Z1083 93),(R Z5213 u79 79),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1973,(R Z5735 u96 96),Z1973,Z1973⟩,⟨Z2968,(R (R Z6778 u64 64) u68 68),Z2968,Z2968⟩,Z3823⟩⟩,⟨⟨⟨Z88,Z4324,Z88,Z88⟩,⟨Z1380,(R Z5420 u96 96),Z1380,Z1380⟩,⟨(R u109 Z2317 109),Z6088,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z3103 u108 108),(R Z7704 u64 64),(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨(R u80 (R u72 Z394 72) 80),Z4459,(R u80 (R u72 Z394 72) 80),(R u80 (R u72 Z394 72) 80)⟩,⟨(R u93 Z1533 93),(R Z5536 u96 96),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2557 113),(R (R Z6422 u44 44) u108 108),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3372⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4596,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1825,(R Z5656 u96 96),Z1825,Z1825⟩,⟨(R Z2784 u120 120),Z6622,(R Z2784 u120 120),(R Z2784 u120 120)⟩,Z3633⟩,⟨⟨(R Z1144 u88 88),(R (R Z5230 u79 79) u112 112),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2031,(R (R Z5763 u103 103) u112 112),Z2031,Z2031⟩,⟨Z2990,(R (R (R Z6856 u44 44) u68 68) u108 108),Z2990,Z2990⟩,Z3864⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4351 u112 112),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1417,(R Z5449 u112 112),Z1417,Z1417⟩,⟨(R (R (R (R Z2456 u44 44) u46 46) u47 47) u64 64),Z6150,(R (R (R (R Z2456 u44 44) u46 46) u47 47) u64 64),(R (R (R (R Z2456 u44 44) u46 46) u47 47) u64 64)⟩,⟨Z3198,(R (R Z7749 u44 44) u108 108),Z3198,Z3198⟩⟩,⟨⟨(R u14 Z478 14),(R Z4496 u112 112),(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z5563 u103 103),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2613 113),(R (R Z6506 u44 44) u108 108),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3455⟩,⟨⟨Z934,(R Z4654 u112 112),Z934,Z934⟩,⟨(R (R Z1869 u68 68) u108 108),(R Z5685 u103 103),(R (R Z1869 u68 68) u108 108),(R (R Z1869 u68 68) u108 108)⟩,⟨(R Z2835 u120 120),(R (R Z6648 u44 44) u108 108),(R Z2835 u120 120),(R Z2835 u120 120)⟩,Z3684⟩,⟨⟨(R Z1197 u88 88),(R Z5249 u79 79),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u109 Z2115 109),(R (R Z5829 u103 103) u112 112),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z3021,(R Z6970 u64 64),Z3021,Z3021⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4210 u79 79) u96 96),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1317,(R Z5274 u79 79),Z1317,Z1317⟩,⟨(R Z2186 u108 108),(R Z5994 u68 68),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3048,(R Z7291 u64 64),Z3048,Z3048⟩⟩,⟨⟨(R u14 Z264 14),(R Z4401 u112 112),(R u14 Z264 14),(R u14 Z264 14)⟩,⟨(R u29 (R Z1483 u13 13) 29),(R (R Z5483 u103 103) u112 112),(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u113 Z2512 113),Z6256,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3261,(R (R Z7799 u44 44) u108 108),Z3261,Z3261⟩⟩,⟨⟨(R u76 Z541 76),(R Z4531 u96 96),(R u76 Z541 76),(R u76 Z541 76)⟩,⟨Z1753,(R Z5598 u96 96),Z1753,Z1753⟩,⟨(R u49 Z2687 49),Z6558,(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z3521⟩,⟨⟨(R (R u84 (R Z1036 u68 68) 84) u88 88),(R Z4703 u112 112),(R (R u84 (R Z1036 u68 68) 84) u88 88),(R (R u84 (R Z1036 u68 68) 84) u88 88)⟩,⟨(R Z1949 u46 46),(R (R Z5720 u96 96) u112 112),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z2942,(R Z6698 u64 64),Z2942,Z2942⟩,Z3762⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4243 u79 79),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1356,(R Z5296 u79 79),Z1356,Z1356⟩,⟨(R Z2237 u108 108),Z6034,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3082,(R (R (R Z7551 u44 44) u64 64) u108 108),Z3082,Z3082⟩⟩,⟨⟨Z317,(R Z4428 u96 96),Z317,Z317⟩,⟨(R u93 Z1499 93),Z5522,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2529 49),Z6378,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3331⟩,⟨⟨(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46),(R Z4551 u96 96),(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46),(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46)⟩,⟨Z1791,(R (R Z5627 u103 103) u112 112),Z1791,Z1791⟩,⟨(R u56 Z2749 56),Z6588,(R u56 Z2749 56),(R u56 Z2749 56)⟩,Z3591⟩,⟨⟨(R u24 Z1098 24),(R (R Z5217 u79 79) u112 112),(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨Z1983,(R Z5740 u96 96),Z1983,Z1983⟩,⟨Z2973,(R (R (R Z6811 u44 44) u68 68) u108 108),Z2973,Z2973⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4330,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1395,Z5424,Z1395,Z1395⟩,⟨(R u109 Z2321 109),(R Z6098 u64 64),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u45 (R u29 Z3124 29) 45),(R (R (R Z7717 u44 44) u64 64) u108 108),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨(R u1 Z414 1),Z4467,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u29 Z1555 29),(R Z5541 u96 96),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2578 49),Z6434,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3385⟩,⟨⟨(R Z904 u20 20),(R Z4603 u112 112),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1834,(R Z5661 u96 96),Z1834,Z1834⟩,⟨(R u56 Z2789 56),(R (R Z6631 u44 44) u108 108),(R u56 Z2789 56),(R u56 Z2789 56)⟩,Z3642⟩,⟨⟨Z1148,(R Z5235 u79 79),Z1148,Z1148⟩,⟨(R u56 Z2036 56),(R Z5781 u112 112),(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨Z2995,(R (R (R Z6863 u44 44) u68 68) u108 108),Z2995,Z2995⟩,Z3874⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),Z4360,(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨(R (R Z1439 u12 12) u20 20),(R (R Z5456 u96 96) u103 103),(R (R Z1439 u12 12) u20 20),(R (R Z1439 u12 12) u20 20)⟩,⟨(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64),(R Z6166 u64 64),(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64)⟩,⟨Z3207,(R (R (R Z7753 u44 44) u64 64) u108 108),Z3207,Z3207⟩⟩,⟨⟨Z495,Z4512,Z495,Z495⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5572 u112 112),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2617 113),Z6518,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3462⟩,⟨⟨(R Z960 u20 20),Z4663,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u45 Z1879 45),(R Z5699 u112 112),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u56 Z2841 56),Z6654,(R u56 Z2841 56),(R u56 Z2841 56)⟩,Z3708⟩,⟨⟨(R u24 Z1203 24),(R Z5255 u79 79),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u109 Z2128 109),(R Z5838 u112 112),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z3028,(R Z7035 u64 64),Z3028,Z3028⟩,(R Z3942 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4223 u79 79) u103 103),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1325,(R Z5278 u79 79),Z1325,Z1325⟩,⟨Z2203,(R (R (R Z6002 u44 44) u68 68) u108 108),Z2203,Z2203⟩,⟨Z3052,(R (R Z7381 u44 44) u108 108),Z3052,Z3052⟩⟩,⟨⟨(R u72 Z276 72),Z4410,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨(R u93 Z1487 93),(R Z5494 u112 112),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 Z2516 113),(R (R Z6268 u44 44) u108 108),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R (R (R Z3314 u96 96) u112 112) u120 120),(R Z7811 u64 64),(R (R (R Z3314 u96 96) u112 112) u120 120),(R (R (R Z3314 u96 96) u112 112) u120 120)⟩⟩,⟨⟨(R u76 Z548 76),(R (R Z4535 u96 96) u112 112),(R u76 Z548 76),(R u76 Z548 76)⟩,⟨Z1761,(R Z5602 u96 96),Z1761,Z1761⟩,⟨(R u113 Z2713 113),(R Z6566 u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3555⟩,⟨⟨(R (R u84 (R Z1041 u68 68) 84) u88 88),Z4722,(R (R u84 (R Z1041 u68 68) 84) u88 88),(R (R u84 (R Z1041 u68 68) 84) u88 88)⟩,⟨Z1961,(R (R Z5725 u96 96) u103 103),Z1961,Z1961⟩,⟨Z2950,(R Z6708 u64 64),Z2950,Z2950⟩,Z3767⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4251 u79 79),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1360,(R (R Z5304 u79 79) u112 112),Z1360,Z1360⟩,⟨Z2241,Z6062,Z2241,Z2241⟩,⟨Z3089,(R (R Z7598 u44 44) u108 108),Z3089,Z3089⟩⟩,⟨⟨(R Z321 u8 8),Z4442,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u29 Z1504 29),(R Z5527 u112 112),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2549 113),(R Z6398 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3339⟩,⟨⟨(R (R (R Z748 u13 13) u16 16) u47 47),(R Z4560 u103 103),(R (R (R Z748 u13 13) u16 16) u47 47),(R (R (R Z748 u13 13) u16 16) u47 47)⟩,⟨(R Z1813 u103 103),(R Z5644 u112 112),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2769,(R Z6598 u64 64),Z2769,Z2769⟩,Z3614⟩,⟨⟨(R u24 Z1111 24),(R Z5222 u79 79),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1990,(R (R Z5745 u96 96) u112 112),Z1990,Z1990⟩,⟨Z2979,(R Z6840 u68 68),Z2979,Z2979⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4338 u103 103),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1406,Z5429,Z1406,Z1406⟩,⟨(R u109 Z2325 109),Z6114,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7734 u44 44) u108 108),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4472 u96 96),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 Z1565 29),Z5549,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2589 49),Z6444,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3417⟩,⟨⟨(R u84 Z921 84),(R Z4624 u103 103),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R Z1844 u44 44),(R Z5667 u112 112),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u56 Z2795 56),(R (R Z6636 u44 44) u108 108),(R u56 Z2795 56),(R u56 Z2795 56)⟩,Z3651⟩,⟨⟨(R u24 Z1155 24),(R (R Z5239 u79 79) u103 103),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R u56 Z2044 56),(R Z5793 u103 103),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨Z2999,(R (R (R Z6867 u44 44) u68 68) u108 108),Z2999,Z2999⟩,Z3878⟩⟩,⟨⟨⟨Z194,Z4374,Z194,Z194⟩,⟨(R u84 (R u76 Z1447 76) 84),(R Z5461 u96 96),(R u84 (R u76 Z1447 76) 84),(R u84 (R u76 Z1447 76) 84)⟩,⟨(R u49 Z2494 49),Z6194,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨(R (R Z3232 u47 47) u64 64),(R Z7775 u64 64),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨Z505,(R Z4518 u96 96),Z505,Z505⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5580 u112 112),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u56 Z2634 56),(R Z6530 u64 64),(R u56 Z2634 56),(R u56 Z2634 56)⟩,Z3467⟩,⟨⟨(R u84 Z970 84),(R Z4674 u112 112),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R u109 Z1906 109),Z5706,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u56 (R u24 Z2850 24) 56),Z6667,(R u56 (R u24 Z2850 24) 56),(R u56 (R u24 Z2850 24) 56)⟩,Z3719⟩,⟨⟨(R u24 (R (R Z1222 u8 8) u20 20) 24),(R (R Z5259 u79 79) u96 96),(R u24 (R (R Z1222 u8 8) u20 20) 24),(R u24 (R (R Z1222 u8 8) u20 20) 24)⟩,⟨Z2146,(R Z5854 u112 112),Z2146,Z2146⟩,⟨Z3032,(R Z7144 u64 64),Z3032,Z3032⟩,(R Z4194 u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4202 u79 79),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u93 Z1286 93),(R (R Z5265 u79 79) u96 96),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2161 u46 46),(R Z5868 u112 112),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3038,(R (R Z7250 u44 44) u108 108),Z3038,Z3038⟩⟩,⟨⟨(R u1 Z207 1),Z4381,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u76 Z1455 76),(R Z5468 u112 112),(R u76 Z1455 76),(R u76 Z1455 76)⟩,⟨(R u49 Z2505 49),Z6210,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3243,(R (R Z7780 u44 44) u108 108),Z3243,Z3243⟩⟩,⟨⟨Z528,(R (R Z4524 u96 96) u103 103),Z528,Z528⟩,⟨Z1734,Z5588,Z1734,Z1734⟩,⟨(R u84 Z2664 84),(R (R Z6543 u44 44) u108 108),(R u84 Z2664 84),(R u84 Z2664 84)⟩,Z3495⟩,⟨⟨Z981,Z4688,Z981,Z981⟩,⟨Z1936,(R (R Z5712 u96 96) u112 112),Z1936,Z1936⟩,⟨Z2893,Z6682,Z2893,Z2893⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4230 u79 79),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1332,(R (R Z5285 u79 79) u103 103),Z1332,Z1332⟩,⟨(R (R Z2211 u44 44) u47 47),(R Z6010 u68 68),(R (R Z2211 u44 44) u47 47),(R (R Z2211 u44 44) u47 47)⟩,⟨(R (R Z3073 u44 44) u64 64),Z7527,(R (R Z3073 u44 44) u64 64),(R (R Z3073 u44 44) u64 64)⟩⟩,⟨⟨(R u72 Z289 72),Z4420,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨(R u93 Z1492 93),(R Z5502 u112 112),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2522,(R Z6290 u64 64),Z2522,Z2522⟩,⟨Z3319,(R (R Z7830 u44 44) u108 108),Z3319,Z3319⟩⟩,⟨⟨(R u80 (R u76 Z603 76) 80),(R Z4544 u96 96),(R u80 (R u76 Z603 76) 80),(R u80 (R u76 Z603 76) 80)⟩,⟨Z1771,Z5608,Z1771,Z1771⟩,⟨Z2734,(R (R Z6575 u44 44) u108 108),Z2734,Z2734⟩,Z3570⟩,⟨⟨(R u93 Z1076 93),(R Z5210 u79 79),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1969,(R (R Z5731 u96 96) u103 103),Z1969,Z1969⟩,⟨Z2962,(R Z6766 u68 68),Z2962,Z2962⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4317,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1369,(R Z5312 u79 79),Z1369,Z1369⟩,⟨(R u109 Z2314 109),Z6078,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3100,(R Z7696 u64 64),Z3100,Z3100⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),(R Z4451 u112 112),(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨(R u29 Z1509 29),(R Z5533 u96 96),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2554 113),Z6414,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3355⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4584,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1819,(R Z5653 u96 96),Z1819,Z1819⟩,⟨(R Z2781 u120 120),Z6614,(R Z2781 u120 120),(R Z2781 u120 120)⟩,Z3619⟩,⟨⟨Z1141,(R (R Z5227 u79 79) u103 103),Z1141,Z1141⟩,⟨(R Z2001 u47 47),(R Z5753 u103 103),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨Z2987,(R (R Z6847 u64 64) u68 68),Z2987,Z2987⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4348,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1411,(R Z5438 u112 112),Z1411,Z1411⟩,⟨(R u109 Z2363 109),Z6138,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3195,(R (R Z7741 u44 44) u108 108),Z3195,Z3195⟩⟩,⟨⟨(R u14 Z466 14),Z4492,(R u14 Z466 14),(R u14 Z466 14)⟩,⟨(R u93 Z1590 93),Z5557,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2604 113),Z6498,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3451⟩,⟨⟨Z926,(R Z4648 u103 103),Z926,Z926⟩,⟨(R (R Z1866 u68 68) u108 108),Z5677,(R (R Z1866 u68 68) u108 108),(R (R Z1866 u68 68) u108 108)⟩,⟨Z2828,(R (R Z6643 u44 44) u108 108),Z2828,Z2828⟩,Z3677⟩,⟨⟨Z1193,(R Z5246 u79 79),Z1193,Z1193⟩,⟨(R u45 Z2084 45),(R Z5810 u112 112),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z3009,(R Z6931 u64 64),Z3009,Z3009⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4207 u79 79),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u93 Z1299 93),(R (R Z5269 u79 79) u103 103),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R Z2183 u108 108),(R Z5980 u68 68),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3044,(R (R Z7275 u44 44) u108 108),Z3044,Z3044⟩⟩,⟨⟨Z247,Z4388,Z247,Z247⟩,⟨(R u29 Z1472 29),Z5478,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u113 Z2509 113),Z6244,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3258,(R Z7795 u64 64),Z3258,Z3258⟩⟩,⟨⟨(R Z533 u12 12),(R Z4528 u96 96),(R Z533 u12 12),(R Z533 u12 12)⟩,⟨Z1749,(R Z5593 u112 112),Z1749,Z1749⟩,⟨(R u84 Z2674 84),Z6552,(R u84 Z2674 84),(R u84 Z2674 84)⟩,Z3505⟩,⟨⟨(R u84 Z1019 84),(R Z4699 u112 112),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R Z1945 u46 46),(R (R Z5717 u96 96) u103 103),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u113 Z2928 113),Z6692,(R u113 Z2928 113),(R u113 Z2928 113)⟩,Z3759⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4235 u79 79) u112 112),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1353,(R (R Z5291 u79 79) u103 103),Z1353,Z1353⟩,⟨Z2234,(R Z6024 u68 68),Z2234,Z2234⟩,⟨(R (R Z3078 u44 44) u64 64),(R (R Z7532 u44 44) u108 108),(R (R Z3078 u44 44) u64 64),(R (R Z3078 u44 44) u64 64)⟩⟩,⟨⟨Z314,(R Z4425 u96 96),Z314,Z314⟩,⟨(R u93 Z1496 93),(R Z5516 u112 112),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2526 49),Z6366,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3325⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),(R Z4548 u96 96),(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨Z1787,Z5616,Z1787,Z1787⟩,⟨(R u56 Z2745 56),Z6582,(R u56 Z2745 56),(R u56 Z2745 56)⟩,Z3582⟩,⟨⟨Z1091,(R (R Z5214 u79 79) u103 103),Z1091,Z1091⟩,⟨Z1974,(R Z5736 u96 96),Z1974,Z1974⟩,⟨Z2969,(R (R (R Z6799 u44 44) u68 68) u108 108),Z2969,Z2969⟩,Z3826⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4325 u96 96),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1382,Z5421,Z1382,Z1382⟩,⟨(R u109 Z2318 109),Z6090,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R Z3104 u108 108),(R (R Z7705 u44 44) u108 108),(R Z3104 u108 108),(R Z3104 u108 108)⟩⟩,⟨⟨(R (R u72 (R Z402 u68 68) 72) u88 88),Z4462,(R (R u72 (R Z402 u68 68) 72) u88 88),(R (R u72 (R Z402 u68 68) 72) u88 88)⟩,⟨(R u93 Z1535 93),(R (R Z5537 u96 96) u112 112),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2558 113),(R (R Z6424 u44 44) u108 108),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3373⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4600,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1828,(R Z5657 u96 96),Z1828,Z1828⟩,⟨Z2785,Z6624,Z2785,Z2785⟩,Z3635⟩,⟨⟨(R Z1145 u88 88),(R Z5232 u79 79),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2032,(R Z5765 u103 103),Z2032,Z2032⟩,⟨Z2991,(R Z6859 u68 68),Z2991,Z2991⟩,Z3866⟩⟩,⟨⟨⟨(R Z139 u68 68),(R Z4352 u112 112),(R Z139 u68 68),(R Z139 u68 68)⟩,⟨Z1420,Z5451,Z1420,Z1420⟩,⟨(R (R (R (R Z2457 u16 16) u44 44) u46 46) u47 47),Z6154,(R (R (R (R Z2457 u16 16) u44 44) u46 46) u47 47),(R (R (R (R Z2457 u16 16) u44 44) u46 46) u47 47)⟩,⟨Z3201,(R (R Z7750 u44 44) u108 108),Z3201,Z3201⟩⟩,⟨⟨(R Z483 u12 12),Z4501,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1659,(R Z5564 u103 103),Z1659,Z1659⟩,⟨(R u113 Z2614 113),(R (R Z6507 u44 44) u108 108),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3456⟩,⟨⟨Z936,(R Z4655 u112 112),Z936,Z936⟩,⟨(R (R Z1870 u68 68) u108 108),(R Z5688 u112 112),(R (R Z1870 u68 68) u108 108),(R (R Z1870 u68 68) u108 108)⟩,⟨(R (R Z2836 u103 103) u120 120),(R (R (R Z6650 u44 44) u64 64) u108 108),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩,Z3703⟩,⟨⟨(R Z1198 u88 88),(R (R Z5250 u79 79) u103 103),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u109 Z2116 109),(R (R Z5830 u103 103) u112 112),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z3023,(R Z7008 u64 64),Z3023,Z3023⟩,Z3914⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4211 u79 79) u96 96),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1321,(R Z5275 u79 79),Z1321,Z1321⟩,⟨Z2187,(R Z5996 u68 68),Z2187,Z2187⟩,⟨Z3049,Z7323,Z3049,Z3049⟩⟩,⟨⟨(R u14 Z265 14),(R Z4403 u112 112),(R u14 Z265 14),(R u14 Z265 14)⟩,⟨(R u93 Z1484 93),(R Z5486 u103 103),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2513 113),Z6258,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3263,(R (R Z7801 u44 44) u108 108),Z3263,Z3263⟩⟩,⟨⟨(R u76 Z542 76),(R Z4532 u96 96),(R u76 Z542 76),(R u76 Z542 76)⟩,⟨Z1755,(R Z5599 u96 96),Z1755,Z1755⟩,⟨(R u49 Z2694 49),Z6560,(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3536⟩,⟨⟨(R (R u84 (R Z1038 u68 68) 84) u88 88),(R Z4704 u112 112),(R (R u84 (R Z1038 u68 68) 84) u88 88),(R (R u84 (R Z1038 u68 68) 84) u88 88)⟩,⟨(R Z1950 u46 46),(R Z5722 u96 96),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨Z2946,(R Z6700 u64 64),Z2946,Z2946⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4244 u79 79),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1357,(R Z5297 u79 79),Z1357,Z1357⟩,⟨(R Z2238 u108 108),Z6046,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3083,(R Z7566 u64 64),Z3083,Z3083⟩⟩,⟨⟨Z318,Z4432,Z318,Z318⟩,⟨(R u29 Z1501 29),(R Z5524 u103 103),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2530 49),Z6382,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3333⟩,⟨⟨Z741,(R Z4552 u96 96),Z741,Z741⟩,⟨Z1799,(R Z5629 u103 103),Z1799,Z1799⟩,⟨(R u56 Z2750 56),Z6590,(R u56 Z2750 56),(R u56 Z2750 56)⟩,Z3593⟩,⟨⟨Z1105,(R Z5219 u79 79),Z1105,Z1105⟩,⟨Z1984,(R Z5741 u96 96),Z1984,Z1984⟩,⟨Z2975,(R (R Z6817 u64 64) u68 68),Z2975,Z2975⟩,Z3843⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4332,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1396,Z5425,Z1396,Z1396⟩,⟨(R u109 Z2322 109),(R Z6100 u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R Z7726 u64 64),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R u1 Z420 1),(R Z4469 u96 96),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u29 Z1556 29),Z5542,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2579 49),Z6436,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3386⟩,⟨⟨(R Z906 u20 20),(R Z4604 u112 112),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1837,(R Z5662 u96 96),Z1837,Z1837⟩,⟨(R u56 Z2790 56),(R (R Z6632 u44 44) u108 108),(R u56 Z2790 56),(R u56 Z2790 56)⟩,Z3644⟩,⟨⟨(R u24 Z1149 24),(R (R Z5236 u79 79) u96 96),(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨(R u56 Z2038 56),Z5786,(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨Z2996,(R (R (R Z6864 u44 44) u68 68) u108 108),Z2996,Z2996⟩,Z3875⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z4362,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨(R u84 Z1441 84),(R Z5457 u96 96),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u49 Z2490 49),(R Z6168 u64 64),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3208,(R Z7762 u64 64),Z3208,Z3208⟩⟩,⟨⟨(R u76 Z499 76),(R Z4513 u96 96),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5575,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2626,Z6520,Z2626,Z2626⟩,Z3463⟩,⟨⟨(R u84 Z967 84),Z4666,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u45 Z1886 45),(R Z5700 u112 112),(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R u56 Z2843 56),Z6658,(R u56 Z2843 56),(R u56 Z2843 56)⟩,Z3710⟩,⟨⟨(R u56 (R u24 Z1205 24) 56),(R Z5256 u79 79),(R u56 (R u24 Z1205 24) 56),(R u56 (R u24 Z1205 24) 56)⟩,⟨Z2136,(R Z5844 u112 112),Z2136,Z2136⟩,⟨Z3029,(R (R Z7121 u44 44) u108 108),Z3029,Z3029⟩,Z3950⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4224 u79 79) u103 103),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1327,(R (R Z5280 u79 79) u112 112),Z1327,Z1327⟩,⟨Z2204,(R (R (R Z6003 u44 44) u68 68) u108 108),Z2204,Z2204⟩,⟨Z3054,(R (R (R Z7382 u44 44) u64 64) u108 108),Z3054,Z3054⟩⟩,⟨⟨(R u72 Z277 72),Z4412,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨(R u93 Z1488 93),Z5497,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2517 113),Z6270,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R (R (R Z3315 u96 96) u112 112) u120 120),(R Z7816 u64 64),(R (R (R Z3315 u96 96) u112 112) u120 120),(R (R (R Z3315 u96 96) u112 112) u120 120)⟩⟩,⟨⟨(R Z564 u79 79),(R (R Z4536 u96 96) u112 112),(R Z564 u79 79),(R Z564 u79 79)⟩,⟨Z1762,(R (R Z5603 u96 96) u112 112),Z1762,Z1762⟩,⟨(R u113 Z2714 113),(R Z6568 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3560⟩,⟨⟨Z1042,Z4727,Z1042,Z1042⟩,⟨Z1962,(R (R Z5726 u96 96) u103 103),Z1962,Z1962⟩,⟨Z2952,(R Z6710 u64 64),Z2952,Z2952⟩,Z3773⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4252 u79 79),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1362,(R (R Z5305 u79 79) u112 112),Z1362,Z1362⟩,⟨(R u45 Z2306 45),Z6066,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3091,(R Z7604 u64 64),Z3091,Z3091⟩⟩,⟨⟨(R Z323 u8 8),Z4443,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u29 Z1505 29),Z5529,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2550 113),(R Z6400 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3341⟩,⟨⟨(R (R Z750 u13 13) u47 47),Z4564,(R (R Z750 u13 13) u47 47),(R (R Z750 u13 13) u47 47)⟩,⟨(R Z1814 u103 103),(R Z5645 u112 112),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2770,(R Z6600 u64 64),Z2770,Z2770⟩,Z3615⟩,⟨⟨Z1114,(R Z5223 u79 79),Z1114,Z1114⟩,⟨Z1993,(R (R Z5746 u96 96) u112 112),Z1993,Z1993⟩,⟨Z2983,(R (R (R Z6841 u44 44) u68 68) u108 108),Z2983,Z2983⟩,Z3855⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4340 u103 103),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1407,Z5430,Z1407,Z1407⟩,⟨(R u109 Z2326 109),Z6118,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7736,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u65 Z452 65),Z4476,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u29 Z1566 29),Z5550,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2590 49),(R Z6446 u64 64),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3418⟩,⟨⟨(R u84 Z922 84),(R Z4628 u103 103),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1845,Z5669,Z1845,Z1845⟩,⟨(R u56 Z2796 56),(R (R Z6638 u44 44) u108 108),(R u56 Z2796 56),(R u56 Z2796 56)⟩,Z3656⟩,⟨⟨(R u24 Z1158 24),(R Z5240 u79 79),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u56 Z2047 56),(R Z5797 u112 112),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z3000,(R (R (R (R Z6868 u44 44) u64 64) u68 68) u108 108),Z3000,Z3000⟩,Z3879⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4376,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u84 Z1448 84),(R Z5462 u96 96),(R u84 Z1448 84),(R u84 Z1448 84)⟩,⟨(R u49 Z2496 49),Z6196,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨(R (R Z3234 u47 47) u64 64),(R (R Z7776 u44 44) u108 108),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨(R Z510 u78 78),(R Z4520 u96 96),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5584,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u56 Z2645 56),Z6534,(R u56 Z2645 56),(R u56 Z2645 56)⟩,Z3488⟩,⟨⟨(R u84 Z971 84),(R Z4675 u112 112),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R u109 Z1917 109),(R Z5708 u96 96),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u56 (R u24 Z2853 24) 56),Z6674,(R u56 (R u24 Z2853 24) 56),(R u56 (R u24 Z2853 24) 56)⟩,Z3724⟩,⟨⟨Z1254,(R (R (R Z5260 u79 79) u96 96) u103 103),Z1254,Z1254⟩,⟨Z2156,(R Z5855 u112 112),Z2156,Z2156⟩,⟨Z3033,(R (R Z7145 u44 44) u108 108),Z3033,Z3033⟩,(R Z4196 u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4203 u79 79),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u93 Z1287 93),(R (R Z5266 u79 79) u96 96),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2171,Z5899,Z2171,Z2171⟩,⟨Z3041,(R Z7256 u64 64),Z3041,Z3041⟩⟩,⟨⟨(R u65 Z221 65),Z4382,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u84 (R u76 Z1459 76) 84),(R Z5473 u103 103),(R u84 (R u76 Z1459 76) 84),(R u84 (R u76 Z1459 76) 84)⟩,⟨(R u113 Z2506 113),Z6218,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3245,(R (R (R Z7781 u44 44) u64 64) u108 108),Z3245,Z3245⟩⟩,⟨⟨Z529,(R Z4525 u96 96),Z529,Z529⟩,⟨Z1735,Z5589,Z1735,Z1735⟩,⟨Z2668,(R (R Z6544 u44 44) u108 108),Z2668,Z2668⟩,Z3498⟩,⟨⟨Z982,Z4691,Z982,Z982⟩,⟨Z1937,(R Z5714 u96 96),Z1937,Z1937⟩,⟨(R u49 Z2895 49),(R Z6686 u64 64),(R u49 Z2895 49),(R u49 Z2895 49)⟩,Z3741⟩⟩,⟨⟨⟨Z35,(R Z4231 u79 79),Z35,Z35⟩,⟨Z1342,(R (R (R Z5287 u79 79) u103 103) u112 112),Z1342,Z1342⟩,⟨(R (R Z2212 u44 44) u47 47),(R Z6014 u68 68),(R (R Z2212 u44 44) u47 47),(R (R Z2212 u44 44) u47 47)⟩,⟨(R Z3074 u64 64),Z7528,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z292,Z4421,Z292,Z292⟩,⟨(R u93 Z1493 93),Z5506,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2523 49),Z6350,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3320,(R (R (R Z7831 u44 44) u64 64) u108 108),Z3320,Z3320⟩⟩,⟨⟨(R (R u76 (R Z615 u68 68) 76) u108 108),(R Z4545 u96 96),(R (R u76 (R Z615 u68 68) 76) u108 108),(R (R u76 (R Z615 u68 68) 76) u108 108)⟩,⟨Z1773,(R Z5612 u112 112),Z1773,Z1773⟩,⟨(R u56 Z2736 56),(R (R Z6576 u44 44) u108 108),(R u56 Z2736 56),(R u56 Z2736 56)⟩,Z3572⟩,⟨⟨(R u93 Z1077 93),(R (R Z5211 u79 79) u96 96),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1971,(R Z5732 u96 96),Z1971,Z1971⟩,⟨Z2965,(R Z6770 u68 68),Z2965,Z2965⟩,Z3801⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4318,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1370,Z5418,Z1370,Z1370⟩,⟨(R u109 Z2315 109),Z6082,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3101 u108 108),Z7697,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨(R u72 Z383 72),(R Z4452 u112 112),(R u72 Z383 72),(R u72 Z383 72)⟩,⟨(R u29 (R u14 Z1510 14) 29),(R (R Z5534 u96 96) u103 103),(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u113 Z2555 113),Z6416,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3357⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4588,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1821,(R Z5654 u96 96),Z1821,Z1821⟩,⟨(R Z2782 u120 120),Z6616,(R Z2782 u120 120),(R Z2782 u120 120)⟩,Z3620⟩,⟨⟨(R Z1142 u88 88),(R Z5228 u79 79),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R Z2002 u47 47),Z5758,(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨Z2988,(R (R (R Z6849 u44 44) u68 68) u108 108),Z2988,Z2988⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4349 u112 112),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1413,Z5441,Z1413,Z1413⟩,⟨(R (R Z2381 u78 78) u112 112),(R (R Z6142 u44 44) u108 108),(R (R Z2381 u78 78) u112 112),(R (R Z2381 u78 78) u112 112)⟩,⟨Z3196,(R Z7747 u64 64),Z3196,Z3196⟩⟩,⟨⟨(R u14 Z476 14),(R Z4494 u112 112),(R u14 Z476 14),(R u14 Z476 14)⟩,⟨(R u93 Z1592 93),Z5558,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2605 113),Z6500,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3452⟩,⟨⟨Z927,Z4651,Z927,Z927⟩,⟨(R Z1867 u68 68),(R (R Z5682 u103 103) u112 112),(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨Z2831,(R (R Z6644 u44 44) u108 108),Z2831,Z2831⟩,Z3679⟩,⟨⟨(R Z1195 u88 88),(R (R Z5247 u79 79) u96 96),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2107,(R (R Z5818 u103 103) u112 112),Z2107,Z2107⟩,⟨Z3018,Z6951,Z3018,Z3018⟩,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4208 u79 79),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1304,(R Z5270 u79 79),Z1304,Z1304⟩,⟨(R Z2184 u108 108),(R Z5990 u68 68),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3046,(R (R (R Z7277 u44 44) u64 64) u108 108),Z3046,Z3046⟩⟩,⟨⟨(R u14 Z255 14),(R Z4392 u103 103),(R u14 Z255 14),(R u14 Z255 14)⟩,⟨(R u29 Z1476 29),Z5479,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u113 Z2510 113),Z6252,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3259,(R (R Z7797 u44 44) u108 108),Z3259,Z3259⟩⟩,⟨⟨(R Z536 u12 12),(R Z4529 u96 96),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1751,Z5596,Z1751,Z1751⟩,⟨(R Z2675 u120 120),Z6554,(R Z2675 u120 120),(R Z2675 u120 120)⟩,Z3506⟩,⟨⟨(R u84 Z1024 84),(R Z4700 u112 112),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R Z1946 u46 46),(R Z5718 u96 96),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u113 Z2934 113),Z6694,(R u113 Z2934 113),(R u113 Z2934 113)⟩,Z3760⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4236 u79 79) u112 112),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1354,(R (R Z5293 u79 79) u112 112),Z1354,Z1354⟩,⟨Z2235,(R (R Z6026 u64 64) u68 68),Z2235,Z2235⟩,⟨Z3079,(R (R Z7539 u44 44) u108 108),Z3079,Z3079⟩⟩,⟨⟨Z315,(R Z4426 u96 96),Z315,Z315⟩,⟨(R u93 Z1497 93),Z5519,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2527 49),Z6368,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3326⟩,⟨⟨(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46),(R Z4549 u96 96),(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46),(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46)⟩,⟨Z1788,(R Z5620 u112 112),Z1788,Z1788⟩,⟨(R u56 Z2746 56),Z6584,(R u56 Z2746 56),(R u56 Z2746 56)⟩,Z3585⟩,⟨⟨Z1095,(R Z5215 u79 79),Z1095,Z1095⟩,⟨Z1975,(R Z5737 u96 96),Z1975,Z1975⟩,⟨Z2970,(R Z6807 u68 68),Z2970,Z2970⟩,Z3827⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4326 u96 96),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1383,Z5422,Z1383,Z1383⟩,⟨(R u109 Z2319 109),Z6092,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R Z7715 u44 44) u108 108),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z406,Z4464,Z406,Z406⟩,⟨Z1553,(R Z5539 u96 96),Z1553,Z1553⟩,⟨Z2575,Z6426,Z2575,Z2575⟩,Z3375⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4601 u112 112),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1830,(R (R Z5658 u96 96) u112 112),Z1830,Z1830⟩,⟨(R Z2786 u120 120),(R Z6626 u64 64),(R Z2786 u120 120),(R Z2786 u120 120)⟩,Z3639⟩,⟨⟨Z1146,(R Z5233 u79 79),Z1146,Z1146⟩,⟨(R u56 Z2033 56),Z5776,(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨Z2993,(R Z6861 u68 68),Z2993,Z2993⟩,Z3868⟩⟩,⟨⟨⟨(R (R (R Z162 u8 8) u12 12) u20 20),Z4358,(R (R (R Z162 u8 8) u12 12) u20 20),(R (R (R Z162 u8 8) u12 12) u20 20)⟩,⟨Z1426,Z5452,Z1426,Z1426⟩,⟨(R (R (R (R (R Z2458 u16 16) u44 44) u46 46) u47 47) u64 64),Z6156,(R (R (R (R (R Z2458 u16 16) u44 44) u46 46) u47 47) u64 64),(R (R (R (R (R Z2458 u16 16) u44 44) u46 46) u47 47) u64 64)⟩,⟨Z3205,(R (R Z7751 u44 44) u108 108),Z3205,Z3205⟩⟩,⟨⟨(R u76 Z488 76),Z4502,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5567 u112 112),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2615 113),(R (R Z6508 u44 44) u108 108),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3458⟩,⟨⟨(R Z957 u20 20),(R Z4656 u112 112),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1871,Z5690,Z1871,Z1871⟩,⟨(R (R Z2837 u103 103) u120 120),(R (R (R Z6651 u44 44) u64 64) u108 108),(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩,Z3706⟩,⟨⟨(R Z1199 u88 88),(R Z5251 u79 79),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u109 Z2121 109),(R (R Z5831 u103 103) u112 112),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z3025,(R (R Z7017 u44 44) u108 108),Z3025,Z3025⟩,Z3922⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4212 u79 79) u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1322,(R Z5276 u79 79),Z1322,Z1322⟩,⟨(R Z2188 u108 108),(R Z5998 u68 68),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3050,(R Z7352 u64 64),Z3050,Z3050⟩⟩,⟨⟨(R u14 Z267 14),(R Z4404 u112 112),(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R u93 Z1485 93),(R Z5489 u112 112),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2514 113),Z6262,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3291,(R (R (R Z7802 u44 44) u64 64) u108 108),Z3291,Z3291⟩⟩,⟨⟨(R u76 Z546 76),(R (R Z4533 u96 96) u112 112),(R u76 Z546 76),(R u76 Z546 76)⟩,⟨Z1756,(R (R Z5600 u96 96) u103 103),Z1756,Z1756⟩,⟨Z2705,Z6562,Z2705,Z2705⟩,Z3546⟩,⟨⟨(R u84 (R Z1039 u68 68) 84),(R Z4707 u112 112),(R u84 (R Z1039 u68 68) 84),(R u84 (R Z1039 u68 68) 84)⟩,⟨Z1951,(R Z5723 u96 96),Z1951,Z1951⟩,⟨Z2947,Z6702,Z2947,Z2947⟩,Z3764⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4246 u79 79),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1358,(R (R Z5298 u79 79) u112 112),Z1358,Z1358⟩,⟨(R Z2239 u108 108),Z6050,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3085,(R (R Z7590 u44 44) u108 108),Z3085,Z3085⟩⟩,⟨⟨Z319,Z4436,Z319,Z319⟩,⟨(R u29 Z1502 29),Z5525,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2531 49),Z6386,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3335⟩,⟨⟨(R (R (R Z746 u13 13) u16 16) u47 47),Z4553,(R (R (R Z746 u13 13) u16 16) u47 47),(R (R (R Z746 u13 13) u16 16) u47 47)⟩,⟨Z1800,(R Z5633 u112 112),Z1800,Z1800⟩,⟨Z2754,Z6594,Z2754,Z2754⟩,Z3596⟩,⟨⟨(R u24 Z1107 24),(R Z5220 u79 79),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1987,(R Z5742 u96 96),Z1987,Z1987⟩,⟨Z2976,(R (R (R Z6832 u44 44) u68 68) u108 108),Z2976,Z2976⟩,Z3847⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4334,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1400,(R Z5426 u112 112),Z1400,Z1400⟩,⟨(R u109 Z2323 109),Z6102,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7729 u64 64),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u1 Z421 1),(R Z4470 u96 96),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u29 Z1557 29),(R Z5546 u112 112),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2587 49),Z6438,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3412⟩,⟨⟨(R Z907 u20 20),Z4612,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R Z1839 u44 44),Z5663,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u56 Z2791 56),(R (R Z6634 u44 44) u108 108),(R u56 Z2791 56),(R u56 Z2791 56)⟩,Z3645⟩,⟨⟨(R u24 Z1152 24),(R Z5237 u79 79),(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨Z2041,Z5787,Z2041,Z2041⟩,⟨Z2997,(R (R (R Z6865 u44 44) u68 68) u108 108),Z2997,Z2997⟩,Z3876⟩⟩,⟨⟨⟨(R (R (R Z166 u8 8) u12 12) u20 20),Z4364,(R (R (R Z166 u8 8) u12 12) u20 20),(R (R (R Z166 u8 8) u12 12) u20 20)⟩,⟨(R u76 Z1442 76),(R Z5458 u96 96),(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R u49 Z2492 49),Z6178,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3209,(R Z7767 u64 64),Z3209,Z3209⟩⟩,⟨⟨(R u76 Z500 76),(R Z4516 u96 96),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5578 u112 112),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2628,Z6526,Z2628,Z2628⟩,Z3464⟩,⟨⟨(R u84 Z968 84),Z4671,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1894,(R Z5701 u112 112),Z1894,Z1894⟩,⟨(R u56 (R u24 Z2844 24) 56),Z6662,(R u56 (R u24 Z2844 24) 56),(R u56 (R u24 Z2844 24) 56)⟩,Z3715⟩,⟨⟨(R u56 (R u24 Z1210 24) 56),(R Z5257 u79 79),(R u56 (R u24 Z1210 24) 56),(R u56 (R u24 Z1210 24) 56)⟩,⟨Z2144,(R Z5845 u112 112),Z2144,Z2144⟩,⟨Z3030,Z7132,Z3030,Z3030⟩,Z3970⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4226 u79 79),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1328,(R Z5282 u79 79),Z1328,Z1328⟩,⟨Z2205,(R (R (R Z6004 u44 44) u68 68) u108 108),Z2205,Z2205⟩,⟨Z3056,(R Z7391 u64 64),Z3056,Z3056⟩⟩,⟨⟨Z283,Z4413,Z283,Z283⟩,⟨(R u93 Z1489 93),Z5498,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2518 113),Z6278,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R (R (R Z3316 u96 96) u112 112) u120 120),(R (R Z7824 u44 44) u108 108),(R (R (R Z3316 u96 96) u112 112) u120 120),(R (R (R Z3316 u96 96) u112 112) u120 120)⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),(R Z4541 u96 96),(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨Z1763,(R Z5605 u96 96),Z1763,Z1763⟩,⟨(R u113 Z2719 113),Z6570,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3563⟩,⟨⟨(R u29 Z1057 29),Z4728,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1963,(R (R (R Z5727 u96 96) u103 103) u112 112),Z1963,Z1963⟩,⟨Z2958,(R (R Z6730 u64 64) u68 68),Z2958,Z2958⟩,Z3774⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4313,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1363,(R (R Z5306 u79 79) u112 112),Z1363,Z1363⟩,⟨(R u45 Z2309 45),Z6070,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3093,(R (R Z7605 u44 44) u108 108),Z3093,Z3093⟩⟩,⟨⟨(R u72 Z329 72),Z4447,(R u72 Z329 72),(R u72 Z329 72)⟩,⟨(R u29 (R u14 Z1506 14) 29),Z5530,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u113 Z2551 113),Z6406,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3351⟩,⟨⟨Z830,Z4568,Z830,Z830⟩,⟨Z1815,(R Z5646 u112 112),Z1815,Z1815⟩,⟨Z2777,(R (R Z6602 u44 44) u108 108),Z2777,Z2777⟩,Z3616⟩,⟨⟨Z1128,(R (R Z5224 u79 79) u96 96),Z1128,Z1128⟩,⟨Z1996,(R Z5750 u96 96),Z1996,Z1996⟩,⟨Z2984,(R Z6843 u68 68),Z2984,Z2984⟩,Z3856⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4342,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1408,(R Z5432 u96 96),Z1408,Z1408⟩,⟨(R u109 Z2328 109),Z6126,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3158,Z7737,Z3158,Z3158⟩⟩,⟨⟨Z455,Z4487,Z455,Z455⟩,⟨(R u29 Z1567 29),(R Z5551 u103 103),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2591 49),(R Z6448 u64 64),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3424⟩,⟨⟨(R u84 Z923 84),(R (R Z4631 u103 103) u112 112),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1847,Z5670,Z1847,Z1847⟩,⟨(R u56 Z2797 56),(R (R Z6639 u44 44) u108 108),(R u56 Z2797 56),(R u56 Z2797 56)⟩,Z3668⟩,⟨⟨Z1167,(R (R Z5242 u79 79) u112 112),Z1167,Z1167⟩,⟨(R u72 Z2069 72),(R Z5802 u112 112),(R u72 Z2069 72),(R u72 Z2069 72)⟩,⟨Z3005,(R (R Z6877 u64 64) u68 68),Z3005,Z3005⟩,Z3880⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4377 u96 96),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u76 Z1449 76),(R Z5463 u96 96),(R u76 Z1449 76),(R u76 Z1449 76)⟩,⟨(R u49 Z2497 49),Z6198,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨(R (R Z3235 u47 47) u64 64),(R (R Z7777 u44 44) u108 108),(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨Z512,(R (R Z4521 u96 96) u103 103),Z512,Z512⟩,⟨Z1712,Z5585,Z1712,Z1712⟩,⟨(R Z2652 u20 20),Z6536,(R Z2652 u20 20),(R Z2652 u20 20)⟩,Z3489⟩,⟨⟨(R u84 Z972 84),(R Z4676 u112 112),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R Z1920 u103 103),(R (R Z5709 u96 96) u103 103),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u56 (R u24 Z2856 24) 56),Z6676,(R u56 (R u24 Z2856 24) 56),(R u56 (R u24 Z2856 24) 56)⟩,Z3733⟩,⟨⟨(R u29 Z1255 29),(R (R Z5261 u79 79) u96 96),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R (R Z2157 u44 44) u46 46),(R Z5856 u112 112),(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨Z3034,(R (R Z7153 u44 44) u108 108),Z3034,Z3034⟩,(R Z4197 u79 79)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30582 ok30582)
