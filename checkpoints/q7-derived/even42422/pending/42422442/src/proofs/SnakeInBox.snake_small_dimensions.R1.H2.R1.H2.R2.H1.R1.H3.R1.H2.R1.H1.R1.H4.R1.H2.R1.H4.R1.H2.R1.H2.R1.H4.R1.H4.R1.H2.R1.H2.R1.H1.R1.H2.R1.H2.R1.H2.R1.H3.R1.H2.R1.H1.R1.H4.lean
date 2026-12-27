import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
private def s35798 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3440927) (lf 8560181059691454447664) (lf 57349)) (node (lf 101715094462601) (lf 1008913531129298998) (lf 101715094462601) (lf 101715094462601)) (node (lf 1564861) (lf 7896017198347805163550) (lf 1564861) (lf 1564861)) (node (lf 1827027) (lf 1044949473161969744) (lf 1827027) (lf 1827027))) (node (node (lf 40133852274697) (lf 3539279) (lf 1153052360450097232) (lf 40133852274697)) (node (lf 10846928735012479320070) (lf 6715317483540607893520) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1630403) (lf 8265105211006091182126) (lf 1630403) (lf 1630403)) (node (lf 1597603) (lf 8707908112678497615880) (lf 1597603) (lf 1597603))) (node (node (lf 96216999387271) (lf 79169938022416) (lf 96216999387271) (lf 96216999387271)) (node (lf 61026049777679) (lf 6641530511643681980440) (lf 61026049777679) (lf 61026049777679)) (node (lf 1044949476249731208) (lf 1008916274136858696) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 7449731119) (lf 91269531746326) (lf 7449731119) (lf 7449731119))) (node (node (lf 117108257235091) (lf 783715955963707422) (lf 117108257235091) (lf 117108257235091)) (node (lf 134702591025301) (lf 711654508132024348) (lf 134702591025301) (lf 134702591025301)) (node (lf 7852433491) (lf 747682760361295894) (lf 7852433491) (lf 7852433491)) (node (lf 974905) (lf 114362497499206) (lf 974905) (lf 974905)))) (node (node (node (lf 1335443) (lf 3359023) (lf 1153055656837546032) (lf 1335443)) (node (lf 1269899) (lf 109962102161480) (lf 1269899) (lf 1269899)) (node (lf 499765) (lf 900806792127774750) (lf 499765) (lf 499765)) (node (lf 761885) (lf 82472499068936) (lf 761885) (lf 761885))) (node (node (lf 110511187370117) (lf 3539297) (lf 110511187370117) (lf 110511187370117)) (node (lf 12416508041) (lf 8264852992934283558928) (lf 12416508041) (lf 12416508041)) (node (lf 1026937276495052932) (lf 7896107282434980642868) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15906676901) (lf 7231952416195958210572) (lf 15906676901) (lf 15906676901))) (node (node (lf 44533509398543) (lf 783715955561054232) (lf 44533509398543) (lf 44533509398543)) (node (lf 8781505959783715618958) (lf 7895918115857467949080) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 100344827939107644646129676) (lf 792718755695558664) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1657385143260282928) (lf 7674737329858134196246) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 7822230218758660702340) (lf 963857187447791646) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 93696104730989123407855654) (lf 7379508363183486566428) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 990909030104334484) (lf 13959913552) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 140753999085790) (lf 135255500439656) (lf 140753999085790) (lf 140753999085790)))) (node (node (node (lf 11074084997) (lf 3522871) (lf 8707755023276515573828) (lf 11074084997)) (node (lf 105014031999119) (lf 123156241842252) (lf 105014031999119) (lf 105014031999119)) (node (lf 12953575599) (lf 810743595539005486) (lf 12953575599) (lf 12953575599)) (node (lf 14967038111) (lf 7231871349203642138632) (lf 14967038111) (lf 14967038111))) (node (node (lf 7453250302387237781643) (lf 3539321) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1044936280432230536) (lf 7896017190651223769104) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 57729259987013) (lf 8265006136212335362102) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638257831) (lf 134149948997646) (lf 15638257831) (lf 15638257831))) (node (node (lf 792713258540826760) (lf 954870333587488792) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 12953460881) (lf 7896017195049270280216) (lf 12953460881) (lf 12953460881)) (node (lf 5436465229) (lf 828747552983023628) (lf 5436465229) (lf 5436465229)) (node (lf 7852679221) (lf 127554489745446) (lf 7852679221) (lf 7852679221))) (node (node (lf 87421443301511) (lf 954858789453594670) (lf 87421443301511) (lf 87421443301511)) (node (lf 9076653868811560468630) (lf 7822284264148849655836) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 135804653068487) (lf 1098968479434702884) (lf 135804653068487) (lf 135804653068487)) (node (lf 3416479) (lf 8560181053094384680996) (lf 3416479) (lf 3416479)))) (node (node (node (lf 4764852231) (lf 3342661) (lf 8707800060372300988486) (lf 4764852231)) (node (lf 1351717) (lf 1008923977362178134) (lf 1351717) (lf 1351717)) (node (lf 141300197744825) (lf 7896071250339426730030) (lf 141300197744825) (lf 141300197744825)) (node (lf 843843) (lf 8781532959386884407304) (lf 843843) (lf 843843))) (node (node (lf 17043571204107) (lf 878285499884830736) (lf 17043571204107) (lf 17043571204107)) (node (lf 15906349221) (lf 900799095546380304) (lf 15906349221) (lf 15906349221)) (node (lf 57729796874249) (lf 105558351380544) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906726091) (lf 90169885884436) (lf 15906726091) (lf 15906726091))) (node (node (lf 14161436819) (lf 900827138327379996) (lf 14161436819) (lf 14161436819)) (node (lf 31339638464533) (lf 8265042148516679974936) (lf 31339638464533) (lf 31339638464533)) (node (lf 14027391120) (lf 882790748645785614) (lf 14027391120) (lf 14027391120)) (node (lf 2023543) (lf 108863999754296) (lf 2023543) (lf 2023543))) (node (node (lf 7896026202252887867526) (lf 954862082686615587) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 106115288719513) (lf 8265105201110486532124) (lf 106115288719513) (lf 106115288719513)) (node (lf 6510256153) (lf 140749300785200) (lf 6510256153) (lf 6510256153)) (node (lf 3408145) (lf 9076734924254977064998) (lf 3408145) (lf 3408145))))) (node (node (node (node (lf 1106053) (lf 3178789) (lf 9076689893756261417008) (lf 1106053)) (node (lf 101165338640532) (lf 105558217089088) (lf 101165338640532) (lf 101165338640532)) (node (lf 1564851) (lf 819741998700740638) (lf 1564851) (lf 1564851)) (node (lf 1728667) (lf 140753058881640) (lf 1728667) (lf 1728667))) (node (node (lf 9740205143286557491204) (lf 3359067) (lf 1153055660595642472) (lf 9740205143286557491204)) (node (lf 88859811120685952352403462) (lf 702640711941718032) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 46734412161093) (lf 7822239241346715402292) (lf 46734412161093) (lf 46734412161093)) (node (lf 7047258149) (lf 78074720927756) (lf 7047258149) (lf 7047258149))) (node (node (lf 6420178585566483398790) (lf 954852740864573456) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 91277957943850287122169870) (lf 702645109854011416) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 15772246155) (lf 117653516173388) (lf 15772246155) (lf 15772246155)) (node (lf 7449976937) (lf 114359276273686) (lf 7449976937) (lf 7449976937))) (node (node (lf 99516339658901) (lf 819741998096760862) (lf 99516339658901) (lf 99516339658901)) (node (lf 9002857885867424759956) (lf 8264852999531353325596) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 5704818709) (lf 936833944711200790) (lf 5704818709) (lf 5704818709)) (node (lf 1693418338862825528) (lf 134153707094086) (lf 1693418338862825528) (lf 1693418338862825528)))) (node (node (node (lf 872488965) (lf 3522863) (lf 7674737348549831868472) (lf 872488965)) (node (lf 121506572181645) (lf 963880277192015939) (lf 121506572181645) (lf 121506572181645)) (node (lf 12953559197) (lf 86866653708318) (lf 12953559197) (lf 12953559197)) (node (lf 123160135106716) (lf 101164197019656) (lf 123160135106716) (lf 123160135106716))) (node (node (lf 13490069641) (lf 3342691) (lf 13490069641) (lf 13490069641)) (node (lf 15637815461) (lf 7379481334988652527632) (lf 15637815461) (lf 15637815461)) (node (lf 98531217785703672605851654) (lf 963869282075770932) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1892455) (lf 1153049057351761932) (lf 1892455) (lf 1892455))) (node (node (lf 44533509398537) (lf 819744752580083736) (lf 44533509398537) (lf 44533509398537)) (node (lf 4362477615) (lf 7084333434206809341976) (lf 4362477615) (lf 4362477615)) (node (lf 44535523106831) (lf 936833943771676680) (lf 44535523106831) (lf 44535523106831)) (node (lf 7986913395) (lf 107763145932836) (lf 7986913395) (lf 7986913395))) (node (node (lf 30238650343447) (lf 810743601377476654) (lf 30238650343447) (lf 30238650343447)) (node (lf 101717107957911) (lf 7896017197248293535772) (lf 101717107957911) (lf 101717107957911)) (node (lf 1098999269653250196) (lf 15973179502) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 135255903944894) (lf 17181802604) (lf 135255903944894) (lf 135255903944894)))) (node (node (node (lf 13221601413) (lf 3350935) (lf 8560226106682844512324) (lf 13221601413)) (node (lf 999903581552459926) (lf 116561319460942) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12819292319) (lf 8264952088618760306734) (lf 12819292319) (lf 12819292319)) (node (lf 1585320401457348688) (lf 7674638242969750470664) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 42333143965709) (lf 3391869) (lf 42333143965709) (lf 42333143965709)) (node (lf 10994736874783047434250) (lf 819734302119346192) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 44535120453641) (lf 100060793241654) (lf 44535120453641) (lf 44535120453641)) (node (lf 16577781959) (lf 8560081961807954444302) (lf 16577781959) (lf 16577781959))) (node (node (lf 936845489248256136) (lf 1008913529116033048) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 7717953587) (lf 819738700165857304) (lf 7717953587) (lf 7717953587)) (node (lf 6510223439) (lf 1044920335097200652) (lf 6510223439) (lf 6510223439)) (node (lf 7852564533) (lf 17181229094) (lf 7852564533) (lf 7852564533))) (node (node (lf 118207768879239) (lf 1008901984982138926) (lf 118207768879239) (lf 118207768879239)) (node (lf 3825655861) (lf 900805692616146972) (lf 3825655861) (lf 3825655861)) (node (lf 1108007568553951382) (lf 936839992360697894) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3547567) (lf 8560081975002093977638) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9597689991) (lf 3293511) (lf 1153035867104346182) (lf 9597689991)) (node (lf 10773348927598900822020) (lf 6641512492847125954576) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 869299194305118384) (lf 7822320302841473335342) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1990885) (lf 7674737322161552801800) (lf 1990885) (lf 1990885))) (node (node (lf 43433863553039) (lf 734173610343907344) (lf 43433863553039) (lf 43433863553039)) (node (lf 1062952877965000868) (lf 79170072313872) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 110514274869385) (lf 954868679756595264) (lf 110514274869385) (lf 110514274869385)) (node (lf 15772246187) (lf 107762072190996) (lf 15772246187) (lf 15772246187))) (node (node (lf 29139004465171) (lf 89620667285532) (lf 29139004465171) (lf 29139004465171)) (node (lf 93089501971846011145191444) (lf 1008889885857775640) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1728595) (lf 1071941932995690510) (lf 1728595) (lf 1728595)) (node (lf 13798700558169410289718) (lf 130854232637496) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 13745439023113) (lf 1008905279020367907) (lf 13745439023113) (lf 13745439023113)) (node (lf 12416622745) (lf 7379481342685233922078) (lf 12416622745) (lf 12416622745)) (node (lf 794697) (lf 1071957876786708536) (lf 794697) (lf 794697)) (node (lf 3178773) (lf 8781478938181588418608) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 1597573) (lf 3326245) (lf 8781587024572645507120) (lf 1597573)) (node (lf 1269787) (lf 954870336271843392) (lf 1269787) (lf 1269787)) (node (lf 1466523) (lf 8264961087021922041886) (lf 1466523) (lf 1466523)) (node (lf 6510321741) (lf 140753864188020) (lf 6510321741) (lf 6510321741))) (node (node (lf 9731907719) (lf 3490139) (lf 9731907719) (lf 9731907719)) (node (lf 12282290311) (lf 6420178585559972954128) (lf 12282290311) (lf 12282290311)) (node (lf 97926681115943859833552900) (lf 864790089602433076) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7852564517) (lf 107761535320076) (lf 7852564517) (lf 7852564517))) (node (node (lf 783713206245908614) (lf 963849490866397200) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 131403519221903) (lf 6420178589958019465240) (lf 131403519221903) (lf 131403519221903)) (node (lf 44535388872717) (lf 1008923970718318668) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449944113) (lf 135249997512726) (lf 7449944113) (lf 7449944113))) (node (node (lf 117110136316053) (lf 86866519416862) (lf 117110136316053) (lf 117110136316053)) (node (lf 1499191) (lf 7379481341585722294300) (lf 1499191) (lf 1499191)) (node (lf 134704470319301) (lf 140747891458070) (lf 134704470319301) (lf 134704470319301)) (node (lf 208914457788476) (lf 129756331606096) (lf 208914457788476) (lf 208914457788476)))) (node (node (node (lf 1409392645) (lf 3375413) (lf 1153035866164822072) (lf 1409392645)) (node (lf 990895282651873420) (lf 5235114019) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1564735) (lf 954849988058923038) (lf 1564735) (lf 1564735)) (node (lf 6510338079) (lf 127552476479496) (lf 6510338079) (lf 6510338079))) (node (node (lf 1006739467) (lf 3457393) (lf 1006739467) (lf 1006739467)) (node (lf 12416589961) (lf 7895990169053459496976) (lf 12416589961) (lf 12416589961)) (node (lf 1035945575462789314) (lf 1008905279020580916) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7449927751) (lf 96766553096206) (lf 7449927751) (lf 7449927751))) (node (node (lf 79724190736521) (lf 878307490654584856) (lf 79724190736521) (lf 79724190736521)) (node (lf 1450159) (lf 7822203197156533583896) (lf 1450159) (lf 1450159)) (node (lf 61028197523471) (lf 1107970729612066824) (lf 61028197523471) (lf 61028197523471)) (node (lf 16443662547) (lf 130852890460196) (lf 16443662547) (lf 16443662547))) (node (node (lf 47830836371475) (lf 900815593925050414) (lf 47830836371475) (lf 47830836371475)) (node (lf 100617327796375) (lf 819740899189112860) (lf 100617327796375) (lf 100617327796375)) (node (lf 7986667591) (lf 16510050422) (lf 7986667591) (lf 7986667591)) (node (lf 3187075) (lf 135256305746036) (lf 3187075) (lf 3187075)))) (node (node (node (lf 7231862348606289805445) (lf 3473729) (lf 9076734940747651481668) (lf 7231862348606289805445)) (node (lf 303139) (lf 123158389325902) (lf 303139) (lf 303139)) (node (lf 1564831) (lf 819750794927980590) (lf 1564831) (lf 1564831)) (node (lf 123709958095056) (lf 9002803816279254106120) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 9731940491) (lf 3506557) (lf 9731940491) (lf 9731940491)) (node (lf 11745452171) (lf 8264961079325340647440) (lf 11745452171) (lf 11745452171)) (node (lf 5436416069) (lf 1008906378532208694) (lf 5436416069) (lf 5436416069)) (node (lf 860263) (lf 7674728318260832927758) (lf 860263) (lf 860263))) (node (node (lf 5570207763) (lf 783712101566103580) (lf 5570207763) (lf 5570207763)) (node (lf 12148170899) (lf 7379562404179991855128) (lf 12148170899) (lf 12148170899)) (node (lf 6510223437) (lf 140747891376140) (lf 6510223437) (lf 6510223437)) (node (lf 134706483601589) (lf 114361021104176) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 118209782145171) (lf 864790095440904244) (lf 118209782145171) (lf 118209782145171)) (node (lf 35737953542169) (lf 85767142080540) (lf 35737953542169) (lf 35737953542169)) (node (lf 712789) (lf 1107976778201088038) (lf 712789) (lf 712789)) (node (lf 3326217) (lf 7674728331454972461094) (lf 3326217) (lf 3326217)))) (node (node (node (lf 10134610055) (lf 3391821) (lf 1153049061244076102) (lf 10134610055)) (node (lf 1876133) (lf 684626313297985552) (lf 1876133) (lf 1876133)) (node (lf 1153027620231119024) (lf 954858784151928878) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1990887) (lf 9002902895471056437256) (lf 1990887) (lf 1990887))) (node (node (lf 25840603750407) (lf 810737552788455440) (lf 25840603750407) (lf 25840603750407)) (node (lf 1062952877964951692) (lf 954842291477528592) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 128107132035269) (lf 8265096213702441074752) (lf 128107132035269) (lf 128107132035269)) (node (lf 7315742797) (lf 129752305074196) (lf 7315742797) (lf 7315742797))) (node (node (lf 46732801155093) (lf 954848888547205148) (lf 46732801155093) (lf 46732801155093)) (node (lf 101716973740197) (lf 7896161310237346398232) (lf 101716973740197) (lf 101716973740197)) (node (lf 14430150867) (lf 747682760227078164) (lf 14430150867) (lf 14430150867)) (node (lf 16577781943) (lf 108864805060676) (lf 16577781943) (lf 16577781943))) (node (node (lf 1677910025) (lf 864791194952532022) (lf 1677910025) (lf 1677910025)) (node (lf 499763) (lf 7895990176750040891422) (lf 499763) (lf 499763)) (node (lf 761931) (lf 1071964473856475204) (lf 761931) (lf 761931)) (node (lf 3211543) (lf 7674728336952530599984) (lf 3211543) (lf 3211543))))) (node (node (node (node (lf 1597575) (lf 3309863) (lf 8707908134668730171440) (lf 1597575)) (node (lf 221195) (lf 1008911876090257472) (lf 221195) (lf 221195)) (node (lf 4362575925) (lf 7822284265248361283614) (lf 4362575925) (lf 4362575925)) (node (lf 761941) (lf 78074452492296) (lf 761941) (lf 761941))) (node (node (lf 84122371432581) (lf 3408225) (lf 84122371432581) (lf 84122371432581)) (node (lf 11208532105) (lf 7379409277394614468624) (lf 11208532105) (lf 11208532105)) (node (lf 1026937276696404162) (lf 8265006135112823734324) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 15638241477) (lf 134149814779916) (lf 15638241477) (lf 15638241477))) (node (node (lf 26939175854093) (lf 702645109250031640) (lf 26939175854093) (lf 26939175854093)) (node (lf 7010555477762724118670) (lf 7379409281792660979736) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 100344827939109294114947140) (lf 8265105231896812109908) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7315529777) (lf 6789194535126662774806) (lf 7315529777) (lf 7315529777))) (node (node (lf 117110136283269) (lf 107212987547678) (lf 117110136283269) (lf 117110136283269)) (node (lf 65424767508519) (lf 7895990175650529263644) (lf 65424767508519) (lf 65424767508519)) (node (lf 121510330671253) (lf 12349300792) (lf 121510330671253) (lf 121510330671253)) (node (lf 17248936159) (lf 17181573200) (lf 17248936159) (lf 17248936159)))) (node (node (node (lf 4630683653) (lf 3408183) (lf 9076897063737167347768) (lf 4630683653)) (node (lf 10551960965571011592206) (lf 116561319460940) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 4228309039) (lf 8265105202209998159902) (lf 4228309039) (lf 4228309039)) (node (lf 15101321431) (lf 135249057988616) (lf 15101321431) (lf 15101321431))) (node (node (lf 13624254603) (lf 3277175) (lf 13624254603) (lf 13624254603)) (node (lf 828759099600830600) (lf 7379508356586416799760) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 1035945575395639430) (lf 7379562420672666271798) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 6912794663) (lf 114358739402766) (lf 6912794663) (lf 6912794663))) (node (node (lf 114908697059465) (lf 83568118751256) (lf 114908697059465) (lf 114908697059465)) (node (lf 11879702673) (lf 7084360455804573614104) (lf 11879702673) (lf 11879702673)) (node (lf 100949364644900102929465358) (lf 10403020812) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16309182643) (lf 96768163708966) (lf 16309182643) (lf 16309182643))) (node (node (lf 84023517546404981246148614) (lf 95662612439086) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 9076653869361651925158) (lf 8264961085922410414108) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 103367511432038389123694614) (lf 828752501791981604) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3260675) (lf 1153012775078117412) (lf 3260675) (lf 3260675)))) (node (node (node (lf 2617319431) (lf 3178821) (lf 8781713136357328388164) (lf 2617319431)) (node (lf 1351843) (lf 1008922875703066708) (lf 1351843) (lf 1351843)) (node (lf 1441187619047702584) (lf 7379562416274619760686) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 140752589652176) (lf 7305793433487435923464) (lf 140752589652176) (lf 140752589652176))) (node (node (lf 10537279629) (lf 98966985793588) (lf 10537279629) (lf 10537279629)) (node (lf 15906201765) (lf 7822284257551779889168) (lf 15906201765) (lf 15906201765)) (node (lf 4899512329) (lf 900825483825446976) (lf 4899512329) (lf 4899512329)) (node (lf 15638241481) (lf 1153049057485979662) (lf 15638241481) (lf 15638241481))) (node (node (lf 12013707411) (lf 864780749122306076) (lf 12013707411) (lf 12013707411)) (node (lf 16308920467) (lf 7896071238244798824472) (lf 16308920467) (lf 16308920467)) (node (lf 5436416017) (lf 738675560569667598) (lf 5436416017) (lf 5436416017)) (node (lf 134706416484532) (lf 134152230699056) (lf 134706416484532) (lf 134706416484532))) (node (node (lf 118209782145159) (lf 98966985867316) (lf 118209782145159) (lf 118209782145159)) (node (lf 106115288719541) (lf 963856087936253980) (lf 106115288719541) (lf 106115288719541)) (node (lf 5839069209) (lf 936845489918836784) (lf 5839069209) (lf 5839069209)) (node (lf 3293453) (lf 8560226090190170095654) (lf 3293453) (lf 3293453)))) (node (node (node (lf 13355901063) (lf 3359055) (lf 8781695128555888640080) (lf 13355901063)) (node (lf 1368103) (lf 8264825971336519286800) (lf 1368103) (lf 1368103)) (node (lf 581699) (lf 963865983540903982) (lf 581699) (lf 581699)) (node (lf 1925315) (lf 8781587002582412951560) (lf 1925315) (lf 1925315))) (node (node (lf 81605370723237347941498886) (lf 864770297789153296) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 26941189316623) (lf 8265096187314162008080) (lf 26941189316623) (lf 26941189316623)) (node (lf 1044949476249747652) (lf 963880277192048712) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 1957999) (lf 8560181044298291658772) (lf 1957999) (lf 1957999))) (node (node (lf 83418980732527781374738436) (lf 963877533110681628) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 134702322573461) (lf 6641539521041959993372) (lf 134702322573461) (lf 134702322573461)) (node (lf 14430134419) (lf 891797948303196180) (lf 14430134419) (lf 14430134419)) (node (lf 974965) (lf 130855037943876) (lf 974965) (lf 974965))) (node (node (lf 3825410069) (lf 954863187500105782) (lf 3825410069) (lf 3825410069)) (node (lf 516139) (lf 7379508364282998194206) (lf 516139) (lf 516139)) (node (lf 1827037) (lf 1044943975603830854) (lf 1827037) (lf 1827037)) (node (lf 3490077) (lf 9002893910262034235440) (lf 3490077) (lf 3490077)))))) (node (node (node (node (node (lf 548869) (lf 3473695) (lf 8707755012281399296048) (lf 548869)) (node (lf 101715094446217) (lf 900825489529700416) (lf 101715094446217) (lf 101715094446217)) (node (lf 1548467) (lf 8264952079822667284510) (lf 1548467) (lf 1548467)) (node (lf 1827019) (lf 1071971070926241872) (lf 1827019) (lf 1827019))) (node (node (lf 9739988966106397196292) (lf 3342675) (lf 1153055658985029712) (lf 9739988966106397196292)) (node (lf 10847144912193109418018) (lf 7084252365015470014480) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 1663171) (lf 7084369478396991160372) (lf 1663171) (lf 1663171)) (node (lf 8929278100447367282850) (lf 8781695088973470040072) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 96217938927759) (lf 107212048007184) (lf 96217938927759) (lf 96217938927759)) (node (lf 91276186993368266130636814) (lf 6715317487938654404632) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1663051) (lf 8265096218100487585864) (lf 1663051) (lf 1663051)) (node (lf 16040943791) (lf 96767089967126) (lf 16040943791) (lf 16040943791))) (node (node (lf 99516339626131) (lf 810737553727979550) (lf 99516339626131) (lf 99516339626131)) (node (lf 134702322458773) (lf 711654508266242076) (lf 134702322458773) (lf 134702322458773)) (node (lf 64327135158341) (lf 792718756635082774) (lf 64327135158341) (lf 64327135158341)) (node (lf 958569) (lf 127556637229126) (lf 958569) (lf 958569)))) (node (node (node (lf 1597587) (lf 3408175) (lf 7305793459875714990136) (lf 1597587)) (node (lf 1286173) (lf 109956397858883) (lf 1286173) (lf 1286173)) (node (lf 499741) (lf 7822320294045380313118) (lf 499741) (lf 499741)) (node (lf 15101305045) (lf 6789077433839769534472) (lf 15101305045) (lf 15101305045))) (node (node (lf 13490004101) (lf 3162467) (lf 13490004101) (lf 13490004101)) (node (lf 15637880999) (lf 6641611572038928285712) (lf 15637880999) (lf 15637880999)) (node (lf 1630279) (lf 8265042163909842763828) (lf 1630279) (lf 1630279)) (node (lf 16443547845) (lf 7674674273965792755724) (lf 16443547845) (lf 16443547845))) (node (node (lf 26939175837705) (lf 783709902542848024) (lf 26939175837705) (lf 26939175837705)) (node (lf 8781505959233624260750) (lf 8264852997332330070040) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 100344827939109294114897932) (lf 828747552714588168) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1657385142991847472) (lf 9076734915458884042774) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 7822230220957683957892) (lf 963877533244899358) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 93696104730989123407855638) (lf 810733699934355484) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1098999269653364884) (lf 15570526312) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 140753999085758) (lf 17181769832) (lf 140753999085758) (lf 140753999085758)))) (node (node (node (lf 13221568645) (lf 3359035) (lf 8781541999571487998020) (lf 13221568645)) (node (lf 122606218043535) (lf 123151745384515) (lf 122606218043535) (lf 122606218043535)) (node (lf 12953575583) (lf 810743595673223214) (lf 12953575583) (lf 12953575583)) (node (lf 1826975) (lf 7674593206973476683784) (lf 1826975) (lf 1826975))) (node (node (lf 1155085) (lf 3187075) (lf 1155085) (lf 1155085)) (node (lf 1044936280432214152) (lf 8264952072126085890064) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 40136939708425) (lf 900819986133090358) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577847527) (lf 135249460641806) (lf 16577847527) (lf 16577847527))) (node (node (lf 936828446616682632) (lf 963853888912908312) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 12953460881) (lf 8264952076524132401176) (lf 12953460881) (lf 12953460881)) (node (lf 44535523155985) (lf 882790748511567884) (lf 44535523155985) (lf 44535523155985)) (node (lf 7852679221) (lf 129753513033766) (lf 7852679221) (lf 7852679221))) (node (node (lf 100615985504407) (lf 954858784151855150) (lf 100615985504407) (lf 100615985504407)) (node (lf 1515577) (lf 7896071240443822080028) (lf 1515577) (lf 1515577)) (node (lf 135804116066455) (lf 792724804284579878) (lf 135804116066455) (lf 135804116066455)) (node (lf 3449251) (lf 7231916401692590342182) (lf 3449251) (lf 3449251)))) (node (node (node (lf 2617434119) (lf 3162439) (lf 8781587036667273412678) (lf 2617434119)) (node (lf 1315079680977813508) (lf 5756068777307456864272) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 141300197744817) (lf 8265006131814288850990) (lf 141300197744817) (lf 141300197744817)) (node (lf 106994141370981130044981282) (lf 9002893888271801679880) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 17043571204103) (lf 734172510832263184) (lf 17043571204103) (lf 17043571204103)) (node (lf 15906152589) (lf 7822320286348798918672) (lf 15906152589) (lf 15906152589)) (node (lf 7047028745) (lf 954868679756578880) (lf 7047028745) (lf 7047028745)) (node (lf 15906726059) (lf 91269397528596) (lf 15906726059) (lf 15906726059))) (node (node (lf 7748434236364146507923) (lf 89620667269148) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 64325255864357) (lf 83568118824984) (lf 64325255864357) (lf 64325255864357)) (node (lf 15034097808) (lf 891797947900542990) (lf 15034097808) (lf 15034097808)) (node (lf 7986896951) (lf 114361557975096) (lf 7986896951) (lf 7986896951))) (node (node (lf 7896026205551489900678) (lf 954862087988478004) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 12416639129) (lf 6641611579735509680158) (lf 12416639129) (lf 12416639129)) (node (lf 696393) (lf 882806692436803640) (lf 696393) (lf 696393)) (node (lf 3457297) (lf 1153035864956862502) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 1138821) (lf 3195173) (lf 1153030368069730352) (lf 1138821)) (node (lf 828746454143238280) (lf 105564055650368) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1564843) (lf 819741998834958366) (lf 1564843) (lf 1564843)) (node (lf 1663131) (lf 1099009161364930670) (lf 1663131) (lf 1663131))) (node (node (lf 9740205143287027277830) (lf 3391835) (lf 1153056760107286632) (lf 9740205143287027277830)) (node (lf 12282355879) (lf 7822122127965194256400) (lf 12282355879) (lf 12282355879)) (node (lf 55531042086981) (lf 7896026217641687826484) (lf 55531042086981) (lf 55531042086981)) (node (lf 7315693637) (lf 6789041407241773760524) (lf 7315693637) (lf 7315693637))) (node (node (lf 711647915559436422) (lf 954842291477438480) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 91277957943850287122137102) (lf 702645109988229144) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 128656485138570) (lf 123151745400908) (lf 128656485138570) (lf 128656485138570)) (node (lf 7449976913) (lf 127553416003606) (lf 7449976913) (lf 7449976913))) (node (node (lf 117108525703317) (lf 864780749256523806) (lf 117108525703317) (lf 117108525703317)) (node (lf 9002839869819446395028) (lf 6641611578635998052380) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 7852433429) (lf 1044920335768289302) (lf 7852433429) (lf 7852433429)) (node (lf 208914994790492) (lf 135253218738246) (lf 208914994790492) (lf 208914994790492)))) (node (node (node (lf 1409359877) (lf 3244337) (lf 8707800052675719594040) (lf 1409359877)) (node (lf 846763051944411276) (lf 1008916274136809507) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1548469) (lf 954849988058906654) (lf 1548469) (lf 1548469)) (node (lf 1826911) (lf 107761266884616) (lf 1826911) (lf 1826911))) (node (node (lf 13490135177) (lf 3285391) (lf 13490135177) (lf 13490135177)) (node (lf 12416491657) (lf 783705505100316688) (lf 12416491657) (lf 12416491657)) (node (lf 98531217821732469624815622) (lf 1008905279020564532) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7449944167) (lf 82472901722126) (lf 7449944167) (lf 7449944167))) (node (node (lf 10035389090457605750796) (lf 819738699561877528) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 3288719377) (lf 7379481339386699038744) (lf 3288719377) (lf 3288719377)) (node (lf 61028331806735) (lf 1044920334828765192) (lf 61028331806735) (lf 61028331806735)) (node (lf 7852679251) (lf 114360215797796) (lf 7852679251) (lf 7852679251))) (node (node (lf 47830836387863) (lf 819750800632234030) (lf 47830836387863) (lf 47830836387863)) (node (lf 101717107859607) (lf 8264952078723155656732) (lf 101717107859607) (lf 101717107859607)) (node (lf 1761367) (lf 16375513115) (lf 1761367) (lf 1761367)) (node (lf 17248821441) (lf 134156391448686) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 11074183301) (lf 3375425) (lf 8707800059272789360708) (lf 11074183301)) (node (lf 999903581552459918) (lf 117653516173379) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1564855) (lf 7084369475098456277038) (lf 1564855) (lf 1564855)) (node (lf 141302345490641) (lf 8560081958509419560968) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 42333143932933) (lf 3416479) (lf 42333143932933) (lf 42333143932933)) (node (lf 1433771) (lf 819734302253563920) (lf 1433771) (lf 1433771)) (node (lf 7047028807) (lf 954863182198439990) (lf 7047028807) (lf 7047028807)) (node (lf 16577781927) (lf 9002803819577788989454) (lf 16577781927) (lf 16577781927))) (node (node (lf 936845489248239752) (lf 734173611149213724) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 3691405331) (lf 819738700300075032) (lf 3691405331) (lf 3691405331)) (node (lf 53331750412305) (lf 1071941932861472780) (lf 53331750412305) (lf 53331750412305)) (node (lf 7852433461) (lf 101166881374256) (lf 7852433461) (lf 7852433461))) (node (node (lf 118209782161559) (lf 1008901980485607470) (lf 118209782161559) (lf 118209782161559)) (node (lf 35737953558553) (lf 7822320292945868685340) (lf 35737953558553) (lf 35737953558553)) (node (lf 1108003719927611542) (lf 1044926383417786406) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3178761) (lf 7674674288259443916838) (lf 3178761) (lf 3178761)))) (node (node (node (lf 10134560903) (lf 3342663) (lf 8707908146763358076998) (lf 10134560903)) (node (lf 10773348927598900822020) (lf 6715299469142098378768) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 9445602264933595545776) (lf 7896107279136445759534) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1876163) (lf 8560181037701221892104) (lf 1876163) (lf 1876163))) (node (node (lf 25840603750411) (lf 711647910458277904) (lf 25840603750411) (lf 25840603750411)) (node (lf 1062946280492531852) (lf 954842291477512208) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 128107132035271) (lf 963875879145553984) (lf 128107132035271) (lf 128107132035271)) (node (lf 1071986469458493610) (lf 108861583835156) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 46732801122323) (lf 85767142006812) (lf 46732801122323) (lf 46732801122323)) (node (lf 93091568025198314593337380) (lf 954846689524039704) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 5839167571) (lf 1107970730014720014) (lf 5839167571) (lf 5839167571)) (node (lf 16577880279) (lf 134152767569976) (lf 16577880279) (lf 16577880279))) (node (node (lf 31337759301653) (lf 1008905283517022260) (lf 31337759301653) (lf 31337759301653)) (node (lf 12953526425) (lf 783713201681711134) (lf 12953526425) (lf 12953526425)) (node (lf 794649) (lf 891820488761327684) (lf 794649) (lf 794649)) (node (lf 3277077) (lf 9002839867066505691184) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1138823) (lf 3162407) (lf 9002947953457562779696) (lf 1138823)) (node (lf 237595) (lf 963875879145439267) (lf 237595) (lf 237595)) (node (lf 1400987) (lf 7379562407478526738462) (lf 1400987) (lf 1400987)) (node (lf 794717) (lf 76974940848136) (lf 794717) (lf 794717))) (node (node (lf 10268778631) (lf 3539291) (lf 10268778631) (lf 10268778631)) (node (lf 100617059360903) (lf 6641539514444890226704) (lf 100617059360903) (lf 100617059360903)) (node (lf 125908377215173) (lf 864790089736650804) (lf 125908377215173) (lf 125908377215173)) (node (lf 6778560549) (lf 114358605185036) (lf 6778560549) (lf 6778560549))) (node (node (lf 783713206178758790) (lf 1008885487811190800) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 96218744414351) (lf 6641539518842936737816) (lf 96218744414351) (lf 96218744414351)) (node (lf 59928820162573) (lf 963886874261880910) (lf 59928820162573) (lf 59928820162573)) (node (lf 7449747505) (lf 17181098006) (lf 7449747505) (lf 7449747505))) (node (node (lf 99516339626117) (lf 107212987531294) (lf 99516339626117) (lf 99516339626117)) (node (lf 31339772796967) (lf 783712102170083356) (lf 31339772796967) (lf 31339772796967)) (node (lf 117112149942421) (lf 11007123492) (lf 117112149942421) (lf 117112149942421)) (node (lf 1711431637323710524) (lf 130855843250256) (lf 1711431637323710524) (lf 1711431637323710524)))) (node (node (node (lf 2483134469) (lf 3391797) (lf 9003056044246666379320) (lf 2483134469)) (node (lf 8117414155484147122316) (lf 5235114051) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4362592311) (lf 963857187447881758) (lf 4362592311) (lf 4362592311)) (node (lf 6376054863) (lf 129751499767816) (lf 6376054863) (lf 6376054863))) (node (node (lf 2885787659) (lf 3482023) (lf 2885787659) (lf 2885787659)) (node (lf 15637881009) (lf 8264925050528321617936) (lf 15637881009) (lf 15637881009)) (node (lf 963880284776317062) (lf 7896161325630509187124) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7449927719) (lf 101164599672846) (lf 7449927719) (lf 7449927719))) (node (node (lf 97316511015053) (lf 900803493190197272) (lf 97316511015053) (lf 97316511015053)) (node (lf 12953460911) (lf 7895990173451506008088) (lf 12953460911) (lf 12953460911)) (node (lf 100949364644900102929465414) (lf 698136016963354636) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16443662515) (lf 134151425392676) (lf 16443662515) (lf 16443662515))) (node (node (lf 30238650327047) (lf 900827139535339566) (lf 30238650327047) (lf 30238650327047)) (node (lf 135801968418967) (lf 819740899323330588) (lf 135801968418967) (lf 135801968418967)) (node (lf 5839052823) (lf 2097307) (lf 5839052823) (lf 5839052823)) (node (lf 3195139) (lf 17181868148) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1105927) (lf 3506497) (lf 1153035866970128452) (lf 1105927)) (node (lf 319523) (lf 963886879429279828) (lf 319523) (lf 319523)) (node (lf 1581121) (lf 7822239238048180518958) (lf 1581121) (lf 1581121)) (node (lf 140752589668572) (lf 9076590792574226530312) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 10537246859) (lf 3539325) (lf 10537246859) (lf 10537246859)) (node (lf 15772016811) (lf 7379562399781945344016) (lf 15772016811) (lf 15772016811)) (node (lf 57729796874309) (lf 8265096208204882935862) (lf 57729796874309) (lf 57729796874309)) (node (lf 860261) (lf 8707800029585975410702) (lf 860261) (lf 860261))) (node (node (lf 3422740499) (lf 878297595318222876) (lf 3422740499) (lf 3422740499)) (node (lf 16308936883) (lf 864774696439644184) (lf 16308936883) (lf 16308936883)) (node (lf 53331750395921) (lf 698139315632504846) (lf 53331750395921) (lf 53331750395921)) (node (lf 134705544077493) (lf 127555160834096) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 100615985488007) (lf 864790088998453300) (lf 100615985488007) (lf 100615985488007)) (node (lf 4362543157) (lf 954848888547278876) (lf 4362543157) (lf 4362543157)) (node (lf 5839167513) (lf 140748629696550) (lf 5839167513) (lf 5839167513)) (node (lf 3457291) (lf 8560172046994641551398) (lf 3457291) (lf 3457291)))) (node (node (node (lf 11208351879) (lf 3457357) (lf 1153051260267364422) (lf 11208351879)) (node (lf 12148056197) (lf 684626313432203280) (lf 12148056197) (lf 12148056197)) (node (lf 1153027620096901296) (lf 963865983540887598) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 1892547) (lf 1153030365385375752) (lf 1892547) (lf 1892547))) (node (node (lf 43432789794823) (lf 819734300642795536) (lf 43432789794823) (lf 43432789794823)) (node (lf 1433647) (lf 963849490866487312) (lf 1433647) (lf 1433647)) (node (lf 114912455598217) (lf 8265105220901695832128) (lf 114912455598217) (lf 114912455598217)) (node (lf 893029) (lf 134150351650836) (lf 893029) (lf 893029))) (node (node (lf 29139004465157) (lf 954870333855924252) (lf 29139004465157) (lf 29139004465157)) (node (lf 101716973740181) (lf 8265096191712208519192) (lf 101716973740181) (lf 101716973740181)) (node (lf 16309199059) (lf 792718756500865044) (lf 16309199059) (lf 16309199059)) (node (lf 16577650871) (lf 114362363281476) (lf 16577650871) (lf 16577650871))) (node (node (lf 3825410071) (lf 100066497495094) (lf 3825410071) (lf 3825410071)) (node (lf 499755) (lf 8264925058224903012382) (lf 499755) (lf 499755)) (node (lf 778315) (lf 1098986071620747332) (lf 778315) (lf 778315)) (node (lf 3375389) (lf 8560172052492199690288) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1204363) (lf 3326247) (lf 8781695110963702595632) (lf 1204363)) (node (lf 1286299) (lf 1008913531800387648) (lf 1286299) (lf 1286299)) (node (lf 4362575901) (lf 7896071241543333707806) (lf 4362575901) (lf 4362575901)) (node (lf 6241820701) (lf 6493893499862860808200) (lf 6241820701) (lf 6241820701))) (node (node (lf 9731907717) (lf 3473761) (lf 9731907717) (lf 9731907717)) (node (lf 15637733541) (lf 711647911062257680) (lf 15637733541) (lf 15637733541)) (node (lf 954873085387358340) (lf 900818886621462580) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 15638241445) (lf 135249326424076) (lf 15638241445) (lf 15638241445))) (node (node (lf 44531361898509) (lf 878287699444989976) (lf 44531361898509) (lf 44531361898509)) (node (lf 8781505959783715651750) (lf 711652309108768792) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 100344237589254090412032012) (lf 698134917183275016) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7047094321) (lf 7674674279463350894614) (lf 7047094321) (lf 7047094321))) (node (node (lf 6641530511650192507012) (lf 954852741804097566) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 65424633258023) (lf 8264925057125391384604) (lf 65424633258023) (lf 65424633258023)) (node (lf 134705007206549) (lf 13153894427) (lf 134705007206549) (lf 134705007206549)) (node (lf 17248936127) (lf 129757942218856) (lf 17248936127) (lf 17248936127)))) (node (node (node (lf 4630814725) (lf 3424567) (lf 1153055657374416952) (lf 4630814725)) (node (lf 10551960982613777399830) (lf 117653516156963) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4228309023) (lf 6715425586424339398702) (lf 4228309023) (lf 4228309023)) (node (lf 1843423) (lf 17180983304) (lf 1843423) (lf 1843423))) (node (node (lf 11476787339) (lf 3408249) (lf 11476787339) (lf 11476787339)) (node (lf 1044936280432230564) (lf 810727102864588816) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 1646665) (lf 864791189114060854) (lf 1646665) (lf 1646665)) (node (lf 16040927463) (lf 127552879132686) (lf 16040927463) (lf 16040927463))) (node (node (lf 114910844559503) (lf 107212584894488) (lf 114910844559503) (lf 114910844559503)) (node (lf 106114751783057) (lf 7379508360984463310872) (lf 106114751783057) (lf 106114751783057)) (node (lf 100949364644900102929432590) (lf 738675560435449868) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1108019665060905138) (lf 107763280150566) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 87421443301523) (lf 95668451000366) (lf 87421443301523) (lf 87421443301523)) (node (lf 9076653869361651925142) (lf 7379562406379015110684) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 135804116164807) (lf 882795697320525860) (lf 135804116164807) (lf 135804116164807)) (node (lf 3293443) (lf 7305793448880598712356) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4764803079) (lf 3195205) (lf 1153051260133146692) (lf 4764803079)) (node (lf 1368227) (lf 1008922871206674499) (lf 1368227) (lf 1368227)) (node (lf 1441187619047702576) (lf 864786791067549742) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 843877) (lf 7674728314962298044424) (lf 843877) (lf 843877))) (node (node (lf 10537246853) (lf 116561319460899) (lf 10537246853) (lf 10537246853)) (node (lf 11879620749) (lf 7896071233846752313360) (lf 11879620749) (lf 11879620749)) (node (lf 57729259970569) (lf 7822320312737077985344) (lf 57729259970569) (lf 57729259970569)) (node (lf 128108541542600) (lf 1153051256509267982) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 14161191059) (lf 864776894858919964) (lf 14161191059) (lf 14161191059)) (node (lf 8929043885775664726162) (lf 8265006119719660945432) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 6510223377) (lf 747682759824424974) (lf 6510223377) (lf 6510223377)) (node (lf 1103514964915290292) (lf 135251742343216) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 6715326495144419672198) (lf 98961147322420) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12416639157) (lf 1008892084881047580) (lf 12416639157) (lf 12416639157)) (node (lf 712729) (lf 1044931880975925296) (lf 712729) (lf 712729)) (node (lf 3162383) (lf 8707800042780114944038) (lf 3162383) (lf 3162383)))) (node (node (node (lf 13356032135) (lf 3408207) (lf 8781713142954398154832) (lf 13356032135)) (node (lf 30239724199943) (lf 5829873768000938803216) (lf 30239724199943) (lf 30239724199943)) (node (lf 614467) (lf 1008901980485697582) (lf 614467) (lf 614467)) (node (lf 1925283) (lf 9002947931467330224136) (lf 1925283) (lf 1925283))) (node (node (lf 87420906365067) (lf 900799095143424016) (lf 87420906365067) (lf 87420906365067)) (node (lf 61026184060967) (lf 8265105194513416765456) (lf 61026184060967) (lf 61026184060967)) (node (lf 936859236700815496) (lf 1008916274136842312) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 7449960527) (lf 9003056024455457079316) (lf 7449960527) (lf 7449960527))) (node (node (lf 83418980840614172431630340) (lf 1008895937198424092) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 103916265447589) (lf 6715326497336932417564) (lf 103916265447589) (lf 103916265447589)) (node (lf 16309182611) (lf 936833944576983060) (lf 16309182611) (lf 16309182611)) (node (lf 7986913337) (lf 134153572876356) (lf 7986913337) (lf 7986913337))) (node (node (lf 3825410057) (lf 954863182198366262) (lf 3825410057) (lf 3825410057)) (node (lf 516123) (lf 810734799445983262) (lf 516123) (lf 516123)) (node (lf 1810643) (lf 1071965573368102982) (lf 1810643) (lf 1810643)) (node (lf 3522845) (lf 9076680886557006659632) (lf 3522845) (lf 3522845)))))) (node (node (node (node (node (lf 548883) (lf 3490079) (lf 8781541988576371720240) (lf 548883)) (node (lf 828746454143238280) (lf 900825483422752832) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1548459) (lf 7084369466302363254814) (lf 1548459) (lf 1548459)) (node (lf 1826971) (lf 1071984265065775208) (lf 1826971) (lf 1826971))) (node (node (lf 79791760533807327459983364) (lf 3424597) (lf 8781713156148537688168) (lf 79791760533807327459983364)) (node (lf 10847144907794593103878) (lf 7379400270195359711248) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1728707) (lf 7379517383576880857140) (lf 1728707) (lf 1728707)) (node (lf 1876069) (lf 1153049057083326472) (lf 1876069) (lf 1876069))) (node (node (lf 96217938911371) (lf 79170072240144) (lf 96217938911371) (lf 96217938911371)) (node (lf 91277957943850287122169894) (lf 7084252369413516525592) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 5302231115) (lf 8265105225299742343240) (lf 5302231115) (lf 5302231115)) (node (lf 16040911023) (lf 101165136543766) (lf 16040911023) (lf 16040911023))) (node (node (lf 117108525670547) (lf 810734798842003486) (lf 117108525670547) (lf 117108525670547)) (node (lf 6936804533563976614036) (lf 7822131141761518780444) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 46734814781461) (lf 882790749182656534) (lf 46734814781461) (lf 46734814781461)) (node (lf 958521) (lf 129755660517446) (lf 958521) (lf 958521)))) (node (node (node (lf 7158066364012550996100) (lf 3457327) (lf 7674728341350577111096) (lf 7158066364012550996100)) (node (lf 10478164998020038606868) (lf 109964249645128) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 12953559221) (lf 7896107270340352737310) (lf 12953559221) (lf 12953559221)) (node (lf 15101304989) (lf 90169080578056) (lf 15101304989) (lf 15101304989))) (node (node (lf 10268844169) (lf 3195235) (lf 10268844169) (lf 10268844169)) (node (lf 15637733513) (lf 6715398548333900709904) (lf 15637733513) (lf 15637733513)) (node (lf 47834058006599) (lf 98961281613876) (lf 47834058006599) (lf 47834058006599)) (node (lf 16443547813) (lf 8707691942095406694412) (lf 16443547813) (lf 16443547813))) (node (node (lf 44531361882121) (lf 810737553325326360) (lf 44531361882121) (lf 44531361882121)) (node (lf 1450033) (lf 6641611576436974796824) (lf 1450033) (lf 1450033)) (node (lf 44535523139655) (lf 882790748243132424) (lf 44535523139655) (lf 44535523139655)) (node (lf 1657384043480219696) (lf 96768029491236) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 7822230220957885309060) (lf 1008893184392585246) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 93696104703966975552176150) (lf 810733700068573212) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1098995421161226388) (lf 15838576667) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 140753998954686) (lf 134156257230956) (lf 140753998954686) (lf 140753998954686)))) (node (node (node (lf 10000375941) (lf 3391803) (lf 9002902928456405270596) (lf 10000375941)) (node (lf 855771350710796430) (lf 123158389325900) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1581247) (lf 7822230230848925761582) (lf 1581247) (lf 1581247)) (node (lf 1843297) (lf 7231916385199915925512) (lf 1843297) (lf 1843297))) (node (node (lf 15944059559947) (lf 3219847) (lf 15944059559947) (lf 15944059559947)) (node (lf 1400875) (lf 7084369458605781860368) (lf 1400875) (lf 1400875)) (node (lf 5436416071) (lf 900819986267308086) (lf 5436416071) (lf 5436416071)) (node (lf 16040911047) (lf 17181032462) (lf 16040911047) (lf 16040911047))) (node (node (lf 7674638247921714299016) (lf 963877532842246168) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 1466419) (lf 7084369463003828371480) (lf 1466419) (lf 1466419)) (node (lf 53331750412361) (lf 891797947766325260) (lf 53331750412361) (lf 53331750412361)) (node (lf 958549) (lf 130853024677926) (lf 958549) (lf 958549))) (node (node (lf 118208171548823) (lf 963865988708352046) (lf 118208171548823) (lf 118208171548823)) (node (lf 35737953558581) (lf 8265006121918684200988) (lf 35737953558581) (lf 35737953558581)) (node (lf 1108007568553951430) (lf 882796796832153638) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3482023) (lf 7305703377987562766374) (lf 3482023) (lf 3482023)))) (node (node (node (lf 4764917767) (lf 3211591) (lf 9002947965552190685254) (lf 4764917767)) (node (lf 1315106070263537698) (lf 5829855753602429288464) (lf 1315106070263537698) (lf 1315106070263537698)) (node (lf 141300197728441) (lf 900815588086579246) (lf 141300197728441) (lf 141300197728441)) (node (lf 1892581) (lf 9076680864566774104072) (lf 1892581) (lf 1892581))) (node (node (lf 25840603766799) (lf 702640711203520528) (lf 25840603766799) (lf 25840603766799)) (node (lf 15906349197) (lf 7896107262643771342864) (lf 15906349197) (lf 15906349197)) (node (lf 114912455614661) (lf 963875879145537600) (lf 114912455614661) (lf 114912455614661)) (node (lf 16040943819) (lf 96766955749396) (lf 16040943819) (lf 16040943819))) (node (node (lf 1220629) (lf 85767007789084) (lf 1220629) (lf 1220629)) (node (lf 64325255864341) (lf 954846689524023320) (lf 64325255864341) (lf 64325255864341)) (node (lf 123159329702032) (lf 936833944174329870) (lf 123159329702032) (lf 123159329702032)) (node (lf 7986798647) (lf 127555697705016) (lf 7986798647) (lf 7986798647))) (node (node (lf 7896026205551422750854) (lf 954862082686738484) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12953526453) (lf 6715398556030482104350) (lf 12953526453) (lf 12953526453)) (node (lf 5704851481) (lf 891813891691561016) (lf 5704851481) (lf 5704851481)) (node (lf 3490065) (lf 8781713119864653971494) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 1204357) (lf 3227941) (lf 8560226095687728234544) (lf 1204357)) (node (lf 101165338640520) (lf 105558351306816) (lf 101165338640520) (lf 101165338640520)) (node (lf 1564827) (lf 7822239229252087496734) (lf 1564827) (lf 1564827)) (node (lf 999920077649821850) (lf 1108016360619688046) (lf 999920077649821850) (lf 999920077649821850))) (node (node (lf 9740205143287027277828) (lf 3440987) (lf 1153055660998295662) (lf 9740205143287027277828)) (node (lf 11745419399) (lf 7895909104260166680592) (lf 11745419399) (lf 11745419399)) (node (lf 97926681079912863791333380) (lf 8264961099116549947444) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7315693605) (lf 96766418878476) (lf 7315693605) (lf 7315693605))) (node (node (lf 783705509597364358) (lf 954870333050617872) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 97318524477583) (lf 7895909108658213191704) (lf 97318524477583) (lf 97318524477583)) (node (lf 42336231399437) (lf 963886874261880908) (lf 42336231399437) (lf 42336231399437)) (node (lf 7449976881) (lf 129752439291926) (lf 7449976881) (lf 7449976881))) (node (node (lf 99516071190661) (lf 864777994370547742) (lf 99516071190661) (lf 99516071190661)) (node (lf 9002857884217955877012) (lf 6715398554930970476572) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 64327135043605) (lf 1071941933532561430) (lf 64327135043605) (lf 64327135043605)) (node (lf 208914994790460) (lf 17181491270) (lf 208914994790460) (lf 208914994790460)))) (node (node (node (lf 2483101701) (lf 3195187) (lf 9002947957855609290808) (lf 2483101701)) (node (lf 990878240020267148) (lf 1008916274136809539) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12685058205) (lf 963857187447865374) (lf 12685058205) (lf 12685058205)) (node (lf 6510338135) (lf 108860778528776) (lf 6510338135) (lf 6510338135))) (node (node (lf 7379382255801213173892) (lf 3375473) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 15637880997) (lf 783705505234534416) (lf 15637880997) (lf 15637880997)) (node (lf 127008023060679) (lf 954862082686828596) (lf 127008023060679) (lf 127008023060679)) (node (lf 7047274567) (lf 7674521152677973508110) (lf 7047274567) (lf 7047274567))) (node (node (lf 10035389090457605750792) (lf 864780748853870616) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 4362477585) (lf 783709903146827800) (lf 4362477585) (lf 4362477585)) (node (lf 61028197556295) (lf 1071941932593037320) (lf 61028197556295) (lf 61028197556295)) (node (lf 7718199347) (lf 127554355527716) (lf 7718199347) (lf 7718199347))) (node (node (lf 47832447000599) (lf 864786796906020910) (lf 47832447000599) (lf 47832447000599)) (node (lf 135802102669479) (lf 7084369465202851627036) (lf 135802102669479) (lf 135802102669479)) (node (lf 5839151175) (lf 16375832692) (lf 5839151175) (lf 5839151175)) (node (lf 17248813248) (lf 135255903092846) (lf 17248813248) (lf 17248813248)))) (node (node (node (lf 13221666949) (lf 3408193) (lf 8781587035567761784900) (lf 13221666949)) (node (lf 8191210140077751713934) (lf 117660831105102) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12819226783) (lf 7379517380278345973806) (lf 12819226783) (lf 12819226783)) (node (lf 141302345474257) (lf 8707655911099364409352) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 9887797105876965343236) (lf 3441021) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1400971) (lf 7822239221555506102288) (lf 1400971) (lf 1400971)) (node (lf 4899528713) (lf 963870381587398710) (lf 4899528713) (lf 4899528713)) (node (lf 15503777959) (lf 7674674275065304383502) (lf 15503777959) (lf 15503777959))) (node (node (lf 1204243) (lf 711654507528044572) (lf 1204243) (lf 1204243)) (node (lf 92487031301390908245950482) (lf 7896026202248525037592) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 5436465169) (lf 1098963530625744908) (lf 5436465169) (lf 5436465169)) (node (lf 7852564533) (lf 107763951239216) (lf 7852564533) (lf 7852564533))) (node (node (lf 100615985488019) (lf 1008913530592428078) (lf 100615985488019) (lf 100615985488019)) (node (lf 4362543159) (lf 7896107269240841109532) (lf 4362543159) (lf 4362543159)) (node (lf 1108007568553853078) (lf 1071947981182058534) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3211529) (lf 1153022670817132582) (lf 3211529) (lf 3211529)))) (node (node (node (lf 11208302727) (lf 3244363) (lf 8781695123058330501190) (lf 11208302727)) (node (lf 1482917) (lf 7084234350616960499728) (lf 1482917) (lf 1482917)) (node (lf 1153027620231151800) (lf 8265042160611307880494) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1876131) (lf 8707754990291166740488) (lf 1876131) (lf 1876131))) (node (node (lf 43432789794827) (lf 783715955024183312) (lf 43432789794827) (lf 43432789794827)) (node (lf 1062952877965000844) (lf 963849490866470928) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 114912455614601) (lf 1008911876090347584) (lf 114912455614601) (lf 114912455614601)) (node (lf 1941613) (lf 114359142055956) (lf 1941613) (lf 1941613))) (node (node (lf 29139004497941) (lf 107212853329948) (lf 29139004497941) (lf 29139004497941)) (node (lf 93091568025198314593337364) (lf 963853888912998424) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 5704933395) (lf 140747891392526) (lf 5704933395) (lf 5704933395)) (node (lf 16577880247) (lf 135252279214136) (lf 16577880247) (lf 16577880247))) (node (node (lf 1677910037) (lf 1008905279020490804) (lf 1677910037) (lf 1677910037)) (node (lf 864792845495992472) (lf 783713201815928862) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 598041) (lf 936856485035114564) (lf 598041) (lf 598041)) (node (lf 3293461) (lf 1153022671488221232) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 1204359) (lf 3211559) (lf 9076734929752535203888) (lf 1204359)) (node (lf 253979) (lf 963875879145463872) (lf 253979) (lf 253979)) (node (lf 855787295240175770) (lf 864777994974527518) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 6510321693) (lf 6493884492663606050824) (lf 6510321693) (lf 6510321693))) (node (node (lf 110511187370119) (lf 3318163) (lf 110511187370119) (lf 110511187370119)) (node (lf 8486322024707295297670) (lf 6715326490739862650896) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 117111478853765) (lf 7822284277342989189172) (lf 117111478853765) (lf 117111478853765)) (node (lf 15906709733) (lf 127552744914956) (lf 15906709733) (lf 15906709733))) (node (node (lf 1187857) (lf 1008913528579162128) (lf 1187857) (lf 1187857)) (node (lf 131403384971431) (lf 6715326495137909162008) (lf 131403384971431) (lf 131403384971431)) (node (lf 51132458639373) (lf 1008922871206674510) (lf 51132458639373) (lf 51132458639373)) (node (lf 7315726417) (lf 6789140491931134230550) (lf 7315726417) (lf 7315726417))) (node (node (lf 117108525670533) (lf 89620801503262) (lf 117108525670533) (lf 117108525670533)) (node (lf 31339772796951) (lf 783712102304301084) (lf 31339772796951) (lf 31339772796951)) (node (lf 134704470319253) (lf 11141341222) (lf 134704470319253) (lf 134704470319253)) (node (lf 17249001711) (lf 134154378182736) (lf 17249001711) (lf 17249001711)))) (node (node (node (lf 4630618117) (lf 3424565) (lf 9076843020541638803512) (lf 4630618117)) (node (lf 1302559) (lf 13086867532) (lf 1302559) (lf 1302559)) (node (lf 4362592303) (lf 1008893184392675358) (lf 4362592303) (lf 4362592303)) (node (lf 6376054815) (lf 130851011411976) (lf 6376054815) (lf 6376054815))) (node (node (lf 80396297311661228071944203) (lf 3506545) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 15637815433) (lf 6715425569931664982032) (lf 15637815433) (lf 15637815433)) (node (lf 1035937878814244998) (lf 8265096207105371308084) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7986798663) (lf 107761669537806) (lf 7986798663) (lf 7986798663))) (node (node (lf 114908697059469) (lf 83567984533528) (lf 114908697059469) (lf 114908697059469)) (node (lf 11879702673) (lf 8264925054926368129048) (lf 11879702673) (lf 11879702673)) (node (lf 100948774286038799349235726) (lf 698139315498287116) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16577880275) (lf 135250937036836) (lf 16577880275) (lf 16577880275))) (node (node (lf 47830836371463) (lf 95662612267043) (lf 47830836371463) (lf 47830836371463)) (node (lf 135801968320663) (lf 7822239228152575868956) (lf 135801968320663) (lf 135801968320663)) (node (lf 7986667543) (lf 747687708499165220) (lf 7986667543) (lf 7986667543)) (node (lf 3219847) (lf 17181884534) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1006706695) (lf 3522881) (lf 8707908145663846449220) (lf 1006706695)) (node (lf 352291) (lf 963886874261880899) (lf 352291) (lf 352291)) (node (lf 11806208975238779568176) (lf 7896026214343152943150) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1153045214564942032) (lf 1153018270757289992) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 86321394720901) (lf 3383707) (lf 86321394720901) (lf 86321394720901)) (node (lf 15771984011) (lf 864770298393133072) (lf 15771984011) (lf 15771984011)) (node (lf 44535120437257) (lf 8265105215404137693238) (lf 44535120437257) (lf 44535120437257)) (node (lf 860233) (lf 8781587005880947834894) (lf 860233) (lf 860233))) (node (node (lf 82814444134824463330082835) (lf 810737553593761820) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 12282388627) (lf 864774696573861912) (lf 12282388627) (lf 12282388627)) (node (lf 5436448785) (lf 698140415144149006) (lf 5436448785) (lf 5436448785)) (node (lf 134706416615636) (lf 129754184122416) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 118208171532423) (lf 900818886352863267) (lf 118208171532423) (lf 118208171532423)) (node (lf 3825639449) (lf 963856087936237596) (lf 3825639449) (lf 3825639449)) (node (lf 794711) (lf 882802294390292528) (lf 794711) (lf 794711)) (node (lf 3178765) (lf 1153029267886997542) (lf 3178765) (lf 3178765)))) (node (node (node (lf 13355835527) (lf 3490125) (lf 1153052359779008582) (lf 13355835527)) (node (lf 12148056197) (lf 7822104113566684741648) (lf 12148056197) (lf 12148056197)) (node (lf 1597507) (lf 1008901980485681198) (lf 1597507) (lf 1597507)) (node (lf 1892515) (lf 8560226073697495678984) (lf 1892515) (lf 1892515))) (node (node (lf 43433863667727) (lf 819744752043212816) (lf 43433863667727) (lf 43433863667727)) (node (lf 26941189349415) (lf 1008885487811280912) (lf 26941189349415) (lf 26941189349415)) (node (lf 128106595131529) (lf 109956397891656) (lf 128106595131529) (lf 128106595131529)) (node (lf 893005) (lf 135249863294996) (lf 893005) (lf 893005))) (node (node (lf 46732801187861) (lf 963859940924637212) (lf 46732801187861) (lf 46732801187861)) (node (lf 134702591025331) (lf 8265105198911463276568) (lf 134702591025331) (lf 134702591025331)) (node (lf 14295916691) (lf 828747553519894548) (lf 14295916691) (lf 14295916691)) (node (lf 1112522164304265398) (lf 127556503011396) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 31337759285257) (lf 100060658950198) (lf 31337759285257) (lf 31337759285257)) (node (lf 499739) (lf 6715425577628246376478) (lf 499739) (lf 499739)) (node (lf 778267) (lf 1107993270875504708) (lf 778267) (lf 778267)) (node (lf 3391773) (lf 8707746005082144538672) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1335435) (lf 3162411) (lf 8781713125362212110384) (lf 1335435)) (node (lf 1302683) (lf 109956263641155) (lf 1302683) (lf 1302683)) (node (lf 532541) (lf 8265006123018195828766) (lf 532541) (lf 532541)) (node (lf 761933) (lf 6789041405042750504968) (lf 761933) (lf 761933))) (node (node (lf 110510650499205) (lf 3490145) (lf 110510650499205) (lf 110510650499205)) (node (lf 12416589991) (lf 7822131135164449013776) (lf 12416589991) (lf 12416589991)) (node (lf 1026930679425286276) (lf 900818886755680308) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16443613413) (lf 7305703363693911605260) (lf 16443613413) (lf 16443613413))) (node (node (lf 26939175854089) (lf 734173610880778264) (lf 26939175854089) (lf 26939175854089)) (node (lf 8781442908838841073806) (lf 711652309242986520) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 100344827885064449117683724) (lf 698136016694919176) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1657385143260479568) (lf 7305793441184017317910) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 7822122132367603810436) (lf 954849988058832926) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 65424633159703) (lf 6715425576528734748700) (lf 65424633159703) (lf 65424633159703)) (node (lf 134704470204565) (lf 13154607172) (lf 134704470204565) (lf 134704470204565)) (node (lf 16577847519) (lf 130857453863016) (lf 16577847519) (lf 16577847519)))) (node (node (node (lf 9463472261) (lf 3473719) (lf 7674737355146901635140) (lf 9463472261)) (node (lf 10551960982613777399822) (lf 117653516156995) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 4228243487) (lf 7084360467899201519662) (lf 4228243487) (lf 4228243487)) (node (lf 15101321375) (lf 7305649318299359805448) (lf 15101321375) (lf 15101321375))) (node (node (lf 13624270987) (lf 3424633) (lf 13624270987) (lf 13624270987)) (node (lf 1044931881714614408) (lf 810727102998806544) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 44535120453701) (lf 864791189248278582) (lf 44535120453701) (lf 44535120453701)) (node (lf 16577798375) (lf 129751902421006) (lf 16577798375) (lf 16577798375))) (node (node (lf 114908697043081) (lf 954852741401444376) (lf 114908697043081) (lf 114908697043081)) (node (lf 1581233) (lf 810731500911099928) (lf 1581233) (lf 1581233)) (node (lf 1712209) (lf 747682759690207244) (lf 1712209) (lf 1712209)) (node (lf 2007157) (lf 108862791794726) (lf 2007157) (lf 2007157))) (node (node (lf 100615582834835) (lf 95662746656814) (lf 100615582834835) (lf 100615582834835)) (node (lf 9076626847213796245654) (lf 864776895462899740) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 118211661586583) (lf 891802896575283236) (lf 118211661586583) (lf 118211661586583)) (node (lf 3318163) (lf 8560172045895129923620) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1543626759) (lf 3227973) (lf 1153052359644790852) (lf 1543626759)) (node (lf 1400995) (lf 1008922877850550356) (lf 1400995) (lf 1400995)) (node (lf 1441187619047669808) (lf 864786791201767470) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 827459) (lf 8560172030501967134728) (lf 827459) (lf 827459))) (node (node (lf 702640716170477700) (lf 734170311808974864) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 15906250893) (lf 8265006115321614434320) (lf 15906250893) (lf 15906250893)) (node (lf 7047094345) (lf 7896107289032050409536) (lf 7047094345) (lf 7047094345)) (node (lf 7449976939) (lf 1153052356020912142) (lf 7449976939) (lf 7449976939))) (node (node (lf 12013723795) (lf 878307490923020316) (lf 12013723795) (lf 12013723795)) (node (lf 1482805) (lf 900803493592891416) (lf 1482805) (lf 1482805)) (node (lf 123709085524113) (lf 792718756098211854) (lf 123709085524113) (lf 123709085524113)) (node (lf 1103514964915290292) (lf 17181311024) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 7895918115861830975622) (lf 107214463926324) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 101717107974297) (lf 7896161312436369653788) (lf 101717107974297) (lf 101717107974297)) (node (lf 6510256201) (lf 1071953478740197424) (lf 6510256201) (lf 6510256201)) (node (lf 3244303) (lf 8781587019075087368230) (lf 3244303) (lf 3244303)))) (node (node (node (lf 7305658333200028598407) (lf 3457359) (lf 9003074071839315427408) (lf 7305658333200028598407)) (node (lf 56628540203047) (lf 6420169578360718196752) (lf 56628540203047) (lf 56628540203047)) (node (lf 680003) (lf 7896161322331974303790) (lf 680003) (lf 680003)) (node (lf 1990851) (lf 9076734907762302648328) (lf 1990851) (lf 1990851))) (node (node (lf 96216999387275) (lf 79169937760272) (lf 96216999387275) (lf 96216999387275)) (node (lf 61026184060943) (lf 5829873772398985314328) (lf 61026184060943) (lf 61026184060943)) (node (lf 1044945627757707400) (lf 954873077803106376) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7449960495) (lf 9003074038853966594068) (lf 7449960495) (lf 7449960495))) (node (node (lf 86321931657363) (lf 1008892084880957468) (lf 86321931657363) (lf 86321931657363)) (node (lf 103916265447573) (lf 7084261378811794538524) (lf 103916265447573) (lf 103916265447573)) (node (lf 8929188018558074372242) (lf 1071941933398343700) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 974953) (lf 135253084520516) (lf 974953) (lf 974953))) (node (node (lf 84122774184073) (lf 1008906383028650038) (lf 84122774184073) (lf 84122774184073)) (node (lf 417835) (lf 810734799580200990) (lf 417835) (lf 417835)) (node (lf 1810635) (lf 1107994370387132486) (lf 1810635) (lf 1810635)) (node (lf 3359007) (lf 1153029268558086192) (lf 3359007) (lf 3359007)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3522847) (lf 9002902917461288992816) (lf 77978150488493595035746308)) (node (lf 84122707067016) (lf 105564055633984) (lf 84122707067016) (lf 84122707067016)) (node (lf 1548443) (lf 7379517371482252951582) (lf 1548443) (lf 1548443)) (node (lf 1728715) (lf 1108013062084804712) (lf 1728715) (lf 1728715))) (node (node (lf 9740205138888510980100) (lf 3424599) (lf 9076897090125446414440) (lf 9740205138888510980100)) (node (lf 10847144912192639614982) (lf 702640711807500304) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1613893) (lf 819754093328646196) (lf 1613893) (lf 1613893)) (node (lf 7047258181) (lf 8781713103371979554824) (lf 7047258181) (lf 7047258181))) (node (node (lf 96217938911367) (lf 107212048023568) (lf 96217938911367) (lf 96217938911367)) (node (lf 91277957880799342247591950) (lf 7379400274593406222360) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 99740291179273090748661770) (lf 116553870327884) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 131407344877742) (lf 108861718052886) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 86321931657349) (lf 819744752982736926) (lf 86321931657349) (lf 86321931657349)) (node (lf 9002857885867424759972) (lf 7895918118056491204636) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 7852433477) (lf 891797948437413910) (lf 7852433477) (lf 7852433477)) (node (lf 860217) (lf 130855172161606) (lf 860217) (lf 860217)))) (node (node (node (lf 1089541) (lf 3506479) (lf 8707746009480191049784) (lf 1089541)) (node (lf 10478164998020038606860) (lf 954873085252239432) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1581245) (lf 8265042151815214858270) (lf 1581245) (lf 1581245)) (node (lf 14832803997) (lf 96766150443016) (lf 14832803997) (lf 14832803997))) (node (node (lf 110511187435657) (lf 3309923) (lf 110511187435657) (lf 110511187435657)) (node (lf 12416589989) (lf 7084333429808762830864) (lf 12416589989) (lf 12416589989)) (node (lf 98530627489893313900199942) (lf 954862082686812212) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15369543845) (lf 8560181039900245147660) (lf 15369543845) (lf 15369543845))) (node (node (lf 44533509398541) (lf 810731500307120152) (lf 44533509398541) (lf 44533509398541)) (node (lf 35737416622097) (lf 6715398552731947221016) (lf 35737416622097) (lf 35737416622097)) (node (lf 61028331806791) (lf 891797947497889800) (lf 61028331806791) (lf 61028331806791)) (node (lf 1990771) (lf 101166076067876) (lf 1990771) (lf 1990771))) (node (node (lf 1237015) (lf 1008913529518686238) (lf 1237015) (lf 1237015)) (node (lf 93696104730989123407757334) (lf 7822230220953321111580) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9003002017000365523092) (lf 15838961772) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 140753462083774) (lf 135255768875116) (lf 140753462083774) (lf 140753462083774)))) (node (node (node (lf 11074117765) (lf 3522875) (lf 1153030369411907652) (lf 11074117765)) (node (lf 999886538786652302) (lf 116553870327875) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12819292335) (lf 7896017207143898185774) (lf 12819292335) (lf 12819292335)) (node (lf 6510338129) (lf 7305703361494888349704) (lf 6510338129) (lf 6510338129))) (node (node (lf 15944059559941) (lf 3375485) (lf 15944059559941) (lf 15944059559941)) (node (lf 3154468875) (lf 7379517363785671557136) (lf 3154468875) (lf 3154468875)) (node (lf 57729796874311) (lf 8265042165009354391606) (lf 57729796874311) (lf 57729796874311)) (node (lf 16040911015) (lf 7231916388498450808846) (lf 16040911015) (lf 16040911015))) (node (node (lf 936845489248256140) (lf 1008889885857701912) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 3691421747) (lf 7379517368183718068248) (lf 3691421747) (lf 3691421747)) (node (lf 5436465225) (lf 936833944040112140) (lf 5436465225) (lf 5436465225)) (node (lf 958517) (lf 135251071254566) (lf 958517) (lf 958517))) (node (node (lf 100615582834823) (lf 963865983540813870) (lf 100615582834823) (lf 100615582834823)) (node (lf 31339772813337) (lf 900805692481929244) (lf 31339772813337) (lf 31339772813337)) (node (lf 999917328870719638) (lf 891803996086911014) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3514795) (lf 7674638259462424887334) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4765048839) (lf 3227975) (lf 9076734941847163109446) (lf 4765048839)) (node (lf 1315106069256880132) (lf 6420151563962208682000) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 141300197695665) (lf 900815588220796974) (lf 141300197695665) (lf 141300197695665)) (node (lf 1925349) (lf 1153029265873731592) (lf 1925349) (lf 1925349))) (node (node (lf 43432789811215) (lf 878287698908119056) (lf 43432789811215) (lf 43432789811215)) (node (lf 846773498378748044) (lf 8265042144118633463824) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 128106595147973) (lf 1008911876090331200) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040943787) (lf 101165002326036) (lf 16040943787) (lf 16040943787))) (node (node (lf 29138736029715) (lf 107212853313564) (lf 29138736029715) (lf 29138736029715)) (node (lf 64324987297813) (lf 963853888912982040) (lf 64324987297813) (lf 64324987297813)) (node (lf 123159329702032) (lf 1044920335231418382) (lf 123159329702032) (lf 123159329702032)) (node (lf 7986667575) (lf 129754720993336) (lf 7986667575) (lf 7986667575))) (node (node (lf 1253401) (lf 963869287243235380) (lf 1253401) (lf 1253401)) (node (lf 106115288703129) (lf 7084333437505344225310) (lf 106115288703129) (lf 106115288703129)) (node (lf 696345) (lf 936849887965347896) (lf 696345) (lf 696345)) (node (lf 3522835) (lf 7674674293757002055728) (lf 3522835) (lf 3522835))))) (node (node (node (node (lf 1335429) (lf 3309861) (lf 8707800048277673082928) (lf 1335429)) (node (lf 101165338624136) (lf 954868679756505152) (lf 101165338624136) (lf 101165338624136)) (node (lf 1466539) (lf 7896026205547059920926) (lf 1466539) (lf 1466539)) (node (lf 1810525) (lf 1108019659154571380) (lf 1810525) (lf 1810525))) (node (node (lf 84122371432583) (lf 3473755) (lf 1153056760912593012) (lf 84122371432583)) (node (lf 15503581351) (lf 8264843985735028801552) (lf 15503581351) (lf 15503581351)) (node (lf 97926681115941660810297348) (lf 7379562419573154644020) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7852564549) (lf 101164465455116) (lf 7852564549) (lf 7852564549))) (node (node (lf 783713206245908618) (lf 963849490866135056) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 131404458762415) (lf 8264843990133075312664) (lf 131404458762415) (lf 131404458762415)) (node (lf 59928820162629) (lf 1008922871206674508) (lf 59928820162629) (lf 59928820162629)) (node (lf 7449944145) (lf 130851950936086) (lf 7449944145) (lf 7449944145))) (node (node (lf 117108257235077) (lf 89620801486878) (lf 117108257235077) (lf 117108257235077)) (node (lf 9002857885867424645268) (lf 7084333436405832597532) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 102762974726246480931749908) (lf 1098963531296833558) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 208914994659388) (lf 127557308317776) (lf 208914994659388) (lf 208914994659388)))) (node (node (node (lf 4630585349) (lf 3277107) (lf 9076734934150581715000) (lf 4630585349)) (node (lf 990895282651873428) (lf 1008916280780783688) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1548445) (lf 1008893184392658974) (lf 1548445) (lf 1548445)) (node (lf 6510338127) (lf 114358336749576) (lf 6510338127) (lf 6510338127))) (node (node (lf 1138699) (lf 3408241) (lf 1138699) (lf 1138699)) (node (lf 15637717129) (lf 7822203192758487072784) (lf 15637717129) (lf 15637717129)) (node (lf 118210990497927) (lf 963869282075787316) (lf 118210990497927) (lf 118210990497927)) (node (lf 7047274535) (lf 91268994875406) (lf 7047274535) (lf 7047274535))) (node (node (lf 10035389090457605734408) (lf 864774695835664408) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 1369129474381430800) (lf 783709903281045528) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 61029271330887) (lf 1098963530357309448) (lf 61029271330887) (lf 61029271330887)) (node (lf 16577896691) (lf 129753378816036) (lf 16577896691) (lf 16577896691))) (node (node (lf 30238650327059) (lf 864786790463569966) (lf 30238650327059) (lf 30238650327059)) (node (lf 135802102669463) (lf 7379517370382741323804) (lf 135802102669463) (lf 135802102669463)) (node (lf 6376054855) (lf 16509747227) (lf 6376054855) (lf 6376054855)) (node (lf 3162371) (lf 17181818990) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13221798021) (lf 3440961) (lf 9002947964452679057476) (lf 13221798021)) (node (lf 1335331) (lf 123151745400899) (lf 1335331) (lf 1335331)) (node (lf 1564847) (lf 819750794793762862) (lf 1564847) (lf 1564847)) (node (lf 1153045214564942032) (lf 8781442887394336833544) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 86321394720907) (lf 3473789) (lf 86321394720907) (lf 86321394720907)) (node (lf 1925291) (lf 7896026197850478526480) (lf 1925291) (lf 1925291)) (node (lf 57729259986953) (lf 1008906378532192310) (lf 57729259986953) (lf 57729259986953)) (node (lf 1908841) (lf 1153022669206519822) (lf 1908841) (lf 1908841))) (node (node (lf 1543675923) (lf 878288799225069596) (lf 1543675923) (lf 1543675923)) (node (lf 12282405043) (lf 8264961083723387158552) (lf 12282405043) (lf 12282405043)) (node (lf 5436448841) (lf 1107970729880502284) (lf 5436448841) (lf 5436448841)) (node (lf 7852433461) (lf 108863462883376) (lf 7852433461) (lf 7852433461))) (node (node (lf 118208171532435) (lf 819754099167117364) (lf 118208171532435) (lf 118208171532435)) (node (lf 3825655833) (lf 8265042150715703230492) (lf 3825655833) (lf 3825655833)) (node (lf 9076798001593970114710) (lf 1098969578946330662) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3293449) (lf 7305793449980110340134) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13355786375) (lf 3375437) (lf 9003056051943247773766) (lf 13355786375)) (node (lf 1351813) (lf 7379382255796850196496) (lf 1351813) (lf 1351813)) (node (lf 1153027620231151792) (lf 95662746730542) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1925351) (lf 8781541966586139164680) (lf 1925351) (lf 1925351))) (node (node (lf 43433863536651) (lf 878297594512916496) (lf 43433863536651) (lf 43433863536651)) (node (lf 1062952877562298508) (lf 1008885487811264528) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 128106595147913) (lf 7896161332227578953792) (lf 128106595147913) (lf 128106595147913)) (node (lf 893035) (lf 127553281785876) (lf 893035) (lf 893035))) (node (node (lf 46731190542357) (lf 954852741669879836) (lf 46731190542357) (lf 46731190542357)) (node (lf 93091568025198314593222676) (lf 1008889885857792024) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 102158438002440724053245970) (lf 738675560972320788) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16577781975) (lf 17181376568) (lf 16577781975) (lf 16577781975))) (node (node (lf 31337759301641) (lf 1008913530995081268) (lf 31337759301641) (lf 31337759301641)) (node (lf 516157) (lf 7822203200455068467230) (lf 516157) (lf 516157)) (node (lf 778333) (lf 1044942876092203076) (lf 778333) (lf 778333)) (node (lf 3326229) (lf 7305793455477668479024) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 1335431) (lf 3260711) (lf 1153035865627951152) (lf 1335431)) (node (lf 221203) (lf 1008911880586788928) (lf 221203) (lf 221203)) (node (lf 1548349) (lf 864777995108745246) (lf 1548349) (lf 1548349)) (node (lf 6241820749) (lf 6789032397843495747592) (lf 6241820749) (lf 6241820749))) (node (node (lf 13490004103) (lf 3375457) (lf 13490004103) (lf 13490004103)) (node (lf 12416508069) (lf 7084261372214724771856) (lf 12416508069) (lf 12416508069)) (node (lf 125907571875973) (lf 7896071253637961613364) (lf 125907571875973) (lf 125907571875973)) (node (lf 16443580645) (lf 129751768203276) (lf 16443580645) (lf 16443580645))) (node (node (lf 9346855575561) (lf 734172511369134104) (lf 9346855575561) (lf 9346855575561)) (node (lf 131403384938639) (lf 7084261376612771282968) (lf 131403384938639) (lf 131403384938639)) (node (lf 59928551661581) (lf 1008923970718318670) (lf 59928551661581) (lf 59928551661581)) (node (lf 7315726385) (lf 7305649325995941199894) (lf 7315726385) (lf 7315726385))) (node (node (lf 117110136348821) (lf 86866653634590) (lf 117110136348821) (lf 117110136348821)) (node (lf 31339772698647) (lf 7822203199355556839452) (lf 31339772698647) (lf 31339772698647)) (node (lf 134705007206597) (lf 11812429872) (lf 134705007206597) (lf 134705007206597)) (node (lf 17249001663) (lf 135253889826896) (lf 17249001663) (lf 17249001663)))) (node (node (node (lf 2483200005) (lf 3359031) (lf 1153052358839484472) (lf 2483200005)) (node (lf 10551816850382935736334) (lf 116553870311491) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 4362592287) (lf 8265096195010743402526) (lf 4362592287) (lf 4362592287)) (node (lf 6375989279) (lf 134149546344456) (lf 6375989279) (lf 6375989279))) (node (node (lf 9597722763) (lf 3252619) (lf 9597722763) (lf 9597722763)) (node (lf 15637880969) (lf 7084360451406527102992) (lf 15637880969) (lf 15637880969)) (node (lf 8486466154191170060422) (lf 8265105214304626065460) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7986798631) (lf 108861181181966) (lf 7986798631) (lf 7986798631))) (node (node (lf 97316511015049) (lf 107212584878104) (lf 97316511015049) (lf 97316511015049)) (node (lf 12953460911) (lf 6715425574329711493144) (lf 12953460911) (lf 12953460911)) (node (lf 100949364581849158054887438) (lf 698140415009931276) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 16577880243) (lf 17181212708) (lf 16577880243) (lf 16577880243))) (node (node (lf 47832447049751) (lf 95668450983982) (lf 47832447049751) (lf 47832447049751)) (node (lf 7010591510958326464662) (lf 7896026204447548293148) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 65426780905495) (lf 792723704772952100) (lf 65426780905495) (lf 65426780905495)) (node (lf 3227907) (lf 7305658340891777351716) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1543577607) (lf 3547567) (lf 1153049061109858372) (lf 1543577607)) (node (lf 417827) (lf 963886881576763476) (lf 417827) (lf 417827)) (node (lf 11806208975238779568176) (lf 8264961095818015064110) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 140752589668560) (lf 7674674271766769500168) (lf 140752589668560) (lf 140752589668560))) (node (node (lf 9731940485) (lf 107212852977692) (lf 9731940485) (lf 9731940485)) (node (lf 11476967565) (lf 864770298527350800) (lf 11476967565) (lf 11476967565)) (node (lf 7047028805) (lf 900825483691229248) (lf 7047028805) (lf 7047028805)) (node (lf 15638257865) (lf 1153035863346249742) (lf 15638257865) (lf 15638257865))) (node (node (lf 10134659219) (lf 819744752848519196) (lf 10134659219) (lf 10134659219)) (node (lf 16308953267) (lf 7822284261949826400280) (lf 16308953267) (lf 16308953267)) (node (lf 6510223433) (lf 10403037198) (lf 6510223433) (lf 6510223433)) (node (lf 134706416615604) (lf 130853695766576) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 118209782210711) (lf 98961147199523) (lf 118209782210711) (lf 118209782210711)) (node (lf 4362543129) (lf 1008892084881031196) (lf 4362543129) (lf 4362543129)) (node (lf 712777) (lf 891809493645049904) (lf 712777) (lf 712777)) (node (lf 3244301) (lf 7674737338654227218470) (lf 3244301) (lf 3244301)))) (node (node (node (lf 11208417415) (lf 3539277) (lf 8707908152260916215888) (lf 11208417415)) (node (lf 15369412773) (lf 7895891089861657165840) (lf 15369412773) (lf 15369412773)) (node (lf 565315) (lf 954858784151945262) (lf 565315) (lf 565315)) (node (lf 1990891) (lf 8707800026287440527368) (lf 1990891) (lf 1990891))) (node (node (lf 81604190059559036492267526) (lf 864780748316999696) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 26941189349391) (lf 7896161305839299887120) (lf 26941189349391) (lf 26941189349391)) (node (lf 128107132035209) (lf 954873077803089992) (lf 128107132035209) (lf 128107132035209)) (node (lf 15906717924) (lf 17181081620) (lf 15906717924) (lf 15906717924))) (node (node (lf 46732801122309) (lf 963856087936163868) (lf 46732801122309) (lf 46732801122309)) (node (lf 99517816152213) (lf 6420178592157042720796) (lf 99517816152213) (lf 99517816152213)) (node (lf 16309215443) (lf 882790749048438804) (lf 16309215443) (lf 16309215443)) (node (lf 7986913385) (lf 129755526299716) (lf 7986913385) (lf 7986913385))) (node (node (lf 1677893641) (lf 100060793167926) (lf 1677893641) (lf 1677893641)) (node (lf 516147) (lf 7084360459103108497438) (lf 516147) (lf 516147)) (node (lf 12765570287955020955674) (lf 936857584546742342) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 3473693) (lf 8781532981377116962864) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1597579) (lf 3309867) (lf 9003083061446384140336) (lf 1597579)) (node (lf 1269907) (lf 109964249628744) (lf 1269907) (lf 1269907)) (node (lf 4094074909) (lf 900806791993557022) (lf 4094074909) (lf 4094074909)) (node (lf 6241755165) (lf 81372987424776) (lf 6241755165) (lf 6241755165))) (node (node (lf 10268778629) (lf 3514795) (lf 10268778629) (lf 10268778629)) (node (lf 15637815463) (lf 7895918111459421437968) (lf 15637815463) (lf 15637815463)) (node (lf 8412670170696942895236) (lf 7822320306140008218676) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15906676933) (lf 8560081960708442816524) (lf 15906676933) (lf 15906676933))) (node (node (lf 44531361898505) (lf 711652308504789016) (lf 44531361898505) (lf 44531361898505)) (node (lf 8781505959783715651726) (lf 7822131139562495524888) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 100344827939109294114947084) (lf 10402988040) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 13577299093589848621104) (lf 7674728322658879438870) (lf 13577299093589848621104) (lf 13577299093589848621104))) (node (node (lf 7822230220957885309074) (lf 954870333990141982) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 93694038668630720082395158) (lf 7084360458003596869660) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1098999269653364932) (lf 13288824902) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16577847487) (lf 134155988795496) (lf 16577847487) (lf 16577847487)))) (node (node (node (lf 10000343173) (lf 3506487) (lf 8560181070686570725444) (lf 10000343173)) (node (lf 86441664369572064459407374) (lf 117660831105100) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12953575607) (lf 7379508373079091216430) (lf 12953575607) (lf 12953575607)) (node (lf 1827031) (lf 6494001586253917896712) (lf 1827031) (lf 1827031))) (node (node (lf 13624500363) (lf 3449251) (lf 13624500363) (lf 13624500363)) (node (lf 1044936279761125512) (lf 7822230214356251344912) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 4899528773) (lf 7896071254737473241142) (lf 4899528773) (lf 4899528773)) (node (lf 15638257863) (lf 130851414065166) (lf 15638257863) (lf 15638257863))) (node (node (lf 114910844559501) (lf 954846689523949592) (lf 114910844559501) (lf 114910844559501)) (node (lf 1450129) (lf 810731501045317656) (lf 1450129) (lf 1450129)) (node (lf 53331750412365) (lf 792718755963994124) (lf 53331750412365) (lf 53331750412365)) (node (lf 958579) (lf 114360350015526) (lf 958579) (lf 958579))) (node (node (lf 118207768879251) (lf 107214061289518) (lf 118207768879251) (lf 118207768879251)) (node (lf 9076653869361651826838) (lf 864776895597117468) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135804116164759) (lf 1071946881670430756) (lf 135804116164759) (lf 135804116164759)) (node (lf 3350935) (lf 1153029267752779812) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2617368583) (lf 3293509) (lf 8560226107782356140102) (lf 2617368583)) (node (lf 1466531) (lf 1008923970718318659) (lf 1466531) (lf 1466531)) (node (lf 1441187618913452080) (lf 7822284274044454305838) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 827427) (lf 8707745983091911983112) (lf 827427) (lf 827427))) (node (node (lf 1171471) (lf 684626312694005776) (lf 1171471) (lf 1171471)) (node (lf 12684927117) (lf 900799095412162576) (lf 12684927117) (lf 12684927117)) (node (lf 5436416009) (lf 8265042170506912530496) (lf 5436416009) (lf 5436416009)) (node (lf 16040960235) (lf 82473304375316) (lf 16040960235) (lf 16040960235))) (node (node (lf 14161207443) (lf 900805692213452828) (lf 14161207443) (lf 14161207443)) (node (lf 64324987412501) (lf 7822320290746845429784) (lf 64324987412501) (lf 64324987412501)) (node (lf 15034097864) (lf 828747553117241358) (lf 15034097864) (lf 15034097864)) (node (lf 134705476960436) (lf 107764488110136) (lf 134705476960436) (lf 134705476960436))) (node (node (lf 7896026205551489900690) (lf 98966985883700) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 12953526455) (lf 8265096193911231774748) (lf 12953526455) (lf 12953526455)) (node (lf 794709) (lf 1107982275759226928) (lf 794709) (lf 794709)) (node (lf 3375377) (lf 9002947947960004640806) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1122313) (lf 3490127) (lf 1153051260938453072) (lf 1122313)) (node (lf 56628003266567) (lf 6641530507245635469328) (lf 56628003266567) (lf 56628003266567)) (node (lf 1614019) (lf 8265096203806836424750) (lf 1614019) (lf 1614019)) (node (lf 1990819) (lf 1153035862943596552) (lf 1990819) (lf 1990819))) (node (node (lf 87420906365063) (lf 89619861962768) (lf 87420906365063) (lf 87420906365063)) (node (lf 25841409253391) (lf 6420169582758764707864) (lf 25841409253391) (lf 25841409253391)) (node (lf 1044949476249747592) (lf 963880277192065096) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 7449927727) (lf 1153055654958497812) (lf 7449927727) (lf 7449927727))) (node (node (lf 99516071190675) (lf 1008913529384468508) (lf 99516071190675) (lf 99516071190675)) (node (lf 101716973625493) (lf 7379409283991684235292) (lf 101716973625493) (lf 101716973625493)) (node (lf 1744981) (lf 10403102742) (lf 1744981) (lf 1744981)) (node (lf 7986815033) (lf 17181474884) (lf 7986815033) (lf 7986815033))) (node (node (lf 101715094462613) (lf 1008906378532118582) (lf 101715094462613) (lf 101715094462613)) (node (lf 11584834534455200006170) (lf 7822230222052832739358) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 1810587) (lf 140750777180230) (lf 1810587) (lf 1810587)) (node (lf 3408159) (lf 7674737344151785357360) (lf 3408159) (lf 3408159)))))))
set_option maxRecDepth 524288 in
private def p35798 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x189c22f4231843608c28fec63d0ca147ee05b80dca3f3088410d80dca3ef15cc39d51f5816e042a8f9c373033547c612e82cd0049473e02d91cea3df0e6414351ed888211a28f5c2f30e0d47a600b8682a3cf1ae4254c479095147963c187872071478e23c8067095547861a78414a3bf101c20982e6a3bb096c3638682a3b70a1c8ecc8130f95475e15582e6a3ab1d1c3a28abea3a7021c405c80b23a323143e6482b916e20aa8e7c47909524736043886390c6230c3e551cb802a006c08551c985960c628e3c8cd110b22fc44251c58d061cd430651c38d3a1bda8e0c3cf07ae32e2135c251226209aa8dfc43508ad22f621a84588f871f0c45e51bd8c261e2a246c477091946ee4618862a373094413351b786321c1a8dac28d0e0d46ce210878ca3631aec36d51af9b621df46d151ad88ee1a1c269848ca3571c1c16584148e631cc430651a9859602ec0844e899d12049c08c8eb89d133a240908e92a34f11448cb51a5838a190412651a38c8611443d350cd889243328d0c63f0ee61e928cfc215087606a411d519d842a10f407a823ca18f10d4863519b8c92116c8ccc89d113e214a8cbc21d049111ce31d84728a470b2c199831e8a3b14742f88522a16f187437a90b688e71eac0d2c4450f4d067e0cf800d034911c6239840108e1462e026849a8f6b1f343d9c0070f6a1eca8c3c6e50a1512e603c84b89e7b0ccc88644b98902170c36484b89e03113c3d4477f8d321262088c05700b2016c02a80530246044475b8f071e9e3cf4186829f1f063c043658f8b0efe0a747b04f01853e3e0c12d829d052a3d841da877f1f151fb634482668223048c08a805700b2015402984810fda35fc7558f011e060c343668111097244fc320844904911fb6091812500b2015402987ed1ea23ae479f830d053e44fc14e8f8f076a3d8c3bf8f968fdb048c08a805900aa014c8c3918b053a465c3f6829f23323aea8cbc29d061a465c8ccc7871d65461e2408f390d9a461a8cbc30d053e3aea3f6d13f0d9a120408881d709711e8e22587a28f7b1ef43f645978b22165c306519581760c4c084519386ae10528c8c34f0771463e02681a0a31b055c0f0518b80a645dc7a08481231a12e4364918aa31b014c8bb8f410b86462e3be8f46a31313948b95187a2ee12e47a985c30efa3d6a8c2c47f04b2013c01251838ae218328c0c4e722e945fe34f84a0a2fb35a4306517b8d4e013c24e485f912a217a8bcc8c5101545de27591758d7e45ca408c15908291efe3df88108fdf1efc3f740c18442030289ac0bd02151ff689a87fc896712042595173890212d28b8c6c522df1b3418d51638902458a8b6c26f0049454e8a987fca2d70c4c20a51698f8a200a8b3d13b118d459614a86c70d961ea28b1c6cd0969458612d82949fd71d1c3ab8feaa2bf05740ed515d82ae076a851c6252145456e1658331063d4566217822ea2af15a42d051558c5e185429a864910f321e48a9c8d5112d45460ca81850049453e0c0818f004908be313822ea29b057420a514b890212e28a4d1370c91451e1f59142a28b0fac2139143867a11a28a0c4810d9a12e289fc25b0d9a0a5289ec42908dd1f5e45b87d6a267086c899513b91aa21e23f5c8ab0fd544e6397875490fb231442d47c58f8a21f289bd0b3113144d646a88c6a26710a4118446b866e11aa898c85f112a203a897c42721d1429633190a510b144b60e2820ca2570874110810aa2530cb41948aa8a24f1d1c210878ea24b0cdc8855123906a22fc46651219f361c347ce511f85960c6a88ec6bd0db5446e1ef8f4aa2331a5c3ab86710db5445e3c187851ec944567b587871f3d444e3fc88d0a223030c37690e891631f14458510fa166441a886c42708d1441e20f9106a2170fac23450a987ce42a2884c25d04be1052874c2cb05d9232621990e88f830f4c20d832d08ba21343e088c9220f18843a3878ea20b10cc8695103a1c21162880c7c50fc604aa87fc84d0feb232c3fa481d8f221f9687084568f8f214c09587c70fc91ec63d8881d059143f6136842b05cd092e083824aa1f7057c12450f9909a20ce4658832a1ef120c242860ca16b42d439250f5865a116a879c45921e343843c850ef869e439a876c0e7216143ae21b874721d31164870878ea1cf0b2c2158414a1cb084c3108224a1c70f4c3a384570f1a4386859884ca1bf0f5c1e98b3aa1bb10b486dc18908bd4366118822d085a068286bc4350866313286ac30907fa0e8a869c347074543461f1820ca19f18843c750cd843a070c12450cb87d21d5a1a5c34b0745432634b86daa18f107422d50c58d46127a861c8091027230c40950c181ce18dc85fc41d216121561958eb0821f043c00981108f931f2442a48298f9220a2451c7b11146198a412c8b3104922b618488ad1043235441050bd82ae009285dc21d049542e62b885a2a16f1c843c890b5915e42ce46588c8a1630854196843708b608f4857c84b215b23543fe4805913e2012855c3e52153109423450a788560ba2852c8c31145428e21782308ff31f1c3fc50a182561fd446587e0a13f152484ec62f0c9108be10d818b045d426e33b866f043a09240e281c30ee9117e10d822e88bb117c1f7845ca133084c30a841b0449425e10a8631086e08ea84ac0ab041d424e19487010e4542461e5843308b9) (ReplayFast.packedGroup 6 0x235634a86da9197131c25e8fbc918b22ac8f348c38d3e127245fc0cf004922e696486b905f222aa45bc63d217522ce3d58470845b189411648ab90d6206c14247eb8fd6001a25bc6bf096d22a602c923c914f086c86c489f8d62497a433c5ed10cd1f7603387dc913b096c8b24895a22e4452449c0552549224602c92608cbf018c32f488f88fe4922445c06724f116de23c85b69113019c944488382b247ca3f6c2510fd908961098224846f085411b423d842a08f2132c25104c9098e128826284d3094413442278426089a248c477092121fe1e29104847f085411f423b842a08ea11cc21504710a2612982888503094c14044ab88f212aa142c25305090a0e12982828497113412544a788f2129a42bc4d7256d055642b81549083215c420480790ae201a3fdc8570ff51f9e44f87e690eb227c44e4873913e21fa424c89f10e91f4642487d08f7722543dd4869912a21a23ecc8950fb102d645980b490e322cc43947e391661f8a41ac8bf10691f4e46587d287ff232c1ff486d919621c240fc8d5103d20de46a88368f7322ac3dc4845915622e2283c8b70a0d0d36462834c8f5f230c3d746639152198a417c8a70cc517de44985f6905b223c2fb481f911217da3f3c8910bed1f4e44585f68adf220c2b7450790da141a1ffc84507fd0d36416834c8f7320bc1a642c9903e0b220aac7e702a902d63e980b4800f1ee400347b78f6e001a3d7c7af000d1eee3dd8006a5931ae4033852909514a1610d9284a58f1b14258528d80c24a32962c62523f949960339264a4e71334939438f89020e3a14ac25b05294b0e3468266a3cf019c8f351a5843a46928c3c483230d467631b919ca31711fc8c54f3d88823cf28bfc47f22fd1dfe23f877ea32b01cc8ca50a38436428a0b1c21f02c5142e241850a8457086c115422d843608b2119c21b0465126e23f849a894311fc25044b7890212da1adc25f06b515f6242857c848f0874123424d843a0932122c21d0489433e21190ce893b11fc24e449988fe126294cc6c92531468622591a0a27f01ec89f517b88fe45ea960c40f08160ee295fc5710b894af60dd8024a57703ec01252578c4e0682178c15724ad0bae175840505e14ae62749172a48f135c92352b78072491a95ac06f25671b148b952b18d3e0df2877c44721dd4abe1ae81a09037212440d524788ee1a1c92352ada1fe1152928c47924a1450603d91408b33056c30645938b32164a955c25306020a12247c477091d0a1e1298286a4bf094c946830124bd1b2e08b8086876b01dc12d83b50d954aa634e9138a54f00ac0fb8088a4a316cc255488d84a64942443c5f7110e22fc44652a58d5e4982951c0b90c194a8603a914aa53f1b84306529d8dbe1bda2e0d1d9010516ee2e085baa5371afc25d9172a533120403c85c3096d4a5e35f84b5890201bc25a47db91861f6a94ac01b02254a4e25d86daa5231b0436d484391aa210c1ff526f8d7e49ba947c42b0719498612992608fbb16cc3ee528d8d6214c4254528b8cee1c1a3eec4790d721f74944c39724c94a1e22290aa8b53120435f84ef096916962d285fb0b51127e23f849e90cf1ae40338479079e176c93287dda4a612aa07cc0f90fba219a942c62704594a0e3338706a503101418c465f8cbe196c1cb828686fb11fc024849c86e70df41b98414a4ff0e040cf527d8ce619d4012527b85e6043293cc479073a16dc9329253a4a621a293bc4810d2a0124273849ca4df1a6493745bb8b76183293ac1cb041949ce02d86b4a4e31ccc20a48a5918a229433151ef816e04cc086408d84a6016435b91ee8117113c20a400181160004046526f89ce1b6a936c477005e123a935c6df0e0d46360ff918ca49f493c37b51d18fea1ffa42dd1d110b549a601785cca4cf166c3aa526584a61ae4143526388a2190c3d251db84a607bc1cb91db0115498617c8284a4bf21a492982848d6b11e435a85b109554976228925b8c86465a92cc87d10c9495e1c081a0a4ab1dd43618472a4a7225440c525185f60a12927c6770ea9173623b868f0b0e123a2e5c5cb0c021732926c07b22c5492e2b885c8a4931cbc3518682a48f162424750c588fe4312922c39d247516de35a85b709551f3e04483bf912a1f3a1dec3bd08120efa91dc2532475490e22290a88fbb22dc3ee5241801a00240ed523f8012077291ec253050a4764044523b8d5e018c14344b1890212c21c7c07509690e2e1c78403071548e631192378c72194291ac1c50c821722919c18b0c4e168a918c4f1245f1a6436d522d8bf248ae22587a483c707ec0fb8ee683bf078c00a81dea453055c0cd475f8c4619423acc75f0cd21d62913c3b5075e0aea2c9c5930c1948963978756a4471cbc3518756a443481c90e42958892113414a521f8c4a487631d8650a4372c5c58983c51629486622383b6a42f19fc012521582ae0772909c871119621ea908c54d0ab61554685426784a200cc1334249843a110c855824902ae0682907c0b70219404605b8108a01f403c8088709201943ee10e90fb0c1948360c291fe8d971b2c14a520b8f56195a291c4410a45482608682cd016e0bba903c47f0c461282902c33d2407109c222846ea29b1bd483f4659a29a092232bc6590bf2195a423c3ff10ae211a41dc8bf1075480623f86a30942189c2ce845ea3ff)) (q (ReplayFast.packedGroup 6 0x71412354878c8207148cb54858892074c12254838c0e180c2e454818dc2142aa3fc189071551f614682b886430f8c14882b8863b0c84205831ca8f7062c942545b885a516aa3cc56b103d51de14583bca83f507c3c843bb8ee60eeaa3ac3d3079a3212a39c18b0b4151c60e4820ca8df113c3d3546da1664ef2a35c62521b9517e22287ab28bd51a63099126a8cf4bd40a441638af2058aa32c429224b110489254638c4a51863d5945ca8bf10941f3846c8777072c1dd545d8c76194aa2dc189045520a618488290a714f9e0b293e6a8b318743c8545787021d5aa2ac7350af9514e1d5807722b9514639b9372a89f1094236544d8df211ca413c309100a209a891d12306d54eb631193aca3ff10a48ff544b880a1004201828b06361e541dc5449868e0f241b554478e8e46caa22c8210611510e282851ea88318ec3d4482f8f7620baa1fc6f50f2150f646993bca8771d1ca03543987be11a2a1bc34707924fbaa1ac427067a50c2a19c26d06a20e12a18c44508d150be215942aa84f035ca13542d85960cd4227831ea8570d3ca14c26d0709509e0688024a84b0cfc13682b8a847034487e54218652115aa0fc7e711a150763b3887ea8371f943c75419868e505e3a793eea82b1bd428294138f2250469d08518a81f141428c54098c4a5022a06c6f50a31502e0d38206a813428c22f804501a605f40125407868e4fbaa02c27907414fbe21093eea80710ec31a81b70ece08fc1d19401907620029ffc6a309394ff6312845ea7f7113c18c53f98a82424a9f8c42f27e14fde2ba8162a7eb0a4c0808318a7e742cc3c753f18c4a4e6a9e1c427067a4f0a9f7c36d106a23343c75147884e11148a353ed83120e229f5c26d070d4ece213833327654fa62b885c6a7cf1cf41c453e581b208aa9f1c16508bd4f862828538a7bf06441c453dd80e600929edc669271d4f662aa90b6a7af1d143a38c9ea7ab109c9e153d38c32449a9e8c63d21994eae22693aaa79f109c1a093c2a79b05b411253cb8d2a1bdc33786daa79342cc89346e98dd2142a9e3c38d081e0ba29e2c40b05d14f0e22287ab08dd4f0630c87450f1d4efe2f9851ea77b1d1486753bb890e05942d053b988e6188c9d684450c761e94945d2550d864a2a9dbc19708bd4ed619d93b3888211ba9d8c1ad07454ebe1a38842a75b18e432953a5a74a146a9d5c103116d4ea63118652a74f0fac1a18470905320a444053a590e21fda9d1c6c909694e8642488d0a73f142c306539d919e21c428f539b81b208c29ccc69f272f0b9c9cac2cf0ded4e4e02688c2a7231a743ab938f8cee1bda9c6c28b06314e2e3e28534a7131894118538780f212ca9c2c7e310054e0e02c84cd0d72022443184aa84cf1a4c133538194e6299c07a8a64a6ff015408e8082a6fb07d498d880b000108a602281a3043608a430651b18d3646c285ec07121794dee0948000a6f31ae4142537784ce048c8e95375877e00029b9c15906b54bd603992f4a52b01c494a81e4a6e300b409191d326a94dbe97a831703ae044a088c089022200029b6c63b0f494b3e03a92b2a48f00ac953885b248d16362c692cea6d71f144165369835e1eca9b3c02d0f9a45e43f651eba3d60a129b2c67125154d8e29491cea6c300ac26c930ca6bf0d84131449f8d4e127a9aec69106ce020c9adc80b04d14abe34992aea6b3190485d47338e660d6a9abc04909354d563448266a6a71a9c02784a0a6a300bc04446cb80520154365534f82ae0dfc0d0449f809e127a9a6c30d23dd4d2e272837ca6931a1c9a053478d264c329a2c69323714d0e34c84f106f9431602690c4a683123c24686170ad64cfe28f887110594cf634c9324911b1acc446533b80f6460299cc6b311214cce1b19332a66f01e48ba53358d261232993c6bf264d4cae3598029022e4caa999c69104d14cc61a783baa65f1624984532d8d66016408f932b86024ca604391d905094c9e275838ea64b139c24e532380aa4a344318084a6431ebc3ea80cca63f10fc855531d80d204c405b927aa63700e498cc36104d14c5e0318397050d4c562fc85c8a62710ac87446018c021942988c03b0d264c341b0826aa61f019c35c888ca61b1624247530b89ae4c22455c8ab09554c2634991b92262123a983cae514de06ac54c5305884e11a420582eca6070e441435301a2f209a297fc06f0b514bf618891eea55f00ec24782690afe4aba97dc7cd22f246e297cc059254d4bde3d684610f514b46409927b24ca006c96848c58d72019c17d8527118949ee35c8067102649ec14252f5862e1b1c8b052bb82ae4aec90a52f3804a073408452f18af61cdc0b1525180ca494207cc061251a0bf407c52ef869e0e12976c2d30d054bae2ce84a0a5d30bf455652e78cde1bda972c6bb24d546b628791aca5c7112c20a52e1880a08c296fc3a903c14b7640f87f2a5b71b148a552d98c46168245cc05f11714b5e2f585d514ed4b5622892d38c8642ea968c39103c14b3e347848ea59b06b425552cb88020f0295bc04323e54a961a78386a51310a422f527986a2058a92fc6992361494e92c84aaa493190c123523d8c061942862c59d21893eee03784b29197232c7e084d31f7547ce34c849ca30f212c22c51658172461a88bd0ad0475445635684a8a20b017c95250d98d5e0a127ded25324c9) (q (ReplayFast.packedGroup 6 0x224c99c8e04aa03372ca72c7111b9937be272917a9bc312ec8bd84e31b1313646f74d478082219c6f08d4709c6137c7004d4780ea01e403d80531a8e35246c58d671b96382ca724d4780a601ec03c80750e3603de6b28d891a8e3724996802901620be407b532d8d9634e26f0c04100ea01ec03c8dc31aba376c69f8d831bb200a4270932d0d9637743e58813248a377c3ca8de0a9ff45243c854fd9b920be46b254fba6de370aa7cc0790b8953ce03994f2a9ef1e0c6e054f58ee60f02a79c221043a0c340844137826204dc02054f1843e088433c867b004953be3618706a9db216c95354eb827644aaa74c4bb010d539e17988130509539601486cb016203de07b87caa9c70be40f7839726fe476414054e1a18646e2a6fc413080e086c11080dd008e0ba2a6ec21f0442096c03d8024a3a71a4c01d91d323711f6e188810e8cc3016404340f784a61f6c4098285050203dc33081af0f5d536e2948d9ea9b30be455554d78012044aa6acdd91c0622346e454d39bf636344708dcca9a318842118790a99f37642938dd6a9974674a53d0af08b14a4e6ed84cf1bad14ae4d9852b0a5237ea6ccc6210f2126ce30586050bfe18246b2917d0a4e358a3f5c7eb02f523be362926a8fbb13343ee48e183e216cc9c148678082365c69c81190246355c0348d1e8083219c47780411b2e34e408c94a690cf23bc4d980a30826087c203822110ce532c0124867808223bc4d984ed015602a4209840711c2367c1738299055636544338d9884cf00ec349929304cd529ea538d56936723bc4d9804101361582a5ad4cf09ae52d2a67cdeb099637baa5ac4bf1bf126ce4778413080e26cca52c2af05cd26ce110821f299e0094240927d296a23bc02094b11b2e104c203840d05ce0a64a6889b31bd63714a69831b1be2529417d94d51ac15346209840d29a212046fc8dcb0826103418d8e05294a0bec6b394d58a6226fa4d9c48108261034a6a831b294a52cc4d984c11c1d535693e94d388261034a68d4a7063249aaa67c413080e532e12c82e6a9631a7c02184f30939514e28880350d2646e425e9293a26212328c2c7111a950106203841300820b9a705cd6705f2372a6dacdb505f235626b8c413081a514a020cda10442087c12c88ef008200946b88d971a72088410f8259008200948c28d9d024e144425e89030152287a6b8c4811b3d202e405935e9a5b104c203829b05cd349e35c91ce9a471a5494e4d1d89b2137c6f64d1b810e476444645c180b2170444648ef9a46368c7058d97296a104c203840d0d2a0b9c4778d1b1a5a532c6b88d2705360c6c94980f929623472a65c26f24f9515e35e87a8a6df34f46e68dc701f2356a704d199213d35c612c821f04423822477c40708260b9c7058d9726de0a6ca598d71081a0c7c12c821f044209bc012814111dd514e18d94b09a8700a40178d42a6df101c20982e71c160884209840d043a044c14d831aa39b1ac48e74e11899a13646f54d3b805a00a469d4e09890245b26ffc05b239a49ca698c7951c1134966ff82e69a47104c10f84070442348c7088d3109764acc2718d270982349293fd27f09b613846f6527f9a52134c6924e119c22365a8b7c7111be1458e209840d04420874089916f071d38463888da89c1f1c446fd4e0ba3be52d46ffc6a12539373e8b182bc9b1f0a5c1734d71823a048c6994d2f8e22365a07cc0b1023214c407c4d239a4652d4209821f080e08843c387830efa34bc698d18505cd34be2ff86091bc637cc6c78df49a4752d424387870f061df46b885ff0c12348c6978d311b1f1a74954872f28ae16826b8d4b51b2e1df43c3802f1b9e35c442c881323761c447058e0f1b1e37fc02d8d910bb602226c7cd8f0d8a1b247064e0f80b20a1419580869c17365ca5a8dcf0e2200bc3be86a90d5a1abc6c78dff9bf637f43ca8dfe9b9f1df438887cd10fa1a1c7054d6b9ada1e546b54d9180b612aa6c7c6050c1208848a58d8f1ba217247068d4f26de1b2c6b54d8f8972363c3ca8d4b299636326c7cd91299635426b8c02f0d0e121c42b848f0b9a15fc6cc8e110246044404381e71b1e016410d8dcf24fe35c26c7ce110246021c02d811103e2079c10f822104b60a5c6c78d7900a2383a6c7c21b043a363a708c21b1a6a35341c0819f03ce07fc04480571a6d363ea29819f0702363a707c4810049382e0179269091e15fca678e0b1c1e1e5470854cf8d3a4aa494e8e0ca99b11fc24084fca99707c408854c98d0e1a246ea804f1b6d531e13a82e6a42f087c110867d242d53162c38a38a987016ca60c1fb011149f610f822124f952fe13780509017202c04154bda586203c1df8110a977133426f8df6a9731aec91854b78442087418b8112a94b088410e94a4a96b101c20982eca96752cc17e82f91b9952ce30586050bfe18246ad82fb22f952c6110821d022552be110821d022644ac1798115265152b68ec8086a957106ca54c43708b1529e09c912a89d313a427382bca94b04e408454a385160f8c16054a18d3e1a742cf50f38c2643caa4fc433073e1164a4ec83b109d526e372860ca933097412d8318a92f189c05e860ca92b073c0ea8024a92715c42d042d185a20c7aa48c6112885523e224864103ae465a3adc6710cca1d6aa46c50109f61afc8a5548b8892070c12254898c82) (ReplayFast.packedGroup 6 0x4d1c6dc4d5d801201040248045008e101c2088385004e369c9af8dbb0b1a4e446e04d4f8d264df26a3c693263534fe69f8a6902de29fa69fc17502e2298a697c0f9001201040f48d95008a34bc1518d749a5f00240208047008a35bc0248d770d26009c0fd92fb0001227e6f68d7b1e564c446f348938d7e1a54355c4eb0db507a6004929b01f301fc6d380f903d212ec9588d690d56133c26d927f1bd6224c00480471b9d224e2408da729ba47e46e2813505c61abc6b08dbb1122215e01690c30fd91aae0f480f91b4e12ec9588d888c170964023802483d3368c07c8da703d2227c305802f005a1aac6a78d468c17227c0f480f91b4e182c42b88931a7e215c24094dd296e01240238d611baa36ec68dc055023a346a449c0f903d2182c240889329ba01248b78dd4912703e40f4889f0c16215c6d388931a9e380c3888dd8912737546e28d2f00b237546b0811d1126021a6a7c69f2695224e6ea94b31a9d215e6d3800900a601ec03a91f911260b8c08a8de11a3636ea305c1e901f2369c209840d10ae182c004805300ea0c6447791f9022a0b8c04391d31b6e36d46a748939bb2224c6e4460b90ae227c0f480f91b4e182c69fcd3f1b9201646ae4d3f882610344778d3f063135763578d5c9127359408e94ad112535766d38413081a23bca5783188c17215c44f81e9090203e403f860b1b8601646ae80470579357610f822123f2009408a825923a636da305cd2f2966182c02a8d4f1ab304740434d4f8f96204c86c95009a5f037c305c7110c15215e44f81e901f2215c6cb8d4f00f604746974d4f89025374023804500f652dc6a78d489aa304746b24d4f9a9e01549234d4fa65e35626a4cd73023a354a42bc0f903d21204a6e8047008a01ec42b8d731ade1c446be94b71aa601548e948579a921f3443e88569a9307dc0004d2f9a5e182e30586050bfe18248be8d3f1c05227e38d8d9691170b8c15e46ab85c636ea0f4c0f90d56222c0f48027005e00b40158da705c636ec6b7869f09421674a7b41e9843608840f4889f022a037244fc71b03d2352402d80870f9a45e443e8da70dbe030c17187ed113e36ec34f86f69a93369c6fb91f9026a358c17180551a3636f20f4c047008a002406b81e922f21fb46c941e99a92087c10e87cd10ca021c044811d03ce367c35684ab0b5644ac0ee8d5303d235526a4c221043a016c02c80551b8e358c18b8108913f084402d86ad010e473c3e591bb1a9e12aa445cda71bae016c4458d49010e1f348bc8da705c61fb46db488b80b6086c11081151116009c06e488b822a086c11080dd0d5a030c1088049008e53246ea8db70fda202440791bb10be12a4255848d0a0a18cc2a193488d5703e435581151116375c6ee805b23f2009c35680c3042201240238dd51b6e1c3c3f68809101e46ec42f84a9095614bc29693489117045430586050bfe182408e871122fa47e4004912a8d5703e4355889f1c1e369c02d80870f9a45e438887ed1115353e31986870e36123428293409a8f0b8c795489f9b4e00b4388888b85c636fa355c88b01f2369c6eb8ddd0d5a227c6a486aa913f375c12d8073113e473ca678d3f826a44aa44fc21f0442009c017802508fe3752445c0f91b4e104c206831b111601643578d3f1bae377444f8d5d1a8e473c6a4c02d05c636da6a3c21d299e04d40874d3f911603e438880591b4e0b8c6df802d1a374d9c043488ba9ca370a07cc04101f201cc4458d1b2a02370a68dc04101f201cc4458d471a9e346c6a48029230a34fa6a4c6af0082014c43380870f96204c86c8d4905f6375c38091ce9a930104039807129a5346e020805310ce376c6a48dcb1c0a00a468d488b9a8e222c6a7d1df099a35ac6fc488b81f2369c36f804100e201cc6a3805310ce222c6a78d451b8e361c01480870f96204c86c924505e653bc6fe4d4f90ce01040298d4701f201cc0388da70dbe222c6e88d4f0f2a35426e8c029010e1f2c8dd92511afd362e6e887951ba5222e6fc8d491b96362c01486b91116021c70387cb29ce53ba6a7cd491a6e34f46a784cf111503e66a391df01f237e46b18dd71a8a369c6b586cb0f96204c8828dc7008246d47074d6b8976136c8bd8dea81f3369c8ef86a11a8e0104029886701f2133c3568d6b00ee377c0148087239e1f2c8dd932b00ee49446aa532b808201dc6d3853124a236348dac6df0d8e46d2928c6ad24a1377e35684cf1a6634dc99687cb237649426b5c6ad099e01040298da70826103418c8d6b005234fc6998d3d1126227c40c8d4b10d21b7c25594ef0b62353a6b5c041099e014c433860b0c0a17fc30480870f96204c6ef8d5d1ab622348be8dff1ad5377e267804100a6219c04387cb2376204c20684130632369c946932b1bba1b7ca778dff1bbd4cae2678da7220a4a749b74d678d0e123207cc04100a6219c6ed8d491ace00a426680870f96204c07c8d8b00ee372c698c6b9112103e66ed8d671a92010426680f91c0a219c0298029010e1f2c8dd85b71a62381a949cd59251a36fa355d2931bae35746ed8ddd0d5637be29891ce9a8f010403f807b1a8e0af26f0c4e5118535a66ed84db1ba9351e206804100ea104c03d831900a6369c6a388ef1bde35a46ee8dd51b8635746ed8d3f09b64caa6b4cde1267235a43888d66a6734cb43e588132a02)))) (q (q (ReplayFast.packedGroup 6 0x141430b85f69a3b070c22483b695cb103c201826d05d1288618d831f016e4f724d9c41d278126c6310822691fb1d1c1b546ad8192089a1d3c02f0d0e1ab41d380890f9a1f2c43e91bb091e17446c843a78d5a00bc34385e70bb6494c24743a5874e0fdc1d24295852a465a46ac1590e65227e02c90d8912721f48bc92ae9123013497547cf89ea4a5a355c03b0d26123a305c06b02ae07f40f045b78bda17ac2ed8d048b3b087c110860a8a5f01d4a7544118d3a493a108c00922e507a603881e4826f01c408940f781ee347c10881e900d204da0f4c2111b4e104404884bb0a5e010493e81e9256245cc2ce8df709a237aa2cec4bf098a37b22c6cd9d097e367a208c2110a5e087c1108091008207a40548d571b421044012848129b61632208cd971aae103412d949913620be46ca42118a5e08448fc80408423025c6d384130c0a1034304859d0082219c037806d00d201ac18c85c7042216dc3558ddb1bae360c20885b315c91aae2ce804110ce1034036841300d20c642db821100de1814304806b0b8e369c10e8e0b08221aac04993068d57360417c8d54882352d4a5884dd082116de03786050c1201ac2e38aa91562024c2ec8a66842308442cec52f23f114ae349852a89531a4c01d84a88b1b087c1108a21144a0092297c009007a0102295c03b112512a62c6836704d51046a7e8dd887071ae4033881323d508462098407294907a609e91f881f300ec9a240f79b4e07a407b821101f238443e794ba842303dc25d8da701f21afc46a40f79b4e03e434a80f704221afc35540f781ee08461088d9e81ef03dc0f480f91b4e1204a6e927708220e0c8958115095236742408221043e009412c8d52895301646ca4383890207a4a6e838300b201546ad4383881a12040f494dd08260c646cb8221043e1044012825929e203dc07c8da724ee1afc3838382882303dc07c8da724ee12040f494dd1b2e104c206805300ea0c6420882e30705104635f926a870735441c187131bda535401794ac870736fc8e98df081ef03dc1c191de81ef07a46cb82110082219c07b80531b4e03e434a807f1a8a00a404387cb102610440398dc7111a4a746fd441190ce104c2068d63028a34b46fd852b063e4ba21c1c1e91b2e0844020886701ee014c00c8da701f21a5403f8413081a537403c8075264a0c640a28d43010e1f3415683831a7a34dc69994e31a810e0e208840d076e08741c18dc51b02356c23b8511016223f454d936915910e0e29783831b0a12a46aa452f9bc6357c254c51129b10e0e206841107860e5ca7183b71ac2144456440f780a600646fb94dd00f201d407b421183d203e410f821b042200a401584a91a7634d41568d410b3a068c1c1852e8b3b03e42548211005200ac69a8d431a760ab46a0859d0a5f1e146a644a9842200b46c982e31b4d084602d81e901f2369c6a48d1d04221f3c8fc8135022a0b8c04387cb23764a4c8e98d61251a37c2108cd1d1a92016c2518d9703d203e4448829b0422354404387cb237612a44d9852b251a380a254c05b0952021a108c29b04b6030c02d821f04420874039921723ea0094089811508fe021c3e591bb0422227c8e784a70d6216ac2db421180b6021c3e591bb0f9a21f41088e031bda3cac35893350d26473c25585050a5e4d0244fc5271b5116de10f821d113e38342db8d8d0516079244fc6c105161dd2448c05b0826103410e831b1122043c08a80870f96204c44f48919aba128c6a891cf136614ac4488dc89aa304a46a84d53a3a6364a6a5c01923d135260208da701f23524696807100e61aec36f805b10ce021c3e591bb10261c1c17993791b0216dc6c54d2d8d761b7c209840d1a5a46da6a4c05b10ce021c3e591bb102601046cb80f91a92354c03b8d690cb61ac46a5937705364a4a6b4c05b010e1f2c8dd91cf095635a42d98d8c9ad314c42d98d549abb1ac435c8dcc9aa7128ca7d94b326f1352602d8867010e1f2c409804100e6227e6d4888d1b29224e246913123711f3e27888c283d3365c0048041008e0114024802701f207a44498d1d1aba35a41518d6b00b6227c6a481f51aa602243e787cb23764a4a6a9cdf11ac204749914d498012010402280271afa35246a986b11bdd227e6f48d5f0d62227a3e7cd4703ea1f3c4074d6b9bd635e46de8d631bca1a4c08e937c89531f343e59179237612a432d86b1237236fa6b4c0090082035c8954d658a4e47326aec009008201247084d1d81f2348c6d34893912607a46d380f90d2a4a740048041009237146e384c3004e37346b886b11ab6227e08e8dee912707a40048041009203e46d3827900b238446918d712966224c3e58813111a0a1435c8dfa912700240208045004e021c04481f71a91224602c8279023a021c3e5881323762234a6a92c91bf507a6004804101f2369c0f4889300b21afc02380450092009c00780090022369c34a8d1d1122227c6b78d7b1a5f04a48e9489f8092347402c92a70f9a1f2c43e8813111a4d840238da70d26348c6df48919a3a01646d38d771b7637b40fb8129254e17049ae87cb1be237cc40986df0d061cbc6fa86b7112252bc6b041e981f200248bb8d9503d203e40048041008e01140248d2f02520a8c44f4d2f81f20024020804703d2365402480271a5e0a8c0fb80010f9a21f48bc8d5d1bc6) (ReplayFast.packedGroup 6 0x30c13c826d05de0afc37686cf0e3d49de0839276a69b09d40c6838aa69709b415f534981ca10f46f053478896087468e81c3082a492416680730219210642088d2a68b444c867520988b60f3442590ad241148ae99a945a904710741a9872f082a0e24162816503220c2441187f5216648aa9a0c0db00494ce639e878ea66b42ec05b8e0ca65f21cc429532d88560d3c995c18928514c9632190cca64742ec05d8e0ca6371d541c4530d8306064c01252099822334431b8c11241208f2983d0af046d4be606488711bd54a6e1eb83cd169d4946207831a9dbb43fc22d4df1886e0f5ca538d349bdf116c6f2d0af04790de620e92471bca494419687ad06f2468c3cf8edd08b61e9c4268409080242cc6f8479f886a10dc5f943798f5a4a6c983879f1b6610ac97c826d065a10748db845b109a42cc3fa8def01560de4a3f838b02ca0644915d0e524550de61bc820e9bdf107419691b708b621348598deea61752548cb53098dbe0ba2983d29b0f3e1eb41a78db308564be620a82cf29dd4ade1eb8b34a5371eb46d9832d083a498c95b929b0f4a102420e91b708b62134859842b1be3355413683851bde06240c8922a9bdf10746f88deea53718ac85a810f21624a6c76752b7869e112c1dc86c7256d4bb644e807325a53b768d1862b216a043c8588edd17e61c0461a52838cca4a0a975d2f5113a01dc12652e9818626c296fc2c508294ade215834f08964abe20a82cf0e0d4a9e136838aa5370f34608529790260a0a949c40f080a104c90c528d8a9a04b293fcb75036e2c8a93ec40f080a0e1a93bc105004943ee8cb90fb03c149a65a78cd503563042930c61d0c422f5a929c351004949463d68331065a3d72927c42b21ce44241a98682a48f14ac6f24827a33a10f44134df58e7a0e323b8c7711be949160248500a45726cc5ef5219a2124bb420a5217868a103c1d082790645482666880e7182147ae21b8433182146de21a91b6a3d3213485989b2a3cb43fc22e51df81ce3ae28edc63f21b1473e13682bc9d133a247468f5102363ac28e6d1a9202243f28dbc43318ad46d60928e8ca30b352c341801f02190dc620a837105cd45f605b90fca2df0d4c20a51639d761df4761514d8cd219943ba51319b920e32879c10f216a3b12871c41522120b3c3414dfd885637f286cc077113942d685a8c7b01ce2fca85ac0e501d230d2708d4a7233d383e166810c9c1b465c85d80710219382e03492089c0f01242504d1580360782295c52b0f5a34526ebd4ef24c53456676854d19a7158c7cc452b8786107429586ed0f5a0cb422e884b109a214485690b311621e442f786210c320f6c1f48cd31aee2c3c5dc8bdb233e15346eb8b8899a72dcc6698d15233e153461b8dd79bae1c82295c7ad0a551bce0738637047914ae20e83c309760cb422e884d21660fa41368f5d05620a741598dcf1bde3d247d48e3b1e6e3e8c02c86f304ca14ac38a86af10123dfc7cc91bb09ca3e342ed84aa9c0b498ca7791a29c0709d41754dff8ac648447cc4dfd85d237ee1b884149bf3190c22887a89bef065c1194df386fe0baa6f7cdcf16d137b638286829bcf0dc41774de59bca379c6f64de9864e431a6f3c6ed19321eb46f483d716860cb4376841d1bce3124863884d21664f043c88cb50c4245645d54de7879a3234225832d13d627bc6f78df306620a3c6588695223e379c36f8df58eda1a0a6afc6271abd37ce1e6828b191937b63d68cb10a9a37b26f8c3d71edd37be6f783cd07ae32345a18331051602ac1604def86623fb26f6ccab0ac645326f5c5432885379e3d292630c56379a6f4cc99083a1eb4196845d109a214485988b10f2217bc658832d0a9a1c8437c91a31bcf43b46014de5993210741e1832d08ba21348598dcf1955378e86781650e7a16926f0c6350479377e21b823c9bbb037c85d4dd9835208da6ebc6f9234537563e4845a9aef10b46bb4dd3836e18d411d4dd18dea155485a8dcf8dea51626e6c0c30461372e1a78d889b93103c177437786ee0bba6e3c42d08bd371613682c2874f13041d34dc380b2538a297c52f22c5370610d94969b7f10748794dbd80b253026ddc4cd298536e601994bc9b6f13346ff4db589ae491a6d4c03b2615368e02c91da88df110c23743bb88960eea190c093064136562b894729b2714fca484d8d885a4fb26c5c41f2799044601481109b1310ac9f54d8789c64be26c2c03726bd360e01d9308807300e4986456f82ba4b7a10bc05f24c1055610b8154843311f42b740b5843202d23dcc2570f710d3612b834c8593095416447b184aa1ec2283c47b0a0d0a3e198828e9363108c4d84d8180e64d323edc13b0fb535f603393789af713649344d79885e4e6a6bbc627276d35d622188b69ae710748714d718efa4792125c21d049535be214822e91ab0de446a48918d4622426b5c4f5256d35a62219486851f113c382828f223d358e30885510c91358631e86529abf117c11880b722a1357614880690579356e0ca82329aab108c31087f5216608949f390ce9aa718640b784230449354614592189a9b18ec91546ad8c3e1ab26a4c42f2811351606c945a9a871eb48d14d4187ae117269ec40b08020cfc1744d3b847a4e140964d37885a08ba3f5c0b100621faa69ac635035608ea237c34108dd34ce223938c9a5b)) (q (ReplayFast.packedGroup 6 0x18fc3d6946e8a570de499682bf05960d7408a8eb72986447c18c86f901be37f460e852b26f2337c6768cc10ab218dc9b44dfd857e0b2ca618319223e3adc1bc932d142e286c215821d0e0a4d7c6fe82770d2a49dc173803d05793ade1bc932d057e0b2c08a94c3223e0c6437c80df1d6e3074a1e8ced00e218dc2a68e0f19824da621d9369296d3ade15f82cb29860c6488f8379265a285c50d842b043a041c082870526be09dc93b82e905ce011434e8eb6a9870cc415f528d81ce4a32a5bc6f319d94cb61f2932ca87b0b2c215810b225647d400f82e704ee1c12767c4231d9d4cb679e82be9c1f0d3c1db42bfa65a383c15f837907d22d6c631835d022a491c66f943d06560adca5b5341881e0d449a04df5884637d2a60c5550a3d42d62118621216952ee8cb807121754cb61f28e0ea41f10ac0c980db04553ce679c8eb106023d5a8e6c2fb1f5945f63aa8386a1e709b4215842321e653046c450f38c42108c2078ae5297643f275dc06b03b53ade215838b071209d49294eab881e0b9a707c379057e10ac70794e3052211a4631811529ce09b4215834f070a0de42348a1b291e33cc75585db16b53aae10e834f2659383e13694e3085611a46318e0f05861b048b0807300ee0914a728c1c9c1f10ac2348cc104da538c6318a17143604540368eb716b6383c60e91cd01ca06a475590f303b5383e75d8245241e383c87e4ebba2fa09b421590f329be190475d90baa2fb09b4215803f007a530a75dd49523e245f275bd4e300da0a9489f842b08d2318c08a80ab19be4adc60e91cd01ca3adc2658ebaa9c710ac2348a17143609b415c82bb29c633041a783b9076e36241c286bd21e601ac3978697007e009434182211bb9538e215846918c6538c5ad83cf06563d2aa75c03d0159538e215846918c609b415c8115012602ac66f94e329cf30748e694e581ca2152a71d4870bae33ca15fc2bf06f20cf4159943d8f5a0d7408a8fa30daa14ac66f53dd884643949aec7fb287948562be860ca32b162c3f5459b8eaa1a0c2cd90f69aaf059410542bf867a0de46319215183a0afc072842b022a4d741a78d57082a1eb48ca8ec49aaf53cc6ab535d8e3e318a90ac2bf06f20cf450d9215043a4adca17834f05224cb60bf93dca42b0afc1bc833d16b64adc3d691a129c51c7e38f8cc0857f0de419e8c6304da10ac15f8c1d01ca4d74660834f07720edc99683850ee648543d680711d894d761bc935c857f0de419e82bf069e0edc68e81d716b6538e2ed8cf2a9bf01ac0f042bf867a1eb41bc8a171436498c8d194df0d86190c136842b081e0b34167927d070a1cbc3ba86830d2e0afc01f930aa9bf0cf43d683792346498c3618cc1043a10ac20a83530eea3dbca4394dd879e2d6aa6dc11521de219e07b88670dda537a9eec42b082a4f740c691f0a9b30cf48555341a1fa034c9a054d5867a11c21bcc45306f11c162278704a9a7113487354cf81b60b9aa64c1a90745530e87e840f070937de3138df686f30cb41bc54c1870a1cf40b2934521c952f621983cb08b152ee06186ed216937d687290cf02ca37d2a5bc0811c4d0de61bc94b38f5a3d721bcc33106f14bb63d68f6ea56f190c22892eca1e70d440ab8384a1ab103c1c643798f5a43cc3d683791eba09b479b835d256e0f0c14e82b307b60ac422e8f491f4646dc71d884b0d121abc02c8821106e09944048813050a0a1c22886432346498c8cb90bb0df21d840d380df21a94ade3d68db308563dbc94d92b7069e112421a8415058a431c425882123464b4c37c80df061152be20e878ea95b1dcc3d450f3822a43caa52c1c504111c163828703249d44062a69100a933155468851018de6039c880549790da37aaa48c70b0255516676e86aca853474435654098c6a42c29f6c27307093d8e2b192111ec54fae0618226a7cf0324850539b8a9a04aa9c6c0e521614d2e20d86ac86f30fa41bc534780d201c410352eb886e1bca95ec1c9245712bc2e5520983220d449e650db84be494a391c42b089a516c86d80d301b617e4125935f00490de6196811506ba0de42b3872324223d428f4c517204942d63c8911313613b3e85987f50c4226c43c880c30dda4c4a391c3310e45377616784149b1b070495e4823883a47a422d4723822a1c8c9a390b5022a0cb49a3834f07761e7c215841d08b6212c42690ad216635544118d8d271a4ce2411d39b17351c8e19691b70e4642d408a810f083a1eb49048ece8e47190c2288ddd08a2190c08a832d1a864bac37c91b706ba0de420e882318da156422d88510fc622c4096872300fe1b3c9a54e0b9dba4392411c32d022a0d741bc8d4308a2190c97586f9245608748db842b0f5a498ca7786c30cce1b7c36d8823234a09b470582bea7bb10ac20a838504ea47c2411c8230ee937be31a8deea68f10ac1a79346a203440440153cd83764fda9dbd0af04754e6e5c4934917c148ce2b89232a71b17bc30e823d185d4e1621e823ca6fb42cc3c85379a1de1eb46d9532d869e0eec679863518c6039421e823d0ffe0d3c215932d1aaa2f129b7c6f919da15340738637047a4da640187c50a721414673535f843e0d44873535d983a318c38fc71f19d934ee3108423268a089238fc0e5065610ec215854d0c6e1c048ce8d3b104e200c03f82c50fc62094458812b0616) (q (ReplayFast.packedGroup 6 0x57466fc84512532465a871c42b21c547a68f4902aab9f26cc63853c788564f1aae6c69f0931381e34f8e06ab971024200838c86af112c3b68356ab93063402851498c6245226fdc5eb1bf5454e8a9823aaa1b3ac4a868f509bcb10dc6f24dfb8baa2dc62ef8b7086f70dec6fd52e3869e4b8a89cd14d2271384e2158049009a44c2093c1271d26048c7174127824e04a470951b59ea246d471355c7838a171aae2c07100e6383a929d10924a61052ae1c06f02910bf617e82f91e895706870845cab7f18c440f517d84b2097c8be55bd8bd6177c58f5379883a4de4a57517d8cfe19b48be55bb9366107488155b98c6210dcadbc64922a608f298dc3890e5e20be417931aab6b0f3453555b3879e2b1268ac0131a2956c633e86730ee956be3138d78ab5b005400481a285ff10f410a82fea27b0d0489e555780ee171a6ccc4230fea42cc4d88d990186555aa88c7472a210bfe8568837108608dc17f839ea0431d64abf9020a4d3514420a4dff822a37fa0d6c1ad24d1513e222944eab57227c8ec8d86ab531a943ab557f8e8e55fa6cac6271b29569e04981c90409569697d8088ab47189c118556187be0f941ad4d4baac2352c3415593ab1610520f4d59303d149feac9943c835b06b493f54cf84de533aad0c6270b41567e06d959d830e08aaacdc3ed1edd56661d783ecab170eccac5551f8866547aa6fc00b29bd565e1009196ab2b002c004810aab27006c00a8108a38b43dc8e24d4b9a96007c0845591a4ee53baac7c2bb057202ac36d558d8c7e51baac5c15d2b1109ce1f48273013e0ae2ac4c73706b5500621d9400a9ab0faca6a5587842608545c4544f87ca513aac2c1c900d20832985c641261554be0d4952e9ab7189c21780db1ab5560e03b915e97bf05b45ef55818c82492aabfc745196955f620c836caaf7069c43f5579883a1e42abbce4b0996391aabac7591f6553261a383c7299155ce2108792aae30fac238556f8016006c0d0556da166373a9c8d07f2722420aa4ec3d123ca362a1d0c3470866545ca4e83a0a85350a4379552d8df2553aa8ec41f2a594396a8e90e4aad7443c426956987a61172ab3c1751de5547e1e2951eaacb05b40cd8ee49eab3d547ab87091ea523f613088fcaac748442b18eb8aac3007400b8108aabf006c00a810caa7311141999538aabb4e846f5555b8cce1d5aaacc2612aaf1bb417553af88724ebaa92d525136155563b9924aaaa7108ca8a55318e7215e41ad43b9877254c464c43b987a60f24660435786ae0ee2aa8c34706d5553e198828b088e447a2bdc57b0e75527e1a3949eaa9b0cb49ec549f878a527aaa5c01b001a0372aa4c01b01b9551e3a7861902e24fba1b4c3c706d1551621f9438a8b3106ca2c4bdf82e22f7aaa1c4211b9d546ea8d911327a555061e890f31b1554fe28285430a7154f601e80dcaa77110c8855539884e50e2a89c6212a2554d6a9a8f5c8f8f1f1c22e5537899a1ae4454456589761592a9ad1a306224b52a56c337088250e23a4c61f1bd51d0622594ac8cc71d043a48662aa671c0429c5531879a3232126c44904990c561458d33063a103c18a537d9bd242c442685ef26f9494611c81a728ee35443ca9250aa5f10ec41b90ad073e08dc13c80df063154b6887884d2a570f4c22c55238846548aa94d1a324c6501684d94eea5f31d84a0243f985260c62185d2f9119d0c1e18583f9060d549e34d82eaaa4b1fec4699106aa27544c88355238fea42cc8728365219d54863ec82c8aa3f21fca4e8454aa3b0d9c867551b883e186c0ba8224a82f18840ba9416aa332134a8bc43308b1444621186210fea42cc88855158e3e444c6e74dd38876374a888c9b122221e42a00c1b70c6a0e8ca00823a88d71104235551391a21fe46c555118c424fbaa87c48508fe167aa86c11f1c4d542e7518e57022e3b326f6c7031bd9541e18f831b00e647d294dd29b2a0d542619b931ea9bb53742f685e71a0553765b985e316c14a6e94d94dcaa0f4a6c6605505895a13fa0d6c1ad035230e2a81c6770cde1dd218ac7950629540612e825b063553f631f87a8a9f701a48fa4315862a0ee2a7bc1d3039a0092a79c43b0de553c62b881e0a7db01149f654e78eee3d4aa72c7831c6d538e2289334a9bf002408654db8c863832a61c5e71a314ec63b393b0a96f15e43064a41948229140125457918e4f02417c3850d4a0e2213ec777074509ee13e827b105d50f603881daa6f3438422d536fa1c2433a9b4c44321754d060b793dc849b19040eb824c904f1c04413532d869e0eea3dac7b5011138760928e1ca5a70f5c4a452478d76515a895c32d08b943ce87f84589d6f0b2c19882e886f3186c1bc4dfd8c36106c1bcc16f044901b6034806d06310afe15f844f06f11c7e21186ac86f30afc1bc835d022a111438f924719be0fa42f68b5a8e3f0de415f844518c6114460e844b0e3d14ae21190e4857f0de41ae8115057e4cb429594c31d6e491c87993791bfa3302879ccdf022a156418b8ced0aca4b4c8ef8c1c9bfb0f0c13c82cb063e350c6fe8073183a33cc21d80df0c6a06dc11e880110760e7c1a2912b21cd3adea6182bf29b64cb41bc82bf0a56530c75b8c1d198210ec9b7811506f20afc996852b29860b2c18f80731d6e47d487e4eb7942e286c10e90e7051a4d048798bc49bfb) (ReplayFast.packedGroup 6 0x15044b6458dac1e1634302963c92c3583c2c6860512c225cc4b34961ac1e163430286790cd61bdc37a896092e71894b1e496189063ea2302c6790cd6004423f801f043636744b086050aba03744b386f71a72145c6d3460584361814335867d0ebe25cc3aa8dac8b1b120423f858d2c62120cb1ac481282a589a241c483090a192cb19c64d0c1958c6b188481097e3e32b18d631090211fc2628f70ac1f147c240847f282a583c7b884cb1ee9583e28f84bf0a3e505424084d71f05505625d86730cd61b6a86ac42b04da435487e5411a9a2444e37693a4947f444c2954a27887a583a512c329218d2436310941129a118ae458871c8a3f28fc486851f14ba289c21186210446084c33c866b00460064008801f148218a452886f70a0a373c37a88c711a2369c3fc90f70a5618ac2c2881e921b2894486848108fe1574b24490da82a147c4868a38a82b58d4513490daaa6243228fd63f0a3d240e01180190022007c6e78a408a3f0044011801f003228fc52089030846188433c866b0cfa11fcb238a510a0a1bdc6e786f5119e234443887f90a3e14ac06181650b4a1d5c9d2c33f04da0baa51fca3f144e4e9444c87f5216626c428b94d0a74b240c3108649127718ac318862d0c5e1204242893a947f240c3108a3f0c4222643fa90b30a5626c486794d102ca030c39e86ed224e592a526c0c92749289e4819631282a59344818621044611fc51f96331132289c314493b933229342f595c7127528fe324862b147d593621186212c2a373c37a85f32821592e89889dc947f120424286490baa17ac3188a3f126e571c4c95633ac6605949ee852b14721fec46990cf0e7a543ab19c47f090a177c2d08a38ac6358c4b19847f0c9619346ce90f6a82b240ca0a5649815213eab23c6210cd619f423f89152c860afca8d91270eae297446885a50ff259160b2852aa82b2944211862100460064008801f282a2902b18c47f1ee558b62118dce92072894481853d08fe120427c84fb044619ac01180110cfa02ac15b80a9055e58b448a82bf2c861d5c0cd951b0b4a2972b16c2230cf219ac01180110cfa007cb1f819d0eaa0e2c37b80dd2c5a28e4a8d89dcac5b58b4b185643922a0afc4f7563188fe58c4b1dc5131eed58c623f8e9094af1d1451c4a358baa295a481c53d0aa7120423f84fb120628d42a989070bd6029c49d49038a9614fc48185eb014e24da6f1c5490aa228d2513c7f52166378c2954a25944e28bc3109631113258ec3248a1f943e14fc512562d8a22143c85a5113a2265342513d63f144e1d14b1f8a270cd619f423f90cf11a21fe429587552c5958fe23f84850c4658fc2d096418e7a059469d563f88fe1214afc563d8c7643dab1dc62f144958e63769637818642d2b1ac5870b1234eab19c47f1efd58c685987f508fe433c295873d02ca162c2d28a26a48b00f4922485b8d0e136c42d926c8dc71a34ad241178dbe1b8c18f4083822e020a0f7c05703dd4b3640991bb259a0a1a0f7c02d03de0222b0dc4291abd582619996089e0f1444133485d8d16586a3ebc7d710ba12422d9c5b31e0e16d47c545b38b6616c4788562fac5a3ba42c38ef2ac5b162c2c48f7aa7ff16849ff85a2ac5715442a48cf4ac531a348dc5627ac4e3e3c2658f80ac4f13742628f829b471ae426481291b45589644c909ea207108c88194d0a6530bcc44f485b90b6198288ac12300b24ca2030c0610a524452b0dc0352c35182e1c885ab0c15588e02d802b03ea02229a7c04b269d5886171814aac3f1a1c26d926cac3b4cd40934fbd9f7a478ab0dc51709194d4626d9350ac33430c07c56178d4642e214ac3ab052958562a886f529fd584e214822a8d8f1aec36382bcac2310d4194845b07e60c22b07c55b01ca582ab06c4370c62466ab05c6310c2656dab04c4272221581e1e69516ac0b18f42219196ac0700bc345848e84d71a4c13552af8856439c9574887805a021a2dcc8870b71478e35c91e2ac031ac445155ff86c6413aafed3ab0e0d57ee76e9098abf3188c2cf55f79c8a12fc72355f58852568a135c26b092157ce2ab855b15bd40c6795908306c640c2985c443261552863128232a173188c85c5131885609b48984de78856103c6f3529fa9424a7c37b51d18a56474411d55f19b16474469a53df869e0f749ef55ef889a190c96a9197037649daaf6c3c508ad574e35f84b0aa571064a95482781ea209aa39c62728e50e9e02d83a68a5f4b3c2974dbb805a36ea9e6c3e9269949860c093cc9ac3184c930457b8c463582237c42708dd0d661ac857aab93104c07b86ed080e0bb2a80c02d1e554bee01b92faa5a301c49684a21aa022882a0fc41d283d4aee03892baa5e701c497954ff8c2653fa9c2c41b2709543613a95c8a70b43cc11349738e8a25ca3a8c4371a690d4e1a987510e75454e07293849c33454c32446ebaa1a574c70c81291d710b5616a86eaabd7106c8cd46078c0e17f42d155e9881210041c355e78312083aaf2c5171d25578e0ad819cabb70964aed51ed884a47b2af0c0bb082937de2168df68aeb15d40f251f786a647daaefd30d08bd577620d8226abb7097417451b58dda03da707c1cb1c1d384e0278e12824f049c8da55d987d2064484a55d788960edaaeac43708b5574ea86811d024238ba8fbc75123ed042600580090211))))) (q (q (q (ReplayFast.packedGroup 6 0x154c28f40878b1a19e4339870705e622ac2b181150abe147c241866b090219f423f8485273a129c3ce87990b8a20bc0f380871ee238b46cf802f000243dc3e6887d0b9a3e249338a610f59021e2c6851f090a1204a66879d0f32171441781e7090611fc0968001010e1f2c51c8f7c825b347c09690f6810f163428f848509021e642e2882f0ce619ac24186790cfa016c01780871b6e1f343e58db110fa0e0c87b85cd1e8e3ec41519267041d1e76240847f1f6a38ec7bf8f8d005e36da253c58d0ce619e438382f311564e742b192d30f2a1e749e481e7094e56c4145848108fe38ec7bf8f8d1e9200bca9b44a78b1a19e4339870705e622ac2b1855f273a53343ca92d30f3a4f249d381e71276120423f85ab094e0c5c71d8f7f1f1a3d240179382894f0ce496981150282030c24284810b8e069c2d5858d0a3e2454241847f0c9238ec7bf8f8d112e226402d802f010a4e0c856886d0f963d2449891bb0536425c2538f3713261b8c6c953c98b1a147c2408023003212149e4882ea73b16342b1851f0902008c00c8485273a04e441792d50c7e17149e4c5c70ee6076a455c6730cd622ac36d8f8f1f321df43ca8f96915712047c0858d0a3e120c23f84fb09f202ac41782a50b563cfc35c8067115524ee2c6893b0a3d4e762b19305814e157a97cc437083643d2969c10325a94a1e20e8dcea4e71d4485794a8a393583c48d49158c1e245410d90f6a26715242ad89069a6f185420d960c94bb184c20e960c94a31544af94a41a23e4be47804a1b8c5e280629f864893df433493949418bd6177c4a0494fac1e253a4bfd3c91131259e2258643232e498c1d78470928b10f4af8446d87b211b248ac6150c22259a481c445082920be2f585d51289166e2a08505273900460118011085e166a358c7570e8e3d622cdc0d92b5e0684115451f8a3e19e4335960f12fe166c20e8421143627bcb2180d906821bdc3588ef11be64c122cdc6790cd6008c00c8011003e20bc52086f70d62373c46788710c3a583c4bf859b0bf244cc52880c30d031504a21459b8a3e3bc410d86810cf219cc335867d21ee166c3138fa50e8a2972417ca1b2c1e25fc33e91c913de10b448188d30f92581c48a8a0107864b4c1a781891a6e20ba8e4ca1b07a6245442690b3120527362b18f94934f114c3d64915917a581c22c94a908ba27345008431134e0c94196891502060a2c8e44a2f86864a1a4a4c3810b41147e28f8a2f12920594a00862714ba05c44f79643085a4f92a00c165145e2524a5a8a5d02e25002a5ac165283551ce06c90fca83711fc24295a0a82b113c88f45a78c4e169aa00cdc713dd36b62128daca6b31c1c6fc52738ce619f43ba918588a2521a897c6430c1914766e786f5119e21c428e50cb898638c252bc34707921d9ca004a2f82ca120c5178a5701560fac1074a6187d636fa52bca1b14c2269c242847f0a3e51cc52e8223083a26cc46987c929520f0c1e98a568a3f120c28f897ea14b11447065071883a506a70cc4210fca4f4a530ce1902ca19ac33e847f14c2297486585a494c312042428a610c82571a70cc483145e059484a4dbf814e083a530c5d114c136265728d889b5b0d3c1ec83889b4f10cc37a8dbe9b4b1074a5e4d39aa7e44ec3f94a578b1a27bc4bf835d0b1a120c5179643014e579a508c1a7212d24c62c68a1b08fe12142ef85eb142224c4a39895dac1e2572524c7071d7d2916199912e90e721cc45a4a39a37649ca49bc55d09f115961a394168a5b18e42e34483897619cc33586db08fe58d42968481296a120c49b452d8a5a17a42f689488a5b14b4052856493bb18fc2e3497388864d622b2c5652c6925b61f391ec92a711048e4493788fe24dc25f84cb20ad24de240847f208e135c83848e78c4a194a46dc3170219235e2fc845e8e571acc98b431588960c52296c47f090214b4a0a84cd09c6136481f46fb8c7e1832135c03b04d51ac637a8a448a5b19ac33984bb09021ac425f852c8d6319ac33984bb08fe120472c84cb0db63972296c4d70db639aa23ac63108763862096c6790cd604b437b86270b1a11d437d85630d6214b452e854914911bee313866b0cfa1d52358c47f0d621bd47bb85871f491ac601180190022007c2ef8a408c0b1bd452b4475825a189c2c6847514a2177c5244475890211fc23a96488a5b11fc7b98f911f2a1bd4a6244758cf219ac09686f70a7a02a4313860f09761634335867d08fe53343678475148a297437a8f770b0e1d547d24475a13e226485984750a5a38ca23ad09f113242cc23a852d8dea28e421780d927a6178411589dd031224da23ad09f113622c444c90b3112e18bc240847508fe3ddc7c28da50f161c7401785870d1e1734358852d0df6236c42c88a30e56207a096c60f09761634b0786790cd6120423a847f12fe235c302812d11ce533436786f712ce25b437a85050c5e427c7bb8f851b4a38cc44b8899113600bc40f90b311621e2c38e868f0b9a1cac35886fb2149239e054858d0ac504b6b07858d12fe181430785f9090211fc27d84f912da427c44d87e30152239c0968eb901ce03a44a7895312c3113485d412d81be01fc34086790ce619ac00c867d003e042c8c288e7089a04b4192832d12ba0adc88646058a9225b22c6d60f0cf219ac4b0858d0c4a1bdc4b386f51f22) (ReplayFast.packedGroup 6 0x579c4ba517d870a06448be56618c2643ae20e83d321d525be4b7894b27a217544bd496f87c6575c0d38635086e10744b7895507a6529a4b7d6610ba225bab30c25f04b2597e0c8842b070959764ab897512de19d4336867f0eaa1dd41e687670e8a40e2b2dc63b0ebd596612c86750cda096cac750e1a1c20fdcaa35657868e551ab2ac613295d4dbe9b78458ac1f0874b07437988360de2a7ac44904b6097c0eb94f4aca718c430a8459270a212c42980c3215a21d411e864901be14f40a25651a16651a24c3c4370866261ab27c6390c9d59360b290b8ac7b56ec4b7563589f60adc27c560f88a2442249ed60f2c7a24f2b07d60f2c6a278aaf9c0e51d9524a6af989cf13e20f44494564b8c62454ab24c747139d591e3a3898293b31d1c4ec56438aba1d7aaf2c7472bc946d612e825f084e576c8da8414ac7f1d1c478563d924a05d448b563582da25ba872cdcf131d3c9e3fa90b32a46439479356318cf619b4217962b8dee576ab0dc00f0042188c31281a2aa333664a8c539b81ce4e6a8c4c675002e4622870d3d321c219e2b07c16f02e2255299fc2150c6e141499f5609aaa62762b00c41f2a8157ceaf983c7078a24b2af9c925079627421fcc33107f157c64c180e51351445e2f79116abdf1d1c4924de59bca1172af3c25f0775575e12d825f2bad57963a289e2abbf15049f055c7813e09bc15c55c5a29e4b52ad8c6bf254146461459190ab4315242a88b62ab2315044865537ac122262a87c2bf15cd53de009800901b9434e0db83c90ece10ec86954a7a94e08eaa4ac01300125252a76c19121710e261a783dd0711538630f80c92709533630c87d29ecb3db43be8f64a98b113445b4d399a721ab2a5ac44d02060912852c643214942be857919ca92b18f46c680ff048d1e76220879ca8ff03ec008541b885218949c4941b08bd517685d94bb1abd510e3b7876b0d05509e06190fca83758149858d74a1e31074878845aa80318ec3d584450f494fb60b287f50a554f9631e824aa79342b484b47a18c7e1e829d3c4190c4255029cec3d7083a49ca9bdd0ad233943ce20d83d706f343cc1bc53678c4a51729b1c55d0cad4d86016805929c20a1a6c8c2d905c21052431c6b91b22218c330530d8142025401248db80e6236a985c0b7008a0042979d0bb257f100411852bb8596447c20082e89ab301546ac47f1a20a47649bf43958dbe1b14341434d8e62165c3ae41b99f2e3b0c08f8e3882a7054c1ca834d0fe206e295cd60b07de53fa949c8c711a242b43fc823d0fd714ac3f589b0a4ef43846d252678c724afa929d2e30ee9493e370923f8172142a85ec4c926f5004600890bca4470044b0d5219802257ba8f8c0112615477600895dea1c7004487150db8022436a8e4c0112b2146ce0089252a2db00449865151802253da6c6c0111b1937b60088deca29f004493b470580221c12899c011249d442e0089218a1ef0044949472380221c8a3b8c0110ee1357e0088d5e944300445104d498022352284ec01129293a5e008914e9be700448a84de38022509a6dbc0112575367e00892f29b2b00448f84d5180224772341c0110d05009600880249a3f11e4b004a61a2e619bc2854a39a2ee002499e49a3a6ce221a4cfc06f2571264e08f936292f353b49b0495d92ba38b425f8e2a92bb13642668f7092a7010c24d494f82ae07f401f88929283231c8d9491ba746171a483c75924461682443c059110d232e01687ec917f45741ed92288cfb152c84e466b87a249ca302c5710b3d1676196855b2335163600882ed05d202dc8b643f9859634cc22384151aa203dc03886ed09060ba2110c011088e0b2c1a790ef26be0884ae493ed004a57141fc4557888a53f2202c40f080a0e1228fc8cb1e55121600880d5117d120e008859d00811206006923e88ff155cb15435780220d5c6f64087886e107422c40118b1a147c043848308fe00442ea85df1346267c6ca894e8023163428f80870022264cb0784810316506a240c58d0a3e17544bc40118b1a147c31880110902121431f85c7034e425c85688970b1a147c3098de30c91169e20d96068907254c0434011920e120c2c680110f5a1812241cd77010e19ac33e87570b4d021e2418086920f00444ae4483ac1e120c2f5891a8907241c2418940946b0cb43924907920e25040cb941a920f19ac33e8756905f156c32287ad19a50c7e1658335063d19e620c83d108b10bf6320893a821718ec3d040878b1a147a011c63f27d1007e15682ea8033037c17e40118022111400c8341084e442a008c445003e00641a086790cd6036409680112c261bdc6f9401f920e147c2f591c88033021c2138019003e4b5408680231e79021e043801f0032042c29189070a3e44cc24085631d723e4c4178f80943f1104199911e93df3d1c7d683011d8526fe213912485fb0bf479c499981b20b9a4c9c5df146925861f3947e92a7021c6fc864313dd241e0438472905f14c44cc89bf01ca241a011c443043a008c33e82cb105d169e23f84850316169a49dc10312c124c6288850f1d2d24561a188ab87d604b2302c6790cd61bdc33e87551f5218147d9482faac210523cec333215519ce7b995e51f2117364a982a11e79154e1f78dce894f0ccc4a944838c4e543a096c42908d1021e2c6851f0906021c50f853d0b1a)) (q (ReplayFast.packedGroup 6 0x53224ccc63f28861e924cac7ad234120a692d947f25a917c621a85ef0be214e4414888107e637524c0d37b112d255e052814a91b3236421383251207576c37680f704ba097c48148d984ba096419288d92bb60bac853842f0186093c4ab824f0186549448b4957aa4a2562231c61d2af10e6e2178998802f0e6c11a825b1e920bcc33d8675002e007438381131f5e0c04762439b85e619ec33a87071f5e1c048d18994804310c42278451089626b44d5841d0042581c1e688532b7621d44e093ad1392184c84f89ba804326ac4c08017004207944e28367836e3c4a187c30f1f5e10041b3846313350d9e187825b1e8a100400b8021089e114422587971f5a0d9c1cd8399073a3da478781db03fe117c31287ac873710c44f889ab0652107422d884d2166373c4f94367861e10043cb8fad0896114422782591e62096c7a2843107363da41cc89f112ae26ac3aa8969065227f41b3824e87371eb41e1825b1e8a005c0108755135a262c4f8895907360e7421186211e1e0bfc0ed88c707d2449c127430f861e10044cd49cf8e2e3ea24cdc67b0cda58aa187c67b0cea0c3c383498f8aba47f2496c0191e723afc17d8eae801f25644e8800f004255944964983878a0d1cabe496f86620b9a4a5c41b2bf525261c083ec927b18ec3d349258aaa4f9c9a5491d81ca379246cc67b0cda1bda1b3c4230c2657ec1b39378849f27443aa89eb122e24742bf841b04b224f4127894b139e546419f96092c7d093e48b891d0afe1d544f5893d049e23641f195ee91b31d542f589ea849f1d544f5824f04b6097c68e85eb1249093e48b891d0afe1d544f5893d0f0a1d544f58917123a15fc49e96470c6210dc30a88d90836093cb32896f270a57ec6f2814f0bd601748ca493d91b2106c1278d3b2caa231c46990ad0f921754b0389e7139e53d44c184370c6217ac11e909700ba053c949491d8eaa24744f585df13c52476010800f03461d5448b891d2a36296248ed5e50cda19fc3ae956707a6106cb30936f133610cc4fc85d529ea294a46ecf2710991d5648e88dd122e19b400780210cfe263c3aa9191122d1d5648e88dd122e19b400780210cfe263c46e893d0ec218e43aa86230ae2499c3af9189129218123aac91d0cda003c010867f04be09640ce8755251d261e2189108927b247446e89170cda003c010867f131e245c46e891d127a10c44c3842b1b62442249ec3c30836097c12c845926de213439e87f50a56059485c928f127926a639e964c930f247446e89170cda003c010867f130e263e3ab819b217224f24c3c3c30836097c12c87730856583c4c3845926de213439e87f52c8a0e3248ec8dd122e24741f483c30cda19fc3ab898f2bca106c4d4936f086210dca43899a9353106c9b7951b086210dca438982931f18e43118605217207fc9f491890ebd247648e88dd0cda19fc3ab96590c7219d40078021131e0ad410781a32c361814918875e931f19b433f8757112925be192841b04b211644b1cd991099252e1e983cd139d247612d88dd12c610047079487130e245c33a866d04b22474192958e923b188420d845b12de4de246ec8dd123a245a494c32508b524864db898f01ca23fa48ec91d0c42106c12e825912424dbc9c2910301861bb437a82ef08562762490c91d0c42106c21b8921130e24a422e884d21664ef44a5878e925319d4336825b04b20c941f1958e924310d421984310cea19b433f825f043a4f4496a90e30eea26ac08187572c9237e447a8311065a3d6248ec3c3079a0f4c48e86750cda096c12c958f08360cfc8c889e7139e23c49e895f12812260a48ec6750cda096c12c83312b1d237648b891d2c1e24a446e83d30856249246ec929122e2474b0788dd085657ba46ec41b219e4dbc46984350f92248422e93ab065a2372494c917123a1144b07867b0cea19fc1eb9513085624a447893ab2cce57f492d89df13521dd41d787011ed124a6a899608923b008400b81dd08a640e448e83c32bae24a248ec62108362474469878f2c8e57bc21b92732a82279a48ec41b0f921feca54852b123a05b44c1503984ba09648be852b1362059406190390e7a433c46987c926721174215832505cd45f68be9339878646462158968a2fb1fec46994d10dda1fd4426825d04b2117419290a6927b579449e8d3aa073097c12c928e92f718ec00e8e0c92eb0f6c8c8496f8e7a21349f6838a92d3097c12c8387870e59041c2496384be09648be494b8e7a09649e8899b2c8e06441ee838a922f25bc4ba894b29ea255c219821d12d218ec4aa891707ae19ec00e963d0c4615c49cf494b92de25d44b4863b12aa245c1eb841d129610dcb1e857112c652a442590ad086e529c8cf81a712ae1dcc2e4496f92aa176c48b496992aa245c2f5897a92c718dc4b4495592de255c21983cd2c7a40e48c2903912de255c1e6866d0cfe252c99c875712aa1d1c1a3966112f642e40b2896327dd4ce681c966312de255c12c819107161cf4b2e897b12c64ce2b2ec41d2bce595281cc96f12ae0f34b3186750cfe1dd44ba87672072096412f965f2cb940e6336867f0eae25543a39038accf19ec33a93ab26b14ce61e68433083a581cb1e884d217242cc99c56658c62529ab31d66312c718744b1566387d225bc4ab841d12aa449caf3c8d30f92581a4b7c3e312de) (q (ReplayFast.packedGroup 6 0x206443480b51f1601847cb84f322f502d60418fa1133e1b14305404f8d4e013c0418fa11dea047405a81f51eda0a5c7a3910510320efc33084bb093902d63f88f47052e3ce2041cef5016a3b0c0418f5b02423e2c3e78e3900564cec7a382671e6a460403c8f111b860782090c0831eb63bd40908f97268613c474d81331e8e45ec27a8f34826713c4133917b1e6904860418f5b02420a947a38267055e3cd2090cef501063d6c05a8ec3024214a471c802b0992349c7a382a31eda588c04287cd0cb645e4151829b1eda4c6479a40858992264a041c083056a38e2041c0b51d863bd403f8055005607dc15982a91eda083c79a836101063e5c0dc84df010a04cc3e68f8b22f2139c1348a6f0d1a253c0a140839d8601549a18e9b01061f348bc82628267015404287cb23764b2414f8f46816b3bd405a807100d201d40398f111c723e2c7a384e11e6a053409981e1855a3db2099c02b1b463e5c0fd93431d36048c2e0850c816b04cc79a91811f1602d40a6c2a91eb502d60998f35055e38e414d8f471dea07dc01580591b5e23849c184cd1e2216ac2d785ad01121f2c40989f31f5a02d47cb84f122f502d602c80890f9646ec8f3881324ca0e446be82f3252a090c12082f508f20c9412980df0a7a1494156820f03c24b440a6814b0f6a030c8b280b513be183c41641339dea04cc7a3829f1eb612dc7cb9343264e3a6c27a8f8a8a2b0a8c7b644f5806e0a9471c812300b60a8c7b681fb101512de77a81331e8e12dc14f8f5b09ea145403f812909be07dc53782a3041d13d677a829f1eb613d42738e391f1607dc85e87cd22f20a8c6c28f6c896f00dc34c8115096e12ec27a84e71c723e2c0fb805b1aca1b8c7d6929d1f4d12de14f84b70a2b0a9471c44b7822a14f401b807f09be07dc0a5800125621f347d391792c5104ce1338f5b056a38e40998f8b09ce12dc9938f9705663db426f85148267099c7ad8037024a3e5c278813b0ac104961338f5b056a38e409284c9022a04cc4438d651d361f347d6917906224b949618fa689c3099c7ad82b51c7200b403880751e2223847c5412584ce3d6c0928fa1056a38e426f81251f42099c7ad82b51c720acc7b681fb005a016404487cd0f9645e440991bb26663ec42938ef5218a139c7c5927b1afa479c05b84e08a4f04947d082671eb60acc7b682b51c7200b402c81fb01121f2c8dd87cd22f20d84134865b0d1a22a47d382f324de3e2c8f38527118914561338f5b056a38e4016805903f602243e591bb0b56478c8c08f8a89c30bcc2938e9b1f5a36e49728fa6824b099c7ad81251d360b7438a8fa6824b13bc71c84e1024a268a277c2671ed23d6a133c2671f16145471c84ef1efa1f3c7d090390a2a38e41338f8b09de3df43e7885689df13bc4328f9689df16a476185151c72099c7c587131f5a4b3c27788b890cb16a476185151c72099c7c5932710af278c7d0860b8e223eb22d4c5151c72099c7c5806f0c163e5c38d85a91f41182e28a8e3900be099c7c589e31f5a5864446451590ae3df426c860b1f42215c7be802d00b2099c7c585151d864c9c6978f968c17099c7c587170c161c447d382f311de3eb242bc05904ce3e2c4328fa110ae22348828fad1d864b3c27290398e363e5a4a7d2b11f4d2196133926f1f15145628a80f88c17215c44f4515901e0efc26c8d588a1b52e47d642678a1a099c2668e3884cf143413384bf1ef9099e6b582668a1b099c19282610a1a38e44328f970a2a3df4a58934305d51456133850d1c72128c87d860b056e3db2286c2670d72019c01685151f2e143474d803302464454346903905e63e9c462d2e51f59145601682670d72019c46281291f5a221c35d87cd0f9645e44099629050a3e9c179926a8a1b00b413393431efa1a4c8be86b900ce204c142821705e63b0c09a80b7021e49ec038925c84cf019c7d08689232a099c71c871b0066253c7cb42679f4246543888daf10ca3e5c8c493551012203c38b88132376217c7d3910523ce478ca5886331efa099c35585150a1a577c2b5936aa32b132c7d051899f42132c4a7ce9b0d121ae4033894f1c7200b48c488131a62227c76182f3026a02dc08680711e224b34ad25189805a1a248bec8092371253e4a788090e2e3e9ca5880f91ef9253e409931d220a3b0a432c86511731c6c7d0486591723b0c4328e9b263a202407c8f7d09ea4ac47d382b70d1a58a47b6803704ca3bd41b190c51f6121964628fad1e0e3df427a871b1f421aec783922f1ef9182e30593111de9182e35c8067129e205443282870c16478a87dcf8b056e3c447b69619111143de8bc80f8a073221c8ec89f29ed30ac479cc7871ed93cc630e85050bed3c9e12382450bf24afa757c00d00120782707c4272769379610f8de32b911226244890c9bab0cd41658d3293fb18fc4fe4d1d883a1ffc85690b31096225cabc845b0e32192252cc41b1096213485687f5212e07b411243a188320e82335c4190cd5294e10e94d293fb072caaa49f98c46593a4f9c059111911ae213846a8c0b188c30249f183fe4d3a030c4c700c127ae34b922493cf102c87b452f80ea14ba4f1c4ed256909ee129827a93bf52ec87d44098812485a1d0c3c50741276621691dc93931064a8f49c58832527a4e0c3cf276100ce01993769377190cae849ab8876) (ReplayFast.packedGroup 6 0x43c2019c2711d6d00ae13a90da802300cc0158f7d0022135c7d04033802200ac01980830a02004402a802b006613f4041405580ae3d6c0088fa100aa050c79c405580ae3d6c0158f7d006638e401780111f42015440a881910fa0efcb0f87870bce3db4042808880ab00447d080331c721e0c7d880571eb60154761813b00ea04740908e9b0222079c0fd81f103ee3db47888ef5010a0e0414e81571e8e227c14382f307220434087918d0016090c2de81a11b8248a2090c0571eb600cc71c80111f4236048f793291e8d047602b8f5b00563df40198e3900223e843e6887d2c3e15fc2088fa710ba1c2474d92fd1f5901560088fa100563df40198e39005e1e0c7d880571eb60474b0f857f00aa1f348bc87871eda1fb40904055806638e40088fa100563df402a8db51dea1b2c9a88e9b03ce07ec0f880451eda0bc4788411d806638e40088fa100563df402a80571eb621843e887bf26a207ec7b682a711963cd2077c8d7232d015e0088fa10e223eb408e8f47006638e40778fa70f0e3db4092805500ae3b0c78883ab25e904960088fa10f0e3db408e8f47006638e40158f7d024a0a5c79a4125805e1b8c2f38da881df00440158033010613f408e8f471efa38e401786df11de0c5c7618d590f9a21f46bd80ee823b00447d08db104ce1c4479a8fad04b204747c587831f621a9438b8fa71f6a0e5417082d90f3649c208ec011006600ac04184a309f903be8e18fb0816b4934160408380223e840158f7d006638e4017808310fa359c05a8f970e3614448d68f5b1d360b747d340b5806638e404180111f4200ac7be887d2c3e15fc3c18fb108223e9c38b885d1eb6158409f8e9a8107020c7ad88150f9a00cc71c802b1efa00447d086870f061e1c7d88f6d1f6a050c233808526a225e40f38ef507020a741f693031e8d021602c80b481071f340158f7d006638e401780111f421c446ac8fad1d864b3c1d38f8a806700447d080331e8e0a8479c406186aa058a019c0111f4200cc79a82ab1e7100ce00884ef1f4100460088e39006602147a3401180223db40198f4700c23cd413382b31eb501860f0801180663d1c0158f7d005e01840088819077e36f2008c0331e8e00ac7be802f00220474430401181063cd40198f4700b200ac7be802f00223e2c0928f1100f245dc7cb81330cb61a2c14280ef1f4d04ce0158f7d091a143c2888fa705c63a6a092c0111f16020c79a80331e8e01640158f7d005e0e5c98b865f05021acc24682f31f5a4b947d3850f1f2e0aa49938f5b1b863b0a008c0331e8e00ac7be802f002221ac08ec7d11b79013e038804f24fd00460198f4724ca0e4c1c88d7d05e6222478880831e6a478c8f385ab00223e9c97289ef1bf24a52008c05900563df401782530d16580c24680110f9a36f2077c2f300663d1c15492e5239a3d6a008c6331e2209640158f7d08ee36bc24580391dea047402587b3015e03bc0088ec2810700ac7be8125010504762b681551a59020e0198f4700563df4030802f1b79018601584d91ef900ce0158f7d054a38e426c80611dea00ac7be829b1e6a1a4c1528e3905463db414f8f5b04b604747c5805b00663a6c04187cd22f204ca041c02b1efa00bc6ac81ef010504ce0158f7d053603e479a411d80563df414d8f35023a049687b87cc823b018477a802b1efa0a9471c802f05463db414f8f5b05363cd412d8d5903de3b0c788932726163e5c7838e9a80c300ac7be82a51c7200bc1518f6d053e3d6c14d8f3503ea351c40783bf26fe3b0c08e8f8b264e3e5c03084d51a9d0476261962280c33e5c71c8129024900ae0158e3900c23e8408e82a51e8d04760308fa1005638e4042c2b5055e3d6c1338f34805701847d081331e2200ac7c58079230100ae01580611f42021479a82ad1eda36c402681331e220a6c7a3815703f60964266811d1d8601c498580111d3602f4014811127061f2c2d5881324ca0e440f282430b264d4a08ec0851e6a01847d0829b1e8e13341568f6d03f60534698811d26ea2062099c0611f42021479a82ad1eda04cc7c587dd05363d1a099c02b00c23e840428f35055a3db427390c50f0a3ec2092c29f1eb50216016802b00c23e8434c804d267a12747c584f11f2e04cc7a388e10d723c440428ec300e20492099c02b00c23e84026933d1f1622447d885150d2200b46dd836326b50186015889100c1020e788930b1d8501863c18fb0805700ac7ad81331eda04840418fa100c238e477a868903723d1c97d8d86837300ac7ad8133053a3db20a1c6af016904ce04187871f4104861538f34816b0a747a3406180563d6c0418f691f41013e08682412bc100ae0418fa100563cd43888fad02421a9c94e402b80563b0c041804f00c23e9c71c82671e8e3e8405a8f8b099e1c6c02d8f9726e21c4474d8fad016e04d446d40b584ce3d1c7d0860b0d9a0c5c935404f9f420484a5890388057020c7d0804f005638e427990388057013c25d802b1e6a020c7d08ef5006e346a030c7171f41013e0158f3501063e840308e3900aa1c5c7d392b11d364dc40278711099e00247d692b31f150186021804f8e2e230c7d3402b81063e8477a86a7009e00c40158e9b1c720a647a39105103221a405a8f8b00c23e5c279837c82431c5c7d3404f809e38e414c804f1c72020c7d08f47220a)))) (q (q (ReplayFast.packedGroup 6 0x2532430c47708f211ec6ba80df0c3a1bd429b92130a3111d631d847708f211ec5048a0d131a187437a84510a3221bc43b887122761fec467871f12b61894a5d92d501be14dc38089af020a449c23a89d290af071450a482d88ee11ec9a5861f14991efe49190ef125507ae416855d0a7a07ac42b8a33120218dc07390bf14124d9c3df4857905a157429e81eb08ee11ec30e88610c6e241437a851910ee1fec38f936712d520b60f586568eab085423e847b0bee201c11d4723832e42e2290c3d7010d07ae290821508fa11ec391862108461d5421b882d103e1f4c3f9884b0ffe14aca5481eb047520b621b86370c6a4d0452383d708464dbc22c91030e7a21343fa852b02ca42e437a8a3c905320a442b47558f56108c310821508fa11ec5068637103e231c6e78a088e4718ec29087550bde18dc31a8723105a15744b588878c4a1942416c96b120a10dc3da8a47083a0cb422d90f126f2213437a873d216628f485c9127032e276a3dac3d72b751d563d585210eaa1ed4416921f0d9520b631d8215083a20a43af88568f6b085423e847b0a7a1574480882d0f691d563d587550a7a1ed421b86e301ce28cc435c32d10d31874432c6f521e11ed64308a088eab1ed431d841d086e1b8c07383d71be256eca5381a70352291c525955513ed1b8e21b841d047a42b41eb91868a431484371855d0eaa1ed632b82150c761eac328875f141e189441484230d951d562ae87550cad1b8e3da86e30f8b1f142a0854d12011f16519855512091ed631b8a33120a2834a31955312d51b8e10a847d08f621845048a33126a1f143da86e3299a21ea430c21510bb11dc23e847b0c3a207c437940c8a4310dc20e847708f621742f78637127228cc6e786f5119e234c43887c90a421464061853d0aaa241405389290295217620e82150c7620a442b875f0aba1fb430e8a3321da240242bc47d08f628dc416c61d0dea507a414c47d08f61864405c81f28ad1fc605382068fdb107410a847d08f6207c42588c729521e14a5747ddaaf21d1437a8a368fa31dcc2e547cf814e082a3e2cd6f0f7f1efc310861d12c91efe10a847d08f617dc41687fb0f8a1ed451989050e3e25aa3dac47908f6513429947718f564eb23aac6370e471eac50646e3842a11f423c847b146e291c485861d0c6e039c9c5882c8d971eac4ad46b58dea2432358d15912b51aae32093e88cfb10948f043238f2a0c8a2f8c0e9086a152c31785f1233619f41f99445112d0dee16b837a8d4f0f4c87043ad87560eb4a414689865234da343c47b08fa1f4a341c42329fd19fe1e683cf07922ce233dc41d119104ce24292e10181044608881328ceb019c25f86b524b21aaa336c3311a65197e31e8385232d196ea878ca28c5700940cd81a101a6568a305c42f046117062278335223d16be31588ce8b5316a42d78b0702ea2d7a2d7c16d02e22f2a2d4cba1167605bc64f400f801e37922c6c00f133115b600788288a53003c9854527801e5252292c00f2619145600794428a1b003cae244f5801e5172277c00f28350886007822089c3003c2c64485801e12121abc00f06ad12de0079222891b003c90c448b801e47c223ac00f13b10e9e00791c8872b003c8e24393801e45b21c2c00f22a10e060078d8c86c3003c6f6430f801e453a17ac00f0e450bc60078770854f003c6af4267801e427212fc00f1d2d09760078df284b7003c6f14259801e35220fac00f1b6d07be0078d9e83c3003c44741b9801e1a0a012c00f0049005e2fc9196801f003c00b963082c7189491b400f802e07840dc800f002e058a007c755002e266c21588d9001d06e60dc875512b207d41f49190837306e40f783e903e9093e35b801083eb274400b866d0cfe1d5c3a388d91eb107be50b801704b6096415c80ab0bd2280a0dcc1b9002e19d4336825b04b2563c4aa841b07d20f0c22c884d2166441c12741e1884e240a0dcc1b9002e10c433a866d0cfe097c46c8d9721c61ac412741b9802e10c48da416391b252ca0aac6ed2169053685790c6802f0cfc00b41438a921c0407a85f12b7104fe3088474826724c47484125a4ae08aa090c6f52205044633989312c75020e84881a9260d015e309867c8043039c85f401d88564b8a00bc3310042005c19e801d0eaa1eb200ec33d00ae00744d68083142e289c852898a81070cf402b89ad0cf619d4336867f0222020c4bd898b1a9603945244083810626b2088c33d135a0c3c041c7011415008619e80570cf619d4336867f043610bc37b8021140e1bd4884960f089e262c6a589ad01ca3af2010c66d0cf61bdc04180c3085e086c02b832500421074b07910908620c3c22d884d10a242cc3f18dcf21ca26dc490949126f90086217821b0221005e19e8057002e37fc3aa867b0cea282c19889ad0e0e1c047d74017867a086c21780170042442208ec44f1279015e02b833d11ed015e02b83c3064a04742198435086e23d447688e925aa49743218311075e3c0208ec41d08ae2134859841d1b9e23fa02bc325067a23dc08e8121024a015c37a88fe824b10dcb0788e88243097c12c838512d2238c10d81971212261c411411d867a23dc20e832504b20cc4217842b11da245c47888dd218d044633a866d0cfe097c227910a810b0f4c838408384ba096421782ee80af35cc47840558c26) (ReplayFast.packedGroup 6 0x184c23e847b22b227944aa91270e8e46144688dab133a18c43f34965809248022c7d1c70b1d25668ac895892bf177c4ce49598bbe28da4aac5d512a90916117947b0806100406a80cf048925562ef8a54929f0f1433d494d816e081c9a3803d004924fe5008990832b19042b88185032a24f46e08267004a12bc355493d8c8215c4313821b048e4bcc95182669263177c49f492b8a7e292a494c541149d0eee1a283e30775248e0f583c3079a0f4c1eb89ff13da4cb44a3492181b6099a48cd127122f231c488c81f0c6e293a485c47908f618bc29941838af2073c0c1927892131074b03490588f211ec3178534920707ac309861d148524060de81c70909091693088f70702091247fc8f71e4d23e606c842f045523de07f80fb004923a6226830f0489180e1c0925c8267239c2248627048a42ec0e68603090a04cc30d48e781fe5212439c64308a21ac621784f48c37097494245d98852110c27a458b8dea290a0f5c5d90b1607ac30d85e31451186e2e885d98c3621cc506861b10e6162c50a81eb140a151c35885d9125d1ac6439861b0d6121ce43988898c465182439d46312e21eac32b853d111e28da2c5c61b0b1621cc444898c90e7186c0f5858b10e522262c5861b03d6281423b847d08f60854444860f1412153c37a851910de207c31b8a0c9113162c30d81eb140a18e4328853d0bda178c49786b1941e282444786b08b1718e42c587ab11cd162e23b81eb0b161eac7bf93ad0efe126c7d1804309c638ea2c5c8890b1607ac447895e911322242c5c7ab0b152326295862125b9162e0f584771efe4eb424c918b146e1a8c77b858b1f6521ce50291850bda24ba30dc61b119221cc19693f1120121ce43988e91192117442690b311ee17b449a48f78c362324a3589db08324f048ac8a3690e7186c46483d707a624d4a3589da8c3723244b2861b12020cb443992f90b4e11744c889f507ae4f4449a4873919223a44b2884d0bc6175c51b88e31479186e47488c90c36264496a93ab01be28cc4dc847908f61b542a38701212621cc29b461b91922594310861a91eb169c49548f1a48e1b6a477d2d5259e26ea476c0c311d7064489848e983d6232450e48e3a1661fd429589a9219d238631c924a91bf4b3c2e548d9896212cc33280090939232e2e386c9071d232644487bf88ee11ec3df48b588a213d2424c849116922260f5854f1111223e23b847b0d6922262a08a2290af106c1e892ad1b1520a637c942c8fbb0cb4a2c461b83d6186c37a841d143a28cc21b821508fa11e423d86370a8e1f9c3e9885310f6116c38685328c37085423e847b283e18dc5118a3308ee11ec2a7890c88eb0ca420e854111b107ae31d861b0aba11d40f5875f0fba26742e889a1111e22223eec61b0c76114496a925d2976037c07d88cb0c3624ec2ae875f08ea4b1446480a7070252340268dbf0786215c109841b0fba26f44e3863310511f7620d88bd109a42cc9de87dc91bb0ca446cc701216d232e96a80df0c3618ec49d855d0ebe461496288c988ea11e423d87dd1366179c4638923126a24e489d87010a8214da3eec47708f625c451b8a470dea56423e2c8d7232d186e30d853d08ea11dc23d87c512021efe20e861d0f7d1f1623a87dd0f8a28ca3eec475065a232c10e88d911ba2594ab589db0fba37a42d388c88fbb1884109847d08f6212c426881f0fea42cc319852b219e28f40b2873d21721f7246ec8cb11b74b5446b925c91b31f1423a48d78c4a10bc851852908bd232e23a81eb11d626443e2c41d0c3a1f12430c495292520b60eb87732b010ac615982b10a011f1623b847b0aaa1efe37a94128c37186c3e287bf08ea20b49628451290e24641eb841d065a117442690b31b9e2592416c1eb11111efe30d8861105a1efa464c9f521de26e23dfc4750c361f140f587bf111d227e18b83c08f7f087422894870f7e24fca8989e5113e21343fa90b30a5626c486794d1118b059445cc0c311531cf43769130913f37a42d389c321de27ea3dfc9b32a364d0446989270f9237a42d387be911f26744d9951b2682234c4c2891f0f92169c4c48885869e0f741dd47c58c361f14442886183d621844c848858c7622123e2c63d0f8a22163af88848f8b186c23a888f0f8a28f2447c4750c3620b410e888f26961fd43fd884d11a637a42d389b3220e27ec4e190ef13c9223e2e88a36905b18f43af47c58f8a20b2444c163129922160f58857258a26842e8899c90af25dc2e889708d970f34add461b83d623ac31e875f1216179c2e888df230a244223ac47510ae1b2c23b847b0c3614f435a890090af157430dd20b0c351b2e0f584750d9623ac9f8894c8d97186c23a84ef11ca1b2c237461b88ea23e430d93f112b5186e23a88f90aba07ac4c6863d0ebe283c30d847708fa222449780a70e8a4ef446688850b1e059410385d110ad222623a88f90aba07ac4c6863d0ebe179c507447588ea482c444895b10c22822444c1eb08ea482c962898c90c311dc23d85550d6911d629e81eb08ee11ec23a88611466265c37a84ef121a25aa430c4730df21eac29e81eb08f211ec430899109de35d44b280df0426188429b887b0fea1a1c3198a3d1ad24eb449a8d53146d218629e847708f6218430f80c90a3621c44678423287d218623986f90f5614f40f5886126ce)) (q (ReplayFast.packedGroup 6 0x2a34310867b14ee14fc3ff87f5216614ac4d88d8b219e53440b280c311522b0233dc7ab29a919763438a8d0cba2b6c20e867a8cbb197496b4687884619eeb0a8aec8cbb35bc2ef8af68bef017407584788a7f467457944798fea42cc23c447d887a152407a960a88f7212c46384590f0a595223cc0030846188429582271b9e053c0189320848718dc579422d845a2b04a358a77083a0f5c12194a887130534579422d883a0f4ca54884d216608b48934243909a42cc6e78aec84831b542a3909283ab08b432190cd159e4b540ea925c845b187457641d588660f340dd8241043a07541168ab10a1a242442690b3083a56ec8938af7158235dc546938501860f3433d8791224e1cf43768ac1269a379c873422d83aa090c12082f3266a08b42d39607151a1064a2d8ac0845b10cc1e6884d21661074add867b0f22449c57b873d0dda23ac56041d5879a06ec47b81d50cf61cf43a393cd195d075603881bb11ee040c1c481d5121221343fa83cd083a42cc116822502ca26cc33d91070e7a11ec23c93cd196d11ee9e68cb288f3188c2d2898f23fa45ec09d8d98845b26cc1168dcf17a908b62428187045a0f9ea3d8d1887130f3445087c90b4e581c22e841707121214ace438986522e620eac62f1402177c32485e90a7a343404c8cf9092a5232001c47b08f2000c0ea85d50712292c1f380df22aa14fc51e43e7a5aa0f9a1c4c3e7071220b40ea85eb08a211f4001861508f211ec2fb862f0cba455432480df114246943e488f5125d19760ea85490bef07542f583e708a2521c49c438983aa0f9c22883888b731b242dc43e787ce07542fb85d5134117de1f3847d131a075400185f712be17ac2d3891f13fa26222fbc3e70006075430a885310ea427c4cb447d88fa0f9c00181d50c2a084c2fb8d69132e18bc3438899127d17de2fb81d5000628f4495888e8bef17540ea456d8c5e585223ec00303aa1854109847d0c5e1a1cb12447d83aa17ac49c43e78006084c23d847d03aa185431887e711a215b41f3873d219d15b60ea863102ca15b21f3c0030846000c0ea86150c6211ec23e82130fce2344a68800303aa1854318847b08fa084c2fb87fb044e1a1c44c86490fce2344289865d14120f9c21d89f51b5a1aaa1f3c00303aa1854318847b08fa084c2fb87fb044a1f9c4688755034e07b449a820907ce1aae88389da8cbb000c0ea86150c621fb2323c78100210e26a4383888b73452c25c858b80ea49222b6c003042611f423d88c88a37106ca8b41b7883606dc31a94a686f7112c3b687a883d70d1c1e4941683ab07ac0ea837b148507560f581d514be146c2ed89468a3707ac0ea8a5f0a3615b44ff451b83d6075452f9325134a11ec23e80030426188431a87d30ffe0f840f5851b12264d2479e89ca8a370f840f5851b034e175c10680a71459146e001862108f611f4109881f118e108c28d87790f1d15b63b3856d134a18d40db851a8adb07ac92e8a4f034e18cc28dc0030c42084c23e847908f616e20eac1eb03aa296c28d894713fa27fc6b489a50876000c310821308fa11ec5278637103e1d543f988c7034e14ac893816513da0f9c104451b83d6000c310821308fa11ec28d874713da0afc489858b118e44ec40f8a4f0c7e07ac23c847b0c6e269449d92d50ada272a2c5c1eb0a361d1c4f680030b1626c406182bf2822244a2c5c1eb0006108c31087fb11a6162c3c8451b80064d140f5863f0006108c310847908f6362c4f682bf12261e3c463913b0a36269449d92d51396293c2b6c0df0e0214dc2a08a428a3707ac001862108461e3c463847b08fa084c48841d583d607542f3894683ab1d1400181eb1a76546c0b289ed07ce0afc48985e31b7e28b2001c1eb0006146c50c800303d6075452d85e3145a179c4a3897d0ada27b40c483e7212915b60f5800303aa296c30c85d114be179c4a39185134a085423e847b1231146e0f5800303aa296c30c85d114be179c4a39185134a085423e847b122e26ca0eac00303d625f40ea8a5f0bb645644a344778f5a37fa0eac1eb000625f40ea92331ade286449189fd08ee27fa0eac1eb000607544d28a4f0c6e0854521854110b911de39e851a83ab000c0f589470bda28b431f897d0436189c2b8860d08ee075400580bd1279146e481867a88ef18fc8d3437b83d6286449487be846710bc06c82328007184c001431fa1f2260a001c00312d61524317800306f6427c37c8701112e254489d844f120a037c18f43fb8832581a18fc00308fa11ec40f83fb07ea0c7c29188e50b3a256a1bdc54906f5075631381d504ce09744304195a4921aac03a80bd061e0432001c0030712189c2f58195071710bc22f4195871235dc309847d08f6249c2f485d5224e24cc4a188c7032a247c10a95be871317ac498437ba13e21e448541798e8e19ea002c4510ad9000e2ef89551aee0624216851b071227eca2d895903ce184c10d800326a625841c58a0f07861074a8b8853148e21d450d400386ba11dc00280030cba3ba47bd81790f7a203c3bc87851efe00447af82690f2e0dec794451b8bbe2554a2d80c31aee0624216835d12b2079c23b80050006197439e89651b363ba40bc87bd101e146cb2a8a0f04d2111479482db2151146e309847708fa11ec46388cf103e21c4323851a92ab25548ac875892ab) (q (ReplayFast.packedGroup 6 0xd6a181c33d02590bd6181893505e9250e3ac8f58927f18c445448618ab6184c43091111132015c3248631186521863098b872292218249cc33312d924d6213912501750bd61818cf301e6156c67286f505ea306c31892b901ce33aa17ac0f319ca33ccaa98bc3017633ac317961505ea108464b4933867a0b9a3dfc26d0f7d061e213818701750c0e05d80f30bea0c0a455c445067a22aa2fac0f30bea158c43cc33d1ea1061e92e81bb0886190ca5d92d5264a08740c3867b1b2a4cd420a961326e656243f5c6710cee4d62343cb99144e2e1a2fac55b2931061e0c380db2c250c0e6798c6119ca21e4aa98c1b1786114410e8643085e456486690bb232e33bc65f80df0cf610e44568c970df210849e983471bf25854469958b0bea4b7c4234083886e020a05dc68701760c0c0798b670fd62c84498c43710d5219606488a48fd71fac59989192aa62c323f5c61d086a0c9c432468786061a1c079832d083a24c421b87eb185924c620e845b1096213485690b31b9e24c2447c437111d24c668486f3185924be767884c8d0f02ec3438303123203cc196821d059624bc310949d126210cc1eb845d109a1fd49a58ca9003a3332498c621293a107422d9459109a32a42158331222124be20e8bd50fd7373c1eb95c08007000c3f546638006198a13dc00304f51ede00187b6800f000c00347af80061eba451c00311451eee00187ba8f67000c3d94687860602ec0798687125e18f445a492f923e1074196845b1096213485690b31b9e2f546398c2d043610bc9e080e5271a343411b85ef03524de40428ccd0e7a32a400e834f032e37dc16b838c923f10dc21a8bf08d0f1884079832d123e554c6f4949d086a2134654937921e20f5c3fa873d0dda4e14343852a916b24bc20e832d08b621348598dcf17aa10bc9e088b51a1924be21a843317323154495c42f0d55249e074870111590c0e1818b670c3a03cc37a8927161a0324a6888cf10e237ac5b64927860602eca318b588607249c18146738dea5302088c1110ce524a631b80e71a71249e9e180ba9247554c666491faaa631ca456c6f50aaa0cac85b872107e60fbc45643038606245e5e180f30fef1fdc67248a5a14226c23fbc6210e3e032437a87f710e237ac67543038176518c18147df867a197237ec0c30c151b4e34a88f0860702ec48b830301e6306c672861d0dea33ac1fe8dcf0f16449c1f78745192e1bcc6778df70ffe030ca4b43fd81ce18dc46390ad227653ccaef952d197d0d2683f841121050c0e6728c1b01e63184195861d0aaa1bd4217812b018652840b28003065618742aa86f50256030c21e80e51426179c6778df7192e10841ea8747224e37449ec93ef118e1b4436986fd07fa0d241a390ad10420c0c4528237102a48ea095c0e502561f7c3f090ad10da4efc8a94919a98a18f422687c4922f236c05d49138c42362a05dc0bb122311dc079490b886631523f3cc731a1217c619687010be102ee3f380f301762dd4321890b17c21764a61490b857e544c65b40bb8fce03cc05d86430bd6242c58685d916e1242e485890f8c5e2db2485c55b0c2654dc32440bb8fce17ac4858b0d25aa190c22194bb24ba10a410e8e0d266a002c00d80bb1a2a584c971862a921703ccaa98b66920b45bc9294903a166449c65748f588425852464c3e523d91f9e07987e711922dd46798c39057e32dc21b867911d7212c85686f31a2d232607986130fda18c44648437083a1672472c3cb1c21232607987e70fda18c42ad8ceb01ce4ae437a8ce4915318bc619488f8866303a43cca2718c11f9e079887916ea0afc65b8421111e11041ea87472a26109c1658be104361f9c20a88cd068a20d4aa3836d1a3205948ff488f81e630e45ba82bf196e108464080e5087a544c5f08d111b9e231c8568237067a19740d6487981e61fb431885eb16ce156c37a92b901ce2db2430d1271751217688888988fdb17ac59047e78842373c68847d985160c5406f92508f7f449c623426b8e8e1d1413540858e8e02123dec0ab29451d5622694c5232e06ec18746ab8c4a4e2422f80450892197c05b88b68cf7483ca2d80b70701197621f83df0259075631b870101ea46748b495de81e703cc54f87bd15b6075453b84510cba17d42f7821d083a19ec3558a8c8cf71d5433d4387885609b41a783868f7b4f0c33dc65d15f618bc579465d81e62a7c32e8afb0cf6236c546475581e6236c54f467b81e62a7c10e82130c42108c33d8adb08a2075453b86ab8d562ac41eb9513158243bc8738acf068a169c219884b109a440c9c288430fea1bd437780b3059214ac3ec803101991aae310843506522894b0090f126f2213456086ed0e7a1fd429589b10d0f059406191308cf719749e18afa8a7f0b2caa78d330df2037caef4389865210d48cd4365a13e090e887889882870ca40a1422d86521172079c2430cba2bec079822d27862b6a079ca8d0a7e2b6c1c48ab115e610dc1b2823d047601740d38423121e03cc076876108f2213422c85a7078651dc567436588461ffc85687f52166212c29589b1219e534422d845906ca030c376832526262b02079c2cb089e10dc211890f047a08ec06f80ed01e611e4426845b064a0c643368279159e0e84560842b04da43f4b1c8eb687130ca41c4453f8f5614fc9d98ab08a7f) (ReplayFast.packedGroup 6 0x1a142498f7f24da00e471d81fd1ded264602188c2931b26344c884c1219526467c184db1c5926367b88f75099e38aa4c5c21f296d2626021804d040d261e20d8388930b34fc5458a7502da2afa4bec5490aa22ba223dc41d08f525ee27f84fb0d3212824bbc2cf05d9022e165808a92e310dca95496fab6a29b24b6c3d72b6525ae3b5896106b6377428a49698c5e577a4b2c2ed05d6012c6ca49618cca19a4333835b2355257e31895b692b71b944a8c0bd0a1524c68d089510cff24c433f49239bba142a33fc67f12452566a7787a6926319fc498495583b207440124951a342566a4a3c645132924c61eb83d3166d248e5a283d5190524863a387451929247e6d283c514d124762fd9314922f2a744d98a96922329cc2f08af086ef103c1bb490b859625ba481c275071923b6069892091d7463c01f84fc916b2984306488f8bfa030239dc2cb0662223a2bbc5770e7522a613782ea911f10bca67409387d20cc4136809328f91f960e487e484f7034c13d48618392171c0378206907b17ac2ef8b6a903310bc2fd85790c16117c06d81a08fef102ca5d8d948fcf190422690bb232e073c18747e5837e00923edc0d32b4e00923dfcd9508291496012852528e11e4e15e86fd85ce0bac34a93948de3110ca5d842f021a4cd4005862b2c251a1e1e396568beb01d401245f1885e4caa2a1d3a3249511566fd94c316e90ff68f28dfc87cf0f5c1e98b40874f1eec40c42f587ae0c9c48e427b81b600920c3c73502be15f20b5d2291dcd02ee38095de80af061c02b832527aa05ac0c38057017603cc19682f5183609eca359159192e33940d9912707fa33aa17ac32d018a09ee3fb8bc282d703cc0b58056830f244402b80bb01e6061c19589bf1901061e0c3891100ae02ec079827b047224e4213832510c109ee0798057017624440c382390c260c942ad8687074e18c43248897113242b48598d9922a61efa0c3c1871a2e03cc05d89111a22150c02b8d6f065609ec640418781e602ec488855b1ade061c13dc93905ea1d644e64187922209ec0c3891084f702ec02b80f31ade06cc2ad83a70c62192444b8899215a42cc8a9895118fa1bd49e9878b188e1cf41f5827a874f0cac5f842db883a548ca54427b83124a9a077c1bb02fa03ba0b5c32b065a3182062c8530919015e062816b00ae02ec19b87ab2ae105dea7b91f482d705ac0628057017603cc0bb863b08e61eaca2f86f908464f646398c2d19520394a8d8f5d1d8a34343ed875e82ef031402b8177017508e6213833d2a7505ae02b80c502d61eac9d94177888618f42399405280105ae02b80bb018a03cc23987ab2802518ca2f86f917322f545d4816b170e0394456416b884218743b086f91aea58149e8857b01be069c5db8bdd08720d1c3a792550e4e0f241d18839107a20cc859882506da0dac3c98307061205dc0b5868d0de209ea062c0570176031407983a704720b6cab583e7086e223c1fc8c0087cf55ac310841d26f243c422d873d0dda212c42690ad0fea26c429580c302ca0f9c3799131195d0f9e8988c0085b71154a3583e70df2107416d93d9086e30b222acb8712622f521f3d46b05b6553c44742db90d6456416d4239874e306c1f38bc319d6039c31b8455087632fc2f88c97220e1d1c46388cf1a7642b43f1816504724a340d3807f07c6082a2f8cceb08aa10ec65f83f988560f741a783f888ab039c2a688a501861bcc3ff87f5216614ac86794d1220e059439e86ed2262325a1f3cce528d6325c21086250c3a1bd46e788cf10e233ac37e8dea874f11549e8848d0be2188411183e708660e9ca2c937921e2063c4a3873d0dda384c2d245f18be224645ea45f1a7a217c42198919176d17c620e93d112322edc6e783cd0fc91156675891917863394185c4230c421bd41858dce874f1884a2c93790e8a343216dc3a70367186430e8d0c818b0b6c02b80bb08aa031407940c7879a22f2062c63b018a4f4445a859d07ce1884aa990f126f2251c376873d0e8a0f3468688ed2709031620e81e7123e116c435884b109a2f546398a3b128e30b485687f521661884ab5842b01ca08dcaee822513661e3c0a780c5018e343439e817b27be1fa41f381b30f5d115648b82db80ae02eca35862503ce214c8ac82590c161d6417a80531eb20b7416d80931f4a3ccc71b868d005a46e440783bf011212ec24d84d91ef5015e2fa805685eb1d1c3a28cb280af03cc17a845500ae30e421b841d11d6116a22ac05705ea03cc309841d0ab6583461688a92c29015e02b87ad2a690f9e4918bb680af0bd402b8c8107ce30e40a68d1687cf015c17a80bb01e60afc65b8c81086a107422886430be243345f08cd5078a115442690b3266a4f4c1f345f1886a188415f8085196d0e9e0428ca880af0bd407983a700ad167621a890a874f0e9c17a80f301761f9c2f88903086a16723f3d25d0376190c866845129760874079841d085e214c6ca9335082a1f9c11595890e6637440ff8d7090a710bcacf43a78856087405d84510c86497496a81bb0f5a498c8d1909b0d860e9c1f4826d120a06342024057883a247c22d884b215a214c43a80571866592c63c4951985a592c6394903aad6311a2cec613083a116c2ce884d0c5e240a4a3d56b195117c65cc85f117b10b1e19e82ec84f70b1c13d49358fd6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2264859886d0dea373cb1688f51b26503c8de83f516fa2fdc06187d31bee160c60c47ef980a467465e45e18c5e18c460b438d96a62d5458b8611087a26ea10cc38d0dda37220a8c151043217843098b2d18de18bc3248899114242cc3e48da5189e20b4ae745e182a208642f58b630c2618bc20e8388849b441c59e41518432054412687ef172a2cbc2f08c77105a268c62883cb02411fbe2f584351616177c5b5882d16960f340904523ac5a2bfa126c6110c5e280444b913b049a22843e48899216616ac29185cf2c5a36945c645cf81962bfa291c5eb0c2218bc50088972276093445087c9045a261c581422d879a08b210cc5eb0431128606b80d1134109363208741049a1be42e742198942054610e86450a4620ba065c2130a0a18bc30885df1402225c44c881f0fea42cc4d8852b224e433c065815102f61cfc3f7821889432d54582862f09422d4a3dfc267232d091e3208571048e370407f81350c35148e92e81cf0c8211440c1948f085e1eb44b5437584b643f2123c6270c8224f406a92f2830719040c1837501aa033c47b8267048d0dd632081830a4623fc13388f706e9173e06f8a188a4710b40c9822a86eb42ec205888f25e50b5628482d48497048c714404f905e013c12593b2851318fc3a0877306e9092e417804f137e092c417879d009d092e125882f2a72013a125c24b0b9e20bc02782890c8a25f42b184270c7e3cf46d0808b0a46472c50d8a1d2495148e31f8523094e1e54ac1924a8497190410e804f105e109c04587e70496003450a45cf905e013c19988c9051219143ac891123aa15244e644a188465852236c43f08d9118602184a085f356243df404f905e013c902413f867a109caa2404f905e0cf42139545009e50d4417404f809e20bc19e842708c20aac09f80690b9d04fe23082a1105e0fac027833d051219142b1897d1d723d4479f938105f22a4455281a9027d1186027810f105e0fac02782890c8a11842b1897d1d7238bc78481f1270111864178461009e0cf41448645034e158c4be8eb91ea204fc17c91db1e7d04fe5558a91027e2a9242dc02f10b5013ea47882f08860cf4213846913ea20bc2218641043a0cf421391972976073c02784e1266a1a8420a938f2ac1013e320882f0886465c6b489f5081e109c10e804e92d71e944b587a6943318bc9f047278d3a0e322e7d1a920220b9a144c82f051248122a5c2cf26110a26417854b137e0a222e6c63f0f2a173a023c3330596109c0234289905e152ca9c828886eb0c5c1de4289905e109c2a5833310ce022c2ad86450ac60bcc2d58f3d143217348e58a1b1e1228740088557062e3cfc031839d0d6e0a2440b88450ed21c9c394835b06ea3e5250ec76b2ac1286e038915e8b9b0ccc2e686ea9433109c045863f08820ccc1259197039e42ac50a4a1789523dca50ac97306660b2c213835b27b61382509c74517fd1f460e587d0941f1a54a934977a4d625da506c63f0e81152e4178427067a152ca184a0b84da281e20290fc80d715c4503806b0159282616680c0940f010c01f85a092ef25dc383406b80d601bc9f449f793622bfa1dac3b50b8d274e257807c932f0bb435086f6893f02ac24f46f189f613fc02486d9094101860e880608bbb0b044cb82b88a9719142b1854a8b974904a7b89f68a97152c2bf86f1105e11841f283df07d60cf44e985dd021e3a2437582a1056e0aac051882f067a109c2ad953d23f23e3c795801b059a36a475d84151ee6562427485ca93a720bc23083eb067a274ca6f810f0c8252ec99a80ad024d280e26c8d8293a71bc441783eb067a274a4fdc2710579152e2a586450ac5177619e84270c8227ea2a5c82f067a0fac2ee84610c7e280c087854a940b1e542e5454b905e0facade883d0a96477a501c33d084e27ee4b99197039e27ec05182ab0fee099c05b82e693f70cf4b0e45dd8bba156c7a846f1905e0cf41f583df07ca11844fd821b084e18fc37885710c4e356c90689ff08be08c43158097134a56246ee84150a2a0b5c36c82bc8de319142b1882f07ca1d6431f855b0de23e524ffc63f113a44fcaab46f1867a0f941f587831f1e0adc375810f2abe1bc24fdc82f084e19142b38a511ea217743138d5b241a117c118862b01a6189c2b8821b084e18fc30689a52b12248a2eec5eb0bb9011e522804705d1274620a89d12b1217224fbd54903b5224644884fc83c7078c70f81f91c5127d64b9882e93df199497349ed93da403a08bc4410596109c52286a1022e1bda4f6c9e520ee1c4483d49e58e1a1c5c83c4811843e20424edd39705d52766136927d21f9177619585dc93a71bac74494f729d5177659885dd16551a8617686a105cd20662b8881893a354c420a49cb804a09ec06049c7a24655ca4e1c4e309ae396a4dec1cf06b5266e4cd8fa2937703d44af49819302427a4dcc10f1d7226664dc8999182d26e607380e917cd26de27c804309fd26be6a892c0935b10cc21a8aa4905f20bc32287ad0c8a158c4be8f9893531b2435e84fe8f4314543d049a58ae2171403c924a934710cc21a8c509343099c92e499fa7a644dc84f499d8ee60ef2465c5711195266e2608f8c9333039462e48cba5aa071432088cb2469265e34d86da808f011c8fd44cf9f023e3c26084cf1ee6010c7174993892a13f201cc4bb0afe) (ReplayFast.packedGroup 6 0x2d422c1cb530c3a108cb1688d10ff208944678871118e1bd4109816516aa18dc2828541281e207c24385690b0a4b645ab412ba7e22d4c37a861d14da155421785830d562c5c3e28b290656039409588ad01861be4506805726921ffc85995430f162ce43a28df716ad1f16217821b059625cc59c9543118e44ec336954f01be1be45aa86372bbd160e31d8583162e11443e288b68b0729b45a2843b0b0642b4a798b548b0708542aa86f50c3a21bc46395430f162ce45aa86370a0a1bcc6f5940f0ffe030c3e98df70b062d5a523d3f1166927d621589f4948b4a1c5ad4a43888a536250ac21b01160d5450a4a238bbe338a0b8ca23174605c45e94a2382da05bc653461b869e09b42158a22890b241420792ae8267239c09980fb054e186c12e840301aa12141c293f6947b360c1b54a33885e03645194305886a0c1251dc64308a24c8a00ec2cd003a345251bc3ef0d5928ce92e92d51d5e07d41154a2da1de36cca8487ac944f37745134a298bbe2f02513cd430f5a375a511d0b30fea37d250ec25b001e0d540454a1b868204b250cc38524b906662258198942b1cec187866c9403036419f83db04da43f420282cd07260244148942493eb09b448549e5a84e089a4e5c44301b235e41a096130bf204b4a5d918d232d1bee1a1865c89b7212c85692eb16c5006600c804e84ef15c437d4019803209da17ec433086e302208bc54917a100660278019022e136c30985eb1612006417e8b1b0c620cec21395a110ba19224ddc43310d5046608c8720892f125c05186d909f9136e26d804e85a7256c169850a89b7136c320893b0031136e26d804e93471074b0a44db89b609da4bcc6f91419136e02784db0bd6006408b8afd163a0cec37a94d1119e21c46c980c31e7a109c16586a1148a276c37b82970dbe287a26dc04f003217ac26d80192b42045c19d879d0c2218c43248899084e444447a8b0092e7111c8f04969885e036419a90e90dee10bc16580d90d4124f6165839a85a70b4c18d493181fa040401241f9883607e449e94a90fe607cc9e441f9a132106c49e81f9295109de32282770031136e32282778f5a113c31f8335059604546d9893128de10ac9af87050d4209dc12d82e91e6e014c03686950d3e38ec7d18f7f09b6474a08bc42904360cec16580d91222022c1cd81172c26056413781010c55244606c8370907b3ccc3bb8f2c8f27124c2d246e98c6258522e7c6f50d05148e3a3943689eb25cc222863f232e073c47b948f2976227421383410942026c13787928333109c1a0943882a3119420a40cb81360af200cc019009d02763a985a48033006404e85eb16590276309801902a202742f58b1b16c6427c44c8973088619048cb81cf11ee42cca348b3d03060d0413a8d991611027621e85eb2b4226ec5b140198aa2013c0a8834102a2066400c80cb085213d42218641232e25cc07d826701aa584c025948f256e25e404e879289eb177cad78bee8333032c2d585eb0b9d032e0a880cb08520664221864112e613d406f85228333032c00c95af2b79032e00c897902a2032c4b980df0bd60664291c523107906662218641232e25cc07d8267013a12542218641232e25cc07d82670c22066446887f910ea19243178b0b0a5612840b294be8333110c320919712e603ec13394690dea58b48de8b010e7a0662291c62f12221c0444b913b12d106660cc85a4819716ac2f58afd01961ba200cc0190c2218c43248899216617ac29189a30bbe35dc59849a391ea2c9200cc151068618443188649112e42b48ce843d0476069c4d1883d0c7e11142b8924b13fe184421e895f00321e5490149a3907a25f631f95548b9f173c597497992fa191431f896b02a225e44d18795134a15c495985c493470d0c2b88445141a27fc2af89a19ea23e4c17d8f3e930f0d0c855497d8c8a157c7cc49798bd617a459543b5876a17124bac62f122125ae2f585e90bbe2d7a4a3cd95139506de21d81b68ce71874339493d8c2a2962488c61114011fbe03287ee91931c644f2455b8ab625f21bbc42b06ed19f621594328be30fa42f8443f887e19f232fc4490cbd0ec61d895829137013c02b466d859619b2433c44712e91a8e08a886686e33cf41658441066657242138370869b1a8c1a6488f88364dba423c437294d1fbe35c92cc8e8313644bc42218856088239fc4350866313a28dc435086e2faa1f9cd77163d0e362d38afc82a305442f595a085ef0f2c28d422d8a921544670415381b237da0a8c38d02a2054c2f586310c26192445087c9113242cc20e878f0e7a021c1e1841d2cc2581c5928dcb164d054e309838d02a2054c318864911421f242904153871a05442d584370c62192444b90ad047622843e48899216656e4078821514ba10743c780872cc20bdc423873f02a505460a8822d0bd62c6a116c38d02a208b420e96150c5e2fb2182c32900ab1bd402a422d871a18fc0a885ab045a1d043f786f9072217ac3088649113622c444b913b104210d458e850527f214cc19483890daa0fcc7de8304845b08b43f7c62f0dd317ac58e422d8c2217ac11643f5859a1ba2116c64911421f241168b14871b0544309838d16522f9c3188649112e42b48cf894718950e364a3861302a217843248897215a0e343f7919f182a0fd460b482f84da36621fac5050c92)) (q (ReplayFast.packedGroup 6 0x114c10e86450f5a468c93186c308561212480c09b0295070ea4583dd0386239c480490f8c5a243a53bc62f071315241c44a758baa226a42bc62110ad05fea3d818b02fd279e4f3831a8bef10dc863884b109a42b411e85f7047503b6076805d08f129ce30c872694e3100c9654a6b801a00240f249c382764b5226dca6b1386136a535c4d109ba137c72e4a699c6607dc7784a679dbe07c470f4a659cea132c7344a63809a12723aed36525061d7252fc00b29ad296eabf903a94b3035c7014a559d5e48a2526c1e71499103e1fa860c876f102c20783e3076d071e0e381bd04b520968ce80f5100642b4412884b0e0258421aac35503024fda528c0a521a1293e1a19544949b176c22a47318e6215da472c43311c90dee9b2837a949702941034a4987c60ef24a3c6350c6e345a190c321059a0632480c0fb014a063410248ff9436281a0e0c0d911ee23fc0e0894681270fa404947e5885e214c06c822b067205f4498417f92020812049c09302fe19f2047c0d104b61f94047820c948f02ec8b39542948b0fa484a4a1ba96a040c0dd81c104b60ce21e2c3c52aa127de052833f13ed281e3d689ba93ef0a3c1f1828b2946553c2ee86d906ad2796047802493b31504a0749bb8c861144a944973a6be024e19a82cb01251d2e0ba874a92cf18dc49bc0f5017521fe41b887e8673029419c8140917b0f4c45e418d82fe0634012474b8e96260a1bac1a71aad024e049837492570cfc13683e9140d23f687f94aa8b6b0f340db42578b6a1e2212ac25504ae210a456d3b708b5202e37a95430c3a55723e2d3ab08e650043d586c326ca1dd41a189668f7f18742cd47278ad6202a32ec95b1bf1186e31994788b47153c36a871c8b1319043df45838c46168a202c26d21fa2764b2084048a7f187caee44f580221de43be8f9e89b7412426c8e7487cf45cc1c795c286e356ac7a443678d8a493418e428996960f345aa412b85122da41b88a79057e2d0c210855506ce04ac213861d088a1d1c19e84690fbe0f0c5a7940702ca4a24b09862701862dcc2c4851c86e30d9c095842701b208ac0b282892b5e2dcc1a08b690c3a111450d83c30e8a19744c38b4f280e2d0a1b3c28916d21bd40958b0f2aa629e41a080f72c5a233441a88c7227642d4061842306e22cd41b38b2325aa13d45b780df16ea18cc05d436788461bd485a80c32aa629e41a0962d119a20d407b836706e31114213846907860b2c045837105ce0d1447e8b4286cf2cd40ea8b6e85134f0c095424d93b6103c393414d83be0d9a095c12b029a2da452288c711a644ec3e48a25166a09345b7847714f20a249698b228513289459a861d0dea10dc31b90f1064a14fa126ca25166a187437a8b4f08660fec43590f1168629e4192826d08560b2c49e82e72c6e2c3a0a6c12b09b60a240a6824d16364eac5968a250652186c426424da7e22c2431090eb167a0d3c215824d165a289442683db1aa90b4e0a78002849b10ac19a9111044221341e18086829b053458d93ab165a289442690b327e20cfc5848d9904da09320a6c2d3165a0ca40a68b6285a74fc458486211692107419a960721d621344178b3c851304ac26d85830512112c16993f10c3a107437a8dcf11a2234c3fc87c9144a2bfc58889f7044a2cbc0618165116e14142a080fb121a197c243826f01360142169d3f1089618ec20e93ab066a2bf458e86f51b9e03dc46390ef22762c4ca8d8b1f051619b429f862301fa0b4c319860d0ae22c82144c4db27e20a2421b861d083a1bd46e790f111a2234c19487f90f922bfc112845921d605941e1942f16490a2619a8437083a1bd46e780f7118e234c87790ad0f9211641e18dd501be08dc11e81a70c6a0a241f345838256136c30e841d1b9e234446987f90f9228942c187c52c0e2c9a3e2d3ab162a545c90d842b04da4fc448593eb15f9160e46987c9144a23443fc841d086e021c22d83c3064a160c5938a4707f62bfc4fb8b25044a030c1368165140d160e20e88d30f9210dc22d8325010e23443fc93f105960f3433f89e51605136e20e858314e20cb43e284db165a289421a884b109a42b485993c116ca24ac58d861b883a42cc9e08b65089618ec3588b090c3622b2495c0e5269208dc5b3891f834e1dcc47044db8b061f14538832d09b62c6c10e891921de2c24456d56b1679136e196841d086e136a3e2c58314e21f1458d8451083a0cb45a4843308b6213485987f50c764f045b286b116121884112822729a2433cab5816501861bb439e913116791f1620e832d169210cc26dc4db08b51aae10d842f0115160e20e8dcf11a2234c3fc87c9144a160c35587c51622299c9a5892b15fd1f162c1841d1b9e23443fc88c7227618743e28a65043a24648778a6314e6089419889850a7e20b431980568f8b1074196952d27b11aae20e8dcf11a61f2451286ab0f8a299c4dd8b268f8b10746e788d30f9223443fc86f50c3a0b2c48c87c521e210cc535934b16051f1620e8325065a29ac5319517123e509c85a46ab94ca26ec58a4583883a373c46987c9144a1bd430e8437010e21ac87883c314ce0c94af38a6b04420f4c534412b96b62d4c30e86f502562c14b169553118e233c536913b10e222c42c18b1708a24eac45b8b2901be2d5438085050a82503c38e8537090e1b3c25184c1126e) (q (ReplayFast.packedGroup 6 0x24ac47a8a22828f2fdc60a85e111e9050e1f980d91af2183c8ac87e51a8a0c1430884190c8a050c2a895b92c1a037c1928146828710dc309832902861f3c683461398e2267c63746118c62000c0a189a319490c161f98d790c1e1f946a2817d0c222a341829159153d1846001830517f50fce1f986110c2622845df461187e625fc5be8631173e10ac5de86110aa2358c44b8899215a21b485996150dea0fbc8de895f0e7a037c350804f1ba62eb49ef8a288d4310ac19a82cb285a03dc5df87050d02030c350497f8c8a23fa1f9c3f32cc2184c1f9841912fe19145038b7714ee2e0a4bfc61314362e0c450c97f213d0fce1f98aab1142000c0a18ba4914318c421b86131a3a08f406f833505962e9484f88a10f92021c69983cd17392aae049835a87e7284420e8b8107e6585254fc5df17dd2a365f5851b0652021252ec33f014a0fa46e2414782824c140a34a15885e2852519c619283128c60be8a32878b10641e2435588320d5203ec10100f90c1e00c830685a70fa416946b18c7a1ac245ec41911792496196892492d725aca6e46e981ae1ba24a3c631128d24f619a893c88ff000c624435b86ba11fa027c35d009d05860b0835a8fb3113c3ec49b9822a26e2516c41b2ca523ae47581a0917f07fc45f4a11943600724f2c5730ead24fe49f8bf886eb0dd41074981888a245249fcb7f2a36308a3fec69d0ead19260e590d0863f0c7c1aac4332bd90ce649883388487090c32441bd837a0d522a2c54518b246743fe94688a8b18542a2893e92eb0d1c1e4940292972fec4ba8bfc927f17a462c4545887a03d42a2895e9257000c4c08c928383000c0e08bfc8783112c1e045998346087c2cc47f1a91203fc07d825f038a1fc44654911aca2213243ac3e328ed1fb66898c7d038233ba3e7c74f26f1156e46388d1215a1fe42ad462f8fea01722adc23b00bb42b410a823d04aa017229fc7171f450fce3178b82871b234443a8974835f1d145e04107820a041c49540eb86ba11fc3228a2d06ba11fc53a83350bd60b2c00c95a1121e51cc07583f306ba11fc53a83350bd60b2c2ad894b0c92225c44c88a1215a1fd43e481af0f9e0e346e98b03284e14fa075c01907e60d7423f8a75066a17ac165855b0fda2d9c0758b4d079a358c45087c9295651cc58643f394ea0d7423f89110bd6184c19a842b0ab60064ad0890f0c92225c44c90ad216624fc1f98dd3160658b45a4493fa2222c321c6c38d162918b6316893e9127224c40a49b58dea1a0203ec091051a01f24a5c6150c222c2249ac35906c11f3e5848b490b4e2d4a2adc7cf06ba11fc32292d50206156c669489b8dae1b640dc435386c215cc1a947cf8c8a1f3c3d647e99d5e49721a9c79506a60d823e7c35d0f3a11fa374c335059610aca63468980f212121f9c62d1636585421185df07e511b6212846c8d073c4c78284671e050fce1f98afc88ff175402741af962e374c5a2404f803a0154027889b0682490c0d78631060e17ac2a886f50d062c346bb8b70835f015c0d787ec88fb017411d404f809e01521dac09913c9013e517804e86eb14a410643078bd62d9a105d13f076907e605b802482f7106c4a58d3708b6059423f884b014e42b4508820a829f231c46890ad0ff208ec1ba852a822f11d45c140eb8bd62d6202ac00300aa007444d830708fa10f431881430652045c30a81f908361a244a5845b0aa2212c42690ad0fea08f484b95dd01d603c40a780310bbe05ec3f48a310f5d045e194811714b911f6318800308fa18544c084232c2a338223ec47d177d015600e800311360c1c374843506521f3c0e0805518511f3e02a8b808dd32df42a4c423182a1784b0a43078a9218c41838d450bd62d9c5ac8d63065222843e4845d079a28045a64549860e35143f643079a8a0062001c0031882000c1838b8b084600743748be2860f000c18391590bbe3112169c0a52849000e183800314ea06be1a0924280bb01741698224800700741838a8d14ea24d431886130baa17a42ef8a9f086e107468e823b047a58540d385490322000c1ee87cf18c9000e0f3805d083a2e4c62789b52c0e06bc42687f50005152663e88850a9231da54fcb8f0846585462d4a8d9a8a29d249acbe70baa2fc44428be517d60f346d3492b831a083a39cc165125515262a485e90bbe317c6298c69172e10dc1e680a7083634dc192965287130c946c4430780322a3200ec389003a0c1c11c91850baa325a183c01d003217ac2ea8b4085f34c9492e81bb08a2190ca5d92d5043a28eca6f841505f224d213fc27f060d03be3218451043a214c21780ef219a52eca7187f705f208ac20a8df926ca4dca1adc73906b516e6221812c890b16e496d8df8803b1144a6c801d230a121200ec451003a261c00c8485885619143d68484803b190c228821d24ba0074706448588a208748d1926329de1b0c1678904803b013c00e438994ea12141c48a9f230a4c9496a925d188e30ec95b8c4301f618b41c08aab02fa2e2a555c5490866185420d95eb213e0c9445087c92b8e0f0ca8b4a9f890a0e242f58b248713114c3228a07090a17ac54f8b3c838318bc20d8615071105f647c8d7910a605f42fe81c0953f11d459f492b818624aa546c5eb0baa2cca545d36512b6485208bc551022d1216242864508a6281a242c01908a2) (ReplayFast.packedGroup 6 0x5e60878179018a18642c789b282f305e41968ecb203e14c48034179883205e4196831f181505e60bc83a118a10d6e3ac892113323b02062c0c517fd0c1e3b992bd0ac1051e193802100ae1894217845f02ca096400a8013246e14f4429822f0ac24af4292877307860e044d6835b08320c1c519814715490e0655b8ad914662b12193c47700022b0c3a3802100ae26545688add15de18744a7422d800240820bcc3272be503be000847f18ea315c30e8178804300840c580ef085a44920c5c02128d610b41178477045900860c5946300410d6e85180c315761bd41f940c5886e21ac6534021831645640778919018a0d6c1c08635086e0e34010886b19490fce55e8abb0f7e4a1a1c6cabd15262aec55f841d0a0a0c8a17ec63d0ea906f60738974818b0314a31818a818b45640c581bd05fa03bc1f985d1018a24641c640c581de031454e43f381de08d41f9838d159a434c41c90b32a862baa1f9c43707a656ea17ec18b0ba20bf456c43b78c3a43aa1c6c74707a6189410d842f0116117c1a281650ba255f49f788310c3a42b468392eb18550c8e31a821514e50bf685185d10186338c4058ce88487037c0d38447051621d41db8322837b062c31d80ef088e18942d5821b085e0b2c12c90a322b2117c8c980150afa08a48b2954e831703bca328001031611dc561418b81de51943a380010f5a37fc57786f515ea158c2a09390825f1eb40de40ef81de518c09780ef048616aca358c3d1546062c5f1843728d621ac620424381de518c07785ab031603bc09782fd04861074a35915903820e062e88bfe86b751ac8ac85d119290bf6077946b025e45642e88abe81df000409780ef08fe0afc559422d800208b2077c2fd25aa497433d80ef05fb04bc2e888ab00020bf215fc001057d0bf617e82bf066f00046bb8af885fb000464c8001083a2b0c0e08c02847b169488c82bc825f0d74077812e831749740dd845125aa189431e821b266a3834a3d80bd0c1a51543f5857c811312ec044414786523862097d159025e0cdc2e88bef1862249c615412f866e08f421b863505fa1894210835b031651ec90e832d018614f422d884b10a242b43f1823b028e04ba1adc337047a18d421090eb0ba24e3430e8c70866f456411e82fd0c4a108490e853d0ba20c1e5578af111ba2baa17ec001047a1e7c00084530f5a37fc5598329010a187457742938002039c0728c7a847b08f4a318243848645642e88c5e848708f4a31915904861744671892719d1090e11e94630ba2456456c423d847a37fc45587ac847b000456e8d6f045b174457c41c18c6a4e320dec0011bfe2b720a1c00119d903ae03b84a680ab42cc9434051a50e2b2200ec33707be512caa24001800229d200ccfbb0966000e03a8140800300042f58019000618c42ea830701d623d45a040038002000c2f580190039000e96980010bd6000c00c890f0baa23d4183401d8baa2c82001c35b003a2c4a000c003137e000c04980510002050c318822d0486173c648405180060144049814300aa029c0008003066a10dc51683cd0702106c3189615190d01464fb8002809f111c1658335014e06f40278050828b006c1f94001800626fc0018a1b000205140498bf6828b00040018a1b0286113c4fb897317ea169c8cc894a8003000c50d8001182e0e340a140398a7a052a000c0031436050c30a83d30bbe27dc00081791819000600189f70286286c00082fd2a39000600186450f5a27dc2278143083e286c165833500020c6413c80390c7e1e943b083a10ada302a01cc41f0289000602a8003089e286c05384bb03ce045407e810104be38ec10380010f9a21f401c814502f75634381858c828b18b4b0a4051828a0c64149825a809f040407e80a704be06f44988495291a169428081cb292627ac48e400380a2000c0e0843d0c62050c02a80a7009e0d0422290a9084605ec07a9615194905ee3188615047a257c3ff853d0fea4ba40a5404f867e050c0e080510c2a1754027892b00a2000c0e0843d028601540538a2d078610f40a1832902f507068a380511422050c0e0854888f71bd460a41c19422050c2ea804f038101468a3805100aa0cfc0a180a70702090e3188615045a090a1c0c43708f501468a381430baa01441c085e902850e062ef861517ce2fb42a88e090c2103fe0e58a5080a301540a192d524ba461407d80ff07021a2406b80510bbe1fb2028c25f014e12546df8993055a01422f4c5e9182e0e3660a838d220d17a621a951c8aa32fc44fe8bee8a8b0714103447b87a628b202ec381026d01562f48055137e01721b2c7950b9101762a28335028618541b2805d19b2323c84f842b10b9017631881430c2a079c20d84370bbe11ec2ad90ad219e425c3c288fd00b90d962a281430c2a15441b28cd88aa3050c19a843707a60294516454594360cd40a186151842427c44c90b3220e44442158bf880ab15440a185e9022a451c2a2862f00aa323a317c0030c62175402789d50bef0ca42fb4545acc21512309c62f109915162a28cd88aa3451c2f4855114222fe402ac5d500a915462f48645140e304c2a88be88c23169cab4832917c9026612d80990bc30cfc0a54551886a2444a9543f387d2063433e430587ba08820a3c07f2815050e8a383f302fa35e46a287e522b2183c0a181470c62)))) (q (q (ReplayFast.packedGroup 6 0x283c36d44e1a3aa138228ec28b05560d5a28cc3e306ad13864c28efe86b33e8c7ae871b1f310b7e3ac857683a30744223842f0596086c8c980d90662553c3368361142a47d413880330d2a35720e8c0010cda02dcaa7895b06620a2c270842708560b7c28c82bd05721b1c1f1812b0a3a040409a80d704b614cc36c8101080e1c0c1b082f114e20d640e881f50eb252342cb87991c7607dc77b453388061b6c88c86990a6625541d04533a59e101c29987ad0f2a1e6453881f502be1834311801112ba16a47708ee91dd658bc33a8ee28a67195c2db451d800219b4aa784e1084e10ac16f83310516146415e82b90a3a0f8c09583c30d9e030c29989b11b321fec42688d308ba58b41969513157514ce37c84170a6a030c3a3853301be1bd4543832d0f8e15345e8453594fe55345d14533800204ac20b878d119a1f0c3c485db0ec2015c53881d702ed147600083e302560a2c0bb851d0f2a29c40eb85318bb6015a28ec12f04fe566492e4519816e04c4a9e44e18662553c336828b059613840808a1c89c302dca7b954b23f654f4270826f07ef4a7434a82bc878b0b2c69290e8866b189486e814686470cfc480432188364ab46fe427f889e4db212bc26d085643f419092ee84973d2c1258e8e8483051c01083e90be2062402b835128b6214c3ed402f805e130c33087cd10fa218c319885b1ace185c2b5823f8a0a4dacaef41738c4a371a0b4c04f11fe00046318c1d000233cc31a8c9919da03d45238ce681e3188420e94ab270a223c881884b109a1d0c3a686ef0dea208412a87f50a5605a40b9835f108602cc06687d50f5e1ec445180f106521bfc13f40ed81da08ea11ed38709663eecad68206836701d496d409988a218f42c7404f80020c8c1e9804f01322f8488388ff11a630e43e494aa81330c8c02781b327564f442ce863d0a4e0f4c3a380990c42441c04288cd064a0ca441a854918aa0f144c186230ebe114444e80a504c205944c7823c81332e64194809883670f4c3a381b3220e233446788d30f8622c43e488bd29562fc4227863b048208fc36a8789185a1d8437a87a90df2168a120c3d311a61f24a5588bd17e2233441a874b13ee303a0d9c74707a610645c3863b042a10dc04c832506522e644fb8bd9176e18dc0d9853d0aba2f545e6861d250e1bd42829407119e507c0b288710ad2178c28c8bdd090e4b620d9c0a50ebe052c5ee80c317aa06cc51986f50a824cfc2c2851c8133021430e8bd4809f0c8c04c88ff00020f4cac382410c42441c46388d322761f242e885d7117a52ac5f98c350c66013c29e8c2f0dea1414a0f85ad0a6a14cc06f8828809f00041e9910711a61f24a558c35117a2fcc6138c37119a20d43a38419009e304461794490dea14142a08d83121909060008b89000218d46b08bd717b6449c29888c7173620dc86989f717710266191863b0132441c46388d3106e1f242e888bd0bae08fc9e893ab24ba069ca0e8c532c86313211fc3d3220e234c3e494ab117a233c43886210c7608fc5f78c23066a15740538c31029630ac06189b4847f0f4c88388d30f9252ac46688350e8e10643af853d0aba307c61086f50a0a547448683f714790266191823f275602642ae855b086a090211fc5cf0eb2095c11f855d0b8d095e2e88b84847f18ec1e98437047e175c2ea423f8c6a10dc3a383d3014e19443079127010a231c4668325215a1f0c0a4814b01be08fc12b86cf0e2e1c6c2808e0720f91756add8bca8b9f596c2ae85c70bae2dfa2e3c5d7076e2f1a2adc5d71721090619488bd1ae6214437a88b117a209045e34489a4ba1d9cabd432380020c8c5d48cb7091230049d58c47195e11d465444898c4210740f38437091232bc65486370ab5122641195bb06520f3462389f719150c8e00083231756122447f8c02891300044f481150c6a16d42fb8c8d13ee11fa191c32309124eac04c85c70ba232b46228475194d171e2ae93ab0c7a4f44293845124ba4b5495b89c3037603ec47b81390b1f097c137823d857a08f42b6d24724610266293925d25aa06ec04c88f6891315b429e855d0b8e163c5ff8bfd17f62fe437a85050911163e2e8858e8ab7156cb1645c78afe163c2eb8bf88b1f188420e81e7022a10dc31a85b50ab658b44eb8c8713ee17dc620458da15a1f622b6c63b0ebe1884109841d0ada2ffc9e088c717fa186c2828bfa8adb18d42da85d1022a32244f085f713ee3112191c63b06462de49d58b8b174a11d45d14323883a15b45d38323174a14145d1456d8ebe15742eb8ba08aa310dc310841b2956211c309884a8a9331f42b28c548a6322f499789368a4b1e5416a8514894f1d1c50943f3839628343b988de8743113c5068773113d0e363c18f5287030e046b890330f02421a1c0c73d0ef235c43c2903486cb11dc17c435b8396267218fc7970ee649a2183c0010eb2296a17cc00115860f4c56e42598002337c1e98ca2839318fc1b241798c3a501a0a3c8ab012903160008c99198210841a389c6812b025416583270042015c31c862504b248dc217802100ae072400a821b089e0c1c4e84095885e0c9c11787590c4a117c0b2802100ae18e43298259039200540098853246e0be40a383070ac2043c95e84af012a14944e987610f2a171c13c82a3053a15a427e848706b605e43a387450189) (ReplayFast.packedGroup 6 0x8163d7812a83171ebc0c583bd0b59062e09787e30486062c19382048317221415f805703160fda121c12f0fc6106c3f5835b0ee6090c15f85c707f21d3441283828487015c09787e305f21fb46ff84370c6a4e3414c90f5109642b46f0824304750d6e3f5812f08361f8c1e1836510ce0be43f6828b10ea10dc1ad81a721ea251c9db43658fd604bc20d87e308960f0c0008365110a0afc99880570e9a171c0d38635065222b23f6c3d30bbd1fae99287e387721f8c15f87308fc70ee41e682bf0ea90ef61b883d3057e156a14cc3d308fd08161e9848e83130d3c0108189085a35dc02b92ef2636072c1de829904091ebe0f387af07ae1eb48d085db0c15100e33d9449020100ae2158415236600ac06b84028fb71bd451f471b919227b4389871b21091f6637a835884eb10ac52c827527325432201c4031d551f5620e881c8f9f0b848ce81428f3f11fc17087430cd61d2a000c0010f3d1efe0008bde82570004095465b8002196a0d6c00103591ef6000957e8f630004ac343b980020ee23d7c00125351e6600091ea8f1b00048db4771800233523b6c00116451d560008ad08e9b0004559474b80022fca3a1c00116691cc60008adc8e07000468546ff80022bba357c00118ad1a860008bb88d3b0004646467d8002333a33dc001198d19860008cc08cbf0004681464580022be2318c0011a1d18be0008c368c5b00045b9461b800233c230cc00118fd18560008d048c2700045f0461180023442305c00119e517de0008c268be300045c445eb800230ba2f4c0011821177e0008c028b9f000460e45c780022a822d6c00116b516760008ce68b1f000466f4577800232aa2b5c0011585156e0008b428a93000465a4535800232da299c0011931147e0008b748a3b0004587451980022d82276c0011789133e0008bce895300045eb448f80022eaa1fbc001151d0f060008bda87430004668438380022bd21b8c00114f10d660008c7486af00045cd433980023202178c00118f50b860008c6285bf00045b742ab800230d2141c001196109c60008d0083a300045154125800233ea088c00115cd04060008ca28147000463640638002018c5d687711771018e0518b0302022dec1eb8063010d04060518b0302022a041eb832d08ba018e42690b300c504060008bb927562ecc5c684751761028e00085711772188c051853d02022a045d98bb10dea4a1c30e8475119e2e344388681281e030c24385a1031e060419c4101976604044638062820342b4975918516f5028e00092391771018e9438bb080c3002400a81250c15009e0008391051619b4aa7833103a20f1401384bb0146018c08082830f7a04ac03082eb05760af46ae929d0d3a13cc276813904e20ebc17891cb002207742d5962f107a04446c18fbd1e7509c620183a10a6104467c48f7109523baa030c331004e0a0c3de81010cda553c031828b03a2028c1e2842708065724170827106ae0aac0308a710eda0d82030c95b075e0bc408880611262158c31c82df0c9a1cc41b0411180e207748e5855d0f5a0442178c10507090b7e1798fa31dee0dc471d4283aa9e0a2c19881d105050406aa7828b066207440808283941e348c17582ad06ad0406336954f066207441e2828b004e028c0318101085e109c16590fd0f7a066c8e581390aba0fdc3d682e102233e8c4e78f5c8203040c082865f0ac5018eaa781d106620a2c01380a30cda018c0828a1880c7009c25d81d12a9e0cc414582f30722018c08082b705560bac94e869f02220b7c7498f2b1e7e4d5435790c305050b7e25d871b1d1a3d347838f2482233cb47c78e951e0e3dd2080c06307c60a2caa7833103a20f1421382cb21fa19b41fb82710296100c381836123960bc4538807103ba265491c82de814709bc05183f680c70a2c0e8954f0662018c507835680c70a2c198954f057609c41ab402786620744aa7853303a2553c19883c50202009c33692cf085e109c16590fd0516018c1708d5d057a0aec1f180ad0206589c1ac82bb07c61e543cc87ad14e21d7c45f85a90a69018e0e8954f06620a2c17582710a320cc40e882eb22f6553c0808027059619b4031814b2a9e0cc40e882eb04e21472031c44700c601b40564063a59e2634088812715bd009e080866d2a9e074419883c5080609bc175800105164a7434a82bd013e04ac01f809b0d3e1a1434e86df13de009c96782f30722133c1e083a10f2a015c2a4851f0ba60e0c7df91b91012204c7ea82811afa018c78e43839b06123c42c88130ab60e0c7dc455b8ab63edc91d8f168ab73be483784a91f81147e28f85e523722024407881310be156c25e84d309221444753455b8ab640fc78e923b1f9d156e26392651fa5152679591b91012204c2a4856b24ca156c7e8456b9e42417c91d8fd68ab749942608fd88a9315242e98d828a933c7c7e887ef2079133e15e803f244e004429a8549099e3cac50b8f948a931524a738f588a931c6c7c18e951eea514c79645359dda3bbc38d8ee482030744198954f0cda0a2c2b08139020209bc1fbc3f705d50406336954f0ac227dc09c81010206157c0e88331078a10bc21382cb21fa0a2c4988535057a0b04138917b0a9229c445f815f0ab64b643ac455b926a553a2a4d599244a15240cf815b2bf1152697883608a6b0cc4aa785338d76)) (q (ReplayFast.packedGroup 6 0x1ad489d86cf0a6e130409d80a9057a0b64743802f1fc900e69699283253a110c4c385a925aa037c00b824700720f042478613064e12a201cc4230426190c22192d3084e0874941929d048e16e492e94bb228a15bc6ee8707248e005c96a895b149e277c314857f082a0b14307918d025611bc3ca898726ca1d5c37c83430b52037c2ec88c7119a233c89d883510e222c430086f50b463e9c09d80a9057a02ec16b803881771bd421185af0eee02ec77e816d050502ee05d940f0c66360c29a94490ee1180633e93af0aed1766b1691270aed16be2d794d08b730cfc88645a9a5a6110c4c3847f03324b4c221833d084e11a41e186af002e0d5c1a3951102da54ec3a1459b814e15740a5457997021d445ea421988564de4878873d043115b658c882516b9149e29384df09ba1314735452794ca138c266905e8a133e7471a92ff1f0d0fe61fc8c1e89df38d40f88f0e896f17ec30044a5894a3ccc3478f28894b1a4c3488f7a88fb409c81585111d4911d637b87530d3e1692224c437081d07b653381f703da388221cc6f50b3658b2207c41d1c150fe6632882519e90ef6209840e876b336c2e88cdc871b17f491e4385923a48da060c2cd01a20304284899686cb18ec20582cb059e25649b6410785fa531404f810686b715c42bc81a086831eac8d0430f8e8e00f620e8087108e00f44264173885a4e240b992d50a52497213ac63508f900160258004848f4b5407d84510b121284123405d80ba49740dd92d501f60ed430192d3264a4adc19f8275041e012c15c427587d623fa0fad5f709b213347f74099aaee1334271900080bb0264293925d0376096c96a80fb275601748c2863d137607d4326832283eb49740dd92d508a208740fa8a8b1bf107d610e909b28aa4e7a04cc63d0ebe149c9e893ab25aa497495b89c301f6017409c813504ea026209dc341049204ec0fa8cd925aa03ec06f863d08a252ec92e93ab19ae150428293f106b6231c89d95330c663374a4781cf0b124adc187825b06450c3e1378451138604d418780ca82770d049f8813b070a0d945e4438582760d941a081f508ea2f1a09dc34125aa0e149f8813b175d0e1620e834103ea0e349f88384871b04ec96a4385818e0dd642690b3250e2f1a09dc13b067e0d040fa83291ea210d41948621144a43c442687150e1636647a991b11ead04ee1a081f5086a0ca431e813b026a11443109379061e0e321b4c6332bbd0d961a0863d0892465c45b80fb070a4f440fa812b0c4210d41948857144a43c49bc884d0dea1cf43fa852b02ca326c1a7842b12050d061a092d301450d061b283410b1e09c423a812486cb523c99285b70a310d0692e81a7002e133c221867b0872109c1a0846907860d944c3810086cb18841a391272a22505c463816d0cbe20dc28c87f107461d9c30a435b99ae58b45dd424986ca1b541ad8443130e005c9d587ab08e609249d689bb0eba067c9b193d70b523bfa1b2c443130e35d407d80172c0a4eac3e28d690916026c3d58473280238149d6875d0d8612e4333819f26c6126436d898d0b524f5c77d435b86860f7c45943278c66291a123c341115107d60fa824708dd0926239928b2801091e3d581f5848e07d40954247848e4eac12482f90bda176c635430fa48e1b6c19f8a0e85f318f4b2142498492091c9d585db18f9091e12481f52756523c09592d524ba0be41238c5318e24a1c46987c905ee235c5cb4247a756523c91c82470aba0f5c2f68c6521ae04845c842f9a75607d4124812b18be48e42ae85ed18b109260fa85e7025507d629393ab0c7a461496a925d01f606ec02e83b503ea26ec3d582490aba1d7c4c7948d18be18940268a45009d09269d5824903ea26ec3d5925d03764b5407d83b500ba461431e8c6918b21d7c122804f138604d413a41f58ba2092492e81bb25aa03ec1da91850a4e4eac31e8c7918d615743af920b291a31cc63e8c61090e15040fa4249849246149d585d718e509262f1854f24ba06ec96a80fb076a4eac02e91850d1211449e8863d0dea26ec3d582f904920c3c3af8245138604d41ad84a5064e31721adcc61064f09d4027430f98fa129463b42f988a227bc9358df92136453437b4249a0c239b427184d920d615b482041f58dea185c94388cf10e2503c2e88c78826310dc6f740eb82620dd206dd513057e11fa067c0cf01ab051c1b840cf8eaa15ac1e380170b8e06a4210834708761d1c067816506da501c88b8830819f15ac34391ff0c8900f62f793f2802f00f42148443002e19048cb88ed04561764a478d69067a16e412489f10e761bf486c82bc807b10a422180170c82465c476822b039e52ec6b4803d29b218aa01fc6af0d0e11fa01ec03f007a584a00bc443019e015c01080d5002e497468a94da802f035422184291e7a0b2c00b80db05f223a413d830f01d5074e2e8862c802f08c400b85f92975035692e92d503a612dc0678057004204ac2778a4c819f110c2778429139604cc47380cf01aa08ac11885f9219a4da48cb80fb027607d40e68393009612142af86fd11d503562218429019e08ac11885f9219a4da48cb81f5007e1782067c0d5019e286200bc22b0462463400b42f9888610a410d8659088610a42fc881125110a6633993a12a85090e1a3816d06d103d614185df01ea11fa0e3c1c704ad) (q (ReplayFast.packedGroup 6 0x2a0c2b28ab6852f1d6427a417f82921bac1b541678a4e13fc8c2863f02ce48dc91c84b70c4a24fc2e2876102fe32e466d8bbb03d6323a0bfc41d086e1164423884b0c6e20dc1d28cc482f318fc13c9161227e082c1f583e92a0a149c25b81678b1e04044e2867a81c3450415182a109fe038403b83ab231a069c0b3863b02f2077c53583eb07d21d7c3288759093618941da962f009e09320bcc29d052e09e41e192b702764b1402b920b02f232e45d78ac7065a55ac22e892f190905e61e18767074a20e485981791776108c310878f220e1e4439e8c8f0dda4f1a0bcc83b109e24220b3c3ab04f2069c1e186150cf61d9c1d2883f100a059c95b8615075619ec0d383c304f21d9c1d2883f100a059c09d81111bfe190c41d884f089e05e4895858e82f3087403b83eb08ca4da42b7916a82cf374c2fb40ef889e5102070c2a30542149a06dc35d007e036c070879f0672265407740e181c203be01f82e107a60d7407740e1a91e036c3a185db0671036e01f82e107a61d1c1ae80db01c252bc46987c902ce05e48c282450672174430c417981b60d7401f82e107a61d1c07094af11a61f240b388c7106e02943a581790672434c35783e302fe1eb418341798e96036c1ae803f05c20f4c3a380e1295e234c3e48167118e44ec052833f085e0364178822b0282052c1ac863702ca037c29e8505280e14e44bc86ae82cf0b841ab804f295646143a540db807e11dc3a6403f82ce0d7406d85a90d5e1d1c0f3803f2a260d5c313928906b205940bc40db81b6059e8a3874281b710143a691470e86036c3ef835681c7111418140e18c3a0d6201bc1a9068e10ec1ea88c7119a42b441b8835046e26ac1cf955106da038c0708765050a00dc0b383a6880b1beca8983568687177c1a185f0819f033c1b543f7888a16e21b5c36b240a0dac24485c707ee1cc40c5840501e6106c7b792730b6a0dc41f18754880b0dac8d0875507ee1cc420d84890b8e10dc0c5951d2b760e0c31b88e50aa10dae3d684890b8e0fdc1b58755080a1d3419e85a30ad617642c645a3867a0dac98f87548b1b171ca89910706e2231c1f0858c880b12242e383f7080a15ac8838617118d10161b58755069e0f6421284890b8e0fdc6aa87ff0b450dae1fb836b0426108c202856b0e8e441c46388cd11a24ebc41a87f9058a51244d882610186109c49944058912171c1b5862907ee26c406183e5067a10121b5c3f70e9a0dac1fb83710f3a19ca1b5c4230e9a109c32c856b068e0f243a39107119a234441a87f906d626c413080c31215196649c874c89131964244818b25d9122632c87310d1e1d541fb84890316169c42687f50866223c88189b1118a14aa244c6590d1e0fdc1f691850e621d542b585a7109620dc24480f28d1f0fdc1f183db06e219cea89856a8cb319641f28659084a110c8a1465987ee08e41b8856b02da0f543108747280e49743aa81d70c57176c07946298fe6185e85685a2814f157405340c188560cfc374844f05964d7c498831901820a3400744398c3a26d49d092868057188421c400f801e00aa300c42312c6115a2ecc637070516be92e807125a9107e20f85330836123a20fc419083e13b2155c2930e9603a415545a98d5e0f2423f45a3a33a0e0a2a4c0bf082913862ef8017091d05ae0f3822302da05aa245c44f06c2279a238c33f04b61012081c10308e2523c9928057003a37fc2ed837088e311dc081948f264a14c41b8418987ba06221b3c367096911be3d58e0e81d70b0c94882b8814f166c05380eb02910cee1ef833b2a8a512c23843a1a0321c2c80d4369aa262fe21a1d5130ed90c9e22393f485b31acc95542d7aaa62eea126cae31796554c67b424386560cb462f41cf8eb2067c27041cd83ae26f20c1c747020100fe3a1803f0c3103ee0b78548818b0014097403988560bac12682e6800b0cfc017821d08a2073401c925d146210bc06c8005039e060c4ed89611a8500e6017803911fe04aa01ccd61018a4b4c0e6878d00721bb4878832901f60d5a01cd2d3018a00e40f38d61039a1e3401793a5018608141218329270a0d5a121cd61083a115c40e884d0dea1fd4aee84a8839b031422892d3005e0874992812b0486073401c842b069e289a0e6c8e7067e497447c842f01b207344b240399ac20b5c07d87d90dea0ca401c4005800a23e216bc41d1ac20d5c254848f065210d437a83d1103903160628243805e350c4f792d324d5031601780c501b213b4061859d0c3a00bc21c8142818b4e9401792d305c2090c2d680c50e02050a121c17d230a05a2062c02f0a66108419f82eb04c2167430e86f505ae19841e380c50e9e186cad784ed048620d4466962c85af00bc2ce9543118e44ec01792d5291e050c06f83690c1503ee310841d0f2228fc07d88d302ca1f2451282f70d5e091e1ed942e81f7188420e8791147e234c0b687c9144a11fa05dc16d147d00e6a4e8576805f4b4c0178199256d00be1a18443130e16a496a80fb01be005c01783c1091e12a46b08701224e291c37a8541119e18cc45886130e3a122c367826f019500be10e844325aa49742d480391bf2261cac5842304260d0c06f8427149e105416280bb2c5a231c01783a1275e0a0a017c701005d02ee31084230426180446385d8805f084c08a86f52c5a150428288c70b5e) (ReplayFast.packedGroup 6 0x2c64196824d1a8102560078031012a554c60f40958386003c08a8031012a015c97c884b215a374c07e4095838602540aa884d11c603b20aac437083652a422d85a707860552076c84b109a42b485992eb136633f204ad2f9109a42cc11f92f90386238c426400f8062070c007809527e22a6204ac1c3001e114c21b93f1012a29bc20e80ed295219e422d94bd07862ae40aac325044205e2076c1c327e22134859928715bd003e07f841b006203b44268621001e2a64165843708b60c948758ab921fa09b40618155214d003e07f841b038600c410580c102fe24fca8b817901fa003c4fe8b18841703fc20d94a902ff030486f80c108a6013ca3a83f31ba903b607f803101da084c1058225086e05fa112d0b301824a1c64d417faa4603c2076d0b3219e1cf4a6886ed083623ec54c843715c202cc856884b010e0b6c22d83c307122ae2059c637086e03b46ef403185e6070c10e93ab02fe246407f841d0426089455c90ef14a605e41a284330b4e212c42688430fea42cc4d8852b250e534401880b30dde548406642258386443c42683fb02f24f44a898a6e82ff087411280ff0f8205fc8779553193505fe07f87c1038611349d5863d02f210cc1e685a729c2212c41b817f290e465c02b81a70ece0e8c1a28a53193508fe9eb90ce82ff03fc3e0817908660cb42d3884d109620dc0e193ab047e015c0958179086603fc0e188e302fd08fe11f8a53068a2704095423f8bb62cea112c919038507b61ed83868387114c0f682250386028c50d87e50bee03fc21b951d012604020e1c22504e20cfc20e8435047e351421581c301fe05e431083cd270a56eca6591030186197c2fb86ed0c860bb49048a590fed08fe21a8453044a107408082592a3a56eca6580ff0cbe09142fb41c3844a09c41ee8d450856070c1a780ff1aaa17dc3ff919c844b146420e813b0bee089411f89a7234108fe28c8179083a04ec2fb88e5047718dc13842259be218520f6c477022107060e090890efa423a0e0c7830ef2422a0bac1ed025503ee07d851d0ab605d431640fb8f7e03ec24741b58dce26ba0d8c869183d05fe07f817907960c844348cf681ff03fc5dd84cf0f5606c45bf817f179a15ec2e88bca836305fc5e680ff1776133c0d881791ba61ffc85981b528be2e84aa18bc6836b03fc5dd84cf046a05fc5e681b102f21eac0a641b181fe2eec26787ab03622e843a388892ae906c607f8bbb099e1eac236417f899e03fc5dd93cf02fe03fc5dd84cf08e61be45e386f5150a155430e87ab16fe08545e485610c6e039c4fc8349047e16045e5417f899e03fc5dd920b0ac2092426740ff836203fc219843702f2523c5bf40ff81fe05fc54241b1979a03fc542832d03622c1c1eb837508b906c626780ff150a08945bf93d102f210cc0bfc86b178d03fe0bf8179099e06c49e880fd02fe05e407f81b1899e05fc0bc863b160e0f5c0d88773141a523c5bf84370baa499c4d292b283632c1c5e6939d02762dfa0bfcbc708664a1c43488d306521f245c883fb01822e8207ec17902fe03f422980950362013c19f83dd060a06d45c88825179106d61c381788363114c0bc80fd012a05fc02b8225000e009c89440078c4218d421b8215083a04c4434845b081e43c49bc884b109a1bbc85682550fea08ec4d881b5036202c4018800708f21eec3db81c101ce0b2428383ff0fa61cb41af87b8844b18d420e8a852162039c5e44095a7e251ac04a417f81fa30940bf93f1004105fe07e845316fe05fc5fc804f0f822a620bfc3dd070d03f60bf8b19049a003c54c832d144a11745f483c307a20cc41108bf8801f4fc45bf833f044a21345128be9088e0b2c336832701fa003c1b44225a7e22dfc310841d0fea244c1128bf902ca091a126c84d041742cc9438c1e82ff05fc105824d0a42212c42690ad21661d449438cf8849b4fc4583420b883a015c31a820b086e10743a892730cd642b41e1884b08b60c94196912904422ae20bfc43702fe015c31a824d274e1d440d587ff215a47443fa90b3109605944d890cf29a24be4061873d0dda44c455c424d883a082e53790b101ce2d720bfc12b086e4e9c0bf87ff109a1d440438ca107860e1a0bfc437274e10743fa89b101860f5c9398ca1067e57248778c6b104a33fa0bcc20b197205fc6038179168e4704043884d21664a1c661417f827605fa105c17f279e19ea0bfc17f197219ec1059463175d082e2118ac72a2a330a0bfcac7198619ec4359553086e435c5d78919180d05e666181790cf651ac1db8c8482f310dc5d7841b02fe05e4563417f822a2ebc21b8215198a075462680c1190a51d40784179a85233120b3cbbb2682336a070c49d2c2e126a067c0e10756059c0bc82a1019d05e631f8077256e082c0af81da82a3124c1a940cf819e0eac03b844f02ce05449af81da82a3033c1d580e10c7e059c151893b25aa4bd46fc85c30a4e13fc0a882bf0221054631f893b24724b1409585e70499033e0b380e10c7e0eac0bc844521b20a749058151043a24ec96a80cf25ea0c4c6ff8df908ca564a0a8c3ab088a436403b915f03b6087c0bf92f5062605443d3417f82921bac067417982ce0eac1f6416781c218fc15183ab00ee09e40d383c3040205e414e83eb07d2059c2e18f0125ea05240a3817f24720a5a178cac515b2))))) (q (q (q (ReplayFast.packedGroup 6 0x3a19cc4d5001d0cde269800e864f137c00743238bae003a190c4cd001d0c4e265800e861f13240074309898e003a183c4c5001d0c16261800e8607130400742f5897e003a16dc4bd001d0b66271800e85af1374007414da2e20532164c3d3061d041e1f48106853b005c23b425787d2095a030c42f00c109d630e89b4809f114c027427181ae0c8a02fc05f05b1096608a8334828b00540a24255867e0e6a0c3c5bf030d023e06b808e849b3eecae9817e83eb12049144099801e07d43bf80988493134400742458a7617cc29b423faac601ca11dc5df0eda4e9c2f842258a66198430d856509d9036e06d847e833b297c00d819c8443179400742159bfe01ca105c2cb084e110420a41eb92461832040c081001d070e38d89ed03860e820e8d207246d070e4f6870f0e2a407208fd50b023e3874745415f841e078c095415b82b6057c0d8c20702e9062e927850b017a05020c4c6d5001d060e0f88a031e3d006e00d8015022505fe26d8501001d05e62a7800e82cf144c8f44155801e266c7bf414da2824a8418c4147857e554c2bb411f823e046c70b413b92da25ba092c4ff0a4e003a080c47d1d42143c75140ff931a003a06ac2bf00e7035403980ff00e604041ed80d482030dac039842d01aa50ac1b8836b00e6065c2f3864481ff06241b540d580e60dac19b80d50e621d54219818b2b75035603983e5088a0c0c1b540738ad601cc1b58731028e0dc406a86a70c89035606a887306d5035603987310ad6171c875861d0dfd028e05e85f480e70dac03986450bce0352039c6ff06d60e0c2b586270852550c30e88cf10e237344da40378bda003e039800f0146337408085710b1e188c31d803701fe1d7c66c853d19ae141437a86b5277628fa080c073001e336c01b80ff024a05e40f58c8f0202059c5a8410180e6003c0808ad3006e03fc66b86f527ba1ce485a412580e6003c66d80a319ba00dc07f81672a362d444428c8e820301cc007803705ae335a051c00f00e6336431980a30a0a163c01b80ff0c42108c10986f52c5a150435a8727147e231c2438cdb02ca207c3119156814701cc0078cd680e701cc08080ed014600dc07f891302760494039814d157211bc61f8c9d03aa326a0a6c13b006e03fc051871f193504ee09d93cf00e504ee09d8125006e03fc051852b02ca1094039814d02f20d3c1ec931b2801053601b80ff228e05345af8a6f16ba53cca3687fe829b10ec01b80ff014614ac0b2842500e6354c0d483cf28021d840a6919f100220ec1d1834507ca4c6a0a6c63719f904ee09d846d0f5601ca09dc07302761eac0bc8125228e4eb40a6805682771eac70793b8824b01cc8a38b19014600dc07f891317f204463d5944e814701cc3d58073024a4eb4088813b01462fe42128073280211cc361844506ca36cc482413b80e618ec09286230caa04ec0aa817f1c1e15820bfc0ed0fe642b431b919f02f24674051846d187d055605187f3215a327467f8dd308da05e209dc073275a04960518125289e327a092c03726ba03fa088c07302031eac32b813b0ac103b68a3812a81471fec4698037220e03fa041c0c90e9101ce8a3851900e6044409d85f7010605e405187ff0476467a051d1470a3201cc088803701fe544c08087f5216626c4a6880c32225020e039803701fe044409d85f70676028c8a385192a26040421283d9069e35543ff919d04e101ce8a38519006e03fc08a95130cb500de0398125001e163c00b85f7010601cc007858f0f3a00da041c0a303aa09c201bc0730202003c2c781250dea511c46388cd106a060c210803702220cfc041833b0806098449e4083801e163c21480a3088a11a41e1800f0b1e005c2fb86fb122a05e428c834703520bfa01bc073024a003c2c781150aaa159c01b80a3065621e201bc073024a1bd4a23800f0b1e005c2fb842108520744179802702f200dc892851880e701cc3d5808280e7003c66b807318b203b44938cd881db003c0764073801e01cc076d3f115a501ce0078cd71232304c10a82f30c3a03b4312821b022a0cd42aa856119b2039c31b85050c763ae403991350c1a15a4798881f100e231c2a986f280e710bc3128015001201cc03a90a308be3e4479f8f8125620b8c6be8f7311263caa07ec571253d03b604187ab001e1bd466b4083a7e2020a059c53f1eb9020e312863b0ac21952007c0830276003c05980ff01da4a1c37a88d3216a28fc3e4833f018605945128be9010e25c41e18a0b187d03b6041813b001e0fe2059c08327e2070a04ac84b109a42b40594083812a10d400791290106107422d884d216603fca6886ed219e1cf43fa852b02ca26c4061910710d244c464d40838386020c2b092c48107070c19a8095086a003c89480ed0362003c89483d708ba212c8568095233a1d4402b8ae107ae117442690b310962084856821b086a070c17a80e50bde020c11b8179034e10bc3b98a0d11c21be418482c525c64f5ca5740ed8ada02560078aa903860254595833501fe03b45f492f9109642b49758c6681db003c55481c3012a2cac19a80ff22524f4486b945918c9025600791291a822134859928718c900c622d884b04260954310956b109a1fd4856939d04ea04c2007c00f0062025407f80ed065a10dc20e886b08b6212c85692eb19e903b60e18115066a) (ReplayFast.packedGroup 6 0x6d421f8feb091d12f6017821489770dac17a906a895701cc15f8342894f030c0b2826d0071129606c86fc893f1a840d485f08913051c24742df85be0f04a898282890b19dc9b98ddc81f71d6407d819f0f7a3bca23fc6890b16121223ccf811ee60c0c7c7446f9cfe0c14834446d800a01ca19dc33b00e611a600e8dfe88b70ccc22082cb084e287ca838d8e889b0c8417a8e4486e30dac1b8444788024a0221ac5b11e9d10963de8942810b3584042415382a6167220ad4df02d5103e3c28eb288173a141b58e66880b0dac71543fb9c5a0bd471543bb8ef21e047b542fd80221e047b242c1a17215d42c142a1a28e11da139c5df1ba61a72010c02100ad092e8289067060a39f2091c2a3055a4aea062ce7105b639ea051c7bd07f5016e06293d10c7a096402d821d022a0c94051845125aa497495b81bb29be4cd451d8e0d21fa02f409181ff034607f431182c10c1a491c2b987750c8e092a091c11500b6031419282590146114496a863d043a4cd451d8e0d21fa02f415086230c1a15cc17e959704e60ab4ad483a102463a643c18e948743539471842fd80b6045419280c50542087496a863d08a2383405e86230c1a15cc51d933521fa4f4495b820f212a0e8415795a911290a8602d80c50c7a04541928451266a4f4495b82a1212a0bf41d0c2bb0da60baa17ec05b018a0c9408a825901460a8484a820f24ba1a24157849f074d0a8631e8451022a0964051925d0d124cd4acb812704e60ab49a984fd0ac109ce228863d2b2e4f4495b82bd05d61a549728df92a061bda051c63d043a521c0e2948929be557c200840b04e60fa405181a3040e25348eb40a38c4615c49f480a30c1909cea43840b2912071431e9585294a0834012836f015602f487e83a11196166211cc32d06560b8201fc03f08fd016e02d80c5865a451c062405b864a1134a4382cb029a0bf41378239013e5314082863d232e4f949e8821d04e6125c083828f0542048c12f8759076e3e2474c805b0a52012477984a50e823dea12fc62304be12542d089e50b490a8608a80571c5a16c40089503244a142c71b83950c460eda139c325089a521c165814d05fa09bc04f93d1022a09cc8a6911d01d60af42b082a084e7113419294870596053417e826f0472027c31e9197298a4f4408a8df925ea571c13982bd03fe446492f85a50ac20e1c1dbc32d12410c7618e83270492391218ece49001e3fc2128cf2504a20c7415b82a3077610142078321001e40241db8fc51fde1a5c35b934329723a7480290c90cde1bdc801868d25861b749b088090ec6228a207c3bb06be38fc7238e530cea1de47228e510d324d0ca5c90c91c2a393c337840f0dee3932207c6b900ce094434692c30dba20244098d1f0ec60a1a202c3bb0d7a101472382f524623912202c6bd0642003c9188fee87770eec72483211ffd0eee18383271c8d0ede803877920110c7635f8f25056e0a8c18e8e3f24de3914124803b0d2639249938e1b0db61a5434b8e4d1ca21de47298e55076e1e5472743b784a21acc02f86dd102a206c3319300863b0a8c007831d24de3f0a18ec3b7001e0c9c792825124de3fc435f90c91ff21de47fd86db0d2a3fd499382a306be00dc1dd812b1d8e0fa43ca8ff7063a1acc02f83010dba206c3318c4487771afc36d8669219204ac1f583e30eea18143d643b7801e49bc7fe436f816e47d43f3810c8087010c24e83598cca12d2119c43704662feca898b808467030428d417d876e3dd20a9c17d02a508be23b807282a719f411783cd0866107422c80d52b76213419f863102a620bc254422f879a10cc20e85770e8e1164a8e894f109a12a43078833085e4f8c4c1417d880a01cc1ac817d095208bca8e8576845f05f40f684a884570304039417d880a01cc500840500e605f42f58359085e03642bb83d30e8e08cc0958d79045e08ac307863102ca17449f783bb0c2108ce3a383d301b20cfc20e867921d621343078833216608cca23816506dd05f60be95af291e04ac31885d30c210d6621b84350bd64b4c1ac436faab20dba202c45308ed100e71481f11e090a8615082a302490ffe0a384e087f71d6471b4227844e30649e1862e87e70d240c48a34844f0fcc54e832d044e2c7c1eb845d109a42cc9438c2a844f0ffc5f7843507e62a743178259170a0fec20d8edd07fe2fbc21a83f3153a18bc12c8b850c420fec20d852b044e0594061951d17fe09b410c43ff87e62a743178259170a0fec310841b06620b2c1ff8227018643f4ab58bfe87ff0fec198862108361fd43fd884d11a611743c894af07861bb439e8d89094d0fee1f9832d15390fce31793cf18324fc45c283f317fe441ca8988d3163e1f24052804f0c920fec60643f387e628bc60c43f398564a1c46987c9119e22c437a841d0c5e0cfc0608bef065246fc1f983c307ae029c58f43f98f9e173a1f9c17903121c921eec5b70646147a0f0d2d90b061b0c0f043d9952e2df460a830b182d0e9e1d38f8305ea3dd21e8c36b05ae3dca1dbc2491f1d0ed67bf836b1f450e9e189836b1ee10e862fd891d274614b21cdc86b17a10e2651b86f2870f0e1c18382f5209d0e1e822824920c90e0e31193fe86eb18e425b891b07090dc61898fee86db12ec255400f89b2003a1b5c4d7001d0da62a3800e86bf178c00743498ab2)) (q (ReplayFast.packedGroup 6 0x409208ec69b01a2085c79580330d321a5436c8665023a0cfc1b482b9096a41fc8298fe3202e41a407c88090e1a204c12b908086f70bcc941907a86d3034410b86990db20da208ec0d1042e1a6436c8215023a0da6152924d06d105e60bc8ff086d311bc829411d842e00cc06886d9023909fe7e3827f056a390a19ccf2b02ce03149998305a04a40a411dc3051cad047634d8f2b0d321a5c332868520a63f8c818803b04d22024409811d25060bcc6be9069096a08ea08ec11d23464204087805f1dad0946386907505ea4172127cffd05ea402a10bc2170db21582119c4012789085e10b82b5027a283a10bc6d9042e493434c8182842f199401986d90bba0cfc2b0418387f6003c1908f7081af035c190800f208d035e73982f51ccd00ce01986d9001e00cc15b869b0d2e1a1471280d71c6d00ce0198183264e1a6475a833904660944151869b0d321a547bb8f291e7600b4b14870d10123de44098795049e085a19cc2b70d3238aa119c6991efd060e119869903063dc2119c2510d2a1a6415b81830672397c34b8e6304661c3473087950ef2399219cc6d9064108ce0c182b70d32399c82386950d32060c82d81830d361a647df86d90d3209440c18233005a58a440488131afa27cc179928320b908ce1518fcf056e0c8472041838db2003c15b869b0d2e1a140c18e3d1ce2035e01d80f9101e217c2c380d70921060e36c82f481af1b6401980d70ac100ce34d80d1056e1a640b38f2b04a20a8c15986950d2e1b64342831d030608cc19c8e772c52161c407885f0922035c01980730e1a39e496786ea8673003c0c1c31d2096396c7e896291012203c40983bf13e641349678ed1042e4dfc35b822120a24a640c1431d863a396c190903c863b003c17a8e6882a7054c825427f9fa20c147eb426b8672413212bcd7d05e64a0a128c69b0db20acc1284233801e39ea019c0d705460acc15b80d10d361a5436c85611e56283c07c88091026095c135827f04664a0c019842f088e53dc8fe91f484ff48dcae9426b8d320c7212bc6d901a20adc15980d7141e158433286250c4653dc8b981790db2035c2b086970d320adc33282b3141e53dc8b980c50d36034479580f91012204c151869504664a0c019842b088e475402383b6846708cc7348e43261e39e2119c305067227cc7eb41799c920c147ff40d782f21a5436c80d10cca1bd406b41798dea1b6434a82b706f5035e15b80d702a741841828e768217042c13f928281af0acc1f340d18db205e41e0815301a21b640bc869b0d321a5434b8f2f1f4a09ac7bb40d187820ed419f86d906d205e429e869b0d321a5434b87190e1634f450780d701a2095c67083f7046604aa12bc33f0cce199431e8589297657f4259825684670f5c20e93f1067e08cc1e884570c02181442590ad0af10fde19f80a506390f4619f83d7046618044118bd287831b641b481790e064f3c1dac6d905b70da40bc834915d1095e7fb82db2009004e3328257002645ca1bdce3305b2003c1908f9b1eee28e47c24339860a0ce483143578a821a044248724866f03fc461830e847336740078238818b03148328e7b060a413a18ad04306423982187c1891d020c8483543098612397c1b58e808613003c16c905485ff152430642d385a639b417a8e5e85a7003c1909040852312ec82a41679e56540401d8e5a818b0314822830f1cc5031619c80c480ab0154426410188fa059c08042578cce142a11dc23b20a60c9c733423b8492003c73f4239880a38c2117d35712a6052a0bec3b50c9a0f440be414588f205147ba82db1f05051619b83091ee104be002847700e602141f1812f05a605141488470825f001423b8073132a27dc0b44007ac5a231c89d8967028500161178205000e0014042811525a60d0c3d682df05163d24129812f0b5a544c299412f812a52aa003c2050f5a0f6c7b74005840a02140038005025e0014039823908ba21343fa852b0256024e0b68146800f024c0428995000e173c000823a800f18841c8825701b60ca400384490a3e05b429a42578b5a0b8429989450c15024e0f68085833213b418a841d07820dec2f8809301820d5c042919d215a212c10294a8810b02140498315067e0fdc12b409383320c54042837b0be2123c4ca82fe810b06643d6819909da0c5420e86a107820dec2f8863711ca14741e68437067e024c7f683e9010a123a049c19909da024c1948356812706642768315083a1a841e0837b0be218dc472851d0126123c6b090ea87ef0f040cc84ed018610e4254437b800a0c560cc822e85ff0d740cc84ed0c26013c335851c83330c54039800503321a848a3851d079e0c54039833f0be2111417f83570596030424783470e8e0deca97894085ff06648a3851d093e17c435083cf07ee123c1a3842105fe10fa1fbc3e5062a0cee1fb8072862b0afc24783150676451c19e81990d420d1c28e83c7059617c4220952f087f231c6b091268677087418a8441057e123c08a81990e8e109c04583c10a9a190c8cb815d0e66273218ac3570782249c254419983320cec1ab4199867a066408a831501aa123c1ea832b223506660cc807286f71bd42544315a28e14720dad3250a3a0cf40da83d5263e123a0dac4bd005e01cc32183df043a06d40818314836b0f041ab837b06561c047f487952506) (q (ReplayFast.packedGroup 6 0x10a452685b7241a57d404b827a808f045406a80a3008e11dc0f38199028e17a20ccc0470146079c08a84770956086c1ff8687044e189c13b85032bea030c14c85ea828f04543ef84aa808f00bc23b80170332051c1ae81090126190408a8047007e0cac0cd828504d5066e0f3801708864b548cb8ee529be48a2023c477022a085400b8199028e0d743208443043a109c04592d5232e3cf402381cd2b164bdc334929c814711dc19e82bf046a0454051810f0526215401f40a388d204540f38235057e028c04982df01ce15342b1823f1dda56548e5819a8147045415f80a30c4e48442b187bd0eb23e52051c1e7057e08d423b8445067a04b404084290436045410a863f0462117c022835b0c1a02e492781e303de1ef43ac80a31f4a0adc38b8f9e83df0afc08a821503ce08d423b833d08520204222812d08be08c4022835b0c7e086c30680b9249e078c195803f04ba0a348b28a1e83c71094713920d04ba0adc75d806f0b9a3d52094ce2103e6100a071c1090d050206a3181150102008400b80e307be06b40ef8563067a3c0c0948f0882130f541e7869c8103518c03f81150852005c04082910502079ca5683df0212078c0fd81d903de0afc153956e8503020403f8115050204aa148d463002e0a42040d463002e451c03f8115025602042b182912396043ca1e93b306663cf422d812723ea12bc5024291822a158c03f86eb022a158c199921105563ae2142c467042907ee03f81fb08050a0601083e124e909fe39d828d004909ae7b1807284d33a647ca85111ef5099634f846084af4d4c175869f2539075e30d8ce303ae2b6412c8bc1061633a20ebcce90c360cfc02e855d0b36338c96280c300562f020b9c173015619220e9c2d9001e415a0dbc327060e092472c41738fa2072c9268773149104ee019911c8223044470082d91a51044619382d71a5500f609d8abb007a2b54039945f0256179c0b9403d822204ec55d803d03da2a1a088c03d150e044454d8ac9079a06dc079803d150e106c0888a9b2952213421b80732b76238c575403d82762aec039946b02560f5c21686250436044454d84370c7600f4564834f08964e74add80f315d615c40b3413b82762b540888a9b00e6074c54383350256075c575803d15924e74164891f01e5092e0e48a0c83af04ec56a83d302222a6c21b95ba83a7044454d813b03a62b5209dc073027605ce4448aea827701cc09d8ac90ba20d04079413b80e60d1c1e49463282e2a1a088c13b1592523c0798111157605cc095824b00e504ee0888abb02e604ac1e3834702762b5400b8a8702da5442088c0730276044456a41738276095c56a413b80e604ec56493d10256075c55d817304d22a1a0ebc07302762b249e8812b24ba075c02b824b88a2174ca898aeb0d622a1a09dc451086604ec310925d034e092c55d96010256521c02b910710825072125c45104d604aca4382650496015a135c073086604ec1e582f706f2213457588e30a6104ee0398a870276236c54d413b950e00f601e805700424e74095403d8866114c1c88073066a04ecadd812b15d606a401e82c90e7a1c8c55d4269aa2607b455d426580e635dc543862127a2095c0c88ac915aa10cc1e69103111e22e49c2425780e61144a4380570f5615ec125c5d115d508ee024814a842f563c01982ba83d700cc47841d3886e54720dac43b1bb1054e35292248267402c1818ffc824718dc2a841038662048a017c13307be00bc0818073002e06d4992812b028e190c9b4925d07aa01cc06a8415028d040e099864302064da2099c1d3025e04cc0a941d3a64a523c52681d308a905e63cc951c82cf0bfc0f54153853a01ca049c09301090476190831305ea389c7a98d6b1e9903461958d7c80cf019c27b80c58d76023601986da80cf278c054805f89760a44189904080773ddc17a8f848067034410b86990db200ec92682a50d2a054c14f8179023a00cc12587950e1a09ac73c403381a2085c34b86990db200ec92682a5018a00cc3bd83048077047434d80d1042e3cac01986990d2a1a5c36c866502ce40ac825907d1fb600ec99988091026019c25a838f1cee3b4c046805f0f2a3e9a033c03301a2085c34a816720561a5c83e869b1e561a64825803b266620244098fdb0db2054c83082b500ce35f41da888d06f5059e08e82170066034434d86990d2e1b64132825725061e541798167047609a413f423b9fce409481482b5047509a61348281056a0ce4125880907321adc94b42818ef64052134d013056a03120b3c25725060bcc08e87950d36034410b8f2b00661a6434b86d90cca1a1425a95d322e64cdc0b385ab00a60da41408815102e45e4422826906c640b478d902f0d6e1ca41ce876885030a0414286b7205e0e5c791425784ca1a6c06882171e5600cc34c86970db2199434283b7096a0e3c99b816704ae0f041e8805f1d9a3b543958eac87a3003c721405f80be003c73c43c19fa2413402f8ed084af20548bc826904ae20548bc826906c6003c72b436386c63e521dbc0d10d321b641da82b506390ed67f882f51ffd0da67e58fdf0ef63f82132c6850d2e1a640688033042e1a6c795832504ca202440986650db20ae425a811d06d2268438690631afa3f721b4d2830f2a0bcc79f8d7d20ce40a43bd906484cb03e41328257abfe) (ReplayFast.packedGroup 6 0x20c5d267000105ee302800082f34f540004173a17200020b6c57b000105ae6a6800082d348dc0004161a71200020aed3ad0001056690e800082af4fc40004147a47200020a1d1fd000104fe3af8000826b11cc000412f8c720002096c623000104a631e800082471eac00041098aba000207fc657000103ee329800081eb193c00040f18c9a0002077c64b000103b6312800081c70d7c67140db8492408a06cc0d91f020bd47b940d9860e09247b840d59f020b5c7c140bb860e0c4c7c740b385b20dac72240a38dc2062a021c33f13c6010c7fa87091fed02460d98148810b18ec000408181de0002039c0010c76113c0f5406184f6001a029c001085e189422f8001043610bc045844f0c76014c146833105160b2c408945104f60f14780405380024fc419a812b00024fc419a8027000a0fb433f8053085e246410d863b0116100c0b081df2b1653e48af40538662000421793f105962464312823129f64fea017c06f25b500ae000842f27f9007e27e80fe802f07ec0944007a1460002002d4630003001c00f81e700020014213801700e60cfcaa28000800f000400b80730df6000400f8995149a005cad78072800300ac00f81e7021200041f692ec80030004042802f0dea00ac003801e805f00ac00f81e7005e02141a194d1147e231c0b690ad0d3a467c31b82de805b1b14001c00322e50006015801f03ce1114016863f084e00bc00b807304360364b09913d00c256bc40c915d090a25a444e801f03ce000400b8073067e07242ab851513f602a44b5402d803e005c039802d2b5e2932016c02f003e079c0ef81ad00a600b400f802b01c500b6042871729a2231c46890ad0ff200ac00f802f122609cc29a402b8056051c00f81e702b100ae016802b0856000400b8073067e020406c826d07b64e9401c89db0dda064c1c9869f012227ec89f84fd00020cda040c1470f5a0214000801700e60cfc05990b5094e28fa001c33f00de000a029c0011e1500b6166801700e60cfca11402b802e08aa00fc12b005a007c015801700e63514ad78001002e01cc19f87ad0f7a1d6411690890e224232016c01f0002005c039833f0fca10bc06c95af12ee0204052855f04ae1b1427e402b802e007c03989810255007e0959147025e00ac00f802f0f320214016951d050500b6042802f0f320ee401681790bbd00b601787b1010a005c07895bb0245007e01583b9083e005c03987ad005e1ec4042833f0b9e19840a18533003e0894310843b0e8e441c1a3943b118e23344218165106e20d43e182c521a6512430582610c7e0bac17384010f4a1e9c3b0876f0ed649ac3c483610ffa1e4c0c4402b802e01cc0008a5c803f030c015400180020a8c14d802f003e028c07681df035a036c06a812b02123c541528e23005a005c039833f1e32111409680850d82023422980bb101a203c41583bf065e53a4179805322c102eeb1480bb04c503b600080d501b6007c15180a3005e005c039833f088a04b407d857113fe0a3407683b103b6087c10540ed80660354222801f0002028c06d82a3002e01cc19f812d01f615c44ff863f24964fa4912926f0b4a167ca2885ff0415036e0a380d580020a8c0518158803f000414d801f027e04ba051c00101460a2c8a38017014605cc000829b00e60cfc1518a51003e071c0b4409b813611347f740a3a28e000415180d50002028c1468033054a00bc0af87ad02ae036c0f2402b8056167206ac001054a0832051c001054a1b048b080770419007e00b8073067e10bc25240018066005c039800101521b6c35d866f027602941ee87a10aae1eb2003d5130aed000600b8073067e028c000800708520ab425240078002028c06a914707be0f941568085005e005c039833f01da0d0c6cc95130ffe1a7407a81b48003028c06a83c3005e001c376801f010a534446390ad07f200bc0009102803f1a54156816a800f005c039833f000e036400f40078f5a001c00b8073067e3ea47ae83290fb1001e042802f05c2173c003859c81ab028c00b8073067e035415682eb04660b2c75b8319084e04d40ae40db889e05ea06ac695002e036c03940a38146005c03980d50d2a036e94e85c08147028c00b8073067e0ae406a86ed01ee50943d680db1a46066410283b9041a1e8c22583b31b21066600b8073067e40dc7f682fb1f9905ae00b80730dee0b3c12a415d8f5a005c039833f1eba3ea438c8f9882b31eb41028f6e828f005c517807281ab028c00b80730f5a509406a83b91edd035600b8073067e04bc2258027085e03646bc82ed0bf248b416789588147005c19d409b889a003c7234093867e588415e4081867e03644ab4047801247ca01fc33f013608ea017c01708d9007616c9000802f0a840958477022a005c02382bf003a020419581e7095600fc10e802f04161fa4286815d24b9020600e801701260afc02381e7022a020477284ab005e295492e4081803a0afc00b8489010a011c0f38115050a12ac017925d02123abc0b5401d8102079c00b8115046a011c02b81ab057e024c00e833d1e0607d4772401d857e045410a832b003a00fa040c1e7002e045411a8215008e015c0d582bf0126077c6bf8edf021211143418f05064a0cac232803f0116116c441815912c2012c02289da802f011c04087df002e079c0d681df1c42)))) (q (q (ReplayFast.packedGroup 6 0x114ae980ef01ad011600a80ef0089005600a80f1019604f4084807901ba035a03cc0f1008b032c09e810903a6102a00ac045247e19bc09e80cb02120054046801e802b48fc337866722ca0cfc09e80a30172032c0848a61096201e4a41911d0612003c07b8015025503de09e815a808b011407b8109011a0cfc35d86bf019604f404d80eb85a61c340be82f5062901160ba812b01ee03ac065813d02120cfc184800f003e01149c392c702b71c3427740458212032c09e801f249a056c095833f0ae216f40d880450342005c0d8837f057905d607b8109002903de084806f01f503ae306840d019604f408481eb0471032e9a1810926ae0cfc075837d0cce48fc3328049027a032c19b8717027a04249a1833f01d603dc7184145810a164a07bc3211f0503ae1be8667247e4ac48bd935711b204bc0ae85710462101c20982e8819704b40758ddb1c960c84065900081d704b416c8d210626391c065d17311b201e409785bb249502ce37c82550e1240041908e4a813f0424011408f95222a9c55784370f6901be09193cb01d6032c04f80b301ee05fc037808e81ef027c2b040eb813e02cc2b081448197027c0598561028a006c126409f816627bc9e5809f067e0f9c0a240b38dda45ecae693931186264407581b1001a00240ba81a3067e4f2c4f780cb01ee45cc1d580b3004653c20d1c56102eb57340acc12d02b103ae9c9899102bd02ce07880ef253e573204fd3cb013e26444f784b5074d027e376833f01ee27bc9e580ef014608c40598023003e45ecae693930d3e4ac42c880eb057a06c41d5809e81670cfc1c7924d11160502007c0b31fe6003c72541119f3a0b6471a40ad949605d204fd0d507d9023e056809f008f00dc09540138026011c8ba4013831a23642b8812f025a04443068013093a298c004808e831b1dfc24c895309361994108812480d704bc096806a830306dc18e417d862a003c7374169823e02ac04f849d09360d6411d416386d61c4482c41539e863d043848f44823f047c05581532746058c05584b505fa13d41f4875a82c702ac0978571044a07f42a14153823e02ac1d3411f815600cc36d86bf02760adc00887811ec103f609785fd29061e5407a406580ca0db2070c0e701ca31ba06ec6bf0119036e34c81d0816b526c16a408f825a08ac088800b1169020e0cd884c80fb020c4378877215a1fec1c4407b80f600f42a68ce080f715542a08ad6807304bc01c405d88661b2a027c571044900e609680fc803703fc01c807b13de023402783e90035013e03d80b5028e00e402e89ef011a13ec32484111a4607bc0ef8163025e083425c807d1e02178427d820d097244b4257814703be043c504818d009e191c08f407d837e04bc16e8529011e011411482e301ba085caf482d1227d01ee0a3803900ba05fc10181fd040a4aa444a40398072051c2084039807201ec104814704ca02d403e84f901b61e141c340b593de02ac046407d8b860e0203dc169028e099405582b702f900e60a3820700f64d4c34f8039024a170c03e814708224a74ae594fc80fb051c14b403980f6051c8bf803f1c0e57349a9820f0786081c0e581c503de058c09786cf09ce17143b082b300720fac09386fd05e2475420b87891176230485987c92952245a03dc20f0786081c06781cb038a06fc0f7812f10c205a4307814702c605fc34a8d23082227bc37b86db2c6a0fac1f482ad056219dc2e1848b29fa100421889db0186096c08786eb021e0bc4b179385125a2e5a02ec04d22fd006e05581ff040a26a43ca8169028e1d640b18a0d24ba1dac3cb801b131209c402282b100b9006e3ac85ff034645fc0bf82b10d2a226c151848b090a006c172814900bb049c027d1d504d200f2025c1c9016e052200ac04b002a292a025c0a50046012c19f81ff009e07bc0bf803f045608ba027c0a50046012c0ff929900f20fa419f924d22e64e1c15e812f037e16f48bd82250eb60cfc241826f04b600940a080bd04620702025c33f0169005601180a5067e08341f483eb002a19c433286c90d9a298c15e83090096055c3ab805d02f6013c37a832319c9017611e81a3025e056c2e44015804645cc052820d07d2008c19f8015001201ec15e917b096201740ab81a280bb04bc0bd81532495008e052833f003e45ec16182bd07c6092402e918b14c607fc0c086690cca008c3ba82eb0466096c03e928300ef02143d4405d814a007c19f917b057a0b0c1f1824907d2292c02e833f003e45ec15e807701c229ac0f2849b02b608aa070c077003e0cfc070804902824bd410f809904ab0c3c38b870d20da0c84741421f825a087c0c58571120d0926052833f0dda230c4f795cd2726028c07b800d001226248b092d3043e0794097859681b7092418380da8493409417a902880870dac021423f9d920dac763423b804615c40fe822a8003236c0004231ac660002085c10b000105f60be800083c30784000422d84be0002115c3830001089696c8000843f0b04000421586ea0002105c58300010386070800082c7058c00040a7814e0002102c385000107d6443800083a3074400041f386ca00020f7c4b70001078e910800083bf0e3400041dba75200020e6c2f9000107262cd8000820f041c00041c7a41600020d6c2590001066e4718000833353b40004193a802) (q (ReplayFast.packedGroup 6 0x2ed4aa98cca807f000c1218aaf06522b62017c0ed114d006e001810e802701240fc400d8006158400940038036012c03f800d000602a471787131c69006e00d80b3001a1b7c01780a9007e4f6c44d403f80060492017c003067e00bc048401b800604bc0fa8147016600fc00d833f012602c40a48071033a02b2049c0b3001a024c05480708127003404980a90159024e0018147003604bc0fa80c1033d01fe059803f0036000c19f807f0292029c05c80930d2a02dc097814703ea02b40ce929d282902de0598093067e000c03f8149016e0024ad8869503c6028a05bc33f000601fc0a4803f029602dc08980b3067e02e40498695017619dc337848a8177024c05986950ded024e05c800300fe024c05940b980fe02cc05c833f0006052c006812502fe49148a0869f03a102e6053801b02560a8c0fd40a780fe02cc038c33f000605240a580b7007e04dc2948071028e057c70380cf02fe348ca0a407180060cfc0a4803f00e2003400d8481014e5232059c0bb0166032c0f8804b01721c6478640cb816202e402587191c6502ee058800301660cfc0a581490a5229a405c8719009502e619f80030162052c0a48e2f016607c40fb8f090a523bb2025c00d01520cfc00181490296389c059804b03ee14a4772403f801a02a419f8003029600fc250847e807f000c051800d039a00fc4bd400f801e2772059c01b025502c6054800c814f1a7c0f140a5810a1832051c4fb0301011e070804680eb0cf40bc4067810a076a025c1f11e05008e055802300360b6a011c0ab004501166fc92d52346061c05e80f1225d008e022804b00ce008a022c2010089019e00d85608097006c0258f5109ee1582025c01b0075010e21a8010804740343c38fe68037000c052801b02fe010c9a9800d067e07240928e0700ce13a401181c28087000c0ac401b80060564051800d067e029c5258003014a012c07f814900ce461400d820500861e5403a81030225029e052833f000600340a481c900e2028c0df825a8147000c006833f039202940a495b10de1027e18692b703d101160558045094605a47dd4045814a158410a809f0276011204fc0a5042a16cc02b409d866605e2022cfbb0089026e33b955a811b5764034406f82a202741a94069801a15840ac4067867e029c006405f82ae015a02ec06906dd004e0bf8013024900c621b88230061011e61480e917d5011605d80d48087049427d804d01b500ee01d853d038e010a01dc03b00f614f40e3403b807a153429e832d083a011c07681ad0256011461484372baa212c8568d3500ae00ec097841d035a04ac19695d5109620dc856843701da086c41183d71a0e15c413b805d01be0394637844f00be02045068761199210244d58167085a329202fc0fd22ca069c6fb82c91949017611b81b5034e092c6644047807a153420e832d17a2011461484372baa21343fa89b1023604c402b819b1046341a022c03d0a9a14f40008bd1008a04ac0a19325025a332402e8d06808b00f4196854d1a824d044268d07033614c2021c54100f6155437a846311a61f2402280431595011603d8a25004e2ab2021c90900f501062b9872f041500ee09780f4806b197496a402d825a0e2a011c003067e0f8ca33401980061582006c00d000605640c6401587ae0f3c65e400f8ae2578a006c00d0006003c35f80d8801f0234006c00302fe02940234003802a042419f8003001a128c00c8169008d00360068109000635ac04f8046801b04241d38109000600340378015067e0abc175400d82120cfc00680cb021227bc046810902a90036006800f02ba000c03389ef253a49ac334810b004e1dd2006c0030272008c05c800c80471bb4007857f002a04540218ea91db2415c0588517006a1a2c3eb80cc801b1bb4084833f0195000e00a8109067e0504011800d0006026c06b806f01d5000e007801502120cfc00180190a5e19bc4a88078801b008c084833f001a199434c869f000600b2006c023002a0cfc0a0800f0212298c24e800b001a0024020805f00f2236401d80450119017e4a88a61290219bc30390c9005900ee0d88023001e04b4084833f013e077409480fb00de00b608880b3061d008e08480c5005a005419f81410212008c18b82bd22f6007a011c02d002a0cfc0a081092506007c8bd849d0d8e00240518a5e801f042400780c5004627bc084808d001d008e007805f001e1b3c0848023093203bc075807f007614243868f84807700ec38682f51ef103be084833f023a3d3a065c24f04a241cc17a905a80bf005419f92ff264e0502007c10901de493425180cb00be008c24c8015067e03dc80c8e9f1fe6000c0078fc90a2e1b1409c8fbb023e08fc80d836702560c041108c7081ef03bc065805f005a4482077c109004612641d340cb80be04240378fa280bf04240118499067e010c03789ef253a000c09987110195010e084804300be019c184405f8e2e042419f802d06e1010e084833f00861c2438b836b1fed010e084805f0612058c02140cba0ba0c0c83a40238cca0424001808d0046011a05cc109018900b600a81090059007605c8321003902e672383131c95028e09482bd05860a548b04003802a04240014079825e04b48c14045802a0cfc0a086bd0d7e04246fc807314be47cc0c1401582120054065813d025e) (ReplayFast.packedGroup 6 0x249c00341039372001a080c085134903f6042898a81f7000caca40f99332001a07bc7c7000d03d6351800681e7000c2e540ef8006552a075c00302ed03a600194de81cf21ac00340e5924a001a02bc00300ad038e494800681c3000c0ca40dd914a001a06dc7dd000d03669cd800681af049c00340d5810a0e52067c003239503369ec80068197554c00340c98006541a063d101000d03063798006817f02144ef40bb8d5a001a05cc0852935028600191f4811f02140d2407f800644d203dd0b1000d01ae072800680d3039c00340638192001a02ac003021901461968006809f1534003403f8656001a01ec7372ac1002600480068077000c01d4021810a02844c989b7030e08c200fc08525aa114401a909b12a10076042801f1122291404d875912a2165a005c08503d60072004c32b18b5001e00380091486000c00380050246451c0e74009810a048c0ed40078006002409580070c550026001800915ae001c0798633007a1874282807b00422a0c10984232c5a1ad453988c7090e2b6489d881f0ad208940b28191156e148c5629325152e259c0138aa6800f000c01e80090c3a2b5c282807b000e2a0cb1686b5118e1f6c0018487042600f4282800902ca013c56c816f0b0a29b440f91850c6e2a5a003c003007a002430e86f515ae002c56c87450f16233c43886810186001a005c003007a002430e86f515ae001c061868110e2233c8938d77156d0026001800b0172002409583d7007a107494388d111a61fe43e4803f159a37f4540800129522a5201fc003007a002c94388d10ff2014419480090256114c01f8dfd004e29f4000807e807f009c01f40518006002409583d7007a015422e400b80060024095862b010a00242b8800b001a1dbc2e2400d800612b435f806b0019002e04280090256002c10e821b027e00dc0288773016e062c8bb91ae80a3000c20e80b9001204ac1eb88f3152a018c565808f2951002e00580030172002409583d700a2233c438803d0c3a1bd401c845315962764243804f02f625247b3400b801200e42b8812d02560f5c506877300f225f422586f922ca1b944ad818b0a161c1c00580bf01760bf4001803d00d24cf408040bb810a000c01d803d075a0ea418c8167064a105c85b40b980060024095803d24ee4a1a019c36101010026001803d0182187c10980bb264a00242188433135a521c24680f31596031c0288505064618cc0c78495118e207c2b4822480130214001803d0182187c05d9325046a00cc96a918508a2014407986f511a61f24063808d027e032c3ea80b9064a123408282cb029a002400c40c7800602ec99285d11599002624b80088067000c05d918501e61d9c92e81a7079a00f4060861f0dea4a1c3ea85d1118e0c94194883707460e94a0e8323068a09e40198a53011a2aba019c00325aa2a8c55f848d020a02ac01980088183000c05d9325048200f4540925d230a10740d380f3250e031c3b388c710fe29fa05dc0030182090401e80cf14f602ec4fa80cc8177000c12080cf007a29fc05d84192ada2132068c73d0331033e001803d0c3e030494388d30f92242451280cf01a20354875802715690356001802715290346001803d250e234c3e48a25152243ac55140cf83da000c4fa8aa4818f000c01e928711a61f240608241018e27d453e40cd94fa075454440c18006090406040cb80060f341e98a93264a2ad2060c003018600f437a8439216a2a2205ec2cb051a0cc418d40bb800629ec4b88a7e8173000c20e9421154902de0ec922a816710b495240b193ea014a004c00904590116022925c802b00541444033806627ea056d14703ad01068a38040812b000c1204093825a167a047d0c1012901fe001808e80cb02144678871177e09d406185550c3a1bd4a07807f119a20d441c8027066227d45d68b9f068e1d1c1e4944901f2202440991bb00ca1be452040658dea22bc43d88390aaa024c390871d2a7e091406886d1031218cc032839e81532efc43d886d216601fc053c2752a86030c4fa8b9e81271bd42aa88711162046413a4091800600ec03f928711a61f240498091119d024e20e832d172a3504063812b264a2eca048c6f5116228d4367887108a24a1c46987c9065a1874a07848707e635040959487015611fc00f407f977e249c5c7407180060f6494388cf11a221c43fc934b170609d449380c313ea2dda007c17302f612542729229001d01a627580dc80970104095951317790106001803d035a2ef4025806900fe010404880570126169439e90cf118e42b46708633015601c400f8cbb08fe374c60a40938006024402b8ce10c6601c4001809100ae012c65d8093182a295c0468c908127000c048805719761d9c0348ce1009612540968085043a4b540b6848d0c060234008879518b602f4648834d0e021d1c7d54091800601fc034804b007a06b45de89fd0336051c0278cbb0ffe13cc670854529e63052020c07f00d2012c020814709e2013a020c003012232ec03f80690096015c3b386d7002201043ba40918006012c99289fd182a015c31a807080ff000c025803d035a2ef40b281911a761d1c648407180064c9460a8069007a06b45de81ed0156009c1f18c9118b6441c21e814e80d301a4025c003007a06b45de8ce32a3632449ee8165148a038a024c003159a))) (q (ReplayFast.packedGroup 6 0x11fc9e6897a80370014007800d011a49740dd8451003e0294a2a857d00ee19a43829364802f003c9928004802b003c02d800480270254007400d843a00160008075000a003458b809502210036000802b00ea0014006841d00a200546e788d30f92005c5bb807116f2009c0094017800a003408b8015800a00345c0401386aa2dea006c0050026089c9de93dd11a605943e4800c802700140078051019655ac0468bfa801b001406580512ad62fec2d382470019003e000812a801b00140658c088013001c0a180ab025a4b5492e85af1bf206cc0dd8125014625ec009804d01ae0acc84a4007810604ec0628df9000a05641af8226800301d40048001001a0024003882d0059001e0068009025a079c003845125aa02fc4a895030069001e00680370012079c0038159043a01e400792d501362542003c009001a00dc0f38006801300dc0028009002a2df410d800d002e356c2178325007e2f9c029808b0596113c9af80b1032e2b941368a210a9611d200bc005001a00540048b7d182e001460a861d08f604145f38053089e4d7c6fb80c304f60d5c367809706620a348e74015800a00241eb8119109a42cc00a928717010056217800d1aee00b4006814707ae14f40328160801b001400685e7044d00360048001001a0f5c00b8bd3002a4a1a00bc9b3002b234c3e48118801b002400085e717810026006800907ae0464426819b0059003600483d7023221343fa90b308361884295879102ca00241eb8119109a1fd402883fd044602d41238621136209b402480c308660862004c037000a079c9a080cb19c63054a898c91005a001e228842b043a04b42b8882d007201e4084810d22de0d440038015092a124c004800c802b15c411288d502f5002610e8079092a124c070852504cd001e10e8451085604b408691a324c6459405c837703c100160188123004a011c0028019005d00160028025008e005c111804b19220054004803d0e02316c2278006801300140128047002e4d046718223009632442158031046a005402780690f2a00cc00d8c5b00124a0c8b1882701ba3ac494e82c501860aa417740338f2a47dc008879b00660b2c03781510ea6024c1dd860906e500f60028025008e005c111804b192208d400a80691d7e006c07589f4806300140128047002e00c49a0806719c500c60028223046a00c401e801a806300540348ec4804b001400a80690c6e01ec012402f802a013c11a808300e6040a012c12b0082005e002801500c601f400b870d01b2031c3f083ef0049005e002801500d218dc07195df07de220440380c0800f08d44fa915b017a0282002c015013e005c227802f000a08d40959147008200c437c86f50c3a0b2c013833122b602f402e8bad01ea032403f843b00f227d40d78b9f0f161084859800680bb00bc02b8005002a04ac0209147002e113c01886f90102009c1478331175a4534a8180f5022a44cc5cf4017805e04ac002802f002e017400a8701228e00c4020405d95fe451c5c7402f846a0054017801b005a0014034805d0246064c09a8d6d0ede53bc2f3926b0dca3b6c03c86f517a50176023802f000a00545c781d5177900be0178123000a00f2017c047002a00b40028637177a00c437c8a0d175a467c3ff886d2166029a016c5db00ad0016002805f0bb600ae04a812a800b00b40024017813e0052002c0950256011c002802b002a005c2f38ce303aa317c227801519c6075462f82cb00d2086c37a8ebd0822014c1b9840f1d81005e0158095046a006c06780fb034200bc02e8529089e086c00b82cb06e500b6016821b02ba35dc03c8185085e01841fa831f0201011e00a80690c6e1b8a018c01500d218dc05495de802b00c400a8047177e10dc08940478062005411a809d00362e5403581231d89005604a812b002a014c355844f26be0b2c029823513ea0cc41368ae501a6032413d8d2304fe01b415e4015800a025411a808f010a005402380f918ba32f401f81a9036a1ffc4018801216622c441d803b19c21bd46e7861d0e4a1e2c1f8827c808f025400a808f046a021c073884b215a011c0da8cc8810b00140478085215a212c2908005011e02143ff90b319c21bd430e95430f16324c136873d07b602ca047c437087a3172042c235000a34d402b8a0d0df2021411b81a70ee603b401b80b7290603f4030408581f2033402340838312042c7c74031806204ac04283d7083610dc0908df121e6116468480831a0d02160478223024600f4042408f81963382042c235006204ac11181f30176109c0c9808f0d8649ac04280d103523c4c07982c681a3032c66440858256468402b81ab010a3c4a05dc01b01f23b12042c16b075e50d201ec08f0326109c2358333078a03d4077803d011500c604284370836188406d90eb00a23294411803126f2341c0688056810b032c020407b883601ea012c7f5017500360c58571025a003425781b9010a0092066c051083a033205ac6f502e10196028845d109a42cc06180f700a64a1c023400780ca001a054c0a9000d0246048800680e301c4003409fa182001a001c003013d0176001805c808f011c0034085810a02d203ec07d000d04668958006822b06f400341138736001a088c00307b1016e02d8006821f2194003410d810a059a085c349000d042604283bc820b) (q (ReplayFast.packedGroup 4 0x14000808d0006002c00380ff01561e54083802a8017005c002800f00020234001925d03765154a81800f000a00840838e0480070014000801b24c5000600880010032001a000c005002e453491292d501be49740d3805700021af43ba8735003e002c2e8801301ca000a010c00d000a0094007401f82b213c4049400b800a003c02b85d101590006000800a8027005c0098015176a27245d3400b802e0014007914d244a015c44a83c30ba202b408c884d21664a1c001c00f000a004c00a80ad17a655ac6534001800a00340078017002a0004055925d25aa002c0019503229a1bdc91280270f2a037c0d3812d02b214f423f801f004213f406a8603091a051435480af041e0f0c0a982530742016401180410e7e03dc08c80291096022441b87cd0f961ecc409834b050d008e002801525aa037c0878005002601d4048400b802e003c002800d002a540c8a686f7004e1e54005812d003e035435e8f548017003c00a80050046002c47780988017003c00a80270016008c3ca802b801a00142d792d508fe03a402a804512f5002e00b8005001e003400a80232a06453492e8451091a00ec23f801f0016008435e80d501e23d42013c017000a005493195032a6a3812012c0f1003e029200dc017000a003c046801b01e2001c00480ab2272) (ReplayFast.packedGroup 2 0x200148c2800e80030014007800d08a24b542d780010ec201dc00492db003202ac001801d09e9000e006800f000a0054000876100124b542288077003202ac01a926301e202942d792db24ba06ec02b804306220acc9b2815f077616542be4001801e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35798 : (runProg 6 (evenMask 217) (s35798,get4 s35798 0) p35798).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1.H4 := by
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
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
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
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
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
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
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
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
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
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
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
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2913 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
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
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4429 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4433 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4441 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4569 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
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
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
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
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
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
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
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
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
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
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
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
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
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
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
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
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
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
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h16 h22 h44 h56 h60 h62 h64 h80 h84 h86 h102 h103 h120 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u108 := (R u44 Z2242 44)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s35798 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3463,Z7654,(R u1 Z3 1)⟩,⟨Z599,Z4496,Z599,Z599⟩,⟨(R u93 Z1484 93),Z5241,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2318 109),Z6606,(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨Z159,Z3688,(R Z7814 u64 64),Z159⟩,⟨(R Z957 u20 20),Z4756,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5572,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2520 113),Z6869,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z332,(R Z4015 u102 102),Z332,Z332⟩,⟨Z1167,Z4908,Z1167,Z1167⟩,⟨(R Z1870 u108 108),(R Z5763 u103 103),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u56 Z2797 56),(R (R Z7294 u16 16) u80 80),(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨Z489,Z4198,Z489,Z489⟩,⟨Z1349,(R Z5064 u102 102),Z1349,Z1349⟩,⟨(R u44 Z2139 44),Z6242,(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R u60 (R u44 Z3062 44) 60),(R (R Z7453 u16 16) u80 80),(R u60 (R u44 Z3062 44) 60),(R u60 (R u44 Z3062 44) 60)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3536,(R Z7686 u64 64),(R u65 Z31 65)⟩,⟨(R u109 (R u93 Z664 93) 109),(R Z4558 u103 103),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u62 (R u29 Z1507 29) 62),(R Z5269 u103 103),(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u62 (R u45 Z2339 45) 62),(R (R Z6764 u16 16) u80 80),(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩⟩,⟨⟨Z182,Z3764,Z182,Z182⟩,⟨(R u84 Z1023 84),Z4779,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R Z1763 u102 102),Z5611,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2555 113),Z6982,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z363,Z4066,Z363,Z363⟩,⟨Z1199,Z4931,Z1199,Z1199⟩,⟨Z1949,Z5982,Z1949,Z1949⟩,⟨(R (R u56 Z2864 56) u64 64),Z7362,(R (R u56 Z2864 56) u64 64),(R (R u56 Z2864 56) u64 64)⟩⟩,⟨⟨Z509,Z4231,Z509,Z509⟩,⟨Z1382,Z5117,Z1382,Z1382⟩,⟨(R Z2184 u108 108),(R (R Z6318 u16 16) u80 80),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u127 (R Z3258 u125 125) 127),(R (R Z7477 u16 16) u80 80),(R u127 (R Z3258 u125 125) 127),(R u127 (R Z3258 u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3579,Z7736,(R u65 Z64 65)⟩,⟨Z767,(R Z4602 u102 102),Z767,Z767⟩,⟨(R u93 Z1581 93),(R Z5512 u102 102),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2421 109),Z6808,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z244,Z3864,Z244,Z244⟩,⟨(R u84 Z1040 84),Z4832,(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨Z1821,Z5658,Z1821,Z1821⟩,⟨(R u113 Z2605 113),(R (R Z7079 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z400 u80 80),Z4096,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R u86 Z1241 86),Z4985,(R u86 Z1241 86),(R u86 Z1241 86)⟩,⟨(R u56 Z2033 56),Z6058,(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨(R u60 Z2950 60),(R (R Z7417 u16 16) u80 80),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨Z543,Z4394,Z543,Z543⟩,⟨Z1412,Z5141,Z1412,Z1412⟩,⟨Z2232,Z6390,Z2232,Z2232⟩,⟨Z3331,Z7533,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3641,Z7771,(R u1 Z101 1)⟩,⟨Z883,Z4676,Z883,Z883⟩,⟨Z1639,Z5536,Z1639,Z1639⟩,⟨(R u49 Z2497 49),Z6844,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z302,Z3976,Z302,Z302⟩,⟨(R u86 Z1139 86),(R Z4860 u103 103),(R u86 Z1139 86),(R u86 Z1139 86)⟩,⟨Z1837,(R (R Z5717 u102 102) u103 103),Z1837,Z1837⟩,⟨(R u113 Z2713 113),(R (R Z7188 u16 16) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u65 Z452 65),Z4152,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1321,Z5016,Z1321,Z1321⟩,⟨(R (R (R Z2079 u102 102) u103 103) u120 120),Z6130,(R (R (R Z2079 u102 102) u103 103) u120 120),(R (R (R Z2079 u102 102) u103 103) u120 120)⟩,⟨Z2999,(R (R Z7435 u16 16) u80 80),Z2999,Z2999⟩⟩,⟨⟨Z562,Z4441,Z562,Z562⟩,⟨Z1445,Z5178,Z1445,Z1445⟩,⟨(R u44 Z2255 44),(R Z6490 u64 64),(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3393,Z7610,Z3393,Z3393⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3488,Z7658,(R u65 Z19 65)⟩,⟨(R (R Z614 u80 80) u108 108),(R Z4519 u102 102),(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u93 Z1489 93),(R Z5249 u102 102),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2324 109),(R Z6670 u64 64),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R Z165 u20 20),Z3733,(R Z7841 u64 64),(R Z165 u20 20)⟩,⟨Z962,(R Z4760 u103 103),Z962,Z962⟩,⟨Z1723,Z5591,Z1723,Z1723⟩,⟨(R u49 Z2526 49),(R (R Z6886 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z347,Z4022,Z347,Z347⟩,⟨Z1172,(R Z4912 u102 102),Z1172,Z1172⟩,⟨(R u109 Z1917 109),(R (R Z5790 u102 102) u103 103),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u56 Z2841 56),(R (R Z7299 u16 16) u80 80),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z497,Z4207,Z497,Z497⟩,⟨Z1356,Z5068,Z1356,Z1356⟩,⟨(R u44 Z2151 44),Z6262,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R (R u60 Z3074 60) u64 64),(R (R Z7458 u16 16) u80 80),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3543,Z7697,(R u1 Z36 1)⟩,⟨Z715,Z4567,Z715,Z715⟩,⟨(R u93 Z1529 93),(R (R Z5277 u102 102) u103 103),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R (R Z2381 u102 102) u126 126),(R (R Z6782 u16 16) u80 80),(R (R Z2381 u102 102) u126 126),(R (R Z2381 u102 102) u126 126)⟩⟩,⟨⟨(R u84 Z186 84),Z3774,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u84 Z1028 84),Z4816,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1788,(R Z5619 u102 102),Z1788,Z1788⟩,⟨Z2575,(R Z7026 u64 64),Z2575,Z2575⟩⟩,⟨⟨Z372,Z4074,Z372,Z372⟩,⟨(R u56 Z1210 56),Z4968,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z1984,Z5998,Z1984,Z1984⟩,⟨(R u49 Z2895 49),(R (R Z7401 u16 16) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z518,Z4370,Z518,Z518⟩,⟨Z1389,Z5121,Z1389,Z1389⟩,⟨(R Z2188 u108 108),(R (R Z6334 u16 16) u80 80),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u127 (R Z3263 u125 125) 127),(R (R (R Z7482 u16 16) u64 64) u80 80),(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3613,Z7742,(R u65 Z68 65)⟩,⟨(R Z773 u80 80),(R Z4624 u103 103),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1591 93),Z5516,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6821,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨Z262,Z3874,Z262,Z262⟩,⟨(R Z1065 u22 22),(R Z4840 u102 102),(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨Z1825,(R (R Z5672 u102 102) u103 103),Z1825,Z1825⟩,⟨(R u113 Z2615 113),Z7112,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R Z404 u80 80),Z4104,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R u29 Z1261 29),(R Z4993 u102 102),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u56 Z2038 56),Z6078,(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R u60 Z2961 60),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨Z547,Z4402,Z547,Z547⟩,⟨(R u60 Z1417 60),(R Z5149 u103 103),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R Z2238 u108 108),Z6418,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3339,Z7572,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3649,(R Z7775 u64 64),(R u65 Z115 65)⟩,⟨(R Z907 u20 20),Z4738,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R Z1653 u80 80),Z5544,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u113 Z2508 113),Z6848,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z310,Z3982,Z310,Z310⟩,⟨(R u86 Z1143 86),(R (R Z4868 u102 102) u103 103),(R u86 Z1143 86),(R u86 Z1143 86)⟩,⟨Z1848,(R Z5725 u103 103),Z1848,Z1848⟩,⟨(R u113 Z2726 113),(R (R Z7192 u16 16) u80 80),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z465,(R Z4158 u103 103),Z465,Z465⟩,⟨Z1328,(R Z5024 u102 102),Z1328,Z1328⟩,⟨Z2083,Z6154,Z2083,Z2083⟩,⟨(R Z3025 u63 63),(R (R Z7440 u16 16) u80 80),(R Z3025 u63 63),(R Z3025 u63 63)⟩⟩,⟨⟨Z567,Z4449,Z567,Z567⟩,⟨(R u84 Z1453 84),Z5225,(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R u60 (R u44 Z2259 44) 60),Z6518,(R u60 (R u44 Z2259 44) 60),(R u60 (R u44 Z2259 44) 60)⟩,⟨Z3412,Z7639,Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3496,Z7663,(R u65 Z23 65)⟩,⟨Z618,Z4528,Z618,Z618⟩,⟨(R u93 Z1494 93),Z5253,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2331 45),(R Z6706 u64 64),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R u84 Z173 84),Z3739,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R u84 Z970 84),Z4770,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1737,(R Z5599 u102 102),Z1737,Z1737⟩,⟨(R u49 Z2531 49),(R (R Z6936 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z351 u103 103),Z4027,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1184,Z4923,Z1184,Z1184⟩,⟨Z1937,(R Z5802 u102 102),Z1937,Z1937⟩,⟨(R u56 Z2847 56),(R (R Z7305 u16 16) u80 80),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨Z501,(R Z4219 u102 102),Z501,Z501⟩,⟨Z1360,Z5105,Z1360,Z1360⟩,⟨Z2170,(R Z6290 u64 64),Z2170,Z2170⟩,⟨(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R Z7463 u16 16) u80 80),(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3563,(R Z7711 u64 64),(R u1 Z40 1)⟩,⟨(R Z721 u80 80),(R (R Z4589 u102 102) u103 103),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1553,(R Z5285 u103 103),Z1553,Z1553⟩,⟨(R u45 Z2386 45),(R (R Z6787 u16 16) u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R u1 Z195 1),Z3829,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u84 Z1032 84),Z4820,(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨(R Z1812 u103 103),(R Z5627 u103 103),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2587 49),(R (R Z7070 u16 16) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z380,Z4080,Z380,Z380⟩,⟨(R u86 (R u84 Z1228 84) 86),Z4972,(R u86 (R u84 Z1228 84) 86),(R u86 (R u84 Z1228 84) 86)⟩,⟨Z1996,Z6022,Z1996,Z1996⟩,⟨(R u113 Z2927 113),(R (R Z7407 u16 16) u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z525,Z4382,Z525,Z525⟩,⟨Z1400,(R Z5129 u102 102),Z1400,Z1400⟩,⟨(R u44 Z2197 44),(R (R Z6342 u16 16) u80 80),(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z3318,(R (R Z7486 u16 16) u80 80),Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z87,Z3617,Z7746,Z87⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4632 u103 103),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u127 (R u93 Z1595 93) 127),(R Z5524 u103 103),(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R (R Z2483 u80 80) u108 108),Z6826,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩⟩,⟨⟨(R u86 Z276 86),Z3878,(R u86 Z276 86),(R u86 Z276 86)⟩,⟨(R u93 Z1082 93),Z4844,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u44 Z1829 44),(R Z5682 u103 103),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u60 (R u56 Z2633 56) 60),Z7129,(R u60 (R u56 Z2633 56) 60),(R u60 (R u56 Z2633 56) 60)⟩⟩,⟨⟨(R u1 Z415 1),Z4135,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u93 Z1286 93),Z5002,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u56 Z2044 56),(R Z6098 u64 64),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨Z2982,(R (R Z7426 u16 16) u80 80),Z2982,Z2982⟩⟩,⟨⟨Z554,Z4426,Z554,Z554⟩,⟨Z1425,(R (R Z5157 u102 102) u103 103),Z1425,Z1425⟩,⟨(R u60 (R u44 Z2245 44) 60),Z6442,(R u60 (R u44 Z2245 44) 60),(R u60 (R u44 Z2245 44) 60)⟩,⟨Z3359,Z7589,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3672,(R Z7786 u64 64),(R u65 Z125 65)⟩,⟨(R u86 (R u84 Z922 84) 86),(R Z4742 u102 102),(R u86 (R u84 Z922 84) 86),(R u86 (R u84 Z922 84) 86)⟩,⟨(R Z1657 u80 80),(R Z5552 u102 102),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u113 Z2512 113),Z6853,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z317,Z3998,Z317,Z317⟩,⟨(R u86 Z1147 86),(R Z4876 u103 103),(R u86 Z1147 86),(R u86 Z1147 86)⟩,⟨Z1856,Z5733,Z1856,Z1856⟩,⟨(R u62 Z2742 62),(R (R Z7197 u16 16) u80 80),(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨Z475,Z4163,Z475,Z475⟩,⟨Z1335,Z5036,Z1335,Z1335⟩,⟨(R u109 Z2110 109),Z6182,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u127 Z3043 127),(R (R Z7444 u16 16) u80 80),(R u127 Z3043 127),(R u127 Z3043 127)⟩⟩,⟨⟨(R u44 Z574 44),Z4470,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u29 Z1469 29),Z5229,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2299 45),Z6554,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3424,Z7644,Z3424,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3505,Z7673,(R u65 Z27 65)⟩,⟨(R u45 (R u29 Z638 29) 45),Z4535,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u29 Z1501 29),Z5261,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u62 (R u45 Z2335 45) 62),(R (R Z6733 u16 16) u80 80),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩⟩,⟨⟨Z178,Z3759,Z178,Z178⟩,⟨(R u84 Z1018 84),Z4774,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R Z1759 u102 102),Z5603,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u113 Z2551 113),(R (R Z6943 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z356,Z4051,Z356,Z356⟩,⟨Z1195,Z4927,Z1195,Z1195⟩,⟨Z1945,Z5838,Z1945,Z1945⟩,⟨(R u56 Z2856 56),Z7332,(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨Z505,(R Z4224 u103 103),Z505,Z505⟩,⟨Z1369,Z5109,Z1369,Z1369⟩,⟨Z2180,(R (R Z6306 u16 16) u80 80),Z2180,Z2180⟩,⟨(R u127 Z3245 127),(R (R (R Z7467 u16 16) u64 64) u80 80),(R u127 Z3245 127),(R u127 Z3245 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3574,Z7730,(R u1 Z44 1)⟩,⟨(R Z746 u16 16),(R Z4596 u102 102),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1564 29),Z5298,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2409 109),(R (R Z6791 u16 16) u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R u65 Z227 65),Z3855,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u84 Z1036 84),Z4828,(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨(R Z1817 u103 103),Z5653,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2591 49),(R (R Z7074 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z386,(R Z4091 u103 103),Z386,Z386⟩,⟨(R u84 Z1233 84),Z4980,(R u84 Z1233 84),(R u84 Z1233 84)⟩,⟨Z2001,(R (R Z6042 u16 16) u80 80),Z2001,Z2001⟩,⟨(R u113 Z2939 113),(R (R Z7411 u16 16) u80 80),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z536,(R Z4387 u102 102),Z536,Z536⟩,⟨Z1408,Z5133,Z1408,Z1408⟩,⟨Z2215,Z6358,Z2215,Z2215⟩,⟨Z3323,(R Z7500 u64 64),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3632,Z7759,(R u1 Z91 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4654,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1629 u16 16) u64 64),Z5532,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R (R Z2487 u80 80) u108 108),Z6839,(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩⟩,⟨⟨(R u86 Z287 86),Z3923,(R u86 Z287 86),(R u86 Z287 86)⟩,⟨(R u86 Z1128 86),Z4852,(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨(R u44 Z1833 44),(R Z5709 u103 103),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u84 Z2670 84),(R Z7162 u64 64),(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨(R u65 Z440 65),Z4146,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1299 93),Z5006,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u56 Z2049 56),Z6114,(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R (R Z2995 u124 124) u126 126),(R (R Z7431 u16 16) u80 80),(R (R Z2995 u124 124) u126 126),(R (R Z2995 u124 124) u126 126)⟩⟩,⟨⟨Z558,(R Z4434 u102 102),Z558,Z558⟩,⟨Z1440,(R Z5166 u103 103),Z1440,Z1440⟩,⟨(R u44 Z2251 44),Z6462,(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨Z3378,Z7606,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3680,Z7804,(R u65 Z129 65)⟩,⟨Z936,Z4746,Z936,Z936⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5560 u103 103),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2516 113),Z6859,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z323,Z4007,Z323,Z323⟩,⟨Z1154,Z4884,Z1154,Z1154⟩,⟨(R Z1865 u108 108),(R Z5755 u102 102),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2787,Z7259,Z2787,Z2787⟩⟩,⟨⟨Z481,Z4168,Z481,Z481⟩,⟨Z1343,Z5060,Z1343,Z1343⟩,⟨(R u109 Z2122 109),Z6198,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u60 (R u44 Z3055 44) 60),(R (R Z7449 u16 16) u80 80),(R u60 (R u44 Z3055 44) 60),(R u60 (R u44 Z3055 44) 60)⟩⟩,⟨⟨(R u44 Z581 44),Z4486,(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R u29 Z1474 29),Z5237,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2313 109),Z6578,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3456,Z7649,Z3456,Z3456⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3464,Z7655,(R u1 Z7 1)⟩,⟨Z605,Z4514,Z605,Z605⟩,⟨(R u93 Z1485 93),Z5242,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2319 109),Z6614,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨(R Z162 u20 20),Z3706,(R Z7816 u64 64),(R Z162 u20 20)⟩,⟨(R Z958 u20 20),Z4757,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5587,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2521 113),Z6870,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z334,(R Z4016 u102 102),Z334,Z334⟩,⟨Z1169,Z4909,Z1169,Z1169⟩,⟨Z1871,Z5769,Z1871,Z1871⟩,⟨(R u127 Z2828 127),(R (R Z7295 u16 16) u80 80),(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩,⟨⟨Z491,Z4202,Z491,Z491⟩,⟨Z1353,(R Z5065 u103 103),Z1353,Z1353⟩,⟨Z2144,Z6246,Z2144,Z2144⟩,⟨(R u60 (R u44 Z3066 44) 60),(R (R Z7455 u16 16) u80 80),(R u60 (R u44 Z3066 44) 60),(R u60 (R u44 Z3066 44) 60)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3538,Z7688,(R u65 Z32 65)⟩,⟨Z671,(R Z4559 u103 103),Z671,Z671⟩,⟨(R u62 (R u29 Z1510 29) 62),Z5270,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u109 Z2356 109),Z6768,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R u84 Z183 84),Z3765,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u84 Z1024 84),Z4813,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1765,Z5612,Z1765,Z1765⟩,⟨(R u113 Z2556 113),Z6984,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z365,Z4067,Z365,Z365⟩,⟨Z1200,Z4932,Z1200,Z1200⟩,⟨Z1950,Z5986,Z1950,Z1950⟩,⟨(R (R u56 Z2865 56) u64 64),Z7375,(R (R u56 Z2865 56) u64 64),(R (R u56 Z2865 56) u64 64)⟩⟩,⟨⟨Z510,Z4232,Z510,Z510⟩,⟨Z1383,(R Z5118 u102 102),Z1383,Z1383⟩,⟨(R Z2185 u108 108),(R (R Z6326 u16 16) u80 80),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u127 (R Z3259 u125 125) 127),(R (R (R Z7478 u16 16) u64 64) u80 80),(R u127 (R Z3259 u125 125) 127),(R u127 (R Z3259 u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3589,Z7737,(R u65 Z65 65)⟩,⟨Z768,(R Z4603 u102 102),Z768,Z768⟩,⟨(R u93 Z1582 93),(R Z5513 u103 103),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u127 (R u109 Z2424 109) 127),Z6810,(R u127 (R u109 Z2424 109) 127),(R u127 (R u109 Z2424 109) 127)⟩⟩,⟨⟨Z247,Z3866,Z247,Z247⟩,⟨(R u84 Z1041 84),Z4833,(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨Z1822,(R Z5663 u102 102),Z1822,Z1822⟩,⟨(R u113 Z2612 113),(R (R Z7080 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z401 u80 80),Z4099,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R u84 Z1244 84),Z4986,(R u84 Z1244 84),(R u84 Z1244 84)⟩,⟨Z2034,Z6062,Z2034,Z2034⟩,⟨(R u62 Z2953 62),(R (R Z7418 u16 16) u80 80),(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨Z544,Z4395,Z544,Z544⟩,⟨Z1413,Z5142,Z1413,Z1413⟩,⟨Z2235,Z6402,Z2235,Z2235⟩,⟨Z3333,Z7568,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3642,Z7772,(R u1 Z102 1)⟩,⟨(R (R Z904 u20 20) u22 22),Z4733,(R (R Z904 u20 20) u22 22),(R (R Z904 u20 20) u22 22)⟩,⟨Z1641,Z5537,Z1641,Z1641⟩,⟨(R u49 Z2505 49),Z6845,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z305,Z3978,Z305,Z305⟩,⟨(R u86 Z1140 86),Z4861,(R u86 Z1140 86),(R u86 Z1140 86)⟩,⟨(R u44 Z1838 44),(R Z5718 u102 102),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u113 Z2714 113),(R (R Z7189 u16 16) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z455,(R Z4154 u102 102),Z455,Z455⟩,⟨Z1322,(R (R Z5021 u102 102) u103 103),Z1322,Z1322⟩,⟨(R (R (R Z2080 u102 102) u103 103) u120 120),Z6134,(R (R (R Z2080 u102 102) u103 103) u120 120),(R (R (R Z2080 u102 102) u103 103) u120 120)⟩,⟨(R u60 Z3003 60),(R (R Z7436 u16 16) u80 80),(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩,⟨⟨Z563,Z4442,Z563,Z563⟩,⟨(R u84 Z1447 84),Z5222,(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u60 (R u44 Z2256 44) 60),Z6494,(R u60 (R u44 Z2256 44) 60),(R u60 (R u44 Z2256 44) 60)⟩,⟨Z3395,(R Z7611 u64 64),Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3489,(R Z7659 u64 64),(R u65 Z20 65)⟩,⟨(R Z615 u108 108),(R Z4522 u103 103),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u93 Z1490 93),(R Z5250 u103 103),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2326 109),Z6690,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R Z166 u20 20),Z3735,(R Z7842 u64 64),(R Z166 u20 20)⟩,⟨(R u84 Z967 84),Z4761,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1729,Z5592,Z1729,Z1729⟩,⟨(R u49 Z2528 49),Z6890,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R Z348 u103 103),Z4023,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1173,(R Z4913 u103 103),Z1173,Z1173⟩,⟨(R (R Z1920 u102 102) u103 103),(R (R Z5791 u102 102) u103 103),(R (R Z1920 u102 102) u103 103),(R (R Z1920 u102 102) u103 103)⟩,⟨(R u56 Z2843 56),(R (R Z7301 u16 16) u80 80),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z498,Z4210,Z498,Z498⟩,⟨Z1357,Z5102,Z1357,Z1357⟩,⟨(R u44 Z2152 44),Z6270,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R (R u62 (R Z3179 u61 61) 62) u64 64),(R (R Z7459 u16 16) u80 80),(R (R u62 (R Z3179 u61 61) 62) u64 64),(R (R u62 (R Z3179 u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3547,Z7707,(R u1 Z37 1)⟩,⟨(R Z718 u80 80),Z4569,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 (R u86 Z1531 86) 93),(R Z5278 u102 102),(R u93 (R u86 Z1531 86) 93),(R u93 (R u86 Z1531 86) 93)⟩,⟨Z2382,(R (R Z6783 u16 16) u80 80),Z2382,Z2382⟩⟩,⟨⟨(R u84 Z187 84),Z3823,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u84 Z1029 84),(R Z4817 u102 102),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1789,(R Z5620 u102 102),Z1789,Z1789⟩,⟨(R u49 Z2576 49),(R (R Z7053 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z377 u16 16),Z4075,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u56 Z1211 56),Z4969,(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨Z1987,Z6006,Z1987,Z1987⟩,⟨(R u49 Z2901 49),(R (R Z7403 u16 16) u80 80),(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨Z519,Z4374,Z519,Z519⟩,⟨Z1394,Z5122,Z1394,Z1394⟩,⟨Z2189,(R (R Z6337 u16 16) u80 80),Z2189,Z2189⟩,⟨(R u127 Z3300 127),(R (R Z7483 u16 16) u80 80),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3614,Z7743,(R u65 Z69 65)⟩,⟨(R Z774 u80 80),(R Z4627 u103 103),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u127 (R u93 Z1592 93) 127),Z5521,(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨Z2469,Z6823,Z2469,Z2469⟩⟩,⟨⟨Z265,Z3875,Z265,Z265⟩,⟨(R u93 (R u86 Z1070 86) 93),(R Z4841 u103 103),(R u93 (R u86 Z1070 86) 93),(R u93 (R u86 Z1070 86) 93)⟩,⟨(R u44 Z1826 44),(R Z5673 u102 102),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u113 Z2616 113),Z7115,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z405 u80 80),Z4122,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨(R u29 Z1266 29),(R Z4994 u103 103),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2039,Z6086,Z2039,Z2039⟩,⟨(R u60 Z2962 60),(R (R Z7423 u16 16) u80 80),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z548,Z4403,Z548,Z548⟩,⟨Z1419,Z5150,Z1419,Z1419⟩,⟨(R Z2239 u108 108),Z6426,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3351,Z7580,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3651,Z7782,(R u65 Z116 65)⟩,⟨(R Z908 u22 22),Z4739,(R Z908 u22 22),(R Z908 u22 22)⟩,⟨Z1654,Z5545,Z1654,Z1654⟩,⟨(R u113 Z2509 113),Z6850,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z314,Z3983,Z314,Z314⟩,⟨(R u86 Z1144 86),(R Z4869 u102 102),(R u86 Z1144 86),(R u86 Z1144 86)⟩,⟨Z1850,(R Z5726 u103 103),Z1850,Z1850⟩,⟨(R Z2731 u125 125),(R (R Z7193 u16 16) u80 80),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z469,(R Z4159 u103 103),Z469,Z469⟩,⟨Z1329,(R Z5029 u103 103),Z1329,Z1329⟩,⟨(R u45 Z2084 45),Z6162,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u127 Z3037 127),(R (R Z7441 u16 16) u80 80),(R u127 Z3037 127),(R u127 Z3037 127)⟩⟩,⟨⟨Z568,Z4450,Z568,Z568⟩,⟨(R u84 Z1456 84),(R Z5226 u102 102),(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u60 (R u44 Z2261 44) 60),Z6534,(R u60 (R u44 Z2261 44) 60),(R u60 (R u44 Z2261 44) 60)⟩,⟨Z3417,Z7640,Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3498,Z7664,(R u65 Z24 65)⟩,⟨(R u45 (R u29 Z628 29) 45),Z4529,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1496 93),Z5258,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u62 (R u45 Z2332 45) 62),(R (R Z6716 u16 16) u80 80),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩⟩,⟨⟨(R u84 Z175 84),Z3741,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z979,Z4771,Z979,Z979⟩,⟨Z1752,(R Z5600 u103 103),Z1752,Z1752⟩,⟨(R u49 Z2532 49),(R (R Z6938 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z352 u103 103),Z4031,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1186,Z4924,Z1186,Z1186⟩,⟨Z1940,(R Z5817 u103 103),Z1940,Z1940⟩,⟨(R u56 Z2850 56),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨Z502,(R Z4220 u102 102),Z502,Z502⟩,⟨Z1362,(R Z5106 u102 102),Z1362,Z1362⟩,⟨Z2171,(R (R Z6294 u16 16) u80 80),Z2171,Z2171⟩,⟨(R u62 (R Z3183 u61 61) 62),(R (R Z7464 u16 16) u80 80),(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3564,Z7720,(R u1 Z41 1)⟩,⟨Z722,(R (R Z4591 u102 102) u103 103),Z722,Z722⟩,⟨(R u29 Z1554 29),(R Z5286 u103 103),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2393 45),(R (R Z6788 u16 16) u80 80),(R u45 Z2393 45),(R u45 Z2393 45)⟩⟩,⟨⟨(R u1 Z200 1),Z3830,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u84 Z1033 84),Z4821,(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨(R Z1813 u103 103),Z5632,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2588 49),(R (R Z7071 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z382,Z4083,Z382,Z382⟩,⟨(R u86 Z1229 86),Z4973,(R u86 Z1229 86),(R u86 Z1229 86)⟩,⟨Z1998,Z6030,Z1998,Z1998⟩,⟨(R u113 Z2928 113),(R (R Z7408 u16 16) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z529,Z4384,Z529,Z529⟩,⟨Z1402,(R Z5130 u103 103),Z1402,Z1402⟩,⟨(R u44 Z2198 44),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z3319,(R (R (R Z7487 u16 16) u64 64) u80 80),Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z88,Z3618,(R Z7747 u64 64),Z88⟩,⟨(R u49 (R u1 Z846 1) 49),Z4650,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1606,Z5525,Z1606,Z1606⟩,⟨(R (R Z2484 u80 80) u108 108),Z6827,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩⟩,⟨⟨(R u86 Z281 86),Z3879,(R u86 Z281 86),(R u86 Z281 86)⟩,⟨(R u93 Z1083 93),Z4849,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1830,Z5688,Z1830,Z1830⟩,⟨(R u60 (R u56 Z2639 56) 60),Z7147,(R u60 (R u56 Z2639 56) 60),(R u60 (R u56 Z2639 56) 60)⟩⟩,⟨⟨(R u1 Z420 1),Z4136,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u93 Z1287 93),(R Z5003 u102 102),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2045,Z6102,Z2045,Z2045⟩,⟨Z2992,(R (R Z7428 u16 16) u80 80),Z2992,Z2992⟩⟩,⟨⟨Z555,Z4427,Z555,Z555⟩,⟨(R u60 Z1426 60),(R Z5158 u102 102),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u44 Z2246 44),(R Z6446 u64 64),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z3366,Z7591,Z3366,Z3366⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3675,(R Z7790 u64 64),(R u65 Z126 65)⟩,⟨(R u84 Z923 84),(R Z4743 u103 103),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R Z1658 u80 80),(R Z5553 u102 102),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u113 Z2513 113),(R Z6855 u64 64),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z318,Z4001,Z318,Z318⟩,⟨Z1148,(R Z4877 u103 103),Z1148,Z1148⟩,⟨Z1857,Z5738,Z1857,Z1857⟩,⟨(R u62 (R u56 Z2745 56) 62),(R (R Z7199 u16 16) u80 80),(R u62 (R u56 Z2745 56) 62),(R u62 (R u56 Z2745 56) 62)⟩⟩,⟨⟨Z476,Z4164,Z476,Z476⟩,⟨Z1336,Z5037,Z1336,Z1336⟩,⟨(R u109 Z2115 109),Z6186,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u127 Z3044 127),(R (R Z7445 u16 16) u80 80),(R u127 Z3044 127),(R u127 Z3044 127)⟩⟩,⟨⟨(R u44 Z575 44),(R Z4478 u102 102),(R u44 Z575 44),(R u44 Z575 44)⟩,⟨(R u29 Z1470 29),Z5230,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2303 45),Z6558,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3451,Z7646,Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3506,Z7674,(R u65 Z28 65)⟩,⟨(R u109 (R u93 Z654 93) 109),Z4536,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1503 29),Z5262,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2336 45),Z6736,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R u84 Z179 84),Z3761,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u84 Z1019 84),(R Z4775 u102 102),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R Z1760 u102 102),(R Z5608 u102 102),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u113 Z2552 113),(R (R Z6944 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z357,Z4052,Z357,Z357⟩,⟨Z1196,(R Z4928 u102 102),Z1196,Z1196⟩,⟨Z1946,Z5954,Z1946,Z1946⟩,⟨(R u56 Z2859 56),Z7345,(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨Z506,Z4226,Z506,Z506⟩,⟨Z1375,Z5110,Z1375,Z1375⟩,⟨Z2181,(R (R Z6309 u16 16) u80 80),Z2181,Z2181⟩,⟨(R u127 Z3246 127),(R (R Z7474 u16 16) u80 80),(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3575,(R Z7731 u64 64),(R u1 Z45 1)⟩,⟨(R Z747 u16 16),(R Z4597 u102 102),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1565 29),Z5509,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u127 (R u109 Z2411 109) 127),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩⟩,⟨⟨(R u65 Z232 65),Z3859,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u84 Z1037 84),(R Z4829 u102 102),(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨Z1818,(R Z5654 u102 102),Z1818,Z1818⟩,⟨(R u113 Z2602 113),(R (R Z7076 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z389,(R Z4092 u103 103),Z389,Z389⟩,⟨Z1235,Z4981,Z1235,Z1235⟩,⟨Z2002,Z6046,Z2002,Z2002⟩,⟨(R Z2942 u125 125),(R (R Z7413 u16 16) u80 80),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨Z539,(R Z4390 u103 103),Z539,Z539⟩,⟨Z1409,Z5138,Z1409,Z1409⟩,⟨Z2229,Z6362,Z2229,Z2229⟩,⟨Z3325,Z7522,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3633,(R Z7762 u64 64),(R u1 Z92 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4655,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1630 u16 16) u64 64),(R Z5533 u102 102),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u49 Z2490 49),Z6840,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u86 Z290 86),Z3946,(R u86 Z290 86),(R u86 Z290 86)⟩,⟨(R u86 Z1133 86),Z4853,(R u86 Z1133 86),(R u86 Z1133 86)⟩,⟨Z1834,Z5710,Z1834,Z1834⟩,⟨(R (R Z2675 u120 120) u124 124),(R Z7166 u64 64),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨(R u65 Z441 65),Z4147,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1304,Z5007,Z1304,Z1304⟩,⟨(R u56 Z2050 56),Z6118,(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨(R Z2996 u124 124),(R (R Z7432 u16 16) u80 80),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z559,(R Z4435 u102 102),Z559,Z559⟩,⟨(R u84 Z1441 84),(R Z5167 u103 103),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u60 (R u44 Z2252 44) 60),Z6470,(R u60 (R u44 Z2252 44) 60),(R u60 (R u44 Z2252 44) 60)⟩,⟨Z3382,Z7607,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3682,Z7808,(R u65 Z130 65)⟩,⟨Z953,Z4751,Z953,Z953⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5561 u103 103),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2517 113),Z6860,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z328,Z4009,Z328,Z328⟩,⟨Z1155,Z4889,Z1155,Z1155⟩,⟨(R Z1866 u108 108),(R Z5756 u102 102),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u56 Z2790 56),Z7280,(R u56 Z2790 56),(R u56 Z2790 56)⟩⟩,⟨⟨Z483,Z4170,Z483,Z483⟩,⟨Z1344,Z5061,Z1344,Z1344⟩,⟨(R u109 Z2128 109),Z6202,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u60 Z3056 60),(R (R Z7450 u16 16) u80 80),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R u44 Z585 44),Z4487,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u29 Z1475 29),(R Z5238 u102 102),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2314 109),Z6586,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3458,Z7650,Z3458,Z3458⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3465,Z7656,(R u1 Z16 1)⟩,⟨(R Z612 u80 80),Z4515,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1486 93),Z5247,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2321 109),Z6658,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z163,Z3710,Z7833,Z163⟩,⟨(R Z959 u20 20),Z4758,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5588,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2522,(R Z6873 u64 64),Z2522,Z2522⟩⟩,⟨⟨Z340,(R Z4019 u103 103),Z340,Z340⟩,⟨Z1170,Z4910,Z1170,Z1170⟩,⟨(R u45 Z1873 45),Z5774,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u127 Z2831 127),(R (R Z7296 u16 16) u80 80),(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩,⟨⟨Z492,Z4203,Z492,Z492⟩,⟨Z1354,Z5066,Z1354,Z1354⟩,⟨Z2145,Z6254,Z2145,Z2145⟩,⟨(R u60 (R u44 Z3068 44) 60),(R (R Z7456 u16 16) u80 80),(R u60 (R u44 Z3068 44) 60),(R u60 (R u44 Z3068 44) 60)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3540,Z7689,(R u65 Z34 65)⟩,⟨(R Z694 u16 16),(R Z4560 u103 103),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1527 93),Z5271,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2359 109),(R (R Z6779 u16 16) u80 80),(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨(R u84 Z184 84),Z3767,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u84 Z1025 84),Z4814,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1770,(R (R Z5617 u102 102) u103 103),Z1770,Z1770⟩,⟨(R u113 Z2557 113),Z6987,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z366,Z4070,Z366,Z366⟩,⟨Z1201,Z4966,Z1201,Z1201⟩,⟨Z1978,Z5990,Z1978,Z1978⟩,⟨(R (R u56 Z2866 56) u64 64),(R (R Z7399 u16 16) u80 80),(R (R u56 Z2866 56) u64 64),(R (R u56 Z2866 56) u64 64)⟩⟩,⟨⟨Z511,Z4235,Z511,Z511⟩,⟨Z1384,(R Z5119 u103 103),Z1384,Z1384⟩,⟨(R Z2186 u108 108),(R (R Z6329 u16 16) u80 80),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u127 (R Z3260 u125 125) 127),(R (R Z7480 u16 16) u80 80),(R u127 (R Z3260 u125 125) 127),(R u127 (R Z3260 u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3591,Z7738,(R u65 Z66 65)⟩,⟨(R Z771 u80 80),(R Z4604 u102 102),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u127 (R u93 Z1583 93) 127),Z5514,(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨Z2435,Z6819,Z2435,Z2435⟩⟩,⟨⟨Z249,Z3868,Z249,Z249⟩,⟨Z1042,Z4838,Z1042,Z1042⟩,⟨(R u44 Z1823 44),(R Z5664 u103 103),(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u113 Z2613 113),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z402,Z4100,Z402,Z402⟩,⟨Z1254,Z4991,Z1254,Z1254⟩,⟨Z2035,Z6066,Z2035,Z2035⟩,⟨(R u62 (R u60 Z2958 60) 62),(R (R Z7419 u16 16) u80 80),(R u62 (R u60 Z2958 60) 62),(R u62 (R u60 Z2958 60) 62)⟩⟩,⟨⟨Z545,Z4398,Z545,Z545⟩,⟨Z1414,Z5143,Z1414,Z1414⟩,⟨(R Z2236 u108 108),Z6410,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3335,Z7569,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3644,Z7773,(R u1 Z103 1)⟩,⟨(R (R Z905 u20 20) u22 22),Z4734,(R (R Z905 u20 20) u22 22),(R (R Z905 u20 20) u22 22)⟩,⟨Z1645,(R Z5542 u102 102),Z1645,Z1645⟩,⟨(R u113 Z2506 113),Z6846,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z308,Z3979,Z308,Z308⟩,⟨(R u86 Z1141 86),Z4862,(R u86 Z1141 86),(R u86 Z1141 86)⟩,⟨Z1845,(R Z5719 u102 102),Z1845,Z1845⟩,⟨(R u113 Z2719 113),(R (R Z7190 u16 16) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z459,(R Z4155 u102 102),Z459,Z459⟩,⟨Z1323,(R Z5022 u102 102),Z1323,Z1323⟩,⟨(R (R Z2081 u103 103) u120 120),Z6138,(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,⟨(R u60 Z3008 60),(R (R Z7438 u16 16) u80 80),(R u60 Z3008 60),(R u60 Z3008 60)⟩⟩,⟨⟨Z564,Z4443,Z564,Z564⟩,⟨(R u84 Z1450 84),Z5223,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u44 Z2257 44),Z6498,(R u44 Z2257 44),(R u44 Z2257 44)⟩,⟨Z3397,Z7623,Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3491,Z7661,(R u65 Z21 65)⟩,⟨(R (R Z616 u80 80) u108 108),(R Z4523 u103 103),(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u93 Z1491 93),Z5251,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R (R u109 Z2328 109) u125 125),Z6694,(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩⟩,⟨⟨(R Z167 u20 20),Z3737,(R Z7850 u64 64),(R Z167 u20 20)⟩,⟨(R u84 Z968 84),Z4762,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1735,Z5593,Z1735,Z1735⟩,⟨(R u49 Z2529 49),(R (R Z6934 u16 16) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R Z349 u103 103),Z4024,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1180,Z4915,Z1180,Z1180⟩,⟨Z1931,(R Z5796 u102 102),Z1931,Z1931⟩,⟨(R u56 Z2844 56),(R (R Z7302 u16 16) u80 80),(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨Z499,Z4211,Z499,Z499⟩,⟨Z1358,Z5103,Z1358,Z1358⟩,⟨Z2156,Z6278,Z2156,Z2156⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R (R Z7460 u16 16) u64 64) u80 80),(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3555,Z7709,(R u1 Z38 1)⟩,⟨(R Z719 u80 80),Z4571,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1532 93),(R Z5279 u102 102),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2383 45),(R (R Z6784 u16 16) u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z189,Z3826,Z189,Z189⟩,⟨(R u84 Z1030 84),(R Z4818 u103 103),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1799,(R Z5625 u103 103),Z1799,Z1799⟩,⟨(R u49 Z2578 49),Z7060,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R Z378 u16 16),Z4078,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u56 Z1221 56),(R Z4970 u102 102),(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨Z1989,Z6014,Z1989,Z1989⟩,⟨(R u49 Z2913 49),(R (R Z7405 u16 16) u80 80),(R u49 Z2913 49),(R u49 Z2913 49)⟩⟩,⟨⟨Z522,Z4378,Z522,Z522⟩,⟨Z1395,Z5127,Z1395,Z1395⟩,⟨(R u44 Z2191 44),(R (R Z6338 u16 16) u80 80),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R (R (R Z3316 u120 120) u124 124) u126 126),(R (R Z7484 u16 16) u80 80),(R (R (R Z3316 u120 120) u124 124) u126 126),(R (R (R Z3316 u120 120) u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3615,Z7744,(R u65 Z70 65)⟩,⟨Z776,(R Z4628 u103 103),Z776,Z776⟩,⟨(R u93 Z1593 93),Z5522,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2475,Z6824,Z2475,Z2475⟩⟩,⟨⟨(R Z270 u22 22),Z3876,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R u93 (R u86 Z1076 86) 93),Z4842,(R u93 (R u86 Z1076 86) 93),(R u93 (R u86 Z1076 86) 93)⟩,⟨(R u44 Z1827 44),(R Z5674 u102 102),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u113 Z2617 113),Z7120,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z406,Z4123,Z406,Z406⟩,⟨Z1278,Z4996,Z1278,Z1278⟩,⟨(R u56 Z2040 56),Z6090,(R u56 Z2040 56),(R u56 Z2040 56)⟩,⟨(R u62 Z2964 62),(R (R Z7424 u16 16) u80 80),(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩,⟨⟨Z550,Z4404,Z550,Z550⟩,⟨(R u60 Z1420 60),Z5151,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R Z2240 u108 108),Z6434,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3352,(R Z7587 u64 64),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3665,Z7783,(R u65 Z117 65)⟩,⟨(R u86 (R u84 Z920 84) 86),Z4740,(R u86 (R u84 Z920 84) 86),(R u86 (R u84 Z920 84) 86)⟩,⟨(R Z1655 u80 80),Z5546,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2510 113),Z6851,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z315,Z3994,Z315,Z315⟩,⟨(R u86 Z1145 86),(R Z4870 u102 102),(R u86 Z1145 86),(R u86 Z1145 86)⟩,⟨Z1851,(R Z5727 u103 103),Z1851,Z1851⟩,⟨Z2734,(R (R Z7194 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨Z471,(R Z4160 u103 103),Z471,Z471⟩,⟨Z1330,(R Z5030 u103 103),Z1330,Z1330⟩,⟨(R u45 Z2090 45),(R Z6166 u64 64),(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R u127 Z3038 127),(R (R Z7442 u16 16) u80 80),(R u127 Z3038 127),(R u127 Z3038 127)⟩⟩,⟨⟨(R u44 Z569 44),Z4451,(R u44 Z569 44),(R u44 Z569 44)⟩,⟨(R Z1462 u124 124),(R Z5227 u103 103),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u60 (R u44 Z2262 44) 60),Z6538,(R u60 (R u44 Z2262 44) 60),(R u60 (R u44 Z2262 44) 60)⟩,⟨Z3418,(R Z7642 u64 64),Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3500,Z7665,(R u65 Z25 65)⟩,⟨(R u45 (R u29 Z634 29) 45),Z4531,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z5259 u102 102),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u45 Z2333 45),Z6719,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z176,Z3756,Z176,Z176⟩,⟨Z988,Z4772,Z988,Z988⟩,⟨Z1753,Z5601,Z1753,Z1753⟩,⟨(R u113 Z2549 113),(R (R Z6940 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z353,Z4032,Z353,Z353⟩,⟨Z1187,Z4925,Z1187,Z1187⟩,⟨Z1942,(R Z5818 u103 103),Z1942,Z1942⟩,⟨(R u56 Z2852 56),Z7309,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z503,(R Z4222 u103 103),Z503,Z503⟩,⟨Z1363,(R Z5107 u103 103),Z1363,Z1363⟩,⟨Z2172,(R (R Z6298 u16 16) u80 80),Z2172,Z2172⟩,⟨(R u127 Z3242 127),(R (R Z7465 u16 16) u80 80),(R u127 Z3242 127),(R u127 Z3242 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3566,Z7721,(R u1 Z42 1)⟩,⟨Z724,(R (R Z4592 u102 102) u103 103),Z724,Z724⟩,⟨(R u29 Z1555 29),(R Z5287 u103 103),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2395 45),(R (R Z6789 u16 16) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z218,Z3831,Z218,Z218⟩,⟨(R u84 Z1034 84),Z4826,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨(R Z1814 u103 103),Z5633,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2589 49),(R (R Z7072 u16 16) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z383,(R Z4087 u102 102),Z383,Z383⟩,⟨(R u86 Z1230 86),Z4974,(R u86 Z1230 86),(R u86 Z1230 86)⟩,⟨Z1999,Z6034,Z1999,Z1999⟩,⟨(R u113 Z2933 113),(R (R Z7409 u16 16) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z530,(R Z4385 u102 102),Z530,Z530⟩,⟨Z1406,Z5131,Z1406,Z1406⟩,⟨(R u44 Z2199 44),Z6350,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨Z3320,(R (R (R Z7488 u16 16) u64 64) u80 80),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3619,Z7754,(R u1 Z89 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4651,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1627 u16 16),Z5526,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R Z2485 u80 80),(R Z6828 u64 64),(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨Z284,Z3881,Z284,Z284⟩,⟨(R u93 Z1088 93),(R Z4850 u102 102),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1831,Z5693,Z1831,Z1831⟩,⟨(R u60 (R u56 Z2645 56) 60),Z7148,(R u60 (R u56 Z2645 56) 60),(R u60 (R u56 Z2645 56) 60)⟩⟩,⟨⟨Z429,Z4138,Z429,Z429⟩,⟨(R u93 Z1292 93),(R Z5004 u103 103),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u56 Z2046 56),Z6106,(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨(R (R Z2993 u124 124) u126 126),(R (R Z7429 u16 16) u80 80),(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨Z556,Z4429,Z556,Z556⟩,⟨(R u60 Z1429 60),(R Z5159 u102 102),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u60 (R u44 Z2248 44) 60),Z6454,(R u60 (R u44 Z2248 44) 60),(R u60 (R u44 Z2248 44) 60)⟩,⟨Z3372,(R Z7596 u64 64),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3677,(R Z7793 u64 64),(R u65 Z127 65)⟩,⟨(R u86 Z926 86),Z4744,(R u86 Z926 86),(R u86 Z926 86)⟩,⟨Z1659,(R Z5554 u102 102),Z1659,Z1659⟩,⟨(R u113 Z2514 113),Z6857,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z320,Z4002,Z320,Z320⟩,⟨Z1149,(R Z4878 u103 103),Z1149,Z1149⟩,⟨Z1860,(R (R Z5753 u102 102) u103 103),Z1860,Z1860⟩,⟨(R u62 (R u56 Z2748 56) 62),(R (R Z7200 u16 16) u80 80),(R u62 (R u56 Z2748 56) 62),(R u62 (R u56 Z2748 56) 62)⟩⟩,⟨⟨Z478,Z4166,Z478,Z478⟩,⟨Z1337,Z5042,Z1337,Z1337⟩,⟨(R u109 Z2116 109),Z6190,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R Z3049 u124 124),(R (R Z7447 u16 16) u80 80),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z579,(R Z4479 u102 102),Z579,Z579⟩,⟨(R u29 Z1471 29),Z5235,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2305 45),Z6562,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3452,Z7647,Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3517,Z7678,(R u65 Z29 65)⟩,⟨(R u109 (R u93 Z660 93) 109),(R Z4555 u102 102),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u62 (R u29 Z1504 29) 62),Z5263,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u62 (R u45 Z2337 45) 62),Z6737,(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩⟩,⟨⟨Z180,Z3762,Z180,Z180⟩,⟨(R u84 Z1020 84),Z4777,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R Z1761 u102 102),(R Z5609 u103 103),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u113 Z2553 113),Z6973,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z359,Z4054,Z359,Z359⟩,⟨Z1197,(R Z4929 u103 103),Z1197,Z1197⟩,⟨Z1947,Z5958,Z1947,Z1947⟩,⟨(R (R u56 Z2861 56) u64 64),Z7353,(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨Z507,Z4227,Z507,Z507⟩,⟨Z1380,Z5115,Z1380,Z1380⟩,⟨Z2182,(R (R Z6310 u16 16) u80 80),Z2182,Z2182⟩,⟨(R u127 Z3254 127),(R (R Z7475 u16 16) u80 80),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3577,Z7733,(R u65 Z62 65)⟩,⟨(R Z748 u16 16),(R Z4599 u102 102),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1567 29),Z5510,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2412 109),Z6797,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨(R u65 Z233 65),Z3860,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u84 Z1038 84),(R Z4830 u103 103),(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1819,(R Z5655 u103 103),Z1819,Z1819⟩,⟨(R u113 Z2603 113),(R (R Z7077 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z392,Z4094,Z392,Z392⟩,⟨(R u86 (R u84 Z1238 84) 86),(R Z4982 u102 102),(R u86 (R u84 Z1238 84) 86),(R u86 (R u84 Z1238 84) 86)⟩,⟨Z2030,Z6050,Z2030,Z2030⟩,⟨Z2946,(R (R Z7414 u16 16) u80 80),Z2946,Z2946⟩⟩,⟨⟨Z541,(R Z4391 u103 103),Z541,Z541⟩,⟨Z1410,(R Z5139 u102 102),Z1410,Z1410⟩,⟨Z2230,Z6366,Z2230,Z2230⟩,⟨Z3326,Z7525,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3635,(R Z7765 u64 64),(R u1 Z99 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4656,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1631 u16 16) u64 64),(R Z5534 u103 103),(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R u49 Z2493 49),Z6842,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨(R Z295 u102 102),Z3974,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u86 Z1137 86),Z4854,(R u86 Z1137 86),(R u86 Z1137 86)⟩,⟨(R u44 Z1835 44),Z5711,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R u49 Z2682 49),(R Z7169 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u65 Z446 65),Z4148,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1307,(R Z5013 u103 103),Z1307,Z1307⟩,⟨Z2074,Z6122,Z2074,Z2074⟩,⟨(R Z2997 u126 126),(R (R (R Z7433 u16 16) u64 64) u80 80),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z560,(R Z4436 u102 102),Z560,Z560⟩,⟨Z1442,Z5172,Z1442,Z1442⟩,⟨(R u44 Z2253 44),Z6478,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z3385,Z7608,Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z139,Z3684,Z7809,Z139⟩,⟨Z954,Z4754,Z954,Z954⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5566,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2518 113),Z6861,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z329,(R Z4013 u102 102),Z329,Z329⟩,⟨Z1158,Z4904,Z1158,Z1158⟩,⟨(R Z1868 u108 108),(R Z5761 u103 103),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u56 Z2791 56),Z7284,(R u56 Z2791 56),(R u56 Z2791 56)⟩⟩,⟨⟨Z486,Z4171,Z486,Z486⟩,⟨Z1345,Z5062,Z1345,Z1345⟩,⟨Z2133,Z6218,Z2133,Z2133⟩,⟨(R u60 (R u44 Z3060 44) 60),(R (R Z7451 u16 16) u80 80),(R u60 (R u44 Z3060 44) 60),(R u60 (R u44 Z3060 44) 60)⟩⟩,⟨⟨Z593,Z4494,Z593,Z593⟩,⟨(R u29 Z1477 29),(R Z5239 u103 103),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2315 109),Z6594,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3460,(R Z7651 u64 64),Z3460,Z3460⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3467,Z7657,(R u1 Z18 1)⟩,⟨(R (R Z613 u80 80) u108 108),(R Z4518 u102 102),(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u93 Z1487 93),Z5248,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2322 109),Z6666,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨(R Z164 u20 20),Z3719,Z7840,(R Z164 u20 20)⟩,⟨(R Z960 u20 20),(R Z4759 u102 102),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1712,(R Z5589 u102 102),Z1712,Z1712⟩,⟨(R u49 Z2525 49),Z6874,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z343,(R Z4020 u103 103),Z343,Z343⟩,⟨Z1171,Z4911,Z1171,Z1171⟩,⟨Z1894,(R (R Z5789 u102 102) u103 103),Z1894,Z1894⟩,⟨(R (R Z2836 u103 103) u120 120),(R (R Z7298 u16 16) u80 80),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z496,Z4206,Z496,Z496⟩,⟨Z1355,Z5067,Z1355,Z1355⟩,⟨(R u44 Z2150 44),Z6258,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u60 (R u44 Z3072 44) 60),(R (R Z7457 u16 16) u80 80),(R u60 (R u44 Z3072 44) 60),(R u60 (R u44 Z3072 44) 60)⟩⟩⟩,⟨⟨⟨Z35,Z3542,Z7692,Z35⟩,⟨(R Z695 u16 16),Z4564,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 (R u86 Z1528 86) 93),Z5272,(R u93 (R u86 Z1528 86) 93),(R u93 (R u86 Z1528 86) 93)⟩,⟨(R u109 Z2362 109),(R (R Z6781 u16 16) u80 80),(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨Z185,Z3773,Z185,Z185⟩,⟨(R u84 Z1026 84),Z4815,(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨Z1787,(R Z5618 u102 102),Z1787,Z1787⟩,⟨(R u113 Z2558 113),Z7003,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z369,Z4071,Z369,Z369⟩,⟨Z1209,Z4967,Z1209,Z1209⟩,⟨Z1983,Z5994,Z1983,Z1983⟩,⟨Z2893,(R (R Z7400 u16 16) u80 80),Z2893,Z2893⟩⟩,⟨⟨Z512,Z4236,Z512,Z512⟩,⟨Z1385,Z5120,Z1385,Z1385⟩,⟨Z2187,(R (R Z6330 u16 16) u80 80),Z2187,Z2187⟩,⟨(R u127 (R Z3261 u125 125) 127),(R (R Z7481 u16 16) u80 80),(R u127 (R Z3261 u125 125) 127),(R u127 (R Z3261 u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3596,(R Z7740 u64 64),(R u65 Z67 65)⟩,⟨(R Z772 u80 80),(R Z4623 u103 103),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1590 93),Z5515,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u44 Z2440 44),Z6820,(R u44 Z2440 44),(R u44 Z2440 44)⟩⟩,⟨⟨Z258,Z3873,Z258,Z258⟩,⟨(R u29 Z1056 29),Z4839,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1824,Z5667,Z1824,Z1824⟩,⟨(R u113 Z2614 113),Z7108,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z403 u80 80),Z4103,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨(R u29 Z1255 29),Z4992,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u56 Z2036 56),Z6070,(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R u62 (R u60 Z2959 60) 62),(R (R Z7421 u16 16) u80 80),(R u62 (R u60 Z2959 60) 62),(R u62 (R u60 Z2959 60) 62)⟩⟩,⟨⟨Z546,Z4399,Z546,Z546⟩,⟨Z1416,(R Z5148 u102 102),Z1416,Z1416⟩,⟨(R Z2237 u108 108),Z6414,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3337,Z7570,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3645,Z7774,(R u1 Z104 1)⟩,⟨(R (R Z906 u20 20) u22 22),Z4737,(R (R Z906 u20 20) u22 22),(R (R Z906 u20 20) u22 22)⟩,⟨Z1650,(R Z5543 u103 103),Z1650,Z1650⟩,⟨(R u113 Z2507 113),(R Z6847 u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z309,Z3980,Z309,Z309⟩,⟨(R u86 Z1142 86),Z4863,(R u86 Z1142 86),(R u86 Z1142 86)⟩,⟨Z1847,(R Z5720 u102 102),Z1847,Z1847⟩,⟨(R u113 Z2720 113),(R (R Z7191 u16 16) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z462,(R Z4156 u102 102),Z462,Z462⟩,⟨Z1327,(R Z5023 u102 102),Z1327,Z1327⟩,⟨(R (R Z2082 u102 102) u120 120),Z6146,(R (R Z2082 u102 102) u120 120),(R (R Z2082 u102 102) u120 120)⟩,⟨(R u60 Z3009 60),(R (R Z7439 u16 16) u80 80),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z565,Z4446,Z565,Z565⟩,⟨Z1451,Z5224,Z1451,Z1451⟩,⟨(R u60 (R u44 Z2258 44) 60),Z6502,(R u60 (R u44 Z2258 44) 60),(R u60 (R u44 Z2258 44) 60)⟩,⟨Z3410,Z7635,Z3410,Z3410⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3495,Z7662,(R u65 Z22 65)⟩,⟨(R (R Z617 u80 80) u108 108),Z4527,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u93 Z1493 93),Z5252,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2329,Z6702,Z2329,Z2329⟩⟩,⟨⟨Z172,Z3738,(R Z7852 u64 64),Z172⟩,⟨(R u84 Z969 84),Z4763,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1736,Z5598,Z1736,Z1736⟩,⟨(R u49 Z2530 49),(R (R Z6935 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z350 u103 103),Z4025,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1183,Z4916,Z1183,Z1183⟩,⟨Z1936,(R Z5797 u102 102),Z1936,Z1936⟩,⟨(R u56 Z2846 56),(R (R Z7303 u16 16) u80 80),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z500,(R Z4218 u102 102),Z500,Z500⟩,⟨Z1359,Z5104,Z1359,Z1359⟩,⟨Z2161,Z6282,Z2161,Z2161⟩,⟨(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R Z7462 u16 16) u80 80),(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3559,Z7710,(R u1 Z39 1)⟩,⟨(R Z720 u80 80),Z4572,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 (R u86 Z1534 86) 93),(R Z5280 u102 102),(R u93 (R u86 Z1534 86) 93),(R u93 (R u86 Z1534 86) 93)⟩,⟨(R u45 Z2384 45),(R (R Z6785 u16 16) u80 80),(R u45 Z2384 45),(R u45 Z2384 45)⟩⟩,⟨⟨Z194,Z3827,Z194,Z194⟩,⟨(R u84 Z1031 84),Z4819,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1800,(R Z5626 u103 103),Z1800,Z1800⟩,⟨(R u49 Z2579 49),(R (R Z7069 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z379 u16 16),Z4079,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R (R Z1222 u20 20) u22 22),(R Z4971 u103 103),(R (R Z1222 u20 20) u22 22),(R (R Z1222 u20 20) u22 22)⟩,⟨Z1994,Z6018,Z1994,Z1994⟩,⟨(R u113 Z2921 113),(R (R Z7406 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z524,Z4379,Z524,Z524⟩,⟨Z1396,Z5128,Z1396,Z1396⟩,⟨(R u44 Z2194 44),(R (R Z6341 u16 16) u80 80),(R u44 Z2194 44),(R u44 Z2194 44)⟩,⟨Z3317,(R (R (R Z7485 u16 16) u64 64) u80 80),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3616,Z7745,(R u65 Z71 65)⟩,⟨Z830,(R Z4631 u103 103),Z830,Z830⟩,⟨(R u127 (R u93 Z1594 93) 127),(R Z5523 u102 102),(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R Z2482 u108 108),Z6825,(R Z2482 u108 108),(R Z2482 u108 108)⟩⟩,⟨⟨Z275,Z3877,Z275,Z275⟩,⟨(R u93 (R u86 Z1077 86) 93),Z4843,(R u93 (R u86 Z1077 86) 93),(R u93 (R u86 Z1077 86) 93)⟩,⟨Z1828,(R Z5675 u102 102),Z1828,Z1828⟩,⟨Z2628,(R Z7127 u64 64),Z2628,Z2628⟩⟩,⟨⟨(R u1 Z408 1),Z4124,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1281 93),Z4997,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u56 Z2042 56),Z6094,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u62 Z2965 62),(R (R Z7425 u16 16) u80 80),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨Z551,Z4422,Z551,Z551⟩,⟨(R u60 Z1423 60),Z5152,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨Z2241,Z6438,Z2241,Z2241⟩,⟨Z3357,Z7588,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3671,Z7784,(R u65 Z118 65)⟩,⟨(R u86 (R u84 Z921 84) 86),Z4741,(R u86 (R u84 Z921 84) 86),(R u86 (R u84 Z921 84) 86)⟩,⟨(R Z1656 u80 80),(R (R Z5551 u102 102) u103 103),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u113 Z2511 113),Z6852,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z316,Z3996,Z316,Z316⟩,⟨(R u86 Z1146 86),(R Z4871 u102 102),(R u86 Z1146 86),(R u86 Z1146 86)⟩,⟨Z1854,Z5732,Z1854,Z1854⟩,⟨(R u62 (R u56 Z2736 56) 62),(R (R Z7196 u16 16) u80 80),(R u62 (R u56 Z2736 56) 62),(R u62 (R u56 Z2736 56) 62)⟩⟩,⟨⟨Z472,Z4162,Z472,Z472⟩,⟨Z1333,(R Z5031 u103 103),Z1333,Z1333⟩,⟨Z2107,Z6178,Z2107,Z2107⟩,⟨(R u127 Z3042 127),(R (R (R Z7443 u16 16) u64 64) u80 80),(R u127 Z3042 127),(R u127 Z3042 127)⟩⟩,⟨⟨Z573,Z4452,Z573,Z573⟩,⟨(R u29 Z1468 29),Z5228,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2297 45),Z6546,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3420,Z7643,Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3503,(R Z7666 u64 64),(R u65 Z26 65)⟩,⟨(R u45 (R u29 Z637 29) 45),Z4534,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨Z1500,(R Z5260 u103 103),Z1500,Z1500⟩,⟨(R u45 Z2334 45),Z6720,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R u84 Z177 84),Z3758,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u84 Z1017 84),Z4773,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1754,Z5602,Z1754,Z1754⟩,⟨(R u113 Z2550 113),(R (R Z6941 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z354,Z4050,Z354,Z354⟩,⟨Z1193,Z4926,Z1193,Z1193⟩,⟨Z1943,(R Z5823 u103 103),Z1943,Z1943⟩,⟨(R u56 Z2853 56),Z7311,(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨Z504,(R Z4223 u103 103),Z504,Z504⟩,⟨Z1368,Z5108,Z1368,Z1368⟩,⟨Z2179,(R (R Z6302 u16 16) u80 80),Z2179,Z2179⟩,⟨(R u127 Z3244 127),(R (R Z7466 u16 16) u80 80),(R u127 Z3244 127),(R u127 Z3244 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3572,(R Z7729 u64 64),(R u1 Z43 1)⟩,⟨(R Z745 u16 16),(R Z4595 u102 102),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1556 29),Z5293,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2397 45),(R (R Z6790 u16 16) u80 80),(R u45 Z2397 45),(R u45 Z2397 45)⟩⟩,⟨⟨(R u65 Z221 65),Z3854,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u84 Z1035 84),Z4827,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1815,Z5638,Z1815,Z1815⟩,⟨(R u49 Z2590 49),(R (R Z7073 u16 16) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z385,(R Z4088 u102 102),Z385,Z385⟩,⟨(R u84 Z1232 84),Z4979,(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨Z2000,Z6038,Z2000,Z2000⟩,⟨(R u113 Z2934 113),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z531,(R Z4386 u102 102),Z531,Z531⟩,⟨Z1407,Z5132,Z1407,Z1407⟩,⟨Z2209,Z6354,Z2209,Z2209⟩,⟨Z3321,Z7492,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3620,(R Z7758 u64 64),(R u1 Z90 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4652,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1628 u64 64),Z5527,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R (R Z2486 u80 80) u108 108),Z6831,(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩⟩,⟨⟨(R u86 Z285 86),Z3902,(R u86 Z285 86),(R u86 Z285 86)⟩,⟨(R u86 Z1127 86),(R Z4851 u103 103),(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨(R u44 Z1832 44),(R Z5708 u102 102),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u84 Z2664 84),(R Z7151 u64 64),(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨(R u65 Z434 65),Z4142,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1293 93),Z5005,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u56 Z2047 56),(R (R Z6110 u16 16) u80 80),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R (R Z2994 u124 124) u126 126),(R (R Z7430 u16 16) u80 80),(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨Z557,(R Z4433 u102 102),Z557,Z557⟩,⟨(R u60 Z1432 60),(R Z5160 u102 102),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u60 (R u44 Z2250 44) 60),Z6458,(R u60 (R u44 Z2250 44) 60),(R u60 (R u44 Z2250 44) 60)⟩,⟨Z3375,Z7597,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3679,Z7803,(R u65 Z128 65)⟩,⟨(R u86 Z927 86),Z4745,(R u86 Z927 86),(R u86 Z927 86)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5559 u103 103),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2515 113),Z6858,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z321,Z4006,Z321,Z321⟩,⟨Z1151,Z4883,Z1151,Z1151⟩,⟨Z1863,(R Z5754 u102 102),Z1863,Z1863⟩,⟨(R (R (R Z2781 u102 102) u120 120) u126 126),(R (R (R Z7201 u16 16) u64 64) u80 80),(R (R (R Z2781 u102 102) u120 120) u126 126),(R (R (R Z2781 u102 102) u120 120) u126 126)⟩⟩,⟨⟨Z479,Z4167,Z479,Z479⟩,⟨Z1341,Z5059,Z1341,Z1341⟩,⟨(R u109 Z2121 109),Z6194,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u60 Z3054 60),(R (R Z7448 u16 16) u80 80),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R u44 Z580 44),(R Z4483 u103 103),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R u29 Z1473 29),Z5236,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R (R u45 Z2312 45) u61 61),Z6570,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3455,Z7648,Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3524,Z7682,(R u65 Z30 65)⟩,⟨(R u109 (R u93 Z663 93) 109),(R Z4556 u102 102),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1506 29),(R Z5268 u102 102),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2338 45),(R (R Z6749 u16 16) u80 80),(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨(R u84 Z181 84),Z3763,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u84 Z1022 84),Z4778,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1762,Z5610,Z1762,Z1762⟩,⟨(R u113 Z2554 113),Z6976,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z360,Z4055,Z360,Z360⟩,⟨Z1198,Z4930,Z1198,Z1198⟩,⟨Z1948,(R (R Z5970 u16 16) u80 80),Z1948,Z1948⟩,⟨(R u56 Z2863 56),Z7354,(R u56 Z2863 56),(R u56 Z2863 56)⟩⟩,⟨⟨Z508,Z4228,Z508,Z508⟩,⟨Z1381,Z5116,Z1381,Z1381⟩,⟨(R Z2183 u108 108),(R (R Z6314 u16 16) u80 80),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u127 Z3255 127),(R (R Z7476 u16 16) u80 80),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3578,Z7735,(R u65 Z63 65)⟩,⟨Z750,(R Z4600 u102 102),Z750,Z750⟩,⟨(R u93 Z1580 93),Z5511,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u127 (R u109 Z2420 109) 127),Z6806,(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩⟩,⟨⟨(R u65 Z239 65),Z3861,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u84 Z1039 84),Z4831,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨(R u44 Z1820 44),Z5657,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u113 Z2604 113),(R (R Z7078 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z395,Z4095,Z395,Z395⟩,⟨(R u86 (R u84 Z1239 84) 86),(R Z4983 u103 103),(R u86 (R u84 Z1239 84) 86),(R u86 (R u84 Z1239 84) 86)⟩,⟨Z2032,Z6054,Z2032,Z2032⟩,⟨(R u62 (R u60 Z2947 60) 62),(R (R Z7415 u16 16) u80 80),(R u62 (R u60 Z2947 60) 62),(R u62 (R u60 Z2947 60) 62)⟩⟩,⟨⟨Z542,(R Z4392 u103 103),Z542,Z542⟩,⟨Z1411,(R Z5140 u103 103),Z1411,Z1411⟩,⟨Z2231,Z6386,Z2231,Z2231⟩,⟨Z3328,(R Z7530 u64 64),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3639,Z7770,(R u1 Z100 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4675,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1632 u16 16) u64 64),Z5535,(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R u49 Z2494 49),Z6843,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z300,Z3975,Z300,Z300⟩,⟨(R u86 Z1138 86),(R Z4859 u102 102),(R u86 Z1138 86),(R u86 Z1138 86)⟩,⟨(R u44 Z1836 44),Z5712,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R u113 Z2708 113),(R (R Z7173 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z447 65),Z4151,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1317,Z5014,Z1317,Z1317⟩,⟨(R (R (R Z2077 u102 102) u103 103) u120 120),Z6126,(R (R (R Z2077 u102 102) u103 103) u120 120),(R (R (R Z2077 u102 102) u103 103) u120 120)⟩,⟨(R (R Z2998 u124 124) u126 126),(R (R Z7434 u16 16) u80 80),(R (R Z2998 u124 124) u126 126),(R (R Z2998 u124 124) u126 126)⟩⟩,⟨⟨Z561,(R Z4438 u103 103),Z561,Z561⟩,⟨(R u84 Z1444 84),Z5173,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u60 (R u44 Z2254 44) 60),Z6486,(R u60 (R u44 Z2254 44) 60),(R u60 (R u44 Z2254 44) 60)⟩,⟨Z3392,Z7609,Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z141,Z3686,(R Z7811 u64 64),Z141⟩,⟨Z955,Z4755,Z955,Z955⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5567,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2519 113),(R Z6862 u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z331,(R Z4014 u102 102),Z331,Z331⟩,⟨Z1160,Z4907,Z1160,Z1160⟩,⟨(R Z1869 u108 108),(R Z5762 u103 103),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u56 Z2794 56),(R Z7291 u64 64),(R u56 Z2794 56),(R u56 Z2794 56)⟩⟩,⟨⟨Z488,Z4172,Z488,Z488⟩,⟨Z1347,Z5063,Z1347,Z1347⟩,⟨Z2136,(R (R Z6234 u16 16) u80 80),Z2136,Z2136⟩,⟨(R u60 Z3061 60),(R (R (R Z7452 u16 16) u64 64) u80 80),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z594,Z4495,Z594,Z594⟩,⟨(R (R u29 Z1483 29) u61 61),Z5240,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u109 Z2317 109),(R Z6598 u64 64),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3462,Z7652,Z3462,Z3462⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35798 ok35798)
