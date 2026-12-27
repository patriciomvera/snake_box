import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
private def s29050 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 3252619) (lf 155659) (lf 155659)) (node (lf 25841275035655) (lf 7896125281440327368728) (lf 25841275035655) (lf 25841275035655)) (node (lf 97926681115943859833552900) (lf 918834384776822838) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1892547) (lf 1044949473765752868) (lf 1892547) (lf 1892547))) (node (node (lf 83572078723204) (lf 963857187447791646) (lf 83572078723204) (lf 83572078723204)) (node (lf 91277957943850287122169870) (lf 864777998195752990) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8707854107422429315212) (lf 1062963869524000848) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 61030076637231) (lf 1044949475107930168) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 14161191059) (lf 100063880175670) (lf 14161191059) (lf 14161191059)) (node (lf 9002857885867424645268) (lf 6641611587432091074604) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 48934106488855) (lf 6051207673089068548108) (lf 48934106488855) (lf 48934106488855)) (node (lf 17248821441) (lf 9003074076237361938520) (lf 17248821441) (lf 17248821441))) (node (node (lf 3825410057) (lf 7822131139562495524888) (lf 3825410057) (lf 3825410057)) (node (lf 1548467) (lf 8265006131814288850990) (lf 1548467) (lf 1548467)) (node (lf 679963) (lf 1062977065341255700) (lf 679963) (lf 679963)) (lf 3391803))) (node (node (node (lf 7158066364012550996100) (lf 3539325) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 31339370061863) (lf 86866250760222) (lf 31339370061863) (lf 31339370061863)) (node (lf 1035945575395639430) (lf 918839882334961728) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15638241445) (lf 1153018272770555942) (lf 15638241445) (lf 15638241445))) (node (node (lf 11610988683) (lf 123158389325864) (lf 11610988683) (lf 11610988683)) (node (lf 3288719405) (lf 8265096195010743402526) (lf 3288719405) (lf 3288719405)) (node (lf 5436465225) (lf 1153003977105915912) (lf 5436465225) (lf 5436465225)) (node (lf 16577880275) (lf 1044943978355015748) (lf 16577880275) (lf 16577880275))) (node (node (lf 14295441557) (lf 107215269625920) (lf 14295441557) (lf 14295441557)) (node (lf 135801968418967) (lf 819749695013699628) (lf 135801968418967) (lf 135801968418967)) (node (lf 135804116164807) (lf 1062977064804384780) (lf 135804116164807) (lf 135804116164807)) (lf 3195149)) (node (node (lf 972878684850667656) (lf 6641602569237720039448) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 12685058221) (lf 95665833754670) (lf 12685058221) (lf 12685058221)) (node (lf 15101305045) (lf 1044936278686498838) (lf 15101305045) (lf 15101305045)) (lf 3457353))) (node (node (node (lf 13221601413) (lf 83567716098072) (lf 13221601413) (lf 13221601413)) (node (lf 11745452171) (lf 8264916051025648255006) (lf 11745452171) (lf 11745452171)) (node (lf 13758980235) (lf 954875276826345544) (lf 13758980235) (lf 13758980235)) (node (lf 16040911047) (lf 7231952435987167510576) (lf 16040911047) (lf 16040911047))) (node (node (lf 9961448981879698046982) (lf 1008900880973979692) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 7717969971) (lf 98960878764072) (lf 7717969971) (lf 7717969971)) (node (lf 14430134419) (lf 7231952413996934955016) (lf 14430134419) (lf 14430134419)) (node (lf 7986667575) (lf 9003074065242245660740) (lf 7986667575) (lf 7986667575))) (node (node (lf 84023517546404981246148614) (lf 1008918477656555596) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 31339772715033) (lf 7822338316140471222316) (lf 31339772715033) (lf 31339772715033)) (node (lf 53332287348809) (lf 1044936278149627918) (lf 53332287348809) (lf 53332287348809)) (lf 3522847)) (node (node (lf 122058542669974) (lf 7822203197156533583896) (lf 122058542669974) (lf 122058542669974)) (node (lf 1564855) (lf 8265006135112823734324) (lf 1564855) (lf 1564855)) (node (lf 1827031) (lf 1153040261929697302) (lf 1827031) (lf 1827031)) (lf 3391829))) (node (node (node (lf 11208302727) (lf 810734797835231262) (lf 11208302727) (lf 11208302727)) (node (lf 103915728511141) (lf 7896017198347805163550) (lf 103915728511141) (lf 103915728511141)) (node (lf 100344827939109294114897932) (lf 7896161338824648720460) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1941613) (lf 1062977067220303920) (lf 1941613) (lf 1941613))) (node (node (lf 14026924169) (lf 954862087988478004) (lf 14026924169) (lf 14026924169)) (node (lf 93091568025198314593222676) (lf 112155286896680) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 134704470319301) (lf 1153030365385375752) (lf 134704470319301) (lf 134704470319301)) (node (lf 206715971371064) (lf 9003074066341757288518) (lf 206715971371064) (lf 206715971371064))) (node (node (lf 118209782145159) (lf 116559172304980) (lf 118209782145159) (lf 118209782145159)) (node (lf 106115288703129) (lf 7822230230848925761582) (lf 106115288703129) (lf 106115288703129)) (node (lf 119311441764505) (lf 6051207677487115059220) (lf 119311441764505) (lf 119311441764505)) (lf 3457325)) (node (node (lf 1400995) (lf 8264961083723387158552) (lf 1400995) (lf 1400995)) (node (lf 1153027620231151792) (lf 98964368638004) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1013431976714764496) (lf 7231952429390097743908) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3318163)))) (node (node (node (node (lf 1204357) (lf 3449251) (lf 1204357) (lf 1204357)) (node (lf 88859811120682653817520134) (lf 963853888912998424) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1026937276964839618) (lf 918834387863830582) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 1925283) (lf 9002983975657512042532) (lf 1925283) (lf 1925283))) (node (node (lf 13624254603) (lf 89620801880094) (lf 13624254603) (lf 13624254603)) (node (lf 131403519221927) (lf 1008893184392626206) (lf 131403519221927) (lf 131403519221927)) (node (lf 61028331806735) (lf 5534689829625983565832) (lf 61028331806735) (lf 61028331806735)) (node (lf 131407344877742) (lf 8707836081472738623544) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 945853788350218387) (lf 918839882200670272) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 65424633159703) (lf 7822203208151649861676) (lf 65424633159703) (lf 65424633159703)) (node (lf 103367511432038939215151174) (lf 1044925282898968588) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3219847) (lf 1108015266275442796) (lf 3219847) (lf 3219847))) (node (node (lf 101715094462613) (lf 774702701744554008) (lf 101715094462613) (lf 101715094462613)) (node (lf 1466539) (lf 954858784151896110) (lf 1466539) (lf 1466539)) (node (lf 1810635) (lf 6789140491931134230550) (lf 1810635) (lf 1810635)) (lf 3473729))) (node (node (node (lf 4630585349) (lf 878288798956634136) (lf 4630585349) (lf 4630585349)) (node (lf 26940786647049) (lf 963857187447570462) (lf 26940786647049) (lf 26940786647049)) (node (lf 40136939708425) (lf 918839885421969472) (lf 40136939708425) (lf 40136939708425)) (node (lf 16443547845) (lf 8707691956389057855526) (lf 16443547845) (lf 16443547845))) (node (node (lf 13758472325) (lf 864785697394393132) (lf 13758472325) (lf 13758472325)) (node (lf 35737416605737) (lf 1008893186271871006) (lf 35737416605737) (lf 35737416605737)) (node (lf 6510223437) (lf 8707601867903835865096) (lf 6510223437) (lf 6510223437)) (node (lf 8389566549) (lf 1153030369411907652) (lf 8389566549) (lf 8389566549))) (node (node (lf 12147925125) (lf 10939383880) (lf 12147925125) (lf 12147925125)) (node (lf 9076653869361651925142) (lf 864785691287486508) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 135804116066455) (lf 6125057700878335901710) (lf 135804116066455) (lf 135804116066455)) (lf 3162383)) (node (node (lf 14832279693) (lf 7527046284777389129752) (lf 14832279693) (lf 14832279693)) (node (lf 4362592311) (lf 963865986091106350) (lf 4362592311) (lf 4362592311)) (node (lf 1810645) (lf 7305793441184017317910) (lf 1810645) (lf 1810645)) (lf 3440973))) (node (node (node (lf 7231862348606289805445) (lf 83568118751256) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 24741897609229) (lf 783713201413275678) (lf 24741897609229) (lf 24741897609229)) (node (lf 44535388921925) (lf 117653516173384) (lf 44535388921925) (lf 44535388921925)) (node (lf 15503777959) (lf 7305793455477668479024) (lf 15503777959) (lf 15503777959))) (node (node (lf 10671480971) (lf 107213927448620) (lf 10671480971) (lf 10671480971)) (node (lf 12282388627) (lf 864791188308672552) (lf 12282388627) (lf 12282388627)) (node (lf 64327135158341) (lf 8707691939896383438856) (lf 64327135158341) (lf 64327135158341)) (node (lf 16577781943) (lf 8707800060372300988486) (lf 16577781943) (lf 16577781943))) (node (node (lf 87421443301511) (lf 112158508154947) (lf 87421443301511) (lf 87421443301511)) (node (lf 35737953542169) (lf 963864884029276204) (lf 35737953542169) (lf 35737953542169)) (node (lf 48934106505241) (lf 1044942875219492878) (lf 48934106505241) (lf 48934106505241)) (lf 3195173)) (node (node (lf 6510092319) (lf 6715425574329711493144) (lf 6510092319) (lf 6510092319)) (node (lf 1581121) (lf 954862082686779444) (lf 1581121) (lf 1581121)) (node (lf 6510338137) (lf 140753058840598) (lf 6510338137) (lf 6510338137)) (lf 3539285))) (node (node (node (lf 13355835527) (lf 864777994370547742) (lf 13355835527) (lf 13355835527)) (node (lf 6936768500368374268044) (lf 819741998432305182) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 112713566560397) (lf 1008918475039309900) (lf 112713566560397) (lf 112713566560397)) (node (lf 68726792429613) (lf 140753059053616) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 14027202701) (lf 1008905279020490804) (lf 14027202701) (lf 14027202701)) (node (lf 103916265447589) (lf 8322089000) (lf 103916265447589) (lf 103916265447589)) (node (lf 119311307415701) (lf 9002947931467330224136) (lf 119311307415701) (lf 119311307415701)) (node (lf 14020088513050675216444) (lf 9002983999846767853648) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 7896026202252887867526) (lf 117656066375747) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 105565532897432) (lf 7084369475098456277038) (lf 105565532897432) (lf 105565532897432)) (node (lf 1008925627905638552) (lf 7305649324896429572116) (lf 1008925627905638552) (lf 1008925627905638552)) (lf 3408175)) (node (node (lf 24741763391493) (lf 864774696573861912) (lf 24741763391493) (lf 24741763391493)) (node (lf 581699) (lf 963869284625989684) (lf 581699) (lf 581699)) (node (lf 1153045214430691536) (lf 8707691955289546227748) (lf 1153045214430691536) (lf 1153045214430691536)) (lf 3473761)))) (node (node (node (node (lf 1204359) (lf 3187075) (lf 1204359) (lf 1204359)) (node (lf 819750800901554310) (lf 8265096191712208519192) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 8412670172895966150788) (lf 8265105215404137693238) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1876069) (lf 1108013062688784420) (lf 1876069) (lf 1876069))) (node (node (lf 909820592747806859) (lf 95668450738216) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 8781505959783715651750) (lf 7896125284738862252062) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 100949364644900102929465358) (lf 1044916486537379848) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7315529777) (lf 1099005864776204344) (lf 7315529777) (lf 7315529777))) (node (node (lf 10268876947) (lf 954868679756505152) (lf 10268876947) (lf 10268876947)) (node (lf 101717107957911) (lf 7084360466799689891884) (lf 101717107957911) (lf 101717107957911)) (node (lf 119311441748167) (lf 1044936278015410188) (lf 119311441748167) (lf 119311441748167)) (node (lf 3416479) (lf 140753864818804) (lf 3416479) (lf 3416479))) (node (node (lf 119309428007063) (lf 864774695634141208) (lf 119309428007063) (lf 119309428007063)) (node (lf 4362575917) (lf 918829986730311726) (lf 4362575917) (lf 4362575917)) (node (lf 122060556353738) (lf 1044925283570057238) (lf 122060556353738) (lf 122060556353738)) (lf 3227973))) (node (node (node (lf 4630683653) (lf 783715955561054232) (lf 4630683653) (lf 4630683653)) (node (lf 10920724719606218145800) (lf 6641602572536254922782) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 48933703852101) (lf 105561438404672) (lf 48933703852101) (lf 48933703852101)) (node (lf 1892455) (lf 8707755006783841157158) (lf 1892455) (lf 1892455))) (node (node (lf 11610988677) (lf 918828892922937388) (lf 11610988677) (lf 11610988677)) (node (lf 106114751783085) (lf 918828887084204072) (lf 106114751783085) (lf 106114751783085)) (node (lf 15034097868) (lf 1044926382142177288) (lf 15034097868) (lf 15034097868)) (node (lf 68727329169461) (lf 1044953873959813188) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1237015) (lf 123156241842248) (lf 1237015) (lf 1237015)) (node (lf 1515577) (lf 7896071249239915102252) (lf 1515577) (lf 1515577)) (node (lf 9076770979996205891734) (lf 7969732108252646506510) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3195157)) (node (node (lf 14765490316) (lf 8264916047727113371672) (lf 14765490316) (lf 14765490316)) (node (lf 4228309023) (lf 819754093462863924) (lf 4228309023) (lf 4228309023)) (node (lf 6510338127) (lf 1044943975268007958) (lf 6510338127) (lf 6510338127)) (lf 3359055))) (node (node (node (lf 1543626759) (lf 1008913529116033048) (lf 1543626759) (lf 1543626759)) (node (lf 59926403915789) (lf 8264925058224903012382) (lf 59926403915789) (lf 59926403915789)) (node (lf 59928820162573) (lf 1008922871206674504) (lf 59928820162573) (lf 59928820162573)) (node (lf 15638249700) (lf 1153029268558086192) (lf 15638249700) (lf 15638249700))) (node (node (lf 11745353871) (lf 1008901980485607470) (lf 11745353871) (lf 11745353871)) (node (lf 64324987412517) (lf 100063880069160) (lf 64324987412517) (lf 64324987412517)) (node (lf 102762974726248130400632900) (lf 8707745983091911983112) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7986913369) (lf 8707836089169320017990) (lf 7986913369) (lf 7986913369))) (node (node (lf 118207768879239) (lf 123156241842254) (lf 118207768879239) (lf 118207768879239)) (node (lf 3825639449) (lf 954857687324721196) (lf 3825639449) (lf 3825639449)) (node (lf 53332287332377) (lf 8781587005880947834894) (lf 53332287332377) (lf 53332287332377)) (lf 3211559)) (node (node (lf 1297089473536049176) (lf 810731501045317656) (lf 1297089473536049176) (lf 1297089473536049176)) (node (lf 11806208975238779568176) (lf 918833285265195060) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 123710025179345) (lf 8707610890496253411364) (lf 123710025179345) (lf 123710025179345)) (lf 3473751))) (node (node (node (lf 7305658333200028598407) (lf 107212987498526) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 8707709974640019669132) (lf 8264961087021922041886) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 114912724033677) (lf 117656066375758) (lf 114912724033677) (lf 114912724033677)) (node (lf 1067481769849749676) (lf 1153055656837546032) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 114361021612172) (lf 864791194952532022) (lf 114361021612172) (lf 114361021612172)) (node (lf 134702591025301) (lf 1008918473160097832) (lf 134702591025301) (lf 134702591025301)) (node (lf 9003002018649834406084) (lf 1153040260990173192) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 17249001695) (lf 140753059315792) (lf 17249001695) (lf 17249001695))) (node (node (lf 1677910037) (lf 711652306692849688) (lf 1677910037) (lf 1677910037)) (node (lf 499739) (lf 7896026214343152943150) (lf 499739) (lf 499739)) (node (lf 123159866671256) (lf 7969822183543728963604) (lf 123159866671256) (lf 123159866671256)) (lf 3391797)) (node (node (lf 99517413499013) (lf 864774699660869656) (lf 99517413499013) (lf 99517413499013)) (node (lf 1630403) (lf 864791189248278582) (lf 1630403) (lf 1630403)) (node (lf 106994141370981130044981282) (lf 7969876235535350530084) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3195235)))) (node (node (node (node (lf 1335435) (lf 3416479) (lf 1335435) (lf 1335435)) (node (lf 8486322024707295297670) (lf 1008889887736987672) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 98531217821735768159698950) (lf 954868679756546112) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 6778560549) (lf 7231916401692590342182) (lf 6778560549) (lf 6778560549))) (node (node (lf 9887797121270128132100) (lf 112161125400616) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 8781505959233624260750) (lf 963857187447881758) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 44535523156041) (lf 7305586267904576503816) (lf 44535523156041) (lf 44535523156041)) (node (lf 202317522141232) (lf 1153051259327840312) (lf 202317522141232) (lf 202317522141232))) (node (node (lf 14295408787) (lf 1008911876090257472) (lf 14295408787) (lf 14295408787)) (node (lf 101717107859607) (lf 7822230229749414133804) (lf 101717107859607) (lf 101717107859607)) (node (lf 122610110881943) (lf 7969885229540465754124) (lf 122610110881943) (lf 122610110881943)) (lf 3383707)) (node (node (lf 119309428007049) (lf 963853888912687128) (lf 119309428007049) (lf 119309428007049)) (node (lf 8389107757) (lf 918829989817319470) (lf 8389107757) (lf 8389107757)) (node (lf 8389402717) (lf 1044931880639922198) (lf 8389402717) (lf 8389402717)) (lf 3227975))) (node (node (node (lf 11074084997) (lf 864774695634100248) (lf 11074084997) (lf 11074084997)) (node (lf 7181033515) (lf 7527046288075924013086) (lf 7181033515) (lf 7181033515)) (node (lf 12101460473106039095364) (lf 8265105220901695832128) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 16577798375) (lf 1062977066549215270) (lf 16577798375) (lf 16577798375))) (node (node (lf 25840603750411) (lf 954857684640227372) (lf 25840603750411) (lf 25840603750411)) (node (lf 105564995961004) (lf 864786790262095912) (lf 105564995961004) (lf 105564995961004)) (node (lf 14430150867) (lf 7305703361494888349704) (lf 14430150867) (lf 14430150867)) (node (lf 134706416484532) (lf 1062977068562481220) (lf 134706416484532) (lf 134706416484532))) (node (node (lf 47832447000599) (lf 13087244360) (lf 47832447000599) (lf 47832447000599)) (node (lf 3825655861) (lf 94563235069996) (lf 3825655861) (lf 3825655861)) (node (lf 53332287348821) (lf 7969786151448175050766) (lf 53332287348821) (lf 53332287348821)) (lf 3277079)) (node (node (lf 4228112399) (lf 7084333434206809341976) (lf 4228112399) (lf 4228112399)) (node (lf 12953575583) (lf 7527136372163099492404) (lf 12953575583) (lf 12953575583)) (node (lf 6375989279) (lf 1044953870872805398) (lf 6375989279) (lf 6375989279)) (lf 3490127))) (node (node (node (lf 4764917767) (lf 774708756708950046) (lf 4764917767) (lf 4764917767)) (node (lf 90673421238057828838834188) (lf 810734799177547806) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 100344237589254090412032012) (lf 123153624596552) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15906726091) (lf 1044953872617635888) (lf 15906726091) (lf 15906726091))) (node (node (lf 9597722761) (lf 864790088998453300) (lf 9597722761) (lf 9597722761)) (node (lf 93089501971846011145191444) (lf 954868679756480552) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 102762974726246480931749908) (lf 1044943974328483848) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 206716105818200) (lf 1071984267951456326) (lf 206716105818200) (lf 206716105818200))) (node (node (lf 118209782145171) (lf 963886874261880899) (lf 118209782145171) (lf 118209782145171)) (node (lf 3825541145) (lf 7084360467899201519662) (lf 3825541145) (lf 3825541145)) (node (lf 6510288969) (lf 140753058775054) (lf 6510288969) (lf 6510288969)) (lf 3375401)) (node (node (lf 352291) (lf 810731504132325400) (lf 352291) (lf 352291)) (node (lf 141300197728433) (lf 918833288352202804) (lf 141300197728433) (lf 141300197728433)) (node (lf 141302345474265) (lf 7969786163542802956324) (lf 141302345474265) (lf 141302345474265)) (lf 3391835))) (node (node (node (lf 9740061028098481635332) (lf 89620801503262) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 61026049777679) (lf 864777995108745246) (lf 61026049777679) (lf 61026049777679)) (node (lf 8707854109071898132676) (lf 1008922873085821012) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1957999) (lf 1153029269094957112) (lf 1957999) (lf 1957999))) (node (node (lf 1543675923) (lf 954863182198366262) (lf 1543675923) (lf 1543675923)) (node (lf 9002857885867424759972) (lf 116556554731560) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9003002017000365523092) (lf 140753058725896) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 140753999085758) (lf 1071984269159415896) (lf 140753999085758) (lf 140753999085758))) (node (node (lf 5972893719) (lf 7084261376612771282968) (lf 5972893719) (lf 5972893719)) (node (lf 417835) (lf 7527136368864564609070) (lf 417835) (lf 417835)) (node (lf 761883) (lf 1044943975133790228) (lf 761883) (lf 761883)) (lf 3359031)) (node (node (lf 1026919682161262724) (lf 1008889885857742872) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 46734412161093) (lf 918834384642572342) (lf 46734412161093) (lf 46734412161093)) (node (lf 1876163) (lf 1044943976207532068) (lf 1876163) (lf 1876163)) (lf 3408241))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3375481) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 56628003282983) (lf 8265060162915189489688) (lf 56628003282983) (lf 56628003282983)) (node (lf 125908377247941) (lf 7822338321638029361206) (lf 125908377247941) (lf 125908377247941)) (node (lf 1892515) (lf 1044953871812329508) (lf 1892515) (lf 1892515))) (node (node (lf 1006739467) (lf 1008895937332641822) (lf 1006739467) (lf 1006739467)) (node (lf 91277957943850287122137102) (lf 918821190503039006) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 8707854109071898083468) (lf 127557845344344) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 61029808201775) (lf 8707800052675719594040) (lf 61029808201775) (lf 61029808201775))) (node (node (lf 12013723795) (lf 105564055601216) (lf 12013723795) (lf 12013723795)) (node (lf 1499191) (lf 7084333445201925619756) (lf 1499191) (lf 1499191)) (node (lf 65426915254295) (lf 7231862344203410636812) (lf 65426915254295) (lf 65426915254295)) (node (lf 17248813248) (lf 1153055659521900632) (lf 17248813248) (lf 17248813248))) (node (node (lf 5972893705) (lf 7895918115857467949080) (lf 5972893705) (lf 5972893705)) (node (lf 1548459) (lf 864786794288775214) (lf 1548459) (lf 1548459)) (node (lf 104576584825608356753915930) (lf 1071984264596013076) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3375425))) (node (node (node (lf 872488965) (lf 3383707) (lf 872488965) (lf 872488965)) (node (lf 26940786663433) (lf 918821190502776862) (lf 26940786663433) (lf 26940786663433)) (node (lf 1035945575395639430) (lf 7822338327135587500096) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16443613413) (lf 7231952430489609371686) (lf 16443613413) (lf 16443613413))) (node (node (lf 13758472331) (lf 10939760680) (lf 13758472331) (lf 13758472331)) (node (lf 35737416622121) (lf 954849990743326750) (lf 35737416622121) (lf 35737416622121)) (node (lf 6510223439) (lf 7305649318299359805448) (lf 6510223439) (lf 6510223439)) (node (lf 16577880243) (lf 8707755023276515573828) (lf 16577880243) (lf 16577880243))) (node (node (lf 99516071190661) (lf 112155286896707) (lf 99516071190661) (lf 99516071190661)) (node (lf 135801968320663) (lf 7527091331768779194412) (lf 135801968320663) (lf 135801968320663)) (node (lf 118211661586583) (lf 140753058758668) (lf 118211661586583) (lf 118211661586583)) (lf 3244301)) (node (node (lf 972878684850651272) (lf 6715389545532692463640) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1548469) (lf 7896161322331974303790) (lf 1548469) (lf 1548469)) (node (lf 15101305037) (lf 8707691947592964833302) (lf 15101305037) (lf 15101305037)) (lf 3539273))) (node (node (node (lf 11074183301) (lf 918823944382414872) (lf 11074183301) (lf 11074183301)) (node (lf 15772016811) (lf 774706005648179230) (lf 15772016811) (lf 15772016811)) (node (lf 15772246155) (lf 963882476215304264) (lf 15772246155) (lf 15772246155)) (node (lf 16040911015) (lf 1044936280431329328) (lf 16040911015) (lf 16040911015))) (node (node (lf 9961593097067773902854) (lf 1008913530458210348) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 12282405043) (lf 954862082686615592) (lf 12282405043) (lf 12282405043)) (node (lf 8929188018558074372242) (lf 7305739390291907379208) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16577880279) (lf 1153051260133146692) (lf 16577880279) (lf 16577880279))) (node (node (lf 87421443301523) (lf 1008918473160097859) (lf 87421443301523) (lf 87421443301523)) (node (lf 3825655849) (lf 7896125292435443646508) (lf 3825655849) (lf 3825655849)) (node (lf 6510288983) (lf 9002839848374808018958) (lf 6510288983) (lf 6510288983)) (lf 3178785)) (node (node (lf 122058542669966) (lf 7895990173451506008088) (lf 122058542669966) (lf 122058542669966)) (node (lf 12819226783) (lf 864790092823658548) (lf 12819226783) (lf 12819226783)) (node (lf 14967038111) (lf 1062977065475473430) (lf 14967038111) (lf 14967038111)) (lf 3424597))) (node (node (node (lf 13355786375) (lf 810737553727979550) (lf 13355786375) (lf 13355786375)) (node (lf 97318390243469) (lf 8264952079822667284510) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912724082885) (lf 8265096220299510841420) (lf 114912724082885) (lf 114912724082885)) (node (lf 8389501005) (lf 1071984266475061296) (lf 8389501005) (lf 8389501005))) (node (node (lf 14027202703) (lf 954862082686738484) (lf 14027202703) (lf 14027202703)) (node (lf 101716973740197) (lf 5235081256) (lf 101716973740197) (lf 101716973740197)) (node (lf 117112149942421) (lf 7969930263337716285448) (lf 117112149942421) (lf 117112149942421)) (node (lf 1024123) (lf 1153051260267364422) (lf 1024123) (lf 1024123))) (node (node (lf 6715326495144419672198) (lf 116556554731587) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 105565532897460) (lf 7896017207143898185774) (lf 105565532897460) (lf 105565532897460)) (node (lf 123709622509721) (lf 7969669061156398088212) (lf 123709622509721) (lf 123709622509721)) (lf 3506477)) (node (node (lf 1466531) (lf 819738703387082776) (lf 1466531) (lf 1466531)) (node (lf 1153027620231119024) (lf 7896161325630509187124) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1153045214564942040) (lf 7305739405685070168100) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3375457)))) (node (node (node (node (lf 1335429) (lf 3473785) (lf 1335429) (lf 1335429)) (node (lf 88859811120685952352403462) (lf 1008889885857792024) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 954875284410613892) (lf 1008906378532208694) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1990851) (lf 1062977066414997540) (lf 1990851) (lf 1990851))) (node (node (lf 11476787339) (lf 86869740642334) (lf 11476787339) (lf 11476787339)) (node (lf 131403384971407) (lf 86869740683294) (lf 131403384971407) (lf 131403384971407)) (node (lf 100949364644900102929465414) (lf 6789068426640514777096) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7449976913) (lf 9002983986652628320312) (lf 7449976913) (lf 7449976913))) (node (node (lf 1220629) (lf 918841539252813888) (lf 1220629) (lf 1220629)) (node (lf 93694038668630720082395158) (lf 7895990184446622285868) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 103366625961301253300994070) (lf 8707601870102859120652) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 3227907) (lf 140753327947884) (lf 3227907) (lf 3227907))) (node (node (lf 119307280507029) (lf 783709901133512728) (lf 119307280507029) (lf 119307280507029)) (node (lf 104466222563498) (lf 963865983540854830) (lf 104466222563498) (lf 104466222563498)) (node (lf 1827027) (lf 7231862349700968775702) (lf 1827027) (lf 1827027)) (lf 3522881))) (node (node (node (lf 1409392645) (lf 89620398538776) (lf 1409392645) (lf 1409392645)) (node (lf 31338833158153) (lf 1008893184392364062) (lf 31338833158153) (lf 31338833158153)) (node (lf 48933703852103) (lf 954868679756595264) (lf 48933703852103) (lf 48933703852103)) (node (lf 16443547813) (lf 1153022670817132582) (lf 16443547813) (lf 16443547813))) (node (node (lf 1417357) (lf 864785690951942188) (lf 1417357) (lf 1417357)) (node (lf 3288703017) (lf 783720896249823272) (lf 3288703017) (lf 3288703017)) (node (lf 6510223433) (lf 1153011673687425032) (lf 6510223433) (lf 6510223433)) (node (lf 8389566517) (lf 1044949475913236548) (lf 8389566517) (lf 8389566517))) (node (node (lf 14295408773) (lf 5235081283) (lf 14295408773) (lf 14295408773)) (node (lf 9076626847213796245654) (lf 7527136367765052981292) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9076798002144061571270) (lf 6789140487533087719438) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3211535)) (node (node (lf 12617678988) (lf 774702704026288152) (lf 12617678988) (lf 12617678988)) (node (lf 4362592303) (lf 1008901982364893230) (lf 4362592303) (lf 4362592303)) (node (lf 1810637) (lf 1044942875756363798) (lf 1810637) (lf 1810637)) (lf 3457357))) (node (node (node (lf 1543577607) (lf 954846689523949592) (lf 1543577607) (lf 1543577607)) (node (lf 26941055082509) (lf 7527055295275178770462) (lf 26941055082509) (lf 26941055082509)) (node (lf 59928551710789) (lf 123151745400904) (lf 59928551710789) (lf 59928551710789)) (node (lf 15638249700) (lf 7969876242132420296752) (lf 15638249700) (lf 15638249700))) (node (node (lf 11745222795) (lf 864786796906020910) (lf 11745222795) (lf 11745222795)) (node (lf 8929043885775664726162) (lf 100060390408232) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 46734814781461) (lf 1153022668803866632) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577650871) (lf 8781587036667273412678) (lf 16577650871) (lf 16577650871))) (node (node (lf 100615985504407) (lf 112163273277516) (lf 100615985504407) (lf 100615985504407)) (node (lf 4362543157) (lf 1008900880974069804) (lf 4362543157) (lf 4362543157)) (node (lf 5973401625) (lf 1044943974731137038) (lf 5973401625) (lf 5973401625)) (lf 3227941)) (node (node (lf 6510092313) (lf 7084360455804573614104) (lf 6510092313) (lf 6510092313)) (node (lf 4362592313) (lf 963869282075738164) (lf 4362592313) (lf 4362592313)) (node (lf 6510321745) (lf 7305658340891777351716) (lf 6510321745) (lf 6510321745)) (lf 3359063))) (node (node (node (lf 11208417415) (lf 878307491057238046) (lf 11208417415) (lf 11208417415)) (node (lf 8707709976289488486564) (lf 7527091324072197799966) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 130305886871693) (lf 963886874261880910) (lf 130305886871693) (lf 130305886871693)) (node (lf 68726792233005) (lf 9003074054247129382960) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 14027202697) (lf 1008913530995081268) (lf 14027202697) (lf 14027202697)) (node (lf 103916265447573) (lf 112155421147176) (lf 103916265447573) (lf 103916265447573)) (node (lf 134704738771093) (lf 1044953869933281288) (lf 134704738771093) (lf 134704738771093)) (node (lf 14020088513050138345532) (lf 1062977069367787600) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 7896026205551489900678) (lf 123156242071648) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 105565532881048) (lf 819750794525327406) (lf 105565532881048) (lf 105565532881048)) (node (lf 1008925627905638552) (lf 7969732111551181389844) (lf 1008925627905638552) (lf 1008925627905638552)) (lf 3506479)) (node (node (lf 55528357437477) (lf 7822284261949826400280) (lf 55528357437477) (lf 55528357437477)) (node (lf 614467) (lf 1008905280899776564) (lf 614467) (lf 614467)) (node (lf 843877) (lf 9002839860469435924516) (lf 843877) (lf 843877)) (lf 3490145)))) (node (node (node (node (lf 1335431) (lf 3219847) (lf 1335431) (lf 1335431)) (node (lf 1035927981531652258) (lf 954846692208443416) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 47834058006599) (lf 1008906380411404342) (lf 47834058006599) (lf 47834058006599)) (node (lf 7315693637) (lf 140753058955300) (lf 7315693637) (lf 7315693637))) (node (node (lf 1155085) (lf 98966985670696) (lf 1155085) (lf 1155085)) (node (lf 8781442908838841073806) (lf 8265060166213724373022) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 100949364644900102929432590) (lf 1153002877594271752) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 202317522370640) (lf 1108013064030961720) (lf 202317522370640) (lf 202317522370640))) (node (node (lf 99516071190675) (lf 954870336271843392) (lf 99516071190675) (lf 99516071190675)) (node (lf 135802102669491) (lf 810742495758942252) (lf 135802102669491) (lf 135802102669491)) (node (lf 135804250415315) (lf 1153022669072302092) (lf 135804250415315) (lf 135804250415315)) (node (lf 3449251) (lf 1153052362329145452) (lf 3449251) (lf 3449251))) (node (node (lf 101715094446217) (lf 83567715876888) (lf 101715094446217) (lf 101715094446217)) (node (lf 8389140541) (lf 7822338317239982850094) (lf 8389140541) (lf 8389140541)) (node (lf 1810525) (lf 8707601875600417259542) (lf 1810525) (lf 1810525)) (lf 3260741))) (node (node (node (lf 4630814725) (lf 810737553325326360) (lf 4630814725) (lf 4630814725)) (node (lf 1400875) (lf 6715389548831227346974) (lf 1400875) (lf 1400875)) (node (lf 44535120437257) (lf 7896161332227578953792) (lf 44535120437257) (lf 44535120437257)) (node (lf 7986798631) (lf 1044949473899970598) (lf 7986798631) (lf 7986798631))) (node (node (lf 13758472325) (lf 918828887084392492) (lf 13758472325) (lf 13758472325)) (node (lf 11879702701) (lf 963864884028997672) (lf 11879702701) (lf 11879702701)) (node (lf 1728595) (lf 8707610875103090622472) (lf 1728595) (lf 1728595)) (node (lf 134705544077493) (lf 8707836088069808390212) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 47830433718291) (lf 123151745351747) (lf 47830433718291) (lf 47830433718291)) (node (lf 35737953558581) (lf 8265006130714777223212) (lf 35737953558581) (lf 35737953558581)) (node (lf 9076798002144061472918) (lf 1044925283033186318) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3277077)) (node (node (lf 120958896734348) (lf 774702707113295896) (lf 120958896734348) (lf 120958896734348)) (node (lf 4228243487) (lf 8264961099116549947444) (lf 4228243487) (lf 4228243487)) (node (lf 6510338079) (lf 7969930271034297679894) (lf 6510338079) (lf 6510338079)) (lf 3408207))) (node (node (node (lf 2617368583) (lf 89620399226904) (lf 2617368583) (lf 2617368583)) (node (lf 90673421238059478307651620) (lf 783713204902936606) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 59929625468997) (lf 116556554731592) (lf 59929625468997) (lf 59929625468997)) (node (lf 1908966) (lf 1044943977012838448) (lf 1908966) (lf 1908966))) (node (node (lf 96217938911371) (lf 1008913530592428078) (lf 96217938911371) (lf 96217938911371)) (node (lf 31339638464533) (lf 105557948629032) (lf 31339638464533) (lf 31339638464533)) (node (lf 102762089264516544363790356) (lf 9002893888271801679880) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 7986913337) (lf 9076770970644182138950) (lf 7986913337) (lf 7986913337))) (node (node (lf 118209782161559) (lf 123151745400899) (lf 118209782161559) (lf 118209782161559)) (node (lf 35737953443865) (lf 963864886579478572) (lf 35737953443865) (lf 35737953443865)) (node (lf 5973385289) (lf 1044953870335934478) (lf 5973385289) (lf 5973385289)) (lf 3227943)) (node (node (lf 158336117375000) (lf 7822230218754297856024) (lf 158336117375000) (lf 158336117375000)) (node (lf 141300197744825) (lf 7822338320538517733428) (lf 141300197744825) (lf 141300197744825)) (node (lf 141302345490649) (lf 1153012775078117412) (lf 141302345490649) (lf 141302345490649)) (lf 3490135))) (node (node (node (lf 1122313) (lf 918823944785068062) (lf 1122313) (lf 1122313)) (node (lf 8707709976289488437388) (lf 819742001921966110) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 130306960629957) (lf 123153624596558) (lf 130306960629957) (lf 130306960629957)) (node (lf 130307833036972) (lf 7305793459875714990136) (lf 130307833036972) (lf 130307833036972))) (node (node (lf 114361021612168) (lf 100066497462326) (lf 114361021612168) (lf 114361021612168)) (node (lf 103915996881045) (lf 112158508154920) (lf 103915996881045) (lf 103915996881045)) (node (lf 8117540287063797563540) (lf 1062977064535949320) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 17249001663) (lf 9003074071839315427408) (lf 17249001663) (lf 17249001663))) (node (node (lf 13745439023113) (lf 6346391613663047041048) (lf 13745439023113) (lf 13745439023113)) (node (lf 1007677) (lf 8264961095818015064110) (lf 1007677) (lf 1007677)) (node (lf 778333) (lf 1153022669609173012) (lf 778333) (lf 778333)) (lf 3424565)) (node (node (lf 810742502000967812) (lf 918817891968155672) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1663171) (lf 7822284278442500816950) (lf 1663171) (lf 1663171)) (node (lf 1892581) (lf 1044942876695887908) (lf 1892581) (lf 1892581)) (lf 3309923)))) (node (node (node (node (lf 1597579) (lf 3441021) (lf 1597579) (lf 1597579)) (node (lf 26940786663461) (lf 810734797835272222) (lf 26940786663461) (lf 26940786663461)) (node (lf 126458200121538) (lf 963875879145504832) (lf 126458200121538) (lf 126458200121538)) (node (lf 15906709733) (lf 7969786164642314584102) (lf 15906709733) (lf 15906709733))) (node (node (lf 1155211) (lf 10939383848) (lf 1155211) (lf 1155211)) (node (lf 1450033) (lf 1008893184392675358) (lf 1450033) (lf 1450033)) (node (lf 53331750412365) (lf 7969669054559328321544) (lf 53331750412365) (lf 53331750412365)) (node (lf 202317387923504) (lf 1153055657374416952) (lf 202317387923504) (lf 202317387923504))) (node (node (lf 117110136283283) (lf 1008913531800387648) (lf 117110136283283) (lf 117110136283283)) (node (lf 135802102669479) (lf 7896017206044386557996) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804250415303) (lf 1044943974596919308) (lf 135804250415303) (lf 135804250415303)) (lf 3211529)) (node (node (lf 828746454143238280) (lf 1008889885857480728) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12953559221) (lf 954858784151945262) (lf 12953559221) (lf 12953559221)) (node (lf 6241820749) (lf 9002803823975835500566) (lf 6241820749) (lf 6241820749)) (lf 3375433))) (node (node (node (lf 13221568645) (lf 864780748853870616) (lf 13221568645) (lf 13221568645)) (node (lf 11745468587) (lf 774706002561171486) (lf 11745468587) (lf 11745468587)) (node (lf 1663051) (lf 963875881695756352) (lf 1663051) (lf 1663051)) (node (lf 15638257863) (lf 1099005863568244774) (lf 15638257863) (lf 15638257863))) (node (node (lf 25840603750407) (lf 963864884029186092) (lf 25840603750407) (lf 25840603750407)) (node (lf 1466419) (lf 1008901980485435432) (lf 1466419) (lf 1466419)) (node (lf 16309199059) (lf 7969786148149640167432) (lf 16309199059) (lf 16309199059)) (node (lf 1103514964915290292) (lf 1071984267817238596) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 47832447049751) (lf 112163272900684) (lf 47832447049751) (lf 47832447049751)) (node (lf 35737953558569) (lf 954857684640268332) (lf 35737953558569) (lf 35737953558569)) (node (lf 48934106603593) (lf 1044931880103051278) (lf 48934106603593) (lf 48934106603593)) (lf 3359007)) (node (node (lf 86441664369572064459407374) (lf 783709902878392344) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1581247) (lf 864790089736650804) (lf 1581247) (lf 1581247)) (node (lf 15101321431) (lf 8781623039076013375510) (lf 15101321431) (lf 15101321431)) (lf 3539279))) (node (node (node (lf 4765048839) (lf 774706001822973982) (lf 4765048839) (lf 4765048839)) (node (lf 90673421238059478307602444) (lf 7527082316872943042590) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 100344827885064449117683724) (lf 963882476215320652) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16040943819) (lf 8707836077074692112432) (lf 16040943819) (lf 16040943819))) (node (node (lf 11879440525) (lf 878307492533633076) (lf 11879440525) (lf 11879440525)) (node (lf 93091568025198314593337380) (lf 963875879145439272) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 102762974726248130400518164) (lf 8707754990291166740488) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 206716105818168) (lf 1099005865715728454) (lf 206716105818168) (lf 206716105818168))) (node (node (lf 100615985488007) (lf 1008922875703066708) (lf 100615985488007) (lf 100615985488007)) (node (lf 106115288719541) (lf 810743595270570030) (lf 106115288719541) (lf 106115288719541)) (node (lf 6510288921) (lf 8781713106670514438158) (lf 6510288921) (lf 6510288921)) (lf 3457321)) (node (node (lf 417827) (lf 7084369463003828371480) (lf 417827) (lf 417827)) (node (lf 141300197695665) (lf 954862082686828596) (lf 141300197695665) (lf 141300197695665)) (node (lf 141302345474257) (lf 1044931881579446308) (lf 141302345474257) (lf 141302345474257)) (lf 3440987))) (node (node (node (lf 9740205143286557491204) (lf 86866653634590) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 91276186993368266130636814) (lf 7822284265248361283614) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 8117504253868195217548) (lf 1008923972597448790) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7449960495) (lf 7674737348549831868472) (lf 7449960495) (lf 7449960495))) (node (node (lf 5570224147) (lf 963870386754863158) (lf 5570224147) (lf 5570224147)) (node (lf 9002857885867424759956) (lf 1008923970718318632) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9003002018649834291348) (lf 9003074032256896827400) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 140753998954686) (lf 1099005866923688024) (lf 140753998954686) (lf 140753998954686))) (node (node (lf 1677893641) (lf 711652308840333336) (lf 1677893641) (lf 1677893641)) (node (lf 1007667) (lf 864786791201767470) (lf 1007667) (lf 1007667)) (node (lf 778323) (lf 7969930269934786052116) (lf 778323) (lf 778323)) (lf 3408183)) (node (node (lf 8412526040113556504708) (lf 83571205799960) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 55531042086981) (lf 100060793208886) (lf 55531042086981) (lf 55531042086981)) (node (lf 1876131) (lf 8707755005684329529380) (lf 1876131) (lf 1876131)) (lf 3457393))))) (node (node (node (node (node (lf 1106053) (lf 3408249) (lf 1106053) (lf 1106053)) (node (lf 88858040197222780681601030) (lf 918817895189413912) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 117111747289221) (lf 7896125297933001785398) (lf 117111747289221) (lf 117111747289221)) (node (lf 1990891) (lf 8707836070477622345764) (lf 1990891) (lf 1990891))) (node (node (lf 9597722763) (lf 1008893184392585246) (lf 9597722763) (lf 9597722763)) (node (lf 105015240155303) (lf 86866653675550) (lf 105015240155303) (lf 105015240155303)) (node (lf 61028331806791) (lf 1099008059705819244) (lf 61028331806791) (lf 61028331806791)) (node (lf 16040943791) (lf 9002947957855609290808) (lf 16040943791) (lf 16040943791))) (node (node (lf 14161207443) (lf 105557948653632) (lf 14161207443) (lf 14161207443)) (node (lf 31339772698647) (lf 783720897994670124) (lf 31339772698647) (lf 31339772698647)) (node (lf 65426781003799) (lf 7305649320498383061004) (lf 65426781003799) (lf 65426781003799)) (node (lf 3162371) (lf 1071986469256413292) (lf 3162371) (lf 3162371))) (node (node (lf 5973155865) (lf 8264852997332330070040) (lf 5973155865) (lf 5973155865)) (node (lf 1564851) (lf 918829986596061230) (lf 1564851) (lf 1564851)) (node (lf 1827037) (lf 9003074038853966594068) (lf 1827037) (lf 1827037)) (lf 3408193))) (node (node (node (lf 1409359877) (lf 734173610880778264) (lf 1409359877) (lf 1409359877)) (node (lf 31338833174537) (lf 86866653413406) (lf 31338833174537) (lf 31338833174537)) (node (lf 44535120453701) (lf 7896125303430559924288) (lf 44535120453701) (lf 44535120453701)) (node (lf 15906676933) (lf 7969822193439333613606) (lf 15906676933) (lf 15906676933))) (node (node (lf 1155205) (lf 810742495423397932) (lf 1155205) (lf 1155205)) (node (lf 3288719401) (lf 8265105202209998159902) (lf 3288719401) (lf 3288719401)) (node (lf 53331750395977) (lf 7969732104954111623176) (lf 53331750395977) (lf 53331750395977)) (node (lf 16309182643) (lf 9002902928456405270596) (lf 16309182643) (lf 16309182643))) (node (node (lf 117108257235077) (lf 112163272884296) (lf 117108257235077) (lf 117108257235077)) (node (lf 7010591510958326464662) (lf 7822239236948668891180) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135804116164759) (lf 6051198666989325418510) (lf 135804116164759) (lf 135804116164759)) (lf 3260685)) (node (node (lf 253979) (lf 7084324427007554584600) (lf 253979) (lf 253979)) (node (lf 1548461) (lf 8265096203806836424750) (lf 1548461) (lf 1548461)) (node (lf 1843421) (lf 9002839852772854530070) (lf 1843421) (lf 1843421)) (lf 3375437))) (node (node (node (lf 13221666949) (lf 918817891968114712) (lf 13221666949) (lf 13221666949)) (node (lf 8633859947400709554314) (lf 6641611579735509680158) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1053954476615417994) (lf 1008918473160097864) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16577781959) (lf 9002839867066505691184) (lf 16577781959) (lf 16577781959))) (node (node (lf 9961593105863866925062) (lf 94568939749420) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 12148170899) (lf 1008905279020367912) (lf 12148170899) (lf 12148170899)) (node (lf 1744981) (lf 7969822176946659196936) (lf 1744981) (lf 1744981)) (node (lf 16577880247) (lf 7969930297422576746566) (lf 16577880247) (lf 16577880247))) (node (node (lf 100615582834835) (lf 1008918479804039244) (lf 100615582834835) (lf 100615582834835)) (node (lf 3825655833) (lf 8265060173910305767468) (lf 3825655833) (lf 3825655833)) (node (lf 53332287348761) (lf 1153022669206519822) (lf 53332287348761) (lf 53332287348761)) (lf 3277089)) (node (node (lf 4362330137) (lf 8264925054926368129048) (lf 4362330137) (lf 4362330137)) (node (lf 1564847) (lf 918833285130944564) (lf 1564847) (lf 1564847)) (node (lf 1826975) (lf 1099005862494502934) (lf 1826975) (lf 1826975)) (lf 3473749))) (node (node (node (lf 10134610055) (lf 810734798842003486) (lf 10134610055) (lf 10134610055)) (node (lf 130304007577765) (lf 810734802667208734) (lf 130304007577765) (lf 130304007577765)) (node (lf 114912724082829) (lf 954875279510765644) (lf 114912724082829) (lf 114912724082829)) (node (lf 8389500973) (lf 1099005864239333424) (lf 8389500973) (lf 8389500973))) (node (node (lf 11879424137) (lf 963869282075697204) (lf 11879424137) (lf 11879424137)) (node (lf 101716973740181) (lf 116553870278696) (lf 101716973740181) (lf 101716973740181)) (node (lf 121510599237781) (lf 1044949471886704648) (lf 121510599237781) (lf 121510599237781)) (node (lf 14020088513050675347548) (lf 1044953874765119568) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 7895918115861830975622) (lf 1008923970718318659) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 864792845495992472) (lf 8264952088618760306734) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 123709622493337) (lf 1153003977911222292) (lf 123709622493337) (lf 123709622493337)) (lf 3522861)) (node (node (lf 1351717) (lf 864774696171208728) (lf 1351717) (lf 1351717)) (node (lf 1153027620096901296) (lf 8265096207105371308084) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 1153045214564942032) (lf 7969822192339821985828) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3408225)))) (node (node (node (node (lf 1597573) (lf 3506553) (lf 1597573) (lf 1597573)) (node (lf 100617059360903) (lf 83571205849112) (lf 100617059360903) (lf 100617059360903)) (node (lf 1026932878448541828) (lf 100063880265782) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1990819) (lf 1071984265669754916) (lf 1990819) (lf 1990819))) (node (node (lf 13624270987) (lf 107212987924510) (lf 13624270987) (lf 13624270987)) (node (lf 131403384938639) (lf 918821190637289502) (lf 131403384938639) (lf 131403384938639)) (node (lf 100948774286038799349235726) (lf 7305577260705321746440) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 7449976881) (lf 1062977067757174840) (lf 7449976881) (lf 7449976881))) (node (node (lf 46732801155093) (lf 105564055650368) (lf 46732801155093) (lf 46732801155093)) (node (lf 93696104730989123407855638) (lf 8264925065921484406828) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 103367511432038939215151126) (lf 1044931879968833548) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3260675) (lf 140753462165614) (lf 3260675) (lf 3260675))) (node (node (lf 101715094462601) (lf 810731499300388888) (lf 101715094462601) (lf 101715094462601)) (node (lf 1548349) (lf 1008901980485648430) (lf 1548349) (lf 1548349)) (node (lf 1827019) (lf 7305649325995941199894) (lf 1827019) (lf 1827019)) (lf 3547567))) (node (node (node (lf 2483134469) (lf 774708756306296856) (lf 2483134469) (lf 2483134469)) (node (lf 31339370061833) (lf 86869740421150) (lf 31339370061833) (lf 31339370061833)) (node (lf 44535120453641) (lf 963875879145553984) (lf 44535120453641) (lf 44535120453641)) (node (lf 15369543845) (lf 1044942876830105638) (lf 15369543845) (lf 15369543845))) (node (node (lf 1679501) (lf 878307491996762156) (lf 1679501) (lf 1679501)) (node (lf 4362477613) (lf 864785690750451752) (lf 4362477613) (lf 4362477613)) (node (lf 12396644407632502292552) (lf 7231871349203642138632) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 7852433461) (lf 8707800059272789360708) (lf 7852433461) (lf 7852433461))) (node (node (lf 14295670933) (lf 13086867528) (lf 14295670933) (lf 14295670933)) (node (lf 9076653869361651826838) (lf 864785691690139692) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8191327264458147414166) (lf 7231862345302922264590) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3244303)) (node (node (lf 14765162636) (lf 7822194189957278826520) (lf 14765162636) (lf 14765162636)) (node (lf 4362592287) (lf 7084369478396991160372) (lf 4362592287) (lf 4362592287)) (node (lf 1826911) (lf 8707745990788493377558) (lf 1826911) (lf 1826911)) (lf 3490125))) (node (node (node (lf 2617319431) (lf 1008895936929988632) (lf 2617319431) (lf 2617319431)) (node (lf 59926672416805) (lf 783713201815928862) (lf 59926672416805) (lf 59926672416805)) (node (lf 42336231399437) (lf 8322138184) (lf 42336231399437) (lf 42336231399437)) (node (lf 15638249700) (lf 1044942877501194288) (lf 15638249700) (lf 15638249700))) (node (node (lf 10671480967) (lf 95668451000366) (lf 10671480967) (lf 10671480967)) (node (lf 1482805) (lf 918834384642424872) (lf 1482805) (lf 1482805)) (node (lf 64327403610181) (lf 7969876220142187741192) (lf 64327403610181) (lf 64327403610181)) (node (lf 135805189939383) (lf 9002947965552190685254) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 118208171548823) (lf 116553870327875) (lf 118208171548823) (lf 118208171548823)) (node (lf 31339638497305) (lf 94566322126892) (lf 31339638497305) (lf 31339638497305)) (node (lf 53332287332425) (lf 8707754993589701623822) (lf 53332287332425) (lf 53332287332425)) (lf 3309861)) (node (node (lf 158333969612824) (lf 810731500642664472) (lf 158333969612824) (lf 158333969612824)) (node (lf 4362575929) (lf 1008905279020531764) (lf 4362575929) (lf 4362575929)) (node (lf 6510288977) (lf 7969741127546529169444) (lf 6510288977) (lf 6510288977)) (lf 3408215))) (node (node (node (lf 13355901063) (lf 89620801454110) (lf 13355901063) (lf 13355901063)) (node (lf 8707655931444491223180) (lf 819741998834958366) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 121510062301381) (lf 1008922871206674510) (lf 121510062301381) (lf 121510062301381)) (node (lf 130307833233612) (lf 1153051258790969392) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 96766553849992) (lf 98966986260532) (lf 96766553849992) (lf 96766553849992)) (node (lf 101716973625493) (lf 954875276826345512) (lf 101716973625493) (lf 101716973625493)) (node (lf 134705007206597) (lf 8781623031379431981064) (lf 134705007206597) (lf 134705007206597)) (node (lf 114852565098911132447113276) (lf 1071984268622544976) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 7896026205551422750854) (lf 123153624596547) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 516157) (lf 7527091332868290822190) (lf 516157) (lf 516157)) (node (lf 119311374647448) (lf 1044925283435839508) (lf 119311374647448) (lf 119311374647448)) (lf 3522863)) (node (node (lf 88255274378863047984037892) (lf 7896071238244798824472) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 680003) (lf 864791188845625398) (lf 680003) (lf 680003)) (node (lf 827459) (lf 1153022670682914852) (lf 827459) (lf 827459)) (lf 3514795)))) (node (node (node (node (lf 1597575) (lf 3375485) (lf 1597575) (lf 1597575)) (node (lf 1035923583015338118) (lf 8265105198911463276568) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 98531217785703672605851654) (lf 918839882200711232) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7315693605) (lf 9003074047650059616292) (lf 7315693605) (lf 7315693605))) (node (node (lf 1206988890263601156) (lf 100066497314856) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 8781505959783715651726) (lf 918821193724297246) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 100949364644899552838074382) (lf 6051207670890045292552) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 202317522370608) (lf 140753059119160) (lf 202317522370608) (lf 202317522370608))) (node (node (lf 117108257235091) (lf 963875879145463872) (lf 117108257235091) (lf 117108257235091)) (node (lf 105015777091751) (lf 7527082324569524437036) (lf 105015777091751) (lf 105015777091751)) (node (lf 119311441748119) (lf 7305793435686459179020) (lf 119311441748119) (lf 119311441748119)) (node (lf 3482023) (lf 1153055660864077932) (lf 3482023) (lf 3482023))) (node (node (lf 119307280490633) (lf 918817891967893528) (lf 119307280490633) (lf 119307280490633)) (node (lf 4094074925) (lf 7896125293534955274286) (lf 4094074925) (lf 4094074925)) (node (lf 6510321749) (lf 9002749780780306956310) (lf 6510321749) (lf 6510321749)) (lf 3162439))) (node (node (node (lf 9463472261) (lf 810731500307120152) (lf 9463472261) (lf 9463472261)) (node (lf 3154485291) (lf 7084324430306089467934) (lf 3154485291) (lf 3154485291)) (node (lf 48933166948361) (lf 8265096213702441074752) (lf 48933166948361) (lf 48933166948361)) (node (lf 6912794663) (lf 1044953871946547238) (lf 6912794663) (lf 6912794663))) (node (node (lf 13758734477) (lf 918841537910636588) (lf 13758734477) (lf 13758734477)) (node (lf 12953460911) (lf 1008900880973791272) (lf 12953460911) (lf 12953460911)) (node (lf 5839167571) (lf 1153012773199069192) (lf 5839167571) (lf 5839167571)) (node (lf 134706416615636) (lf 9002983993249698086980) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 30238650343447) (lf 123158389325896) (lf 30238650343447) (lf 30238650343447)) (node (lf 31339772813353) (lf 864785694777147436) (lf 31339772813353) (lf 31339772813353)) (node (lf 9076798001593970114710) (lf 8781388847497343172622) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3162391)) (node (node (lf 1302559) (lf 6641611576436974796824) (lf 1302559) (lf 1302559)) (node (lf 12953575607) (lf 819754096549871668) (lf 12953575607) (lf 12953575607)) (node (lf 6376054863) (lf 1044949472826228758) (lf 6376054863) (lf 6376054863)) (lf 3440975))) (node (node (node (lf 4764852231) (lf 83571205759000) (lf 4764852231) (lf 4764852231)) (node (lf 90673421184014633310388236) (lf 6715425577628246376478) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 59928551661581) (lf 1008923970718318664) (lf 59928551661581) (lf 59928551661581)) (node (lf 1908964) (lf 1044949474571059248) (lf 1908964) (lf 1908964))) (node (node (lf 96217938911367) (lf 95665833664558) (lf 96217938911367) (lf 96217938911367)) (node (lf 64325255864341) (lf 918839882200645672) (lf 64325255864341) (lf 64325255864341)) (node (lf 102762974726248130400632852) (lf 9076680864566774104072) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7986683961) (lf 1153040265150922822) (lf 7986683961) (lf 7986683961))) (node (node (lf 100615985488019) (lf 123158389325902) (lf 100615985488019) (lf 100615985488019)) (node (lf 4362543145) (lf 1008900882853265452) (lf 4362543145) (lf 4362543145)) (node (lf 48933972287513) (lf 1062977064938602510) (lf 48933972287513) (lf 48933972287513)) (lf 3260711)) (node (node (lf 303139) (lf 7896017195049270280216) (lf 303139) (lf 303139)) (node (lf 106115557171377) (lf 7896125296833490157620) (lf 106115557171377) (lf 106115557171377)) (node (lf 141302345490641) (lf 6789194542823244169252) (lf 141302345490641) (lf 141302345490641)) (lf 3539287))) (node (node (node (lf 40134925950981) (lf 918821190502998046) (lf 40134925950981) (lf 40134925950981)) (node (lf 1433647) (lf 864777994706092062) (lf 1433647) (lf 1433647)) (node (lf 121509793800333) (lf 8265105231896812109908) (lf 121509793800333) (lf 121509793800333)) (node (lf 1067481769849749676) (lf 7674728341350577111096) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 114361021595784) (lf 918834384642531382) (lf 114361021595784) (lf 114361021595784)) (node (lf 134702322458773) (lf 123151745400872) (lf 134702322458773) (lf 134702322458773)) (node (lf 9003002018649834406036) (lf 1071984263790706696) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 17248936159) (lf 1153051260938453072) (lf 17248936159) (lf 17248936159))) (node (node (lf 1677910025) (lf 6420178589958019465240) (lf 1677910025) (lf 1677910025)) (node (lf 516147) (lf 819750798014988334) (lf 516147) (lf 516147)) (node (lf 761939) (lf 7305793440084505690132) (lf 761939) (lf 761939)) (lf 3506485)) (node (node (lf 1026919682631049378) (lf 83568118792216) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1728707) (lf 8265006136212335362102) (lf 1728707) (lf 1728707)) (node (lf 1925349) (lf 8707745998485074772004) (lf 1925349) (lf 1925349)) (lf 3285391)))) (node (node (node (node (lf 1335443) (lf 3473789) (lf 1335443) (lf 1335443)) (node (lf 31338833174565) (lf 819741997224230942) (lf 31338833174565) (lf 31338833174565)) (node (lf 117661100425350) (lf 1008911876090298432) (lf 117661100425350) (lf 117661100425350)) (node (lf 16443580645) (lf 1044931881713664038) (lf 16443580645) (lf 16443580645))) (node (node (lf 11610988683) (lf 116559171977256) (lf 11610988683) (lf 11610988683)) (node (lf 26941189365801) (lf 86869740732446) (lf 26941189365801) (lf 26941189365801)) (node (lf 5436465229) (lf 1044917586049024008) (lf 5436465229) (lf 5436465229)) (node (lf 7852679251) (lf 7674737355146901635140) (lf 7852679251) (lf 7852679251))) (node (node (lf 10268876933) (lf 105564056027200) (lf 10268876933) (lf 10268876933)) (node (lf 135802102669463) (lf 8264952087519248678956) (lf 135802102669463) (lf 135802102669463)) (node (lf 119311441649815) (lf 1044953870201716748) (lf 119311441649815) (lf 119311441649815)) (lf 3293449)) (node (node (lf 972861642219094152) (lf 83571205537816) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 12953559213) (lf 963865983540903982) (lf 12953559213) (lf 12953559213)) (node (lf 8389369941) (lf 1153018271696814102) (lf 8389369941) (lf 8389369941)) (lf 3408201))) (node (node (node (lf 10000375941) (lf 864774695835664408) (lf 10000375941) (lf 10000375941)) (node (lf 11611234443) (lf 7822194193255813709854) (lf 11611234443) (lf 11611234443)) (node (lf 5302231115) (lf 1008911877969543232) (lf 5302231115) (lf 5302231115)) (node (lf 15638257831) (lf 140753058971686) (lf 15638257831) (lf 15638257831))) (node (node (lf 43432789794823) (lf 1008900880973791267) (lf 43432789794823) (lf 43432789794823)) (node (lf 3691421747) (lf 95665833492520) (lf 3691421747) (lf 3691421747)) (node (lf 14295916691) (lf 1044931879700398088) (lf 14295916691) (lf 14295916691)) (node (lf 134705476960436) (lf 1099005865581510724) (lf 134705476960436) (lf 134705476960436))) (node (node (lf 84022336846697872777953286) (lf 954875276826345539) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 35737953558553) (lf 1008900880974020652) (lf 35737953558553) (lf 35737953558553)) (node (lf 5973401685) (lf 9002803819577788989454) (lf 5973401685) (lf 5973401685)) (lf 3440927)) (node (node (lf 104464276177038) (lf 7527055291976643887128) (lf 104464276177038) (lf 104464276177038)) (node (lf 12819292335) (lf 7822284277342989189172) (lf 12819292335) (lf 12819292335)) (node (lf 1843423) (lf 9002983967960930648086) (lf 1843423) (lf 1843423)) (lf 3178833))) (node (node (node (lf 9597689991) (lf 878296495940796446) (lf 9597689991) (lf 9597689991)) (node (lf 97318390292645) (lf 810734799580200990) (lf 97318390292645) (lf 97318390292645)) (node (lf 100344827939109294114947084) (lf 1008918473160114252) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040943787) (lf 9002983982254581809200) (lf 16040943787) (lf 16040943787))) (node (node (lf 14026924173) (lf 98960878886964) (lf 14026924173) (lf 14026924173)) (node (lf 93091568025198314593337364) (lf 1008911876090232872) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 119311307530437) (lf 9002902895471056437256) (lf 119311307530437) (lf 119311307530437)) (node (lf 1693418338862694456) (lf 1108013064970485830) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 118208171532423) (lf 1008922871206674499) (lf 118208171532423) (lf 118208171532423)) (node (lf 101717107974297) (lf 7527082325669036064814) (lf 101717107974297) (lf 101717107974297)) (node (lf 5973286937) (lf 9003074035555431710734) (lf 5973286937) (lf 5973286937)) (lf 3391789)) (node (node (lf 1351843) (lf 7527091320773662916632) (lf 1351843) (lf 1351843)) (node (lf 869299194305118384) (lf 963869282075787316) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 141302345441489) (lf 8707655926492527198244) (lf 141302345441489) (lf 141302345441489)) (lf 3473755))) (node (node (node (lf 10268778631) (lf 954849988058832926) (lf 10268778631) (lf 10268778631)) (node (lf 91277957943850287122169894) (lf 7896071241543333707806) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 8707800064226900869260) (lf 1098987168514752539) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7449927727) (lf 1044943977549709368) (lf 7449927727) (lf 7449927727))) (node (node (lf 10134659219) (lf 1008906383028650038) (lf 10134659219) (lf 10134659219)) (node (lf 9002839869819446395028) (lf 117656066375720) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1761367) (lf 1153051256106614792) (lf 1761367) (lf 1761367)) (node (lf 140753462083774) (lf 1108013066178445400) (lf 140753462083774) (lf 140753462083774))) (node (node (lf 3825410069) (lf 7526983234382605828120) (lf 3825410069) (lf 3825410069)) (node (lf 94905178124558540946620442) (lf 7822284274044454305838) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 778315) (lf 1044949472692011028) (lf 778315) (lf 778315)) (lf 3522871)) (node (node (lf 1368103) (lf 918817892102406168) (lf 1368103) (lf 1368103)) (node (lf 97926681079912863791333380) (lf 1008906378532159542) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1925351) (lf 8781541981979301953572) (lf 1925351) (lf 1925351)) (lf 3482023))))) (node (node (node (node (node (lf 1138821) (lf 3424633) (lf 1138821) (lf 1138821)) (node (lf 88859811084653856798556166) (lf 954846689524039704) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 125908377182341) (lf 8265060179407863906358) (lf 125908377182341) (lf 125908377182341)) (node (lf 1925315) (lf 8781623046772594769956) (lf 1925315) (lf 1925315))) (node (node (lf 11476770955) (lf 1008913529518686238) (lf 11476770955) (lf 11476770955)) (node (lf 97318524477583) (lf 954849988058873886) (lf 97318524477583) (lf 97318524477583)) (node (lf 44535523106831) (lf 1152999579059339272) (lf 44535523106831) (lf 44535523106831)) (node (lf 16040911023) (lf 1044953873154506808) (lf 16040911023) (lf 16040911023))) (node (node (lf 14161436819) (lf 107215269199936) (lf 14161436819) (lf 14161436819)) (node (lf 65424767508503) (lf 7527055302971760164908) (lf 65424767508503) (lf 65424767508503)) (node (lf 65426780905495) (lf 7969732107153134878732) (lf 65426780905495) (lf 65426780905495)) (node (lf 3195139) (lf 1099008067020685420) (lf 3195139) (lf 3195139))) (node (node (lf 84122774184073) (lf 711652312329994264) (lf 84122774184073) (lf 84122774184073)) (node (lf 1564843) (lf 95662746697774) (lf 1564843) (lf 1564843)) (node (lf 1810643) (lf 1153055654958497812) (lf 1810643) (lf 1810643)) (lf 3440961))) (node (node (node (lf 2483101701) (lf 711652308504789016) (lf 2483101701) (lf 2483101701)) (node (lf 31339370061861) (lf 954849988058611742) (lf 31339370061861) (lf 31339370061861)) (node (lf 48933166964805) (lf 8265060184905422045248) (lf 48933166964805) (lf 48933166964805)) (node (lf 15906676901) (lf 1044936279760240678) (lf 15906676901) (lf 15906676901))) (node (node (lf 11610988677) (lf 819749694678155308) (lf 11610988677) (lf 11610988677)) (node (lf 4362477615) (lf 963857189998084126) (lf 4362477615) (lf 4362477615)) (node (lf 5436448841) (lf 1044925282630533128) (lf 5436448841) (lf 5436448841)) (node (lf 2007157) (lf 9076689904751377694788) (lf 2007157) (lf 2007157))) (node (node (lf 117110136316053) (lf 5235081251) (lf 117110136316053) (lf 117110136316053)) (node (lf 9076653869361651925158) (lf 8264961094718503436332) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135804653068487) (lf 6051207674188580175886) (lf 135804653068487) (lf 135804653068487)) (lf 3293453)) (node (node (lf 12684796045) (lf 774702703623634968) (lf 12684796045) (lf 12684796045)) (node (lf 1564735) (lf 954858786836348974) (lf 1564735) (lf 1564735)) (node (lf 14832804045) (lf 1153022669743390742) (lf 14832804045) (lf 14832804045)) (lf 3391821))) (node (node (node (lf 13221798021) (lf 89620398850072) (lf 13221798021) (lf 13221798021)) (node (lf 1417261) (lf 7084333437505344225310) (lf 1417261) (lf 1417261)) (node (lf 1679437) (lf 112158508154952) (lf 1679437) (lf 1679437)) (node (lf 16577781927) (lf 1153022671488221232) (lf 16577781927) (lf 16577781927))) (node (node (lf 9961593105864873598982) (lf 94566322036780) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 16308936883) (lf 98964368425000) (lf 16308936883) (lf 16308936883)) (node (lf 48933972369477) (lf 1044936277746974728) (lf 48933972369477) (lf 48933972369477)) (node (lf 16577781975) (lf 1044949476047454278) (lf 16577781975) (lf 16577781975))) (node (node (lf 118207768879251) (lf 112161125793868) (lf 118207768879251) (lf 118207768879251)) (node (lf 35737953542185) (lf 918828890305691692) (lf 35737953542185) (lf 35737953542185)) (node (lf 5973401673) (lf 7305793436785970806798) (lf 5973401673) (lf 5973401673)) (lf 3178789)) (node (node (lf 6509813785) (lf 783709906368053272) (lf 6509813785) (lf 6509813785)) (node (lf 1564831) (lf 98961281581108) (lf 1564831) (lf 1564831)) (node (lf 1843297) (lf 1108013061749260310) (lf 1843297) (lf 1843297)) (lf 3490133))) (node (node (node (lf 11208351879) (lf 864780749256523806) (lf 11208351879) (lf 11208351879)) (node (lf 130303739076749) (lf 7084369466302363254814) (lf 130303739076749) (lf 130303739076749)) (node (lf 130305886871749) (lf 963882478765523020) (lf 130305886871749) (lf 130305886871749)) (node (lf 7315497005) (lf 1108013063494090800) (lf 7315497005) (lf 7315497005))) (node (node (lf 14026907785) (lf 1008905283517022260) (lf 14026907785) (lf 14026907785)) (node (lf 99517816152213) (lf 123151745351720) (lf 99517816152213) (lf 99517816152213)) (node (lf 134704738771141) (lf 8707800026287440527368) (lf 134704738771141) (lf 134704738771141)) (node (lf 14020088513050675347516) (lf 8707836094666878156880) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 7896026205551489900690) (lf 1008923977362178134) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 101717040857240) (lf 810743598760230958) (lf 101717040857240) (lf 101717040857240)) (node (lf 123159866687700) (lf 7231862348601457147924) (lf 123159866687700) (lf 123159866687700)) (lf 3359023)) (node (node (lf 29140078370853) (lf 7527136356769936703512) (lf 29140078370853) (lf 29140078370853)) (node (lf 565315) (lf 8265105214304626065460) (lf 565315) (lf 565315)) (node (lf 1153045214564909264) (lf 1044936279626022948) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3440993)))) (node (node (node (node (lf 1138823) (lf 3539321) (lf 1138823) (lf 1138823)) (node (lf 127005875364007) (lf 7896161310237346398232) (lf 127005875364007) (lf 127005875364007)) (node (lf 1026937276495052932) (lf 8265096208204882935862) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 8929278100447367282850) (lf 1099005863434027044) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 13624500363) (lf 94568939094056) (lf 13624500363) (lf 13624500363)) (node (lf 7010555477762724118670) (lf 7822338308443889827870) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 100949364581849158054887438) (lf 7969660047360073564168) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 7449747505) (lf 1071984267011932216) (lf 7449747505) (lf 7449747505))) (node (node (lf 83418980840614172431630340) (lf 105558351306816) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 101717107957927) (lf 783720901484331052) (lf 101717107957927) (lf 101717107957927)) (node (lf 103367511432038939215052822) (lf 9002803818478277361676) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3293443) (lf 1108019664321953908) (lf 3293443) (lf 3293443))) (node (node (lf 119307280507017) (lf 819738698689347608) (lf 119307280507017) (lf 119307280507017)) (node (lf 4362575925) (lf 95665833705518) (lf 4362575925) (lf 4362575925)) (node (lf 1728715) (lf 7969732112650693017622) (lf 1728715) (lf 1728715)) (lf 3195205))) (node (node (node (lf 4630618117) (lf 774702703288090648) (lf 4630618117) (lf 4630618117)) (node (lf 10920724719606218145828) (lf 6420241643651337650206) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 48933166964745) (lf 1008911876090347584) (lf 48933166964745) (lf 48933166964745)) (node (lf 9003074085041038983332) (lf 1044943976341749798) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 13758734477) (lf 94562832375852) (lf 13758734477) (lf 13758734477)) (node (lf 4362477609) (lf 94562832187432) (lf 4362477609) (lf 4362477609)) (node (lf 15101206733) (lf 7969741112153366380552) (lf 15101206733) (lf 15101206733)) (node (lf 68727329300565) (lf 9002947964452679057476) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 7822230218758660702340) (lf 116561319460936) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 9076653868811560468630) (lf 7822284272944942678060) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9076798002144061571222) (lf 7305649321597894688782) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3260687)) (node (node (lf 14765490324) (lf 7895981166252251250712) (lf 14765490324) (lf 14765490324)) (node (lf 4228309039) (lf 819754093060210740) (lf 4228309039) (lf 4228309039)) (node (lf 6510338135) (lf 7969885235038023893014) (lf 6510338135) (lf 6510338135)) (lf 3539277))) (node (node (node (lf 4764803079) (lf 1008889885857701912) (lf 4764803079) (lf 4764803079)) (node (lf 59926672416781) (lf 7822203200455068467230) (lf 59926672416781) (lf 59926672416781)) (node (lf 44535388872717) (lf 963886874261880904) (lf 44535388872717) (lf 44535388872717)) (node (lf 15638249700) (lf 9002893910262034235440) (lf 15638249700) (lf 15638249700))) (node (node (lf 11745222791) (lf 1008901984982138926) (lf 11745222791) (lf 11745222791)) (node (lf 31339638579237) (lf 1008906378532012072) (lf 31339638579237) (lf 31339638579237)) (node (lf 64327135043605) (lf 1044942874816839688) (lf 64327135043605) (lf 64327135043605)) (node (lf 1112522164304265398) (lf 1044953874094030918) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 100615582834823) (lf 117653516173379) (lf 100615582834823) (lf 100615582834823)) (node (lf 3825639465) (lf 8265096202707324796972) (lf 3825639465) (lf 3825639465)) (node (lf 6510288981) (lf 1044949472289357838) (lf 6510288981) (lf 6510288981)) (lf 3162407)) (node (node (lf 158336117096472) (lf 7527082313574408159256) (lf 158336117096472) (lf 158336117096472)) (node (lf 4362543153) (lf 98964368588852) (lf 4362543153) (lf 4362543153)) (node (lf 12986944728738600517712) (lf 1044926384021225508) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3424599))) (node (node (node (lf 13356032135) (lf 86866250981406) (lf 13356032135) (lf 13356032135)) (node (lf 8707709976289488486540) (lf 7822239229252087496734) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 130306155323589) (lf 116556554731598) (lf 130306155323589) (lf 130306155323589)) (node (lf 130307833233580) (lf 1153052358302613552) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 114358739894408) (lf 98964368547892) (lf 114358739894408) (lf 114358739894408)) (node (lf 134702591025317) (lf 963882476215304232) (lf 134702591025317) (lf 134702591025317)) (node (lf 121510330671253) (lf 9002983960264349253640) (lf 121510330671253) (lf 121510330671253)) (node (lf 17249001711) (lf 1099005866386817104) (lf 17249001711) (lf 17249001711))) (node (node (lf 1253401) (lf 123158389555296) (lf 1253401) (lf 1253401)) (node (lf 499755) (lf 819750794927980590) (lf 499755) (lf 499755)) (node (lf 123159866687640) (lf 1153018271562596372) (lf 123159866687640) (lf 123159866687640)) (lf 3375413)) (node (node (lf 88255274414891845003001860) (lf 8265006119719660945432) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1614019) (lf 7527136373262611120182) (lf 1614019) (lf 1614019)) (node (lf 827427) (lf 7305793448880598712356) (lf 827427) (lf 827427)) (lf 3539297)))) (node (node (node (node (lf 1204363) (lf 3391869) (lf 1204363) (lf 1204363)) (node (lf 1035927981061849222) (lf 963853891463200792) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 98531217821732469624815622) (lf 105558351347776) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7852564549) (lf 1153051257985663012) (lf 7852564549) (lf 7852564549))) (node (node (lf 1207006482449645572) (lf 105564055535656) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 8781505959783715618958) (lf 954849988058923038) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1712209) (lf 6789077433839769534472) (lf 1712209) (lf 1712209)) (node (lf 1657385143260282928) (lf 9003074058645175894072) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 12147925139) (lf 1008911876090232867) (lf 12147925139) (lf 12147925139)) (node (lf 135802505339063) (lf 810742496161595436) (lf 135802505339063) (lf 135802505339063)) (node (lf 122610110881991) (lf 1044942875085275148) (lf 122610110881991) (lf 122610110881991)) (lf 3547567)) (node (node (lf 119309428007061) (lf 954846689523728408) (lf 119309428007061) (lf 119309428007061)) (node (lf 8389107765) (lf 8265060175009817395246) (lf 8389107765) (lf 8389107765)) (node (lf 6510321741) (lf 6494001593950499291158) (lf 6510321741) (lf 6510321741)) (lf 3211591))) (node (node (node (lf 10000343173) (lf 819738699561877528) (lf 10000343173) (lf 10000343173)) (node (lf 3154468875) (lf 774706002158518302) (lf 3154468875) (lf 3154468875)) (node (lf 48933703852041) (lf 954868682440998976) (lf 48933703852041) (lf 48933703852041)) (node (lf 16040927463) (lf 9002983976757023670310) (lf 16040927463) (lf 16040927463))) (node (node (lf 1171471) (lf 94563235029036) (lf 1171471) (lf 1171471)) (node (lf 12953460909) (lf 94566321848360) (lf 12953460909) (lf 12953460909)) (node (lf 7718215763) (lf 7231916385199915925512) (lf 7718215763) (lf 7718215763)) (node (lf 134706416615604) (lf 1153040265016705092) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 47830836387863) (lf 8322089027) (lf 47830836387863) (lf 47830836387863)) (node (lf 31339772813337) (lf 918828887084433452) (lf 31339772813337) (lf 31339772813337)) (node (lf 1777753) (lf 9002749776382260445198) (lf 1777753) (lf 1777753)) (lf 3211543)) (node (node (lf 2080563215) (lf 6715398552731947221016) (lf 2080563215) (lf 2080563215)) (node (lf 12953575599) (lf 864790089333997620) (lf 12953575599) (lf 12953575599)) (node (lf 6376054815) (lf 8707800033984021921814) (lf 6376054815) (lf 6376054815)) (lf 3457359))) (node (node (node (lf 2617434119) (lf 89620801191966) (lf 2617434119) (lf 2617434119)) (node (lf 90673421238059478307651596) (lf 7084360459103108497438) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 100344827939109294114947140) (lf 117656066375752) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040960235) (lf 8707800048277673082928) (lf 16040960235) (lf 16040960235))) (node (node (lf 783713206178758790) (lf 864790095440904244) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 64324987297813) (lf 105558351282216) (lf 64324987297813) (lf 64324987297813)) (node (lf 102762974708232082422267924) (lf 1153029265873731592) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 7852466233) (lf 1062977068696698950) (lf 7852466233) (lf 7852466233))) (node (node (lf 118208171532435) (lf 8322138179) (lf 118208171532435) (lf 118208171532435)) (node (lf 4362543129) (lf 6715425586424339398702) (lf 4362543129) (lf 4362543129)) (node (lf 5973385241) (lf 1071984264193359886) (lf 5973385241) (lf 5973385241)) (lf 3309863)) (node (node (lf 319523) (lf 8264952076524132401176) (lf 319523) (lf 319523)) (node (lf 141300197728441) (lf 8265060178308352278580) (lf 141300197728441) (lf 141300197728441)) (node (lf 123709890961617) (lf 7305703376888051138596) (lf 123709890961617) (lf 123709890961617)) (lf 3359067))) (node (node (node (lf 40134926082057) (lf 918841536971112478) (lf 40134926082057) (lf 40134926082057)) (node (lf 26941189316623) (lf 7527136360068471586846) (lf 26941189316623) (lf 26941189316623)) (node (lf 130305886822541) (lf 963886876812034132) (lf 130305886822541) (lf 130305886822541)) (node (lf 130307430383788) (lf 1044942878038065208) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 1204243) (lf 954863187500105782) (lf 1204243) (lf 1204243)) (node (lf 6936804533563976614036) (lf 1008922871206674472) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 9002984002601856041108) (lf 1099005861554978824) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 140753999085790) (lf 1062977069904658520) (lf 140753999085790) (lf 140753999085790))) (node (node (lf 3825410071) (lf 6641539518842936737816) (lf 3825410071) (lf 3825410071)) (node (lf 516139) (lf 864786790799114286) (lf 516139) (lf 516139)) (node (lf 761931) (lf 1044942875622146068) (lf 761931) (lf 761931)) (lf 3522869)) (node (node (lf 1026915284114751620) (lf 954846689523990552) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1613893) (lf 864791192335286326) (lf 1613893) (lf 1613893)) (node (lf 1990885) (lf 7969885242734605287460) (lf 1990885) (lf 1990885)) (lf 3375473)))) (node (node (node (node (lf 1597587) (lf 3506557) (lf 1597587) (lf 1597587)) (node (lf 22542605918217) (lf 864777994169024542) (lf 22542605918217) (lf 22542605918217)) (node (lf 126457193447558) (lf 105561438355520) (lf 126457193447558) (lf 126457193447558)) (node (lf 15638241477) (lf 8707655927592038826022) (lf 15638241477) (lf 15638241477))) (node (node (lf 13758472331) (lf 123156241842216) (lf 13758472331) (lf 13758472331)) (node (lf 35737416622125) (lf 7896161313535881281566) (lf 35737416622125) (lf 35737416622125)) (node (lf 53331750412361) (lf 8781325793804024987656) (lf 53331750412361) (lf 53331750412361)) (node (lf 16577896691) (lf 7969885260326791331908) (lf 16577896691) (lf 16577896691))) (node (node (lf 12147957909) (lf 105561438314560) (lf 12147957909) (lf 12147957909)) (node (lf 135801968418983) (lf 810742499248603180) (lf 135801968418983) (lf 135801968418983)) (node (lf 135804250415255) (lf 8707836057283482812428) (lf 135804250415255) (lf 135804250415255)) (lf 3178765)) (node (node (lf 972878684850667668) (lf 6420241640352802766872) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 1581245) (lf 1008901980485697582) (lf 1581245) (lf 1581245)) (node (lf 8389369933) (lf 7969822184643240591382) (lf 8389369933) (lf 8389369933)) (lf 3424585))) (node (node (node (lf 11074117765) (lf 878307490654584856) (lf 11074117765) (lf 11074117765)) (node (lf 15772000427) (lf 7895981169550786134046) (lf 15772000427) (lf 15772000427)) (node (lf 15772262603) (lf 112155421147208) (lf 15772262603) (lf 15772262603)) (node (lf 16577847527) (lf 1153051258119880742) (lf 16577847527) (lf 16577847527))) (node (node (lf 43433863667727) (lf 1008900885470511148) (lf 43433863667727) (lf 43433863667727)) (node (lf 3691405331) (lf 864790088797028392) (lf 3691405331) (lf 3691405331)) (node (lf 16309215443) (lf 1153018270757289992) (lf 16309215443) (lf 16309215443)) (node (lf 2023543) (lf 140753059217476) (lf 2023543) (lf 2023543))) (node (node (lf 84023517438318590189256710) (lf 963882476215304259) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 4362543159) (lf 94566322077740) (lf 4362543159) (lf 4362543159)) (node (lf 48934106603545) (lf 1153018271159943182) (lf 48934106603545) (lf 48934106603545)) (lf 3473695)) (node (node (lf 122056462221454) (lf 783709903281045528) (lf 122056462221454) (lf 122056462221454)) (node (lf 12819292319) (lf 7896071253637961613364) (lf 12819292319) (lf 12819292319)) (node (lf 15101321375) (lf 9076770944255903072278) (lf 15101321375) (lf 15101321375)) (lf 3375445))) (node (node (node (lf 10134560903) (lf 783715955963707422) (lf 10134560903) (lf 10134560903)) (node (lf 130303739125925) (lf 7822230222052832739358) (lf 130303739125925) (lf 130303739125925)) (node (lf 100344827939107644646129676) (lf 112158508171340) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 15772246187) (lf 1153040263674527792) (lf 15772246187) (lf 15772246187))) (node (node (lf 11879440521) (lf 918833285130903604) (lf 11879440521) (lf 11879440521)) (node (lf 93091568025196665124454420) (lf 105561438289960) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 119311307530389) (lf 9076689871766028861448) (lf 119311307530389) (lf 119311307530389)) (node (lf 206716105588792) (lf 140753059233862) (lf 206716105588792) (lf 206716105588792))) (node (node (lf 118209782210711) (lf 1008922877850550356) (lf 118209782210711) (lf 118209782210711)) (node (lf 106115288719513) (lf 810743595673223214) (lf 106115288719513) (lf 106115288719513)) (node (lf 123709622509781) (lf 1153051256509267982) (lf 123709622509781) (lf 123709622509781)) (lf 3440941)) (node (node (lf 1368227) (lf 7822239225953552613400) (lf 1368227) (lf 1368227)) (node (lf 1153027620231151800) (lf 1008905279020580916) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 9445746397716005191888) (lf 9002803831672416895012) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3490139))) (node (node (node (lf 10268778629) (lf 954870333990141982) (lf 10268778629) (lf 10268778629)) (node (lf 91277957880799342247591950) (lf 8265006123018195828766) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 8707854109071898132620) (lf 1062963868517138459) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7449731119) (lf 8707755016679445807160) (lf 7449731119) (lf 7449731119))) (node (node (lf 12013707411) (lf 1008913531129298998) (lf 12013707411) (lf 12013707411)) (node (lf 9002857884217955877012) (lf 123153624596520) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 65426915254343) (lf 6051171644292049518604) (lf 65426915254343) (lf 65426915254343)) (node (lf 135255903944894) (lf 140753059381336) (lf 135255903944894) (lf 135255903944894))) (node (node (lf 5972893717) (lf 711652309242986520) (lf 5972893717) (lf 5972893717)) (node (lf 1564861) (lf 7896071250339426730030) (lf 1564861) (lf 1564861)) (node (lf 680011) (lf 1044953870738587668) (lf 680011) (lf 680011)) (lf 3359035)) (node (node (lf 30239724216359) (lf 7822338305145354944536) (lf 30239724216359) (lf 30239724216359)) (node (lf 97926681115941660810297348) (lf 100063880216630) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990887) (lf 9002902910864219226148) (lf 1990887) (lf 1990887)) (lf 3506545))))))
set_option maxRecDepth 524288 in
private def p29050 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f063f284ef90321f02271c4ef09c50ffe1f383fe9f1301ac0ef83231f1141c627481970ad941a604485908a4f064c83445218a4e148226fc4df0b2141be31d841f87e2018c20f506d812e09e438f80c50e532044394504b8322412a835c19520d300dc04050678b7a1792000c001027940a627490288eff208c3bf837ca0cb0e8c1b550418c724102831c3c71fe1418616a84cf021d417e3028688a0bb0d5451047cb83be1f2a27dc187010113de27b858709f5416e2d48f74a0b3170c82bc3b90385103e1f7840ea0ab16a40d650538c9a41462fa8688a09f0e241475041a0821b3a192c3b5064a0e041ee504d8c7a405239ac8110e69411e1f78041208d0bae175836aa097147c18e816685cb0bac172838a828303e40a05049897a16427d9c2871f65411e23b840ca08b11d423485908a4314842c84e018ca638023f8c8130fe217c2821c63b202941062fb864ca07f186c326503d878a0e2a81dc6570d113eb60c48faca0530fbc81d4633a05219b2299c0290a6508260eb86330612082281dc045081d40e631e864c842f077c10b5037878e171437d503587de187c207503385123eca818c3c7205f17140e0502d8a2a1642815c66f2053181435a453387ce185c26683fe8a6314c42c585329f2701bc7c950278ac212e429744e78c52139c7ea474f87de1d3a38ec7e10e3940960c7842180be0202196c64500c61082195c32b070a0cb2811c3bb1ec120060eb8277040e03043a9872d90021cb2810c009000a058a80fc00502c9106e1f8841aa03b1d5439cc7f50e710c06034841e85fb0c041c082fca03716842dd85e08f9701bc3e55019824216a427a50178a36106a80ac61f0c95404e8088bc307322c42808c393071e0e4458f500f8b0a05ae1e086fa82cf05ac0088166a01b0d1c35e500b83ba00fc0f946bd86b20d544e546b98d7a17dc35c4677802e028c79b46738cee17d433950098b46120a803c257200b20743b0c7fd0ec1400e35586ad186d1d963c68764a00308d41404fff8c5a07ea271c4e30b21205e40b88190ed13ff634f86290d6d3fee1bf83178b7e070a189c31706260e2a10cc3bf078608627fcc5bd0bc13fde1de83249feb03f40b24ff381fa04ba7f8c5c503853f4e15e837d1fa620527a9cf530b213fbe08c8fec9f13191c10c45e99f1207022f3c5e90b0a179a7f6c5a9035d3fae2df85e09fd3078411e80209fcf0edc1ee4fe58c861a2220ac3e908293f8e161838a9fc31b4c3688e869fbf077c321860e9fbb041428a84c28e931d24409871a9fb713742c84fd989a23f5e40d87c390121f0a794c6e31e513f561f7803b081d3f4e411877e9fa30eac1e8480790361b74389c713100d3f3e1c986e68e23205c38888050dc13f3615281ff1c393f2e2cc86e487fb0f9c1fe479590221e520f6c1d503d91b9e37186e68dcb1b8c3724fc98dc60e5c3734fc78c6e192a7e2c68904760e2a7e1c3c703813f0621e859708b13efe2e283c70df93cce1df8f329f73170436586fa8aef0e6433586ea88c316f47dc445b88b615dc2304fbd8b2a15342e74fbb8b3e198c7944fb98e023ede1dd86fc87cb1f3c39e43e387ca0dfc1f14709808a102a383c0030e121c1a7b1c65b0889108e03684228a530ac47b1442387e214a432284229f6b0f1437f44ed8c3e1022275c4eb0ad5138627084ed0b213ece0ef863d04293ec61f8863b08413ebe16183269f5b03f40b4441d87e210727d5c4b90b213ea611d82688e63204c3984fa78c5a011c2064fa590261d2220ec51d08393e8e31d8f9a9f4303fc1c54f9f812200827cec3f108393e6e1f8841e9f33190432482909f270fc47c94f979f0220527cac2190c86191c37f4f938c92107a7c8c647042d3e3e07e81629e3b169478e4f8d874a3c6a3d8c7b110461f8a7c5c12b02320082092c115024a008278dc5a91e353e26081838a9f0f0fc42114f8583be192410c4f83873e0f82391c8010e453e0641187b09eff1e4c399c7f50e653df634f86b48eef168c23d47178e2e1dda3c7c8130f1d1f2e32482168f6f208c3e547158e2a1eda3aec8190eb93dee79287e49ef31f2c41188148fa71fb43e947cf8e261f3a7bbc5ab1eeb0e7c0d84f1f8b563c7a7b9c6ab072e1ba27b8c1e71bb53dbe32b866e9edb1dcc404881a9ed708ec1484f698c72192a7b3c61d0d6e19562ff864a8ca7194c2f986549ecb205c33287110ff21a6a3fdc7150ff53d8e1ce83dc9ec30d847904f5f816606c27aec1e103c60e2a7adc23b04dd3d6679f83d09eaf0e4c1c88b3e9eab1e2438a87fb0d353d4e08281c08ee320643b84f5187e60fd42c84f4f8a7a12d426a4f4d896a14327a5cf270d353d261c983ad055a19947a04f478cca095a7a2c2c31e8708ec1d0838a9e831b8c1a586ab07a21b9c79fcf250f091c6637183990cca1a5c3fb87f90e321c443d888170dd615cc7914f3d86ae0d2c4e64f3b92f6296479cc3a3023e06ba79bc1b1035a0e8c097430d85020de41864f35857a0c32799c14b03813cc630e864a8e9f18a420747478e8e20443a7478b8e2e1e2a3b6c7170ed93cbe14087f70ecf208c3b34f2d81fa0082795c4b909e93ca634b86eb1e4f1fe4792c819102d1cee411873a9e4715dc2484f2187360f7278fc0b51e3b0e940d84f1b824206ba78cc6050bfa07040a6814b0d9d3c5e153867f0d31) (ReplayFast.packedGroup 6 0xd0c512420581f20c146eb9083027a09dc80e82048e5735ac700872b1a4e3ec46998d2f085634c40ca819909ce41346928d2b1a6e0bf469482d5060a24a424289269253187c7e347959bb210ac6eb472b8006411c70090930e5606540728fc08433018431e82188e57000c3ca872a924f2ec4195863920291e5630f8035015a1032395c72b09ce35ac700909303320bf46f38d91036e427c847472ba126380432988008bdf208c6f3400380060ff63298d32812f16ac0d640039ad6000c62181951c0205bc6b09093082a025c68284870f29025e7008d6b0006310c0ca816f1ac2424c39583e7082a0144041802f089e1e542438d6901f2025c38f87230e0a1e442f783fc8f2b24a4496807f00fa3622395c41500a2340c6b38def010603e401581b707d2121c061872b124e1c1a20acd011b1a362c041802f089e121c02a80970e3e1c8c3ca8791082935866b08d33212240326b0d0931a5a01446b08425090e340c6b38083005606dc061872b0e5e1c843a28097094a073a6b0c0511bde3414017844f010606dc04b871f0e4a1ca43a280c3093e073a696cd8d084a362a67fc72d0e15310e0018d6b1ac2349c6988fb11a5e14046998e01102234b467f844f188634c47cf85cd0c36402462a4fb180c63ec46994d618ca6358284fc5c5037d42662c685e09f2b018440c4d619c0235ac00188112126425a408c81100c63ec47ca8e02800700ec001819520aa06b42d5840a800735840018d330c3e3e7e6988d6b1a4e424469785011c023f1c2428c489ac3194c001803b07de35ac7009093213206540cc84e705fa427c2438929178e01f46b08d899b1236560db8a849b1306fc2c58f9e9ac335846c482d51b29427e17e8d051bc635a46ff845105aa06b42d58bc4a13b16fc0df509b890e37e284ccd6b1c02424c00190979bf2121c6248e030a02364284ac5cd1bed37f624484871bf9424e0318f9ca123018c7d84d079a0a10ac6834f9f837a06fc1c283870b1a04247cf508d877e06f2001c6530005363e6c7842b1b19000e6b58e01211a018c03080031a6542360788d331ad638047ce8801032a06642738de705fa000c6c881b7211a423e6fc8e0f1ada121c16a8a5ca11b06f414283bf0421422e2208090800720040cc8de7032a05bc6fc83e900aa36446848dcf1ada0c1407c81b7010600ac0eb813d0e72000a2f5c1b71b2110561fe85eb0829420e6e58de30442375a806cd2f084a34b26b5d00d00be35ac004816902ca0efc01a8037038616140d6506d95ce12a4570500d80fe35aa6fdcdfb1bf13e562188df29ad7194c02f8d6b010206346f34dfb884a37ca228c447089e11446f78dfb1be318942064d6b80be3e740409025030e35ac6f886531c023e546248ae310460c8c6fc8e0309fe38426f8c05f1f3a409404081871ad603943298f9d1c0234d46fc81ad035616141bf839f038637c46258c1703922a126b5ce011002204430f840d088e35ac07890471f833f042158dd90d2238127e0cf5f1bad35ae40088110c3e03947e390391ad6372c6978d691a0a37f40298083005609e42448fc09ad7420c21584851a6237346b58d071c0e020c015906c9f83031404b87210e553eee04d80209f2b37c46fc4f73877e0c5a7afc6911bf5074e041802b012e074c3a287249e8f16941d181b09be3121c6994d358b4a06b2242c487090a34d2400c8011c05208e6ed82211b9d206614488138c860852408c8111bee10946f84811886210ac6f748098b8e15ba400c42b1bf11ff63248f868feb014c40047f38dc63eea3f6c1df1f291fae1cc8f4688e30fbc23847e1879240322bbc6e30aed1f7e24d8fc08fbb16ac7af46ed8dc61bb20f7c1d503dd10061f38400837706940dd420b83ae082a102c1d70409105e1f48416840f075c103478d8dc63dca374c6e30dd110661f484188dd71b8c375477d8f1a1df23a0c78d0e811e063f687808fb71fb43f547c78fda1f1a3dcc7ed0f711eb63f687ac8e1f1f8438747278fc21c9a3d5c7fd0f551e863fe87a08eb71ff43ad479f90121e7a3b9c8090ee51c3640c870c86fb20641be47a790321e9a3ebc8230fad1de641187788e8b1fd43a2472190261c82382c8110e0917c63f985f08b071f6c2c147d98fba160a3ebc7d70b051e063ef85828e1b1f642c1437d8f020df2001c70d00051c2e38580028e0b1c14001470f8e1e000a815c62320554226302866e80b718d402d84870829421e320841aa10b16947f5501b8abe406a180c3f106013ffe0ee8ffe9fbb0fd47ee4f6387e63d8a384c3ef0e1114a61db8528883b01b420e44ed87de13b2122c1e1048908560ef82148427077c109444587e611120fdc1dd03f507e60ee81f883eb07740fa41f783ba07da108c1df0421102e1f7840a88230fbc20842cb83c60b2a261c3f5098507ce0ee81f2881b0fbc206440987de1022191c06b06453ece0338fb29f730f047dc4f8580de3e127d3c3ef1f4d420e02a805b1a5111c6238840ca1030d9c1cd8368a0ff12e4295507d82860082139c0c9004109b6136838304e541ee031851b8c823e6a196c3f10a360cb283cc6570cd9411e31290469e8b0ef47a242eb87ae0baa83bc247012941d61ed836a861f0c3c1c54f9180764092191c1df06463e4210cc1df043206f2839c1df0636191c10946778b5619da80bc645202d)) (q (ReplayFast.packedGroup 6 0x9a408e90aaa15f16e405f81baa15b09a4855c62703f142a616e877310361ba2853cf4b0dc9429625c852ca14702ac0d550a1887a124284ed09908fd426e84a853d1e01425e35c8bcf18a62ba41a786ad1d21425635486ab1791424615b8f9f073a42444fc85b31ada3c7c2c985a913e627dc4fd84a90cc61aa42a790710dc942461ce83e0a11f017406b508d8f1a1b944e686a91e5a27da838c81f0fb6173a7cfc1c5038e0e948388f1f1f3d3ec62ce878c9f3f3e7c7d88c44a1071aa4372508185e21ae2838d04d0b4a30727cfc2b71f3e35b41dd85930b520f746288c590662198c354855720bf1c44372504d874a35b2819c5bf1e6540763318c14a01b198c5415009a00a094a706c3c31c193f06322841a9f630e747cfc2b707c13db67b682dc9ebf3c943c643e187761c041f04f458b3a1aa43744f2d825a06ba790c7c309a13c2615a83b707c13b4e2a38ed29c23104c2874dfd8b7637f2706c0d1062d381e2b285a10bc537fe38083bb0b4a0e7c0d880e907c137f62af85e29bf71db43dd4df78e26206a6f1c03901013786322841e9baf1eb440f4dcb8c5607d26cac6ab0e21364638986e09b1f1aa47804d8d9aa606dc6dc4d8b888a16426c4c81d0f5611726b6c0ab036135ae3128d6984d2359e11f866c9ac30ed41ad8f209a6f010c0f94d338c4207d2698c5a51ee934be2d281b09a5b01b47ce47358c321cd2695c1871fe934a601c81f69a4f019479640ff81fe0b2a692c5bd0df53426034851a818f133c06344df80ce137a0d3c03d034e3d747dd4d078bfe417a682c03f03ed340e316804703ed29b63168a6c800306dc0004d01842a3d1410b4cff8f9a1422624c0410815310e316804708212ec60448f6295d719741224ae381fa0bb409742ef85de07e2536c047081d145e28b85110b2124b623185909253187c238c04108e1249e22e87ab0fb1208e17681f8902301b47d1474d85860ca23a2c2cd06060d8a324c64904291cd6016824b03d91c9e3e185828e4b18ac0fc47058b0a14ba2f6c1470211073631081f6812b06dc041824b005a01440ea80f9012a1c7c39287270e521c143a2874d018217b40e682a303d9000602887290e6a000406048098b1617823a5c74b0e460252400c18d08411ef61d2826a8f330dfc0d54795842e08540fc8f4503ed1d4e31681f88e630e741ee872f870e09ba2f5c03903e515a63298f0889cb047c1d184838b5606ba23ec47d0b12120a139c0fd04e63fd226fc28d102512b627284de890b0d7c1ee445185860bda20cc2430c1d10562fe866c87ff1974043c08704890ff60728f4686230f041c5413d870606c2061c31102d1016e3208f868007000c02d8061010200d407883fd1c02000c09e805b00c235ac69387fd1a5e34cc819848501850ff602d8061027a000c6b583fd010200ec01a87fd1c0203c420a90331bfa030a1fec05b00c21ff409e80031ad638046c883fd1bf1046e08d810887fb121c061c0c313e9031e30b83fe80b7194c02d40c3989204e409b8bfb211a2a1202dcd331c0235ac09e9093018636446fc81b71b9e121c028805b0f321cb406382771bb5030e8498e012136373c7008003027a424c1fe80e5083227d4028805b0f321cb422880c301063422228c13d026e312220cc0511a0a06dc04189f5018605c40bc87291ad237dc3de803708a2202425643fd9ad63642103c277040d0c960e58a88827b0ff4329813d00c21ff40018e011bf600ec040430586fe0cba062ccff0189081601d81cf8c3e103209ec653212638046b58003040a04f46f38d91213606dc6e7832500a237ec27381cf1a12411c0728ddb1bf209dc0638e0b0e5a1a343cc87531c1a1064105850706060c1470841cf836e01446fd808301861cbc3a2856f20e2171c6b68171039d0c1631f908106ce41c436786a305fd04f66fd803b010200446e78d9100a20c14398882301ca37e42f58d09090e05dc04180c30e5e1ce409e80f91ada13a42b485a51e6d1cc66c883051b2205dc0db898f211a25c2192c6351bf108160018e01064a08146998d31212210ac6974325902200ec16ac061010108160018e011ad6424c40088110c3e08143ca80f1208e0b542158e050d1a3f1c70342d59ebe3802102ce011b1e06dc02888011f8e03946fe8d070106030c39687990ea608142158dcd1c0e18d413c8419041604e44bf89bf078606f2102cdf7212a05e4505909d12fd000e1fe8325212608140018d6b0ca638046fc848705aa01846c88d95037a0efc1e1821085ab38040cc80e50bde0b52395c39f035d0c963298d33212608146b590971c010b566fc848715c508661628108840b000c0b78d6b1c021cac40881950332424c6fd900d1a5a01440db892d040a018431e8219042e3cc418182fd064a121c6f78d691bfe03e401882d5099e04f408787310e6d0c96512834f14b908164088199032a424c4968d2d201a06dc0288dfb006a05bc03e80e512520c942438d69040a372a192c2fd125a34b480681b71bf6249c31c86510bee1b3c1e08325037a29e4512834714b9249e4968d2d201a06dc1958927037e42742c5858509f2159a494cf310c02180c31b86391bfa0cac49381bf213a162c494492d9bc610946f04929924e06f41c2837f0772042417b8021013e24a42528bdf18160cd457a492995d60d54610492794da) (ReplayFast.packedGroup 6 0x3c0435c82f11d120d645734dfd8eea311459e8dfd093a312a6fec09318b20e642cf86eb103a1eac22e843d18950f861cf89a707c227e42d9877513e6199c254859713f60e64375881d103e1eac3ed85cf0a9e27dc2d481b10126117421e89f487c3269c4fd8665073234c404985a5073e1dd44f9859f211a20743b08a8713760ad41f04a8b8e02419a544c09321ed2a16035821094eb12c477a4a598c4e07d213dc1ff04f51f1e2d08dfc86170c2c3e38a88949311742be85ce946f0aac0f3825314430de416d47c795160a8c51b866507321664375881d0ff628843e382ab150612a434d430b861629d454582a314921c045428a5907363c22542c30b14ea118433c8a8b054628dc332839914421aac15590f50dcd292651b866507322924375839f21e529265248665150943e61cf90f7821606aa542c2a121ea19fc54250f5903a1fec34a50f38b26167c0d880ad150543c640e8761150d41762ca8f778a9e173a3e3c30b14ea1dd60568f768edf155c36e458185ba1dbc3ba877f0f8e160426a4f3b856a3d826b6c54f09a92a1e11a82a104ad29a6335859f0dd90c962cf857686172a2c185832502de0a8c51b83911e8a207441087610f162a1c52c8f3b023e0e8c2d581ab1506024c335905d0722096c12b81e506ee0f44198833f05ee0b0c5344a87854628dc1c8830b1e8a20843c5881b0ee635b48788a2086170c2c544832502de0a8c51b8a870b52048479d81ad012602b45458a830b321e34335881d0ec241741c887eb06ee3d02878c391068e079c35883d106ea0b6a877c3d106ea0b72876c43d08b90c2e2d2830aa0bb0aa4510430b864a05bc1518a37072241742578a830cce0ab4545859f0dd63cec1a5830aa0bb0c941518a37072216f42f08a8b0aca0ab43328a871e8a4174151830b146d25ee25a853d0a190c961928a8a8e8b16ec2f2432592f6072c54482a3146e16941c88357055a199418586eb0dce16743558a8714b20e8c796430b8722206c40e88210ee61d843c583d106ee0dd412b80931a5e34d41d1810b14b21aac16e42a385460c2c3a2897b1a1e0c92875c5bd0dfd43a638b880ea1cb1f0c26a474585461d14545500d841a3fda3a2cd0f0e8935b61578a208e8b0c2c1c982a307922a243818599074a3c7c7c680ab1506403454381ab09521bac354854f0216047c3a286b91e0512161da848490db1aac863430b854629d41ce8f1f150621b44bd8d6d0b2616942d48a8915162a1c2a880ab0356042c80684a90d520c2c7e54d6d873a35b2438c7db101921b6436887112063c7c15b8d0f0156439c866c4b101e93e7e15e83392151240e1ce90cc8e8b14dc185c81b103e1f0c3ed84d50af6173a151cf9f06161d1415189e51e3e3e3460a8903183a433c2d990e4a1cf0e9405581ab022204746b6858900fa00847f490b101be0242872cbb71832307c35883970b36153c37490cb903e1f6c6a1c4a90b9d240e7c68c191e3e0e9448389030b4a432c0d7810b023e2edc60f86b121ca306c2b181510342017456986b9069e36940db8d42a1cb30540d285b7096a1ac4371859b0a7a13543df87d721c710f460b50e1895e168c2f050dd814e4372848c3472121437e1fb84f0a1bb027401050db8b1a11fa86cc44909a142ce23f847b19df189420749318f02207a151cf9f0616343c151477b9eb21ba2151c3a503920eb43bd80ab13f206c40d58f8d0b263164085811f023a04446288bcd0d620a8c1a38ae685470e4c37488210f16206c3b9893121520b841e882bd03ca0a6c5fe90b3171a0a8c57347459f3e0cc467787450392343c05589f9074a3e340d881ab18a2164c62c810b023e2f3486bc2bd0d6242a26fbc59d0dba37dc37450d587a23cfc37550d38b1e11fa85ec6eb203b375c22b458b8dc6162c85e85e1102a12bc80e86eaa1a310f422b474586163e7c4f28745176e433e1d090cd823e428a865c5a521951d16185874519dd432e78e81af007a02840888020a193065c2f150c7857a42a61cb90a8a18318a420650bf8c86084a677c30b1f3e33bc14d90bf1a1e4302862c49d1e2d343e1d28d0ea187167c37450c183920eb44fc8bfd1e3e0d746228c59179a0e4c3318f40a17f27945f6835d176e194c1d280ab1e36343c0d586b91832400c60e81970a9e3bea677c3a519dd42f660b84b30b161f5c2f0843d095e305285dc5bd217312bc2f04cef9f3e0c2c6878ceea16f12f408450b5843e3872859c23b077a09a404e8021041a033c1475091855e0f42687c5a51ad933be1d28cef13ca07244fc4cef99de42440e48d0f17d942465fe8d0f86ba42c2677c23b19de2ff460e80ab171a0d741d68f1b1e3e06ac5738bcd18a2311435c8c590e120a8c1c786a91a1e393c22a8f4099df1dec0e48bed06ba3c6c0558ad3176e30640d590030a9e1ae408e8111032e064c72e8cef1fd203b411180671c6d1dee48381c912690c2e1ce9091056e0eec1f083dd1ec20cc41af865306162ebc5658bff0d563c6c85886b9047639941528b6a86170c2c8588653046608ec3bd8bcf16b62b041528f1b212a1ae4732477b8762194c15e8769171e2ba478d86b918a61ab41528e648ed306943718599072e1dfc40a878c86170ec40d28bcd15ce31641cb82bd0dc642c4119823b06fa2e343b4877b03fe0a9418581b704f542c605581ab04de))) (q (q (ReplayFast.packedGroup 6 0x2cf40568c450cce024c15683910b3e1bac40e88210ec21e2c12d83d103ca0cc42998bcd125b079c5734533823e0bf226cc391053e14ca263c78f17990a5e5948297182a16ac05681ad175e047c35c8c1d015a16ac0d68c1f155e16643718baf183204740858bcb0b66069433286eb102a206c40f87c30fb6136467784c7092e3dda263c47b182e10ec25187d70b9e131c75744d9983e30742cc86e3188e0fdc26c84db096612d42e68c1b1de617044964c4788fa12047608497087644542e742979652199c14b4bcf8c5607ea5e5c399183d0a5e14b8c1e9627170437d4297983a2ca487184a916250a4e14b838705252c4e2d981a516261b8c2cb8815103a1f5c3d5845708ba024c5d78c19098e1c6a5d7c12120a92c4e2cb8576955f047c0908c190d622eda3c7c3a321f91c6e2cb90710aed14ce11a8256818f0aac34d402983720a8c01480c6889312d43eb43cd8cca1b9a063cb29183e440c5db86ab072a19947e4881b103a1dcc3b0876915a500a6151830b0052031c2d29105220606941e685bd0bc214dc2b286b906962c4c5e58bcf179219942db86e3212a167425a8f45102a206c3eb87c3087613448598d450ce6112477940298616446462382a30052031e151830b075a440c5574029a206031c2d285dd2226048435c84af0e120f3c0148d2f07020dfc03d80bd0ce60d2c5e58bcf2176426c5e443298042182422240bd8d960ca203dc34b067e2eba014c6b902de039c07480dd0052393c36b8e4a80531ae40148d390dae34f2014c6b90ce602f469f86d7197600a4339807b0e361e3c2998d131cb534fe7358d13869642ea063c5bd095e125c88185a502de178c2b28d13079e0f346a28d73014a039c07480dd081632fc7288d3f005206dc05e807b1b3a1c6c0c5878f1ade031c35c8e709ae716f4697837f0dfa19e41a587f3179d35161a58bc49a27440c25785652236391c6a28d13055a2cda6a2c16f014a039c06e840b1996351473c81b7017a00a46d3807b03161c6c6b9878f0d72031c74d4d139a6a344c33987091d32115473c511b81d2038c69a8d45031606dc6d3511986160eb488182a3095e2f1c59c8c3f055a0e3c3338f411899445e09084f2a167169405690b31a69445626387d6a227068c07381aca167047409090b2a2230f1437e510f87220ab41e84c47988e440e2d28f38a1772c4c3338bc4988f0cc40dc82a3188e2ca45db8c1f146e2b4a12cc1e70d560e6440d881d0ee61d847b882db02160de40d6809304b219ac0568c14946f1aac1cc86650dce206c40e87730ec228da623c2a306160eb41988aaf955e40442d290bb179e2cfc1e887890f0e1fec3898c471ff214dc2b291030dc1311e24b84af188e1a6a85dc5a5155e40441e887850f0e3c94389910f16261e3435586e10b3e14dc85d8b36a21f1694808910d0aca3fe424b82ad0cca3d541e8510d855a19941e887851e4a4254373510b8126042c69a5109815a06b2557c2ad055e2aba882c5bb0ac61782881c6ab0d5a314a87bc647042543962cc878ca19319cc78a43e18b4a0e7c0d783bb0e0216f486483de83730f8418582a3037109f60ff827c850308d405f8280837337fc0dc509788461ff4193506d9b8606dc6aa5067a1ca206a194c1530651311e3338c4697f316f42f141b9873e06e2582c2ab1cd11da61a78a36837306e459e8f1b0eea2cec59b859b0a9e12a43b487e90fce1fec3898bf921fe2c1455782a50d36198c59f4bf986620d845898acb8d5a1b820dcc1b90cce19943ba8c46837306e4565906721fe069478d877518822e142ca83b321fe1dd45c2823505423c6c6208673188e1b8c1cc86eb0d52194c40a881d0efe1d8478382bb04a61ae40f2811f05ed2b2e0dc835f06c20cc478d8775188231145e28ae117f21ab42a7839503ce0af416d8249a1d21b820dcc1b91e3609240498acb18a631645e7859b09521da46fe87e9171e1fec150869a95970e642cf8577103a207c3b087db150e2b2c3b48bc91bfa2e22565cb8d1bfa2f323b4c5b309523dda124cf1b035606c408f8593179e2f245e683991e8a16cc254854f20e106e678d8447072a43dc0d581b1021604743848593159606e462986ab14d2206c3b98f7115c906e616686b9088e19cc3568ec1089e3bcc78a906d1cd60f6c071865303e63a5c6ae90971c2a0d3c0dc8249059e1da457350f7859a3c6c2238093014a2b2c08581af0b2619cc35c91030d5a3c543568673059a41b473583db03e63a5c1698e14a0db0aac8368f7b21ed440e16686b918a2314c25486ab1de603a473582ab15c92b2e1ca8acb22062a1c3af87630ec21dcc3ed881d220a31442cb857718a5441e2e08fb6a20b111c2cd86ad20da3dc61ca81e7069e0b82565c2cd088e0ad487f84850662194c0f98f7115ce2b942cb86ad20da2b2c3f2506d95ce41b42d98f7695970e543ae877105ba28dc15e8acaa2072e345c485b30952165c2a786ad0b9e1f943d384ef08ba15fc6b651018cf21fca87fc3b7056a0f7287ec11f035543ee05f8f3b850237ec2484dfd876e3cea1f0c2a306160f840e38dfca1ef2ba45708aaf073243ce2cf86ea9ee30aac7b8508d841a0d9a6fecdfd1bfe2cf433390678eea31126fecdff1bf91a8635084c29bff16946ff8a8a9bfb0e7c3ba8dfd035606c462c86730b5231442b885570d52) (ReplayFast.packedGroup 6 0xa3a806c14f201944fe89f8add06b227ba8bfc34306b227828bec22d0446389a656c221195945ee0e08065038545e61d08129016206aa8bbcfd70dc9058e02f81629a7b3f1c69e51758c9a3f1c31c86f8a2e7130c2c84dd385ce0e2a65ace2b196a08ac6e95171898627ea8b7c05f02d145b685f90f70df138860308216997f32fc8908e209e9b14fc7a641b38b5206ca7c2d0f71f0a08440358530864f0a241935163a2c6304a186c5c51f7e40dc0e081c30cf21afc09880b7061945ae1c986e8a2d31b2c37f51678d0e3ed28b2c1e505f1019e1e385c500cd458e57f81ff1755458633c86bf2225457e0c881c0a2bb3e4c298515b887a104c3d7515983c643ca86dc58521b5455e2c98f38a2ab08fc1c5507d829241f28a9c665046a094a8a8c143216d40662b084b9203103561628f4281a70354069514f8e0640da8a6c51f0ad537de35485571bed452e0358214a293171479951478d6a0bea8a2c117025200828a1c357067e27828a0c355067e2b3a89fc35506ae266a7f8c3ab075a29423f6c65704d5019e3f680671fe141462f99050a27b0e2c11f8688a2770cfc538441987120e0c20c5139942a04ec4c2513787120e0c17c40d381a6008289ac11300413d4e0e08f5302d130464f08c11026e29c2899c7fb0f1144c645f88c30c1d44be3328b44a1e70b14010476f8d521dba364c6c921e544b608b802088333d7420c838aa2570eb41d48a7085c70e2c1718268a2530b1c1c551278bee17cc36750bba1760bfa892c38b1eba08fc307511987424462891c01702d144860308210a23f022c122511da06e344c7df511b83e209b288cc26b222f0b8c1c551138b8a0f1c37f41b3825a06ca886c2ed04d943f6343860ea1e71b143074f778b523dda873c35515893cb61d18f2ca1c7163c23c50df8cc643ca85dc38904e142ce3d68762a1370e8c0d74e4ba19e439a194c3f3065135b62ca8d6c8cef001c33b49938b5e392a05ec3c101790a8e25c82a28097126c4c94025804a012a51bc34f146d030e08180c2840f014c1034d2b80be34aa534c39914d13cb62d48f2ca02f0fc480b509587720c5a7a0c3931e811ff61cf8f1a807f189c01f406f80de1ff27ffc0471ffd3f7e1dc858a9eef06bc0d880851f1505ae2de816a9e7b02b45d74e798e063efa728c3a31e35393e1538fd09c9714e47a6447387263d12133c5ab036100fe01f826703f5119e23384730b21369e1b983710fb11ebe2da84b50f5e142a6b9c05f01fa061c0b446338c4618ca6a2c0051f3534fe03280d68c3300cc30c81ec9a7b3da437f4d39838e071448d4d138c7e1a22177c62b05dd311e2b1841a979f001406b487990f224340e489508c9301bc3244bcb819e1a22226c44d0fad05ce312803b02e52b9e31c86fe939b010c4e64ad38cae3f7a3a4c1f104d105ce237840c80f31d2403c409582e20252025c04b02e601e20a0c04b02e605024fdc65b0b2127de2d4808d0b2127ce0ab815d0041273617a8bce9327165c8764829877e170c0af81c082970efc0a581bc8f5f12343b2c7150fa1162e2e1814d03810c2e1df815b0379096e2c7858d0a5d095612d836f04a90a8e2b09116852f3aac67284291d8d09660e48828837310cc67c40298b16096401482a3061607144d383ad0372131c14b876513e627ec33587ae8ecb0e442d284af015a34bc69a89fb074627343b28f410cc211f423f84e921311ebe4c987af025a27324c9c25900520a8c18581c5134e0e441d682ad1e811ebe1c883ad0b4a06bc4fd83a3139a3d043b2c2a91325162e014830b04b207140dc858b13e602b44fd84c7052e34bc1d182a3134e0e441d68f3d2219162e3b2830b04b2071401489f70b1627d23b2c02905460c2c12c81c50cce269a2c5c30b037200a4263829704b2071415189a7075a10f41c882ad093a27ec7a086a9139a14cc1e6c3a3012634ba12cc1b900520c2c263829705462ca41e68c15015a279469783a3176e0d440568d2f07462edc60f86ab071a169412c45778cb211121e6c447079a06e4185802913ca0a8c59484c7052e16943b28c1f0ce6167c3358577103620743e187ab0b160e8c7968d2f035e3064049810b0d52155c26a857f15a611722c5cc1f0b3e15dc40e87ab0cd60e644f281a5176e1aac3d78ff91e02305c24b85570b7210f422b8c190b16437a3d7cc1f0cd617745698ef28ecb0c2c0dc8029098e0a5c2de8447079a0a8c59485a5034a179460b84970b72199c60f86730dc60e642cf87651a5e0e8c5db86ab1e291d963338c17087a111c049845d0f4a1ebc3eb876509662a1c2c88b77176244421e6c1b9061600a426382970b4a0a8c1e683a31e5a34bc0d78c19012602b460a8c1f13ca155c2cd810b0d4e2ca41cc8a690cd6206c3e184d50afe14cc569c49d182d2abe25a853f09a914ce2cf8d8914d10f360dc802913ca2edc1a882a316520e54353830b098e0a5c2d28c1f04b30f3412c8ad2898f071c0e489e4852f30740e289f8805306e418582a300520a5c0e484c7075a14ca496c78507a114ce3538b3d07220ab42998093015a3114333892d179a0e8c08f8c5914d2207441087610f16096c1e881e506620bdc161833f17f924b659e8c450d4e316433382ad072229a440e8761125a096a299cbaf0f1e1ae2263c29703922cf41d68533098e3d2462c453398b2)) (q (ReplayFast.packedGroup 6 0x220c05f88ce8f3301846a98ae9010200dc3cc8ae295d3347472c878f00fe2ba485881f31c06089c7438527031a35fc04a8db895d30e0c11d81ab1822064c70182271d0d2b8e0308d1d1aa6396401c80371c0635fc0d58227012a0e0c7438db906324672560cae915ca1ac456048238086208a3a3c04315c501ee03d8bed06722eda30cc4af0819081e31a821b040e1d1c30c41ed849a07b2929cf630b21145e2eb8516a4a318a479542e7873e06aa07fc2e701fd44f66878f569e8716fc1dc81c0996b0e847a1913c89f7017c01b84fa995732d4112821d1955493e056847c9a07225444b83331125098e1318d02a49b0cd45fb4c97998a05e464b524b9c1a1a22924c58f0b1213c26e8cee71de613347564cb39ba232a4664821d19653746924822b044a3742924cde9043e38a21f1c0eb07c5491e3338ab69e5716842af8f2aa48b0d0c3705243900e45aa225c54f0d52167c37184b50b5e41743f187e509de3c9426886e90dca0dc422587d6a4830f0c2e290630382050c069523f8ff61fa2406c33307a11f4e3e9880ca45718ec20d50679f621ac483351878b6e461a8fec3b123f9454608a9150a1eb0a9487a4769872a1da2858c3a5216109ce0328272a12f01b484b5117874645148ac82fe9c83086c7194cbba45632ea711c1c710d533062ad897298ef0e643744c578396209241dc1c91075314e63b8c570a72314a63bc5410a9a31da656c1f1222d17b608985ec845b08b47118223198108b61168cac9c3332dc70c82251c810c8e191852aa47b39dc2148e7ca17742ec205523ba46633aa91cc58f0b1213d291bc11f034518860ee86209fcf0e6c7f341b3874606ca08dc4bd023548d6536826308f948868a281aea2fb45f491052339d6210a4767462183c209aa2f6c4c10bd9187630e862105f137666ec840aa46316642ca8c368aa315444f58545186515462a8853913d948be9178a130a8a31da917c5510a72285a85dc047217548b62a1854f153d386e38986de9bb30e8c0948041035532ee6ec8e1b043e32ea8bed17d19620884663522ba45632bc10d8ca4a45708a41118dcc88f316ac23c52298ab2306a913ca3f154e19ac54842c58152008208dc2c5023517b616285ec85eb3e9c27982f509e1489688983c708460702892c3a1224944d601e913494cf18942044a1d94ce0d5419f8a1ca22f048c0244dcf8ab6150c2a78a0e85d30ba488b431185860c424c7c98f067e2642653cca71b9e08741158cb09b9f389c10f8cc6994f379c6e78225194d488e7018ceb043e38d285dc3a10082011485d52219c3a32f41128e42a43f150c2a78c32a43b17fc261521b858a044c08452198b32165c54a521787220e4c4625215894a1c6a909c3a321e73d74879838aa42317fc2f986b4a41f156c2a78980a41b153c5514267815a099a41dc1c71075482e7928324a413153c4cb52078746181488f9128a327156c8c94a67943e0d0c533485d90ee2174192888ca40b15642a78c18a40716642cb859518c948062a78a8ea327153c4f5469f85f61a7c8a3d193228d14262d78508a247003c89145338cd60e642994df7873237da8ffc5a9209947f62db813b037547b6253869a8a1b14343c650ab84de010c8554c11a01634dc0d54aa5954a30428e9d1ed23a62faa8f6c6ab23d90a8e2d482a283f7189c0fd513986420e2a552caa5227147ee2d484f2a3b302c408e81aa8d470c741b2432186421a8a8b4d16923b22f028fcc2cb071547de799836aa223170488846a382061a8c16551f583ce2b728f9c211224201ac0cd51f1821642a2059c5ab023a02ca8f7c39306663ec479fcf3f1fa147b63548be4a3bf19948ef51d9879247628f5c38f05b947a63328f40816702cc0d651e787261baa8f2c10d05b9478e25a83f909a147860868aaea3bf1aac37351dd8ee20b721bec007002e04ba168c75d06fa0b4412951dba25e31a43338b54a25f198c89751d9a2d20d5c4eb51d78cae189c33651d58d8214f436e45a78b4e164423484f8a3a71ab463c50278d96409a145d1d305162f028e9c34b06722fd28e8c2bd05b5473e2098e7aa39b1ac42ce810d2151472e1cb90dea2d30d2c1a889ee97670f048b4428b867e2eca045c28b011547267df90371e32344a8e3c627050700e40fc427f85060ddc13f51c58c4209b28e1c5f30d6d470687b90bf0dfd1d4e0238752a37f163423d51bd8722094a87ec68521f9095e1c88256a377169c240858f09f146e61d18d04a34f469c01c82f69a0b047c682878ea36f0e648d9d1b31e8946d622d8dd70649195630e86550d6946ce2ab86a90e2114362ba850ca3630904051c0a321152a9609c8135154946be30285fd0d9d46b633291908efb1df440751aba00a1b9a8d4c5c10dfd469e17b919303ed469630d864d234717f433751a182b60554010519fa33a01ac147519d852a0a3c321821695d7169c7d5408b81162baa8cdc55718e944b626085908fbb3cb41d185ab09ca1f7433b912d213546664a089450041465e7a885ab128934168c98d0505ed45963539164a32b3c947a2519385ee18ac17d51918732095c8c7d0050dd946361cc8f44a31715541fc84d10afe115a38cc67f0e3146263679112a30f1b0425a853d027614328c2c58509e5460e1ab8850a16b17147a84ae78c6e2b9a6edcddb216a32f28c0c05d00c2) (ReplayFast.packedGroup 6 0x8ec30085f9002a0034137826b01ba1e5414741b983723afa47fc3f307de16ac05ac0b508f523ae6c887e691b7153c6c74651873e0f721efd25d003600ac01490b507be24ec258802b124a181c2fc83ef0b5219d449c866d0ca224ba1efc02b005217141ef48d381a2418a41fc39321bd09664698259107d234e0e58e22918709148fc488d8b2e16cc0e485cf0e36244c3f288ad1e4a433c7d888da90ef242c0e48876910f22340e4892090a31eac3f4448b8826122a39bc7b10b9d1aee81b8f331bdd120e2e78f5f0fc90f7e2d58f50829b0d6c1ef401f87760e2a00dc96f0906053448d87fd12be003400f801b002a0e7c13391990c0e17e41f786750d5219b49318ec107f224d233ac5f90c161adc79686b4890717e430586750b521ad4241467592de003400f801b002a053448d839f04ce46642cf92630362413404988c312aa0c9424e843d1b11120e0a6891b073e099c93186070bf219b44b788510b52257c2ab86a90ae23c020a6c6bb0cea23ac1e484830bf2182c0a688871e5a34e435a8851023e1c0c6c3414d92de0e4c85a85930d761ba440d87c30b8a0f1c0e0867511d6120c796895f1e9e259c0a68829230623fc1d487370ef522d630386010b8a0f1c8318f330382034434491888d771aec4b747378cea23ac1d182670536181c30085f90c1619b415682a72262234c36dc0ab1eb51aee33a88eb1e5a22d233ac96f059a120c30385f9003e0054006860b003637444af86bb0d621b6c0978fed1a2e19d48cc87371b091b6e4b78dd112be1ac42ce82cd0792120c1f8834b08e642a440d82bd0f861c4c47f8f4f0db636a44b386bf02a614c26e8c3c9221a21440908dd120ed44362d481c5216a221a36dc34b0db544263568f4ea1db48f46634fed803e00341d280ab1de747fc09781aa9dc344343984d5d8126251624e90ec916b1aa44af48a18c0e17e41f983ef0b5602b4240904d0cdd200605681b289f30a946ed448782161caa241c80109f2042c45a885112be043447583a30906251430385f90356039c05580d90cea1cdc4aa896f12be17e41f8860b0d6a1aa46ae8ef3090e3b82400c801114113e608583f507de16a427c85f90c163cb435b48019fda200283bc3ef07ea47ea7f6c8b510a205ec70c88b510a20d6466385711e5a22d4428810b11d60dac086839f1fda257a7acc5a909f11d2e1cd874a9ce71a248894def8c02182c367858b878e162a45ac10b100222d46e8c91b0a6e17e41f8860b07ea345c4b789450b3e374447f83a9067e37bc47586b70d56490c35f86c112ce17046a38e35832214d26f7c96f128a167c8678f2d1186257c354877b055222826e8c96f1a2e25142cf860b1b520d7416183a31e5a451a6d4c91b12de14dc475834b0d5635d6388878c9a8f1c0c74d4d178b56442268ac6a90ef522d6085839f035e16ac9318585232e25bc17380930ffa257c49a83f9094e116c3d580ab103a0c944614801805624d23bdc3930ef51e661cb8f591f611d2e161835b05f51cde4b7866b11851cd624d871a8ca3198c6e844018cc6199445a413f843638d2019c5bb0a5900ae30085f90c9600cc09f802b24b61e62015c033005615642ae8850805700ac01985590aa61ff44af402b805600cc328802b006610042d0855312251c861b08fe68ca3156448d413f80660fc470c8735084e10c4763402b80661944934865124c218042fc83ef01d600ac32583cf1c9900ae01986010bf200ac327874a8057003400a9261010205bc07380e101d600cc68a86510bf20fbc70c88010a4e39346a48d171b5635dc02a80830a0206dc07c8095005604fc6f9873703ee1c8483b4d158ca249842fc83f1002a00341f7926d0102039c07580e124de34547248d471ce620042938da91aea02549358deea4df0fc41f780eb079e3922936c651006649a670c87348ca319440198431084e49841f88e1901d63b1a328c033084e18042fc83f10ca20f3c3258e528ca300cc21884270c0217e41f892690ca23b1a934d2690066109c1f88e191ca549a693080e701c200cc21383f124d238646a583f11a3617e400a800d010220042938db11af202546fc926b8f1e07e2934c4270c0217e41f8864b1cf91e661f78799084e3afa3ccc3f11dbd18562d285e283db18540f6474b87de1d2c2138e768e970fc473e473587e20fbc750842b1d55081e1268206830f36340c38d7e8067003401980150bf2498404081f7219e07e2019c6010bf20fc401986511d9d00ce93083ef0066386493480eb1cb100ce30085f90ca249841f7926901ce03843cc83ef1d62380c68e8d530066020c125874b0e691e66930801507de49a407080e705361804701821b1c6a1e6410a52699dca1094758526187de0fc49308e19246748cc21784351d41499e2e08590a4cb109c6675263928a198c4b752618c0217e4930864b19d549862fc860107e2498c2139260a4c717e430083ef0c96333a930c64b19b14626300860b029a462292fc3c3038549762d28400a4b70fcc1fa85d524b3176c2c852578496081a92ac2b51ac1467615286989c3318042fc864c9277128c254893a880316f47a8422d845a386218ac4cf08010c3e18a830ea30b018429350a5897246148524791873219942cc86ea8e471c8c3c88400987f12a42518c3e95d316842f04ae39d02089c72a495192a2)))) (q (q (q (ReplayFast.packedGroup 6 0x4947c740c58f960c8a028c05101060312316c62d104546860028f9ca33319ac8da5197811211947b148078b321aac403878c8e230d4435587112315363e0df81bd0b0a363a8cac009000a05a216ac03905a92b8e5718e00a2a746543f250278b82409a858d0cf2161361629c8d84862b00c418a50bb885e4992813c153204d34e615091528bbf16842ef4c518abe34e2300c3b50c011ad62d086b48e8f06243a34419870e1062235c46b18a10c361d7830c85a30e541684f53a2f63d4a533ca67217527ce1d189f284cb099491a518b872a477a8c4c2ad23d1454e1cc9152a30717149124dd99e5a3762817c7031f713d7e8178f5f20c513ce25e84f28c43460c14d8620803f07840f1801e8bdf0e942f75183991e22a4157888e9cdf19fc7374c8b8c9a077c6458e69043638f284ac6090c0642528b5c333057a47aa8acc5bd0df945362618d8a9aa302fc33f849d1aa1451630485fb1e3e19b289ac16f06d544c633f8f3aa13b12bc84e5125843638ea88bc59d0d5214f492146198bf6002c2d084b920361864279510d90a6072c4b550fd857a4732879c59922d5177e2dd855f0bbd0a3e0ef81e107860a3a7aec3c71eb9323e1dd8c8ea1bb137482250b58d56218a6b8c947118a198c45849478cca199c4a34d6387e623b630185fb0c99238647686ab11c1323e1cf8f5c851f03441474c8b83ba384a0bec17d02fe060c0c28c8a82fb358c662817d191d358e0c0817b1ae1322664490b502ea05ec6b150b59912323c0b88c9a991305fc0c181791911367e0c081751b3d095e40e88210ec21e2c12b837707a121ce86f8872a13b168c84e46218c1217ec78f83a50cda188284ac8d30d123efa848c121033d41fe0d285b9087a249a466c279119941f641986ab10a541de44986ab11452586332885291db23b4356896091c31aa44705067893a4282368d0671d121b4474b50678da61b547804f35894612a44fe491b852a246c14743b182760ce436083b11e693e2e00780051f153b4e2098ed2a05b1b8c2ce870ca03f16fc6934fff8826124a7f6c3c301a206f27f4c59b23153eee14f8fd09f1716fc49780cd037d3dde7d88f7b20b93d7e064800c9c6b0e7c2d28d2f1c6a06ba7acc1c322f624827a8c6ad09a9392e36386c30c1d38d67a18dd12129389e2de870107761bea711c3f908ad38662df8317001a07026f7c6ab0696490a5fcc5a517f11cf63e1873c9ba3021401e800c9b53070c6c7c37f036136260348f9c9b0f11f47ff8e009b0b12d42d7850a9a7316ec83f4d278b4612bc2f24cb1828a053c04f4c5586221b3a628c659187f0224222400d801a349a569c00d248127ce006922092df003488b4967801a44924afc00d22b1255600690f292970034909493b801a44d249cc00d228924d600691a0925f003483e4925801a43f23eec00d0fb9034e00680d28833003420c46c9801a1b22490c00d1eed246e0068ad2922700344f94125801a0492485c00d1f15069e00681a6920f003486e48ff801a392a139c00d04e523260068fe88c1f00343074021801a008245acf9b0bfa1112456c4e90ad9228625a888d8b3a419a443c03b081521fe6f0852c90ef21dc3328663162921de5ec8667163d21ae30d866e90bb2a541cc8a388c7b18f471046f9a4161e1236dc5a5210a40b40e046b58972157c278460b877646a2162c38907060bda12ac1e704a9027e006809f0589181e00680a51f7517e62fc8991069626322fcc35106ae2afa00dc55100350f7e004901e84b3315429e8c50829712ac61f401b986a30e429f89ee802b0e3c848400da4ba0f7c00680150c0e17e4305801b039222840a5887f10ee221c381866d0d6a1b6a0a5c8b504b100ae068814a801b0054483802b0a6e096437c85630ac2006c25582590036005400688a110d6242c44689208df30054483802b24ba0f7c2b346f78f861ea21efcf2d04b217e430586b707bd1bd611d82b305291b6e35486631e291aee2e1826a8ce316f437b4259802a497400d8259001b00347df8703002b005415b86070bf202ac3ba82e70cda19c439846758cda09b2338c82304d916b61da85ac8c030d6c7d745ef815609a22d6c35b0e99120667c821f1c790fce2f783f3044e086c71343f39c86087470e43f18f1a150c83843ef87761be200ac775002a12042584015802a181c2fc83f307de0fc2200c39f0909005670c86070bf219c400a84011dd5005600a8481801a118223cc59d096a043483343f58452086c65843df87de0fd40908f5884d7034492f400da4ba003200ac93b0035003600d800d092e181c2fc80150cde23fc3364015801a125c1f983ef08f224ea006c3df0a6e0fcc1f7800d04d6180435d801524ba006c33a8f510b5a1b6c05684808db7221c2cc85cf0fca3c9443b885d0e3607244564675910e19d412c85ab0b5221dc200888d1e2a1aa443f40158d760f7c92e80148d7709ac1ef86f51ea217643814601801a181c2fc866e88031004464866712950fc6337847884d749741ef826b0ae2159c1cf86070c021a242e083df07e20fd478490ff0dde38d2135d25d0b521ff47a885c10add003613586070c021a241e2904d074a181c2fc85ab0cda0acc006426b84d6181c30082b30d1109ae30386010d1223fc1d285f90cda1b6a00ac5c5216a0f1c2d481c1206e171435d914c801b) (ReplayFast.packedGroup 6 0x224e161835d0179224642987cd0a15223e192866b111320743d5845e8aeb16dc0d283ed07d614fc81687cd0ae9220e2d18ff890f316f4439c5a50bc1219e365853090c70f9c1f686a90b3a3f6423948598b3a216242fc6a90b3a134242cc3e707da0fac37186a90b073c842c1457587da0fa409b850a89b70e6c7f144d789ae15d426d413f827e380a42bce9519f2089471e47e18fc217e2429c3eb07da1c32423c33f068a0ce44e5413d8c0e04f404848438222181a41dc5bf093e0702419d113078246a41ef483184820242416c82d198a087c6f2482d843a0894652482b9b9a08ac7124323878a0acc7b540218c461964010400b80160c8a412c00b1ebd1f760058dd08f7b002c7c546f9801632c2379c00b1c951b260058e188c43002c7ac4619801638d2303c00b0c0d027e005809e801b002c006460f80162b4a306c00b13e51826005896e8c07002c49d45fb801624e224fc00b12691206005892e85df002c492428f80161f72069c00b01a509ce00586c88413002c49041e38016244a092c00b02490786005890a83bf002c48341dd801623fa02bc00b04e50086005860e803b002c010401980ae0822009c04705dd002e009800b191e0dac00c81e10622004c0058c8f20c900660098c8f06d2002e0058013803a077c0f181dd1ac5002e47681e303ba077c00e85fb051e376c0c68193033212041ae81df003a127c147800b03c2004c00c8e1d1cb2366430183091cce1bcc4a5460391e615642a3855311fa23ec30c88f68bf7078c2fd8c8f09020d7424f88f103c6180c46583c5003a077c0f082910dde07746ed8e1d1cce06341848d988c07078c00e81df1f9912060f18c8f090217ee1558620890317ec30686b70c12078c00e860303c2077448e88d70df240fc2408ddf03ce1ef445446f98c1224742fd860d0d6e120400e8e648c13078c00e81df03ba18244768dda8cdf06ac0d6837f0c9f16140e04609832606641e4849f0e0616f42d28d3501ce178224fc1e3003a180c2fd8c8a890716642ac85b1093e120a244c7031cd9120635588d688ff169488244118b4215b2147c2ad0c41078e00e81e103ba1044647889703c6215c0e283ad1056440c2f78893111e462445141e38822323c44b847f051e16fc00e85fb0c1a12041d188930d6e41dc1a581e31c890a3e4478897003a0a7c14788908903104464788971a5e024c451847f111e0e4400e828f04ce224444c8235200d11fe68784118822323c4a34411913e00740f081dd191e225c0e5882b051e17bc90b8891111e0a7c7ae85c507463ccc45188931a0622548f78fd1113a1e1479e8f2523d50f6606f9062865338e410f8cf283c747dc1b1401f8746099a00ec6030bf6077c0ee801f03c600743278480803b007c3048603003a0ad434482b70bf6223c44d88910cfe19bc1ec88a283c7007c3048603003a0ad434482b70bf603ac06f866f03c6077c77a8f131abe38fc24488cc83c7007415b85fb0c1219bc07280eb003e180c15a86891ae2078c23f858d1f6d078e00e82b71ae2037c2c285a320ae22c200fc01f003b00740f18867121a182430185fb0026006419486891196035c05f867f0c9a355a194c01d056622a41e28897001607840098019123a252c51b88d684e338e4679821f1c15078e304860311a61a24889906301be40c41e3801d0bf6077c30681e303ba225c15c864d12ce329c18e8362825b1994416401d8c1217ec0058013003a183400c812d0df216f488182710b4a19bc4128831065210442c8858b098520c62fd800b095e103c92744118bf61824337800b0026007400c83291ae210442c848258b4a2ebc2b280e91ff110462fd860d0d6e180c0058013003a238420884c3220a158c07588ed19f63e6c91980288df304b414d86090bf6002c0f08013003209c490b866f104a21e445888bf119e20c41e28947129620cc33c882d1106239c1d683470f321be479e895a906720944a383c5116217ec304866f03be078414c80df0e062502418c29b0c12180c00980190d12217c06b867f1ab62544416c4a30b323ca2412c703212904b63048603104a07140e5812d1106234c3448e78825b20940e286090bf6002c00e80190b7a09c42d2866f025a418c07180db210a34d479b84e9095a493c222412d84e2485c14d8859111219941ab812d012602b412b8872825b1694005801d1a6a3cdc085812d216a3db443148259076211c14d86090c06002c0f08013003a006413885a5105a25844198f2d0746255479b8f5d04ce0f1407480db104a210c3448d51106120ce4298393106641f41a5884da3163f2488582569077211c14d884d04e220ec251882d20c6234c05b88310e324432138d14504e106e60dc8ef0928f225c42b81c9113d09c60f081dd015609c241dc83b18ad23166558e2b1bda087c66548b1928e231445f866311521dd44584947928e19944678775123925060ef81dd1c7e385c10f8cfc919f25ac0e4888890bf217c0e488ce8df30eb40e483d112821be44b548bf90b2072445f50078cd6401c19251eb864a2262804c399064a19ac80444818902384a8f4c59920e23ec28efc3551a2947361d08310a2b30f148ac50ef903620843b9878b21dd46d61ba83d09f930d2c1c98f6d9e823f241ba8f6c87b31994789401f87b2007a3bdc34b0ef509c61d282708647)) (q (ReplayFast.packedGroup 6 0x25c42785af07da0fa41f5850b01421f440d28715104e171488981c30cf202dc24a8848908b0c2c1df85a9037a070c0aa858d0c0e04f442f430b819a0c2a247c8af026e21142478851039604c4818886890a304dc2d783e707d61dd42ba887d10ea16a42cb8f7501261e742e7885108b122be2478845038e0fa41f685af0a161f3c3f387cd1e4a1e9c0e583e707d622bc43e888b10d216a42cc877523fe3dd443a885b012622c6335845e915f16bc4578911123e3cb42cc91ff11b2173c4558397092e0c9437589090cc2099c056874b06fe436c0e148af8b5e1e842e788910eea24f424d894c8f43165c2cc87a091231714327486f8e96418a422c48f012e25744378885034a07142db813712320e7c04b8267128625b4371884490df025c1f383ed07d20fac81890630b8a0f1c09880650c420e94460896d0e9603244a9894303c216d42cf866b20aa142c04987cd0f4e117a42fc1e120a91e8e2c6813c8e970334457464f873e0ee431046098772193c395448f891e025c1f383eb0c1222142d781cb0b2a21a43ba88750e961e7422b866311151e7604b8885093621ea3a5c3e707da0fa43d287a90f6e1f0c3a54609812e1824818906300ca1e744b687c30b3a226c354828f903623a4372828f0cc6250a3cec0970f3625b23a5c50b02e2134a304c595039616bc26284fd07ce0fb41f4903120c604c46c287cd0f9e13bc3f384d309a2173c085817b021a1a9c3ce809707ce0b9c395856b0b56182425488de8c130214032874b232a182462180d919991e76487849b1a2e242237bc09710c624622bac1312061123e2ba8097038e25b21f0c3e707da0fac37b409787c2025c48f80970f4620f43ce84c507d2123c0d28869220622fc46c86b10d7231f2247c79d0b3a1b8c04b848f122a241429d885f10d240c4098886f0141217e3ce848f012e2454482853b0b6e21623d1c85f0f3a123c04b8915120a14ec1f383ed07d21e8c43490310262247c2ce84d30f7e1edc285886f8b6a243a42fc5a50f3a025c085810d213623623d1c79d091e025c48a8575123d1e7604b83e1120a123c48a879d107a15244888f2d11b2247c1a886ab072e1c4437088ab100a3c7c79290df12111e7604b83e10b7a24442478915120a3e34881856511562364574891f092e151c3d1918b1e4a1e72426c3ed07d221ba1f0c48f109a1c041f0856d17f121363808bf90b4a2a2c2e885a50e5634c42309197095921162cf80a0905f12bc7f5448f9bfe123a37bc59b08b21bdc26947a387ce0fa421c47a18eea25223cdc3e707da217a247c48f012e2414250890e891f025c48780970f3621a424783c7117e40c428f88b1206d1e6e24780970abe244429b81a50b72216448f4695927a1ff4422448f8b7616942f187010b7616942f08497091e025c4848d0f1156199c48f860f87ce0fac2cf901d0649123e2dd90e081430fb41f48890812f02842478949091e028404b8695127a343c4598f2d11be1aac1c9860f0f361994426479b891e02841568d0f11651a562a988628c1f123c05083570696211488188de891f16f42d1848f0a6e42e2247c48f1e3e231c1c886950f461e2c307885506ae393c46a81c51c1a222a307c6950f461e2c2478f1f118e0ab41c89103016623bc1a58e4f07a223541d6860f11151a5624788b7012d123e2de85a32172123c41788630d2a0d5c1a5880b11c6159441a448f90c61e8404b85bd20c60f1c03288bf091e3efc46588b109421e6a465c3e707d23b3c44e8e9e916316f41f383e90bba3a7444e8ec6891f025c83180b70cf2123c3d0806510c61e6e457894c891f0fa41f584a11162123c7c0879a917f418c6849182913b2b9c80a482f9e3e22fa3d0d0311e3e22fc41787a111de139444e47a19e3e20bc4638097206222fc1d6834b221e1e243d088b79162255a417d0311e3e22fc431869506620d5c1a5880b11c620d42b2909090171394796884a8d2b218c1d68f1f012e16f446586ab10161b7c35f882f0f121fec45b82ad0cca1a5433c86ff06fe099a45bc8a51e5a22e2417c3ad1e3e443c0e288a509ca20ba405cf1f012e202c40787a10f1622c488788b691970e4c1f383e90dc22014405880f1e4a1e843c58fcf08721a441e848bf90b6222c431887d1e5a21948c5834b1b2922be06481e11a2d025e01490632062019405089231e3e0a3c45789371eae237415686ab0cca462c1a58fc904ae042c049809691630f9c1f484a1087122a6133889b07462392451c41b1f3a17cc002840c913f103435a489b87ce0fb47d886b11fb121be4298cfe8e4f13bc3ce445b8e4e134a050c89b08b60284437889d838a2152437c86f1136116c05083ad220623bc1a5889d12c63e344638667055a3d54887489d87ce0fa42cd8553113e10e43cf87a8912b115c37b84d090df02840da802888b70f9c1f588948143227443783e7126e169425380a1113e166c4b188a3118e199c22d8093035a0f1c0958824914716fc1d283c70c41028644e886f126e02844638667055a1e9c3fc91ec814316941d28f1d014206bc05883c70d91227e49b84a707ce0fac22b84590cce024c78e88c6913b0f9c1f586630b3e0e4c86f881d0f56226c22b486f87ce0fac43784a7112a222a44dc4a7093a24aa44cc2a70726225e24e867f0fe522561c9859f0cc642f2146c28d065d) (ReplayFast.packedGroup 6 0x19bc2a786948aeb16641f583ed0dc602842e48541102a1f5c0d285ad098a18822a0c5990aea1ff478d838d0dd21a9c80c86f7122a150448246f78aea13142d681c90c433cf431045758b5a15d234ac60f10f919be43a893d0b1614e449f45ad8b9a17242cc86630b5918261e388248aeb18242c585750b66153c43e45758b1605bc2cc86e307da0fac2a7893d1016238c43e85750f1918262a186088c4324f443a82519e362ebc1c0837f014a026c128460f9a2e02b42d580b302221e8a304c54f12b116b61f383ed07d6115c3d5881d1b4e1baa2bac1a51261134e08f85ed0f1e181c0a8807d033912562e184b90b5206fc6d4906903c50b7e1d290a2851f0a3c16f445b8fae23043d288b0851f19ac46040a18142025c147896d092a0284147845b0f42134a22dc49501420a3c22d84d3923e07240e5888b0b16215222dc3e707da0fac22d888b0b66071c42a87750ffa25244b184a920ba1f943d384ef08b2134c04990f888b7170483180b712ae09ac2d8845b0cfe235228ec7dd038112560508969051f0a3c24a8915012e25942cc83e707d61dd449f86630952183c22b88bb0f5247fc3e1879b12b1125604b89650b3207244318959092a47fc4a788bb07d316c439a428f851e166437183ed07d60fa40d285b30392214c3c087e5103e071c2e788590f1a14744888f2d11b114763ba84a90d290fa614785750b1640c40af815d02ae418c30380c91166217c2cc83e905ce06ac1d1851d1096072c488451d90c6226c46c43e987ce0fa4085804502521ae42d686a91d6a147475245ad909623e4471858386a221b22bac5990aea21a4431887d0b0621d443d85990b62126c2e7871b0fca216c79280ab0f1a06cc43245839e7a072c413457587ce0fac3ba88750f3a198c22b860f0f52216c3e191ff0f3621f22b9c7030df50a3e04b828f0dee25742b98885012e0a3c48c83ad0b52025c796904d11d246244604573812e0a3c37b895d09721704818815d02ae418c30389f710bd0a3e147877506f50a3e04b85c107760a3c44281a50dc60fb41f5857312ba3cb447484d98f1a205426c87d68ae7025c3cd86a90f86206c63b86e51182198c78f8942851f0e7c04b862122f625742ce879b0d52226c3e1828e89b316e44a94495927e220443788a912b1123e192829f1e7d08662608157022e086222fc4a30b9d116e1f483eb092a128c39b42df87ce0fac44491e68143160c247809701421ff47c68f1b175e0e041bf80a50136094416f837b1292165c4b6437b812e16642cf894285bf024c04b83e707da0fac16f896d1286221446086e3034a16dc33587d70f4a117a16fc09307da0fac2d782df034a20f437181c90fae1e944244373828a053c30342df85be222a128d151116612040de40a1891e160c050809704a2164c2b9857924063ce42ba896c84a3094408e811106f60dcc445437b84a2044408e810b07ce0fb41bd84d30f7e1edc16f811f012e116c41a88e888b7047c088811d02160fa46c28131115e0f864598d8e86f721f41b9c8b320c5094604b83ed07d209444ae896310fa24f42d782df035619bc1d281311172142c7bc832484a3025c1b9896d128622141f080a501360dec128891887c3025c1f383ed0f1e06ac47483a50d6223042688fd714d10dee04b83e707d6024c052809b015612044608fed0cd6234422f90b309b10dce1b9888b12920dec052809b0a110dee1f483eb035a06ac337858506fe04c40e180b712ae126c3d743738b5e0fb41f482df0f1e06ac1d283730f9a142c098866f106a21921b9c3e707da13bc79284d10d62237c19288a485bf024c052809b015614241f383eb10b6223c43a425189021822050c48f0b060f9c1f683e9034a16dc05085ad10a2213439e88a712920944173809305be142c3e687a70fbe255a16fc2e7026204ec480840106be03940cd425187ce0fb41f5810b023e134c22d88ef0f8a1f241b9837b0f561c5c41b86ad07c2115c12882de914f160c24780a112c51cf605089630b5a214405083e707da231c0ee82b70156100407682e7120202dc08591fd0e7a134a428c5950b2e24f2426c48f0b0616b4050883c906f126c4ab45ad8142025c4b640a18b6e069404b83e707da0fac37188371e721e3c867859301261f5c42680a10f4a205435f8131027616b442481c9118222c44a1484987ce0fac45588b1121116b62d688f5064a229a41bc6e30b6e06941f683eb0aea480c41b87d70f7e20543cd816f11c6472c34a4575812e25742ba88e88b07123c04b85ab1e7a1dd40568f390362345c059837f02221e8c424888512da160c4ae88e9034a15d2424c10b109222bc42847a383620dfc45981bd1b5205243d1848091670334064801c915f0fb443e888d10c92146412888a909316bc41b883d8392247a41bc1a5039224442ba88d8906b167444d4583812e16d44a945758dc60f9c1f683eb0b3a1ac42c1445b87ce0fb41f5859508b514262409030891f123c04b884f0a12166442a4509812e213c1f483ed0aea1afc28487cf0fce16bc2e784a3109115d642a86e309fa15d441b88350262059c1e38850906b1b8c04b884f0b5e0fb41f488b30a1604ec45745758dc6025c42785af07da0fac1e08851026215d441381a503921e0441e881f0b5a1e3441a48b387da0fac3e6870d034a22be818882690a3))) (q (q (ReplayFast.packedGroup 6 0x172c0e589bd02ba273c1d58a050b8e136414f86c31351241e2548058920b23f40e384a914ed240602c88ff894612a461048fd93ce126c4f448fb8cc6479a0d9c0ab036523e62d885b314f123de1528a1e91eb0cf424748f38b2e16544ff48f18cfe0fee33383fa91df078c0e0486387223eea02cc0590392072c431897d12fe25d44c386f3130247fc796897312ee0d2c24748ed8b8612e410c89f7019a23a606e885e91bf1ae474d86ab0d52274a431d03102ae170c1e3917b20c601640e588290b8e05740648607108e0d9442f88630d86237c4fe89ff139e16c47bb48df91be0c94247881f138226fc3ed84168d8740c40ab85c3078e057441483a50e061b0a46fc9ab0de626b2431c6b90b8e276450986ad1a8d123e1c9848e8de711cc7bd8416892b1e2c727424d87320a843f942198b52170c24a80a51b51070e1ca8235087a3cec46f87b30ee21e9c16c824b049a012a0aec5c304320574052809b1166078c0df415d8b86086426b83e103c622cc0e1405990c6171c3818059038e1bcc5f78a77185240c41a2855b206e418c0ab815d0d7e22cc303880709ae2ee2379c1c70de62a0453c855b0b621c6c41cca35074a47fc3408a7a8de7170c1e38fbf206e418c818917b10b6147c06481570a4a078c2c886070b52464c26b88550d721bca26bc3a3025206aa1fdc2a10d2d016627e89e7137220e44ed89e90b2e0ebc21e85b107f627c437180590b6210f42cb8fbf20c619e405b84910e2a1fa42e7855913c90fee2e3870280b325e40d280bf11d2464c4f585cf0e361aa43f187e5134a1cec7c084ef1e4a02ac1d281bb091a3f2c0d5805902160fec22a84d691d31b8c1d791ff1e5a26944e58235064a0e647e948e7846a23961508f3a91c7071c53b48499fd22dda0e1c1c3070e21246d4414d876a053246cc8d91c011fb63f6868891c308a470946c38df61b0c37e48df8b62428246ec8c904d123667208e5485ff188c17f47ed847e1fb246bcd13162514d62e086ef0a6923564678a6511a31ab455148cf8f1a3f2c3548a5e919b1b2c30046498c923e14433c15310cd232e2ad9208918f186c8e24885a0762212460c5c1176522ee1dc8fdf10520d9c1ee4885910a1a2245cca5321ca291245bc26f114a19b2453cf931bc20caa43fc87f0e0920b65e9878d18c904fe09f8e589057229c416882a882b17cc20a48b19caa3bac457c68d1dd922ae6b4826c915316642cb8a04914f20b465748a584de189c134489b803a077c048488f8ca63aaa445c58721c518a6204862914cd2226365832a8a5f14bc29581510a35221611f826e910308ec81e46f3908e0d9474546c38d8621d416591550de521f62d8906690f709bc1368043119121d62f985f70bea0b2c7e2485b8cb621660468444908f216c423885890d3153c5be485b908e216a0acc16102b20072432c5b31519218e2e3902e90b70d5c1a589c890b3276c1a88bac90ab400c5e186a91779214e1a28ac890a3214415147058b0e1c12428d0c12031213e161832e909b1aa426a484b91920242278c7530e4a13c2424c5890121210600b84c11b151a0e0a88682907b153c61540d38b860f0c0e181c102ae034a41dc6b1151d20de85f90f70c1520d62cc85b10cfe173c91f86988fbf19e435f860a8d03153c3404797887a445422b46e9894a3ef2341c14700391a0625485970d52198c7e5881b103a207c3e187ab0fb6173c2be857b08ba2a246b644b7869e364220bc5b1093641721fdc5b3034a02fc24d843d20ba1f8c3f28f810fae1e9c248848d096e1f7c341868107f60fe43748797082d1ec63d8905c904f09a4136861b1acd20962bd888c90170cdc87e47f18a9e30da3e4c011000a04ba3e2cdcf233628523dfc553159518861ab862087cf155c1f347af8cfe40023d4c56b1cbd1e9633f90668f4717dc84447a18aca2ba23cec59d0b3e318222cc3f908b11e6e19f8e4e8ef71aac3548be28e7b0e948ec473594c21ac454f4721a00a1faa38bc71705951b1615887208be31b142f84261869e1b8212ec25d04c20e2a38bc5ff0c0a39ca387c11f033d1c2e3318665168502c608e80b105cd1c1e2ce91e6812f042400e4051812e014237bc0970e1517c604b85f08dd3025c3f846c5812e1c3a34ac0970e0d19be30d8d3c8af331243848d3487db0e8c1f642d19e4a1b8c8f38fcf0af20b42310c9d5068e26622e4c5b1141104b61cc812c8b5b156c1a888068aeb44a462a45418f1a2f5228ec33f0b3a345226cc6ab0ef509267b8834f0491108e8d8801c87db169469781af007a0fae1df883b010a0c5a1f3c10d1ea10dee3228f87084601a484f428f9166070a140c3c10d8a1bfa050c67f07660a0204bc541012e25b42a08097051e2574050853d12ca155c427853706f6134c474437b812e1504147895d0b3a1b8c050853d12ca155c427858b110a06941f683eb09b10a3e2a0809701420f9c4b2854b109e1ff448c896d0a3a250c1bd8baf1f1a024c147451d812e150405083e712ca152c79e884e87cf025c2a0851d12da162c44289530b720f9a28ec541012e0284427855d1265116e1dc85c30a3a41621f3c1a5175e024c37180970a820f9c1f683eb015a02ac4a1837b08b515062a080a10ab224da2a0c0a10a82156c2ac88408a83166437180a107da0fac2e485ad0a8220543eb81a50aea) (ReplayFast.packedGroup 6 0x3c215ec059038e1da41db82b50f1a1d8c3288331073e483c2cb84a911e222ec2d885cf0fca1dc479288cf11aa29cc5328aa314860af41ca91e48f1b3cb43c6476980b20ad43b18d61073e165c4608931241e12a447888bb0b62173c3f2875d0ee23c9446788d5145a29943b48a4291772a74446c681152d21b63fd80c6906f12a433380c68f1b0ad41db8651097216a482d83fb24ce026c84680cf1ec60a4a3b1c2b504760ac448f4583856a358411d891e8aff0fa452e43fb873e416c7f78606856302ac15841c389521c6a02cc1c300b20eec2e083fb22f60704414815d123a055c30382e7021615fc50289dd139e1aac7cf457f80b20eec2e083fb22f607040ab860705ce042c414839f02ba41643b180b7123a193c0e1855b0afe2e646048c5f168e0ebc2d8867f09460a8480085cf0b031f6c3b5457f8ab616042bf8b6d10162d722bfc57f17a22c54096c67f054204b22bfc6a910160d44854888d18022c8c1bc83750afe15ec33f84a311c91606601858317a50fee02c81c307f626f4502878d135219941cc8791103a1d84543809320b616044ff478d80b222a40e18a050776171c15b80ab23fe194417389ff0662042c354854f0f1a277486389cf106e24d44ca478d9ac235d44e745818a9e27f479a883513290fee0e181c714962a542ad8a8d1136245216ec9ad0d0226ca0e1c0590776170416e917b038220a40ab81c3073e057432783fb0c0e0b9c3b1810b0b022c3c5ba8ba116ce23345d345818ab61e341f486811735070e02c82dd105241641dd85c10382055c05b917b073e0574327860705ce042c3b185811e6a21b44ec89b313c6283415e83390385160602c82dd105241642e083bb22f607040ab839f02ba181c3b1867305ce042c32786b9016e165c45d84a911ce199c2ad85810b621f84483d23f0b9d160611a8be118de30341a88395057a1ab41d7858083870ebc2d8867f0385239e5a68b510cfe243c20b48cd868a1ab420b8395057a47743f248bb80b20b7441485c1077645ec0e08157073e0574303876305ce042c32784a90cc61e341508f4b0f211e362cb86811632160c5924763856e22ea21dc4a9075e16c421e867f11cd0b7602c82dd08760fee4e384a9073e1a044e084b90b523cb48ff905b24ce26d41fd899e8877071c52984a9073e1a0452784b90b523cb48ff905b24ce291451783fb812610ec48943e78cce1d8a16ec3e70b2e01641cf82dd130e198c34089811e5a47fc82d897712e6024c35582350542464216ec05907ce0eec2e385b307f60b7479688370f1a284c4ce84a90a9e0a9482e8935247e241a3c6cf2d073e1e34254886d8cc61a044d689970f223c9c499478d9e5a0e7c15b80ab0ca20b9c17688270d02277c7e6899685bb01641f383fb0b660eec16e84a9127226cc4958a0c85bb0e7c331886d0ce61a0416e89d31342416c1cc8791012643c216ec39f0d0221b433184a90b2e0e5c3c686ab103620743b9876105ba0a6c85342dd8ca20cc416e82a1150e39ac0498487a0b61ae216ec9a3135a0af42d4848705b921b61cf8597056e02ac8ff865105ce0cc4085868113be21b44e943fb8d96230446686790b6624844ec84a9127626cc33383fb072a1fe43ff875d0fb62a1c82e809320b6284a49dd1ff1426267482e923f2339248633c85970952198c126892113420e5c79482a51311248633184a9073e165c8ff868113a624844cb4933854a1a6a490c397054a3ca2489c6ab0a650f9e0e380590776171c490891307ce29cc49d8837145a0a9449a867311e224ca49dc1c700b2248448983e714e60d141d7859714ca0af449c867311e2290c11a83950ec6024c173905b02162a8c35c86ad0b0332142c0476389521eb43b18a8692730eec486c2b712190f9e36588c10cf22334254859714ca24bc4788a4307f61fe43ff84ef0fb61eb42e780930af6416c1f38aa2925f299415b91ff15461ae451686ad054a194c732492180b2071c1cf83bb0b8e24bc4908f2d241e20dc3318937054a24d433989330d0229ba499c1ff068224ca49acf2d073e0adc055865105ce0bb44138934926f1a0451349358ae204fa499ce291c7e0f6c70f4921873e165c1dd84a90cc61a044908933064a0a847a54933946628f451883450b520af435591f10e55248615b80ab23fe19441738a6f14be0cc4490492f8d96230446688c10cf2071c1cf85970952198c340824d125e28f4498c4b90b52416c5d89266925f47fc4678a27103a1fec8ce44c9a1a213247e5492b854208d41d9843d0cfe43ea3d6c5970fb61eb45244925998247fc90749238a9a47a2490c10b10d9149e3e48526923f0e7c05585ef21560b9a48ec5c30c9e480a48cc235054246b2359c6b309ed24565118835854a20d2489c55b130d24467f981aa921f1f8c7c0887c921b0d9c328465f8cbe1112484c9091c6523361dd835b119a1d34485c643229524261108e80920f1a6c480c6630cce26ca478c6630cce290a32fc65f071522be1c88393168d226e2558a828fc31274478470f9192226a36dc03120c114fe34888ae85e70bcc6e9452986c21c3a26dc3c90fc111e61da84da862b14fc23c42e38c2e0c52158c52904760edc158839d05c50c361e3830c84af0e4412b46c38b761b6a2e5c3ab075a292a02cc90100b2241c0e581c912f901664808059120e)) (q (ReplayFast.packedGroup 6 0x4024247881510361dfc4eb81e50662450c3e182bb07463cb417b82f91f72284408586a71e9e28523e9c3a32136045c30381b084e709cc37f46bd8ff6282c24e80c71335193e7558ee5086a3392149c6411f260a4a2fcc5f9069e1af2162c2a51335097e12f82c485ff22ac1c482fe8af70e944404541934a0c9440e87fb13d21274487414b943220fc4f7413982d2052c00d8059039604e44138c29184a2fbc79682bd0d820d146118df7165504e60e381690296006c02c83bb1e5a15042d781390b8a0af4818826b22f6448c8ca895f0bf6193a09cc13914d62a5454786c1068a3d343e9876e8a8b20cc122454198ce156c0e38a910b8a09ac5ca8c5b094620d457741698296006c02c857b078e1714488903104d645ec891919502d2182408181cb0a82151400d80590c9e211c5dc8bef18521d1e36088068c9f0f1c1cf82e707160ffe12283ff127d15066338c0517aa3094405864f18c104e609c813714d5052e3a388bb0e8e40c40aa85c5078245ec30380590036072c0f088cf05ce042c901855b0a821f94402882d0b5e052c2e7482d97aa21141a886e08a83480c2778f250a8220b425a8935117235b22a0c54118cd233e6128c2917720c5461148bba0620c2c83181550c0e135c45948b98d522f62422c77b18cd1d1e00d8747104f072c47147478af60f0400d80590b8e0d6c0e38f2d152a24ec2ad856b144619cc51c83590cca3a222bdc01b00b2072c0e38a9114b629dc5118a95062a2a3c8ff905b1472024c3328791200a095226ac575071232d2104c39f1e11078618588450192082442f81e107020294303849f216d11761568a2e85bb2a641f48aa6857b0e940558940827f0abc559401b8396006a043c35b08a1006e02c813f09aa021c00d85450b5e418c05b85970b8e23fc2e787e30fca3e0479282dd10fa19e473c401b8b8a0f1c8bd90630b2e171c5988c3b019219ac1928c2d103a10f424d83e90f56117400d809310bd021e02c82bd0ce6171c2e2864f0ad60f1c8bd906311a603242bd85fb05ce029449c894b1066021a2bdc8d30b8a193c8189063078e12a42a280b70af6199c77380e301ba194472d82e71a3e092c3a38e048af7209c2d785450b2e173c3f28f250896472c58c42bd8ab6418c06488d300b217141e3917b0b8e193c339856b09520af42fd82e701ba03646bd817b19c50af625485970d720af42e785b1169231c4635866b11b50af63f287e91e4a1fec15e86bb11fa1f845a944d580b2071c09f84d514fa15142d78905117513560e3805909aa15142bd8f2d073616bc45c87ed89521fb23c0d0d90f0122e65218681147915ee02c84d50b5e15140e3857b095215142d781c70fdb165c2e7871b0fd21fec3338735818e28b22bdc59714861fb451844d5838e0e7c26a8f2d128513560e38a3f0cce12a455383251036207c3e1855b0fb6165c2e787ad0af6024c173905b02162a7c39a84d49067022c49f482791ce2c3a1b8c0c7157904fe09f882700b23cb42a891790742071c2cb80ab0356182453e8a7b150216bc25a84a90b9e1f9479290df06e224f2413c13f00b2171c8ff855110aa1ae42b585838e063c0a09fc1c700b2171c1dd858310663cb46e7856b1e5a0e7415b82b1122a02ac49d82e705da22ac41385f3042604fc49b8a2c9067071c1ce82470b2e24548ff84a9124a250c2d785cf0fca13bc79288cf154624d453245838b060adc6b04583838e160a3f6c4a920e2472a2c1c39d0776016415b8583015624ec8ff82e71b9e22e48188609063a1d1c41987ed0be622aa45cd1ff073a165c4a185af219647fc2c188b9125e233e2cb8663119d250e5538681153d25068189063232a015c0d5493fa35e444a488c0ab074a40c48ff9195122124f6816843d14f124ee15b86509273127c81849358d5a478246ac24111a923f647e8b0a92630e3c15481e7237a0de416c486d90da1fa212ac2ab04a924561dc80ab209a0adc17385850ca245ec7d681c091fb0c945d446bb96920c9463844c781a2467c7f642dd98620c9459642bd864a439458d4059857a0b7426389e700b2072435d897c90cb16c443244c78396131a465c4b924cd131e16e82bd00b2071c35d8a7685bb0af416e80590ec626a479a8a050f22199440e87fb018e265216ec059038e0af435d876314722a543c88665103a1fec511889b018d0af615e85c304d6016215ec4c7057a3cd416e80590b8e25e44c387030726444433c86850fe620e41568972898f0b7415e898705ba0af426389730cce12a43c8881d0ff6031c4b844c78ec6016216ec1c9057a0b7447e81c913e216cc48a89a5098e1c6a3c6c3f91d650b7615e80590ec616cc480839f1e6a1e3416e89310a9e284c3c8881d0ff6031c46549318b2e1c6c2e787e912431fec48ec0c7133924561d291ff0d0227aa489c2ab03ce3772263c559098d243e4d28667018e2642472c9a5131200544d048d5877a3f8a15ec1cb057920e61d280ab05663d6c33683a5047602ac45245ef847617ba15ec2bd038e20e42ad8597120a235241cc8390fc9235647c85ce90733c9454083251071233606580cf003922ee540871b14691da601a808085cb17e41a686bc857b071c02c878d057a483c2e383b7056a1d8c328839f0b2e12a447888bb0b6210f42e787e50f4e117404982e705ca09042fd80cf0962) (ReplayFast.packedGroup 6 0x5140ef460380d606822f8d0e90f7d0b2615b8484837f12042c38585038206fc1c280cd1166180c084411585263e6a05dc2c9022a42da05cc0bb017217c234ed12d013d19365e081c514c518e6154829f157518761a48ac48c2f402c2f580ec898f0d3c263460186b60b0c30e864d207218e430045b98aae2b2a265c5471c21131e7218d331ba9123e2a587c48917079c51542fb82260bea224c4a11ffd0f962a386de8503341c14043e18cfe122a1e1c34b21cd0dbe2538e228667413c19742c7a30e0f948fe423987120b1c48d402b8336147c0d1401581fe005411c8a93066600ac472433384722a4c4698c27168a476c11c8a9318d22e5c11a83ab055a418c8189149019a050c603827f17ae181c3c7423998d208e446d8333219e2f5a199cc27075a2e5c153904d0b26136212ac35d112d08e66138c69168a0eb415691db0472301c12a8bd7184e0eb46348393067e455c86a4255855a0e4c199879907a2318c3c28baf0eba024c12a8af084ff0e4c19982d1125908e66138c69075a2d14381918917ae0d7434f423783ce379a015c2b3047600aa101c0ab11660f840a4870e840304740d641bb86e6066a00ac0ff002a112461e8c2f15ba06ec46d8b808377245c33f848f054a03ec53f858b229230e45fa85b503fe0f0a07dc2a50cfe127421e86630b3e1b8c0d285b90766419c79d87b30f760dbc11b82390f4e3c9438687410eda251486890c3037609fc01786170d3a03ec10082030be1123e05b80bf20c629fa224c48f08922fd44698a7f034a2ccc61e83990b3e1b8c33386eb185e205440e843d093a16e43eb87ab128a115c049878f175e2f041458c3523a6132c863444991a629fc0d28c2f087a2ccc61e83990b3e1b8c33387031f721bac61c8815103a11243d58c35128a024c5d7448f96662e0411a82a1098e2fd41d7848f14fe162c8318c39016e1af4617448f9666123c5c044c796662e048a48a7f091f052c617401581fe209c24788db00290f0e13f8dfb0f4900563318015119e47fc86786b923a61c0c1b18e9a802b198c5d58aff075641348ff83a5219e02ac2c98c7917d606ac00a810b0f0a13bc3818fb9221231ea015c02b0786131a472c7031089123e24788db84760acc858448f83b61c0c422848f1552294451583930b3e0eac1aa90d4891f1c0c0ed83ad091e450446d839311c7167c86a48db875a236a247c3ad03b63ee446d86e30726167c86f90d51036207440f834b0f861fec867848f158a24cc5b2448fa3fe433c5f291d3091e2f9a46dcbab15fe236c3c487fb218a31ca46dc015219e2faa419c8db1cd9209e07f88271065236e1e78e98919f304c19d8afe917301f400e4897858646e2413c8d323b619cc38188970b3e479c40e88210ff61e2c41383ad1172233c8a0910e904f290454d849d104d22e638191db0ce6225c2cf91e710421e2c1c983ad1172233e5a5849d14e922e6887833106961a7c3028ac4912f2d545548c7307220eb424e8aff0c0a44cc0634833a3b619cc419484d81261e3a419c703106521162e283c723911a7e72882c31e72047c1d1869f201d20d658e8b6502962f7a419c2b903b639b2416c0bf0f491d361e08faf0e9a242c37f4827818e28aa403c34b221d048e1a58e4e8227044c091801c83b70abc1538aba83b307640ed877e857714ec8ad40ff857637fc07f4781896a21323bcc1f100391c662da84731ef225ea302c2a906aa0f422a0c3ab09b10c367e887830ece1de418644498b6a112215dc0ff1a1e0aea247c1a50b6e14f425a87808647129c349431f8d563f248858256857703fc1918e0d0c0a123c4f389a513720c7c70689b920c60aec4f4448f81fe0c8c302848f135238344de83ab0cca0ab42a0448f81fe0c8c30280ff1c1a123c4cf88991355123e83180cd01fe38342d287d3091e26d451b898a891f2264247834b13a11816502860513e11af62da843d093a44c2302ce0d1366271c15683ab141a19fc3f087f70af71d9c245d063016e4002191c32301fe122c4f389a912fa199415683ad0a833d044e783a31e5a34bc4ff809308e6095c1aa899489170c8c2a0832301fe24042bd848b12e515ee1d685a50b3e23ec410878b103a1eac480848b1356251404981b107462392245c2ad0b3e23ec40e87fb23da00a2191ca05064603fa22cc59b087a126422c432393e2261c19183a313b226cc1568391075a24041a58a0d07a21274490878886db03a47364323930e34bc04985a5035e26cc1d68901141a127419189d91e5a284c2cd89450f4e1fe448e432382160ab41c8834b07a21e143ae87711262267218fc2a70542269217bc5b5087a126424542c582ce367213ec5c311dd03fe07f82f70ec603fc17b8a03138a282c50c867f093a0b1433182b70fe61a5c1b7836d072e1fdc4eb87671ac209f217bc9b114320e64501866721be1af440e427d933609f44f042bb816e127438c414b893a16e449540ff8576052c15983a5015641340d58f5b107216143028657056617bc2bd83231f6a0c7c07f42bb93de27141538a0314320e4c44b8a0a829727bc0a588d3130a0eb44d88a030cce282c24e89ef133644fc0639133221d052e4e289b11406052c4c289ef07560ab411a9063141602dc33f8f2f0fc1052e50181a5138a26c44f7823507560e441568a1902961c0c37191890b3e))))) (q (q (q (q (ReplayFast.packedGroup 6 0xebc33f90670f761db420c82031621106615087ae837b183c0b4c0c320c602dc0de841900b216640b489d1078627544e78f350aeb19fc43e85430e6d14362ff91c2837b1dd406183cb037a3c7c28641bd9396006c5dc411983c21d2c08c81bd22de03ba286cb11178604b45dd42cb8d4a0b2a1bdc3b90ca1030e0df80c280b70dec02d91128117418c2e283c7223e022c78c91128187030c0ae850d056e358415e45458b8a0f1c820854522251436061815d0742171c381850c81870574061454595ce414a286c3c71f7e40dc689863f047e15d226ac5432451121e3ed87b91e46173a22dc3e913d10fbe2d5872b08b606c21e5c3cb07de0f1c2e284d50b1640c48bd8b6316be050c30782030c0e121c5ae44d587960fbc0e589b4890f2d9c5808baf07d214e45b043ef8792171c47283cb090e05a44e783ef0831121e2e283cb0792171c68b886f0b5640c4381848701fa3efc81b863f1a0e45c434444878792171c381848686f30cfc1bc448b93a647fc4d0448787920864414884706ca072c46f89d8889f40c40a183c70b8a45ec2c58bd117ba080c30384a90b5e2f8458b8baf0e3614e45ed420385be413439e81110b12080a20ccbd9003627621f7c89913a10f8632990ec87b3341c42d9172879706fc1e543d5857203d21e5c01f00b20f1c1e485c70e063efc81b863f0796007c02c80c287970e8426a40c3a0c603242e283c722f622ec2fd85c5078e45ec818919512be418c1d18f2d240e030c8a343c38b5e17221d8c9070d2d06fe79c878f014a026c0df43798d82445a1b3d07111f50d3601e803701d9030e061854507150ca63ba83050ce63772190c6ab0dba200c40287b71e4a1432189c3b3215d0c3e1d8877d23a90a4620c8290848b0e545108244860b0e7c608409780fe064c04b41f3a31e094a001c1f30eea000a168ce0114b2361a10fd03b0be63dba0f9c2d103e62f0461e8b33146e2b720f9c2d1043e234c0f98beb163a087c1c98b650756000c5ef8beb0cca0a6c437906317ca02dc2ce87af102e1baa10fc3c303e6000c10f8f1f1639087e14d81f314c60eb45f583930006199486a859d17ca3cf432689d683e70d2c0018f1f043e234c0f98b55043e0e3c14d8bab07563f443c1876707c231ca10fc0031e3e07cc5aa8aa9075a0a6c1c783d115fe079c3c28771043e240450c421f843e000a12ec0bf0f5d07ce0018f1f03e6000c78f825c85a33c7c001425d80060a6c16883c30f32345c12e8a41169e071409089b085a30e3c1bb837507960eb4520848b0cca094c3af877305b2042c68b425d800616ac14d838f07a21e143b8875d0f32199412e837905a109761c780ad035a042c16c893115ee3cf447e899a84331d2c10c4245a356094a0eac1d51c1d087e68b8f3d0216474c17041f585a21e120afce1707b637a20adc91119d5040e1c08304802b0024002816c8007087c00183d92062005415b88d30ce6476c831815b020634cc7d98cb282b72bfc55a8af115762bd433f849d0499040e112830f229617cc0fa40158006040c73c90310c3a0acc2e283c715ce452c14d80150f7e453c00183d9043e40c41e383210dde097446241038536000c00a861d05661efc10f90310206056c0af8f891032444a0afc00320620f6410f80150c3a0a6c15987bf0206056c0af834d078e329c3a9825d0642444c02d90ed104d040e15983d920620f1c0338ca704ba040c1908716843f087c15b88ce843f000c818821f04890b3e0719062848b453c00a816f0d45087e81883c707b60f5483190371f7e022c89c41f38b8a09ac15c41d59c76087c67b40038f4a0adc15a867323b6091448581f30bd6039406f80eb0006087410281d523b619cc6858e011bea113c5a28c69146e2f5a001c5eb1f2a448446081d5000508767468e0b043a38e20f9c653048a1e9415b91db0ce60ad414d82cf061e07d40f985f3000a0854112ce8d1c72089467942cfa3b619cc57f8ab5158a2bc45158abb0dc6472c1cc859f034a08d41d986ab102a40243bf9191059e024c2438e96861f382c746822b19e509163d282b723b619cc1dd82b507b607541228d33061e037c0758003220e235c2fa9174861f0eec65491750bee17cc2fa868907de441c367831d06be364c0ba80fe848b1e9415b82b507b6075448583d523b619cc12285eb01ca037c07580031f720c3a0eac90b03aa0c4c0f3848b16aa2d14586870f01f62d2a189cbd7106a298a187c36703260b9a122c3bb06520c3c13881f503e617cc2fa80070d12091418983ee861f41cc18783ef0cba3f92194d16d0652382c0fa81f30bee17d400380091185242e55a8af114562aec0a58af48f7f242c3df49118c9e10c421b8cce921f3324741842d1cfd1e9600a816f0f4a0d34381836b1d3224043318a93038a309a485caff0cc62bc2482c0450819187600a816f0f4a476c1a6870306d63a621a6c34d0c3a2b72480cc3d038a2aa247ec64d091607148fa8b328917122c52048ef99e6060c77b48e7800e2f3a3d2c7a5119f44d400a47a5802a10540b787a4869b0d341a98bc0904f31645c68c45183a226462547bf95fe2b745628af115760eac1c9834911c51e963819169207e3a52387ca41161a02fc5a5470da3a63a6a35ec0a722351a7e06d906283b7076c5c082a515b9123e0b7848e88b31e9c22c414f829e) (ReplayFast.packedGroup 6 0x181619c87468aa314e4450429f853e136222dc53923d106e60dc85950b2e116c00f81391e5a27fa22dd1570373116c00f8059027206e42a8897313061a5c4be85af0b9b213c4b8455188b60b34469801a88b7116c166852991a6030a22dc1b91e5a1e3c294825509ca19cc0498f2d074600ac0dc841708b629dc54a885d14d62a3c1568f45067e199412b445b8b8e1c0c049836d064a19ac40f84a90f590db6540845b0cce0ab41b68ef48a5314dc269922c88b712a454a445994fa2a441b38aa6882f1164521437187221812015c2cd0056006c469837087b732ec1ed882a86e300ac1cd81b91e5a1dd409c83ca80570b340158dfd018500ae08f82e7012613947968417073606e4166802b06e21c8422c402b9e7216142c3811f05ce1394796836107360f241db8fe71a0a225c14d838908b20e642a8845b0a6e173491692010a521fcc0628679005515462d8888d10c900ae7da829901b200aa22dc1c31031116651e86811471105e0df811f05ce024c27283610372290c54a86830e7a23c425487ad0ffe1cd20dcc1c7039215440dc89a513e2007c796805908b6279a0dcc1b50b6607242a884171e5a007c2e387030372487c22c8b2f0386308a22cc1c91e5a15442e381b5003e16cc20b87030372487c1d1883511fe0e648a985ce882f15440e481b5003e30a47968c370f1e024c6188417005211643f24551838e16cc16685c70736154400d8f2d056a1dd433980591b9e15ac32688690cca070c72d82ab132921a64d48681135919364d9899d109e28122a8c3bb059a171c1b08f611bfa193427e8f2d023e0b9c0728567246d116e2a8845a83731a0c26981990ca600a46ec81b8909f199c254886d0b9d20d63408b2a904f16642ca8b50903337f453b477d8a9e1df23e5c4dd08cd108e3e58423042d08ae67c8e950456384a089c2c3201a235408946db831e40c2137c2e31efe1b6a11cc3c501aa0e8444083a104760acc05780a30de209bc452823900391a5e02c85430d2d205e5008a17064a26ba401c9810a72260a3dfc5990b2a284a323c3bd041a213a107c20f109d028e12080cb014508e606782388847191c2984287850e083421147af8cc625123a9d23b246642ec66c474d885a3b3a3a4c58721a50a5673488e119f1090e12182948e77396439bcef90d1a3bda378c2b304760e843a446bb80da016a00dc64d0186006a300c5fb03550d9e254836680371cec00d86bb073618046b082b709fa171c3ba8f2d0ad6373c33985af0de21cdc34081c313591cde4d486651ded1bc633989b3140a199c77b46bb80361cdc39d84fd02ce0eec1cd87751e5a13f46e785c70ad61aec27e813b0d8237046df91270de234f46dc473b8e6e072400d801f13ce3cb44f583a30d0227c239bc01b003e0e8c79683cb92fa2604340898680370f2c0e581c7003e006c53b46bb93be278c34089dc829b0e6c0a6464d8e9a19340b480c30e6e071c35d82b720460e6c7968775141e28043408a168d771cdc0e3875309ca1e3c04987af09520eec3c78f390b26047c1b085b31ec2039491b819b0a6e04c42e787e30fca1cec79283130d751ebe5a1872118cd1d4e4d787751402052c50447378eea2a4439b8753120628fa3a9c78f0ea62a9a3d2c6e900511d36326874d06c21a0a3bec55916751a0e2f6811f0f1e026c05286070d0601f40cd476d9eca1e423afc07f11711d4e04987208e9b19343ba80588e4308d415087210f211cf67288c528e6f006c4c1471782722802387c54f0ab2310213dc235053a09ea36ec0f501e2017404046cf8a9e28f2352c0f1211e03d234bc139130519767de80288c9b030c32e81cb039219344c18e5109ca0e8c54f8a910d022a9a32ec64d14fa071c4f68e5109ca0e8c6198c250d0230ea326c5c70e06193207dc0bf01f519362e383a31e5a099c02c85ed0f1e0294303840b00fa00a432981b9896206e230eca7b0d0229da2e4c0af04d915d609c89ec8a9b0a9c1508a348877128c53c416986e2030c52281c916b21dd45ae81690ffa2d841cf868116cd0fa62a6844a86e305a4061837107d2240c3fe843a889716643c884ab20e110ee21d8575161110ee22585b306c20e6c2cc8775023e0b9c1dd865101ca48dc29b8791103e1f6c2e7843b0d02128c5c8444b889600a43c88665095620743fd869b0536408a2bac39b09ca1a04583444b920628ba1f4c37102d2030c1f481c91ca213945278a4b0de629321f4c3a31e5a099c867886916f22c0c1f48b7a86e305a42258775023e1ff417390cf17322e9c0498b0f0a9e12a433387ad0ffe0dc2227c1130345112e0618a5303922e0a21dc4a9172505a60b489b50186071c522416982d20f2c1cd8f2d0eea27044e3868113790f2e3ba8138837b0d6c2e086cb0e9905a6061801f02d204e40e48974818706f481883cb018606fc5ac8fdf16c645245ab86c10262150c5af85b109462d9c2cc85cf0fc61edc2658b5a837b030c21d89b5037a030c1e5843b0eea2d6221dc01f00b204e44de89c713863cd42258f2d138106f600d8b5c82d326e400d8b7881870f2c2e380c3078e17140b49063206245ec0648143090201fc0de85c908760adc0ef90cc8877418c05b91490b16113c2ba8bd9176a10ec58f4575894616c42cc812d162a15d458d45c9a0c602dc8a4858b177e2eb45dd8bb90b5e)) (q (ReplayFast.packedGroup 6 0x16bc10041bb9a6e17ac0d14015802a066a0afc04b0eea06ec0dc870f0cce19cc2a78287043a0cc4182822f03ce057c194421d837606e402587750e1e199c339854f0a860b641cf853721fe0c143298649043a08ba143c559179108be2ac8ae4837708bc02581bb02921dd41cf82db0d56439440d881d0e261fec51b82dd0b66199414381c315c10b76513868114450b6e1cc85990372052443b86eb103a1fec16d85b3089600a216dca1b106e296a143c4ab0db21f7c349422f8372052402581bb05ba1ae43ba92030ce60c1418785b3045e480c57c884f18c908be025814903721ab4117836d08020d7c460829b050e19e416d436d9812213c568422f8d5a08bc3d2833911d508be1178af2861f2a8c54a825d0d5a199c70a42dd94ca16cc3ba82dd17b10b6e33384a9076108be11790e9248906ee0dc86b906da16cc16d81bb0b2e070c1f3830f109e2be21f3c1c30b2e213c57e430f8b66165c25485cf0fca13bc3f181c30cce06941ca84470ce6012c0dc84b5061e0ad442786ad157a3214268844d07cd0c3e1cf848506520c3c568432983ce0aac194436d85b606ec0a487ed0b5e07f216dc1bb029206e416d85b305bb165c0e1884f158d0b6e22e8a608377012c3ba81b905b606ec5ea8c67146e2bba0ddc04b0eea06e416e86b90376319451b8aec8377012c3ba81b90d5a0c3c1b6840106be0a1c2a8810b05ce03940dd4287850e2bca1b6cc09146e2b3216ec5b30eea2f642258bc485b7012c3ba81490372296c5478a95152216bc1f44287869e079c6f58d331d2107f65538a371451012e025828703fa156459441fd809606e41438b11166a439440f87db029228d42d981fd1656165c6a14287809607f40a482db080a0a1c014836d05ba48121b6c325103a1eac40f87db0cd60db4252871b0f5a16cc0498baf14f50a1e0a4804b05b61014143802909aa4852202c2db009607f40a481b900522ee42418c20874f1ab41a785f11ee10c3e3568339061d0b6e0a482db00510dde35691e285b7012c0fe8c29094a171c33987030cce29d2143c5af0b6629f2117c39503ce08ba025c1c9029200a40a4804b037228c45218483147509161148ce480970724143804b02920ddc1d3832510361dcc335840508ae0b6c513834b0d560aa40f3824485b70c9440d877305b61bcc5124405864a20843c5814702a605443038baf080a289c53783a906e11016192881f0fb620743d5866b06da00a21d3c377050e012c0fe81490372171c20283a708af04842b084b91e3641540cf819d0702026c03e8096880b05241bb8287009607f40dc85c7028e05443038baf074f2a8c35c848686ef0a1c02581490372286c532832510421e2c2e38371074e0ea452a85c10d9615ca1bad0d506ee40221b6c4a50b2e0fe4374857d08ad0a1e02581fd029206e40e4828705bb0484151905500822142143ca9514b62a3c143881b0ee6288c16dc6b107220aa40f3834705b60dd43cc404b83fa052416e8121080a0db482a809303922a9c9138325103a1eac0258a9886db07240dc8149080a0b740909055093616bc2cb81fd0b8e19cc381836d0a9b12a41f8449b94ca150c2bf440583fa052420281c9152110160fe8149037210140e485cb2432296c54a829f1495101616e81b9029207f40e481212432296c54a8543093637bc53586bf1e36415405d83730c0e083408142dd839206e40a481fd080a48b416e84a9037205240fe845d0d7216bc2e3871b1546121e35686730e06199c78a445d8b5e299438d84a50051101652d8a8f152216bc9168a9507d3226c8f443358752203216cc54f0ab2313a143c32521e620ec52d425d94ca079c516422f866a47420fec0b31a2e044405682670706052479e82d903fa2cbc47c8b3503722c447d8881f0fb6197420288cd165a128c11741fd83fa117479e82d903720974143854d045f3cf416c822f029223e44918028850f1cf45dd425da46230c45c187f104b908be3908b7c83fb0b640a488f904ce0e0c1bf8d17022202cc0568f3d0146233400e840500fa00a424b80ed07d20a6c3b6829b092e233461b8adf0cba079c3f4875b0ff61a6433c829903fa0a1c926822e88bb3cf416c814911f2099c1c18d17022202cc05681b914ae28d453d8a8114f23ec440f87db0cba1014466812d148d0b660e48f3d029206e416c8a311476290c51e85b109461b3c8f442d982923cf40e4826707060e3468b8111021602cc05681b905b202dc466845d090e1e442c087470d620d2c877474794ba1cf609681688cbb125c32e448783922a7452985b109460eac33f84190ed6483424342d98292072484584050052007424b807d01da0a6c16c4581952e04b452742d983721db454e8a65154628b42d88fbd03ce0d1c3f287ef0ee21e2c8da82d8880b422c45c80ee809310140248a591b9646ea0a2c4a9168102ee0a280ba8a9b12ac2518c1684bb0ecc150845f0b02097222ec54d08b9117e2d8845e887723e421d85ce8e6b0f0419742d183ce0b421f4c1b9177a2f0c1f48b1087cb1b041f24149a062050c83188b3023a0f1c2e2917b0c0e0b9c0a485c711c91c86597812d18551a0e438905c8403173c3e09108829309ac7f680d10b0a16340a481430c0e04f4100801c8c0b1d9c20c449b8a861812248c539093610f42e787e31f021edc24891611325) (ReplayFast.packedGroup 6 0x442c14341498a7a04b423941398a7a04b67eb844a824719943318b40823308d48d641138cca198c59540c38a7a112a02cc01b185d00ae10c8118803700ac00f801a805700ac2948149005601640e481cb12ed01660a4802b05b6295c0e389ca80970e841ae88d502260b0c228900d0ef100ae025802b05b6171c2d686bf229e012c872881f0fb600ac2ad8599038e072c16d843a809700ac0e5813902de0b3416d85c7037240c41a8886f0d72215438190370d463a6a015c2db00563c7c096402b85b6012c02c801b04d6072406188d30056345c35590e50696042c14382a912e1030e0e482db0186012c35590e5103620843b9878b0246070c00d89c31a2e20a4085916b136d030e2cc804b018600aa135c01b0096016416d89a50d56439440d87731a2e042c7b8899080b30b6c2e380590b8a40c4135801b038616ac3818a17206e3efc88e852513f50b6e3ba801a85b3402c69b81ac8563216c2c8429fa1263e74130c06901d908ee3b28492838714a411d81c30b3216bc0a483f1095627d211dc1c30b3216bc25183f0838713f400d81490b8a1dd478f886f04d627c483189b30f7e48bc50689c7016e117c1d586050fc50466133837f1a2e02b408c41b9838e072c54040c392ea0a7c4bc405993e207244c3402b92e607244d2401b8292016409c801b142e0fbc096839f09521a045078f2d23fe416c4ea89af01261aac299843d1411006e09680c30b6604e40a4801b073e06e401581c3139d00ae0a4813905b200ac09641c38386276200dc0c3025a16cc0a48139003606e44e789d9073e070e2a186810386122a0dcc1b9029204e450285430d56439440d871304c226520dcc14902720b6406185b30a9a052409c82d9018616cc2a184a90b9e1f9c389899d0c9a09848ff86ad142500ae158802a825b030c2d98149027207244f3845d03720f1409689a513e2150c0e1412d829208ec05583a505b604b40d582f3139506e60a48139018607244f3845d003626e44e5812d134a052c4f4412d829227c40a480ab074a47fc0d589eb02161542061c139029204b414d8329056e0ad406181b912fa25d44b98971046a079c804898683730adc0dc814900b204e42e383c307ce0b64167837b1b9e15ac35c864d0d563ba2194c12d053604e40a48329056606e4469897d12f225cc4b889770b2e0e3c33381e7068e0dd44c34329825a0a6c0a480590272030c1e583670292016409c906320620f0c1f380b702620ca422d8a008653052409c83e706520e5c2e391011cf10f2e0a48139025a0dec4be897912ea261c44c897e86f7418c34f80c9019a217a194c05902720f0c1948487142d04b60a4813908b204b41cf83cb11a6052409c83e700b20f0c19480c320c640c405b80cd0262373c2e787e51e4a0dec241881686f70dec16f891501fa0c742489112825b052409c845900b204b41b3c97d130625e440185af06ce261a096c8d308b2052402c81390b8e030c8319031016e0334098849b090626bc4e18a17025a2822241c13907ce01641e1832908b6121c24185391382281c09689ac89370b7c07e84911cf1116e09c89ff08b62812248c60705be0e94442841510f50a7e1d5829e890f28342488a12890747a438d89ac88b311644698149027247fc4b98059130616bc4be85970d2e173222cc14900b204e4061848312fa260c2cb85af09521162241c891029201642e390630b8a0f1c06480cd0b52078442f8f53176239e222cc3f1130d030e00d80c312ed0cd61b181a2843b120469f42018dde14ba0a4c14900960adc2e381dd0eea02ac8664169856e3e0c1c390b08293120c0a48201066a16cc0d2804b0156433c46d8f8d209a164c1d281ab02d2042c22c84a9043a121c8e58815103e3e043ed882d107a173a243c4a90b6630c461b87b1105908762548b8316fa1b8c33191cb043a205440e87ab0f2e2dea22cc5b31852308c2438c14866b120c0a4804b1f1a0e94100861d150105a65dc8a5717862ef40b48bbb0cc616cc0d284a9087a20b43d987a71e4a132481642018292120c02580ab219e236c7c683a50356126c0e4810b209a164c25284b7054e171c38184a909962a74551920d0b620cd41008fb908b1132e1538540896f293c3408a52866b12a419a85b1153a087454b43358952173c1b387ef066a29ca252ca951496172c15384d88937072452d8a6502d2226452e43358f160cd2243c4ab1245120e78f804a82270d7408943678b3e0d9a22ec0590ae90dbe2cd836e88af16d4265444d86a216e2224c5b50891112e2ce8780882f167486b4405856e247a15ec203057904f6007813c88031aac7e44335871e0cd21f7c0590e2d09ee1d7827a87d314dc4884123871e048a1f3cf3501fd0ec6867825486db029c378432991e603fa187c39f21fd0b761cf83ee85930e7416442db856617ba16cc8a901fd0b2e0b48b6480370b3400d4107820e0b2a09cc16f027104f600b813c850f0e3c877415f882610e20a2c6d10ad1012e02587fd02be05241438a3d0b6606e458c804b104e2d443ba8b41028a472c40f87db0efa173a143c2d9050e16cc0af854f00961dd41cf86ad05b63ec4340881b096e2ac216dc6ad168e2adc254868304c10b660258775073e057c0dc8b150d022c7a143c04b02be05241cf8775082d08be3328a94843b20948f442018b2a))) (q (q (ReplayFast.packedGroup 6 0x2dca2bac01b180d15ce00d8bfc8ab7006c5fa45598036304a2a8c01b18c5153e00d8aa08a9b006c50845438036303a2a0c01b186914ee00d8ba48a73006c63c452f803630e20e8c01b03a114a600d8a928a17006c53845058036298a26cc01b14fd135600d89ee89a3006c48b44cb803630f2264c01b184d12de00d8c1c8957006c58e44a980362f5a252c01b13ad128e00d8bea8937006c50c4499803627e2249c01b164d124600d8b548917006c520448780362d2a241c01b1689120600d8b3288e7006c5a7445f8036266a22ec01b15f5116e00d8ac488b3006c55d445780362ad2229c01b1455114600d8ace889b006c56e444b80362bfa21dc01b15ed10e600d8af0882f006c6394411803631b21f8c01b18150fbe00d8af487d7006c5cb43a780362e7a1bbc01b17010dd600d8a9a86df006c5ef433780362aa2191c01b18b10c4e00d8c4485ef006c5e642a380362e320e4c01b167905ae5d781210176159404d83730ebe06720afcfc1224e3da476385dd1d9d04ae00280111de504362de85e70822179202dc01b187a057c5c18e0d15020f14095805b1876158c4f8855f186e307c687810d095e177461485790ce607247dc8d2507f22fdc28f81351b59057e60f815f0ff630c4250867f0545057e618801b0e7e30f4095805b1876158c4f8855f183e057c5408313026a2fdc7dc85dd0219057e00d8c1f094230f4095805b1876158c4f885bb105240c45fb851f0a2a0d1481b91130bba17644fd924b0c6e0da4740405b803604ac29b8c1f187a016c54085bf1c1a2e0c0b58c291862104c2da867f05ee1ed43cf87cf02be0fe461b85a120c640c409884570563142c35f84b30562444a0b5c01b187a016c54084af1c1a2e0c2df8c1f078e22fc6188413094219fc7638ecb1f8e2b9c2fa924a80b7006c60f812b187a016c2b28c3102d630a4257810c82d7006c0958c3d0aca30dc60f853706ee440c5e1405b89fa05ac00d812b187a174c2ee8c1f00b604320b5c01b13e204dc2db812b183e30f4618841302d61f443ea87150e820c4c5c1833705ee16f46938c2882d7006c29b8c3d0a1e1afc360816b17ed04ae60f812b1876151c00d8c31183e12841b78a81025630ec2098c3d064627c409b8375095e0e9c687867303923b421d3cd2d083618ec6dc43759d8a34b46d9432380360dbc540812b187630c42da8c1f082630f42de90e118520c8c1ba82f70f6a1f3c28781310ca636346c48ece86eb006c61e85bd025630ec60f8c31082619e433f8b831f6a3f041ba4323803630f42de8c310d7e0c8c33c867f1f6a2e0a191c01b0d7e30f42de90e1185230c460f84a106de2a040958c3b08260bdc3dd8f810e821fdc1d3850506262e0c7da86870646106c3608699039236bc7678bf70536053c4638fc6874f006c0958c3b186230f42de90e11852307c17b8f810fee1ed43cf8715087a0dbc54081a50b6a194c641832302be114c3ec436f803630f42df90e118520e9c61b812b187630c421e8e0d1706307c33f82f70f661e9c1b78d0f03910e9e00d8c3d0b7e43846148e0d170604ac61d8c1f1862104c574867f05ee1ed47c0879f0fee418c45f80dd0a8e057c19184551a310cde00d8c3d0cf24562168c6b91d690a8e8ce8ade8257006c61e85bb0b4a17846188d0f166a438461482a311da04ac54081e302962e0a151c01b1852307c61e8c370af20fe42a983ee83c71b1c8b3412b803630f47968bc30b76343c870867318522cd4333812b1f4e405470581e715bd04ae00d8c1f187a1ad41518f3113e2157477b410d803630dc61e8d0f166a04340958c2908160fe40f1412b9862128400d80ad187a007c5e18d0f02562cd20f1c4a70cce19cc756405b803630f402d8a8118761e844f88137003630ec60f8c3d1a1e30c420984a103c607243398ec91a5a36da0f1c01b187a3cb45e18d0f166a02b4095c2d115bd043600d805b150230f42d28007001200140868c3b0c0e183469a885f178604744f883df026e215435c835106d63692086c01b187a16942dd85e1003630f408681290785043600d8c3d0ac627c42af8c371786307c00d810d187a04ac01e8f1d166a0e9c56f412b8036078c61e405b803630f402d812b03c7029469a412b803630f42d2805b000e0014306810b023a04ac01e8f1d166a30dc4f88bc310aa113440287711ee22b7a02dc01b187a016c0f18c3b078e0c5c364808d0d85078e00d805b187a42142df84fd078e0c5c0e0818b00ad016e00d8c31187a16fc2d28d35078606bc1f58bc306fe3fec5fb81c122f6021424081e313e230ec19b805b06ca307c25091ce82bf12840af43ef839219cc75943e9878a34921f3c37f0e5d0f2e2da84b50a76104c28543c38b4a426a1c7cb911c1a2a321bdc5a3105d0dde209859b07f212641bb872708710d1e819834686eb194c767436791a623921a3c125066902d62d180b486530ca452f86a914c90ca635588d0851b0f1446086cb05190c7e18f8efb1d221b54787431f9fc23bf436b8e9285e7054c44442db80362c745aa8799169d056e0ad83e90c9e10cc758428780361ae4386426b84d62be43558ac284d71aa43568ac6849304440a3819c8433167c86341cb97122d6c5b58417171d04b629e812d2319072659a86671851071e332831f2315070e55186ad0a7a092451641b984ae) (ReplayFast.packedGroup 6 0x57c0e08b7d16f62dfc2d08b770a96128420982170b6a02dc5bc843d091a1ed43e782b10a1d085e2df903120c60f1c257821682bf072c81886bb20c60f1c0b1815f1c1a16fc07f89c3138226fc25789bb0942104c10bcec715ce4054798864b0c3611f444587dd0b4d0706706827d0382072c5c58b870b6a2e3c2a58357206204c410b91130d7e0c847968b5a842f16d483180b70cf221bc10b427d8382418c06485bf078e45ec4748e0d039609f45d481c106ae0aea13ec1cb03820d5c81886bb04fa0a2c15dc5bf20c603241e3917b039640c435d815f1c1a343c0f0885f0e963cb433983b901b20d94487428b8b7e418c06483c722f623a213ed063019216fc1e3917b1c1a2e8420988e91c1a2e8425082338ca63b1a0e0c1631c1a2e9c0b181cb1c1a2e8c2a58357173608cc5c985b520c602dc41f81c1103619e438991130d7e1b7a119c1cb02be09420e5c15f039623b480d416382c6057c1198e0d171613141288b9507f2270c2aa85bf078e45ec2b68ba90d5216943e9857905a108ce262815f039716fc70683c71052418c064827d2062055c45f917b0b4a0574303884706ca06b40858045006e0f840e5416382be38340b189bf17420c5411983ed16bd058e2da816302be38342df83c720c640c48bd80c902620a2c33c91130d7e0aec07f8f4d0f9a13bc38c8b990b4a18342cd893516cd0aee27e84c504a10a2e0b190310262418c05b85b509fa131411d9063016e057c7068251042d08ee1e587650891085e5c78b850383419c7cb883e82c716940b185bf077e07040aa8829098a38345bf8b7b0502130c18b80c902be164412a8b79088a216c32c8fbf00b608ec2ee821684ab20a4128c56d06f5058e818805b1c1a058c80f8b790cc6057c4dc84c51f7e40dc88e85f50cae09445bb84090aaa1e32128c51f235d058e02d81631c1a16fc1e38b7b22f608ec2ec87d284773834354815f137216741bd8b790cc61274372881b103a1f0c3d5884882c738345b48b5900b6057c706880b1371057e706815f02c609445c4416382be38345c78e0d108a1c040b1815f20662ddc1bc8b6a846708cc5bd42178cc6167437184b5042e2054841423386f22dba10bc5b5093a10f463f87d682c7057c2c58e0d1715057e818814320c603243af858b0f7a40cc70685bf02c6057c10b85a3095e027c54587a101ea08cc14d823b16fe2dc45d483a90a3908ee2098b7b16de0de45d042179c1a06d41c784131729057e0b190310262418c05b858b1c1a16fc0da815f203e381c7df838f172a2e4c33c84a10b6a08ec1e5415f82c6418c70680c9206208742c586bb20661c040af821709422dec5b78b9d17420de45cd4217a066383410b8b7f172a2dc4257837b067e064473d4217a06638340598b6d17322de41bc8b9282bf058c2c590310d7640cc70685bf036a1e842b28497095e0e3c5b68b950d82151c0af8ed282c740c40a1906301921d7c05b858b0f7a40cc70684a702c6085c5ba8ba917422e9c2da8413087a04942b2848d03461ed4198871307c9085e0b184a7088e40c40a1906301921d7c706858b0d760f1c81985bf0cc6211410b81cd04a208ce5d184131735073676485dd0399085e1e384152076444c78c91270cd9073666d8ed1086a3b5c44e8ea282c738342c59063016e40c409884a702c6198c1fc9033108a1c040e68b7f16f61aa42a984b5087a18e20e6c6630b3620fc40e87ab21a22dbc1bc8b9c82c72ea415d8ba0824738843018216823f048c5a84117856a045a083c1070715045e15b85ad0b2e0e64332800308b2007c79686730a76047c2cc8117066246ca08bc45900060adc2d685970cca007c339811f0b320b742d5839b04aa06ac26b8117046615f41a081351b46058c54281cc8467000c15b85ad0b2e007c1f5859f053611e4119900903ca44dc353828b0545095600182b70b5a165c332801f07d6167c0498325103a1eac4a283a6823f0adc3c78361023e095407280a523e6073665981cd04490ffe2f991a2877319943318b06845f23c41178a3885bb015c1dc85c30382055c8bd905905ba18640ae88b30c0e000c1ff90cc8bd31aa482f4451868a114229ec5970afa202c16543ff806e00d417341b185da0b62068c53d0a99015e30c877501a212c402b40d1a0c606c448a80d1014a026c45983ff0bd106c61dc839f035606c42c2905703820324006811d2329015e1dc8619073e0c2c34181ab0362161479990570382032402b85fb006e000c07a4683814a026c49c45e987720e7c2f483b9073e16147d0872a826f117c09b84528d03127420b46758b9e19cc72b466b889a0ab422b428b894e198c85342878e060a2c143465d86ee07fc2ad453f8a7e22c43478f0483e30e8435e81f11ad632b2327c1f90ce9025e0c680968c9b0e4c86a46498cca120210ac07d042918ee35584a4841f0ef4366820e8c73166c44a401b80363fc20edc01b03b518de00d86388007006c001461d803644ea07fc01b01fd096600d82588c0b006c55245f18036474a2f7c01b225d173e00d91da8517006c14545cd803645fa2e5c01b227d171e00d912a8b73006c8a045b78036458a0e9c01b03a516ce00d89848b63006c45e45af803626c22d6c01b161916ae00d8a508b33006c4e2459780362eaa2cac01b18d1160600d8c5c8aff006c63a457d8036)) (q (ReplayFast.packedGroup 6 0x3a3470582271cc106fe1de833282bb022c19b40cd819a227a083c17b02ea359206dcc9302e23282066c6b5008a3caa064c5990a7a14ea045d063019a032404582dd00b2057446981070092007c1d184c90c02127406d80dd0ce9022e0ae808b003e3cb40df859d0b3e15420dfc15d037e07c4045810705ba234c024826907560af416781c90aea22641f842cf8726124c0df801f03e2173c241833d11c50af645d815c84d3022c0ae810711a616b40df801f0b320fac2cf81c9117615f20fac3ab046a07d4431415d811609a433282dd11a6041c0248e79043e0572134c26905ba234c08380490b5a120425583ab0c1e21bc2d7834905b509a608382dd11a601242e7867302bb000c2444157874209b417f8268820f3c7c12682dd078e0b3c81882bd074a02ac083815702ba22ac43a8e78859f0b3c185824d20620b7c1d280ab02aa21ea083c10705bd0b3e16e8e791e3e1054469903a8117234c16e87031f7e40dc31f83670b9617141e382cf0116391c1688fc30d1240ec351823f22310b4616e83670b961c0c04584cb0b2e0eac7df867909220b4443142cf85ba132c14d824d09220e4416785590e060d9c2e588d3061a165a168c57b0f050b3e45d8002857728dc22c42b785561162159cceb04a20ac42158cd8856310dc3a6425199ca3b942178ec6849b343c00183a1049a0acc15b82b104ce03fc15d825108990aee0e283750b560cdc44c852884a3016426884cb06ee094426c42b1a0c60324687800307421a7c0668600816b0ca40e2885480af12bc05a402980ae00a2151c58710110a5e1ab885284fb09f4911428ba036103a139c3c104e50a06257888284ff13fc2808dc684fb05fc0c18c9084cb12743f942598b3a477a126cd0f0499095614b82550866109466c4255999e10b4750425181f61322126d0cf000502fe05f80588477162484c421d8e0a441210bc5a3237e438204ec23d013a024422188b6842301f403f80e701c2212c3af4203a20607c600f80fe83c312e4260812e839b0e8c69783c320c61f7481841c18cd60abc1558480809301242408143854e16b208ec0e120c5041e02186088117132c153859680930a841568376808f011c02b80670b8a0f1c8319031117e162c36d917b22be03240a1818b0a1206fc001836707ba159c1ce808b013e0122045c4b1023a173c33980f51d92339c02084291d59011e03380570b8a0f1c831903122f603240a1875f06ce011c1b0844e808f22fc818814320c603243af850911a645242c58047034601142a28752808f000c45f8367038240c40a1906301921d7c284858b2292234c1e385c507ae15143a98047008203d4258846308de11b42e485910116041a0e0c8d3108904c615282a108ad047625084a70b0101ee8d381a280cf015c16e806702c60a9c3079063019240c40a1875f0b1622fc70685bf108a04740e081e10bb2194c15c807a823b418c064903102861d7c45f85bf0aca1e84167865300f732f4729842f1cb1019e3de82dd1c1a01ec83190310192050c3af8067095e027c1ea4067a0c603242c58e0d0b7e019c2b281c10bb22112033c2dd00f6016c089867300ae047483180c92062050c3af858b117e0f1c8198e0d0b7e21140e68131059e019c88991271ed21cec2178cf282633b9c2178ce680cf19e4706805705ba047483180c92062050c3af805b2066019c45f807b02c6194c3a98fa709f22ab41268ad480f701ec1bd84af0ca640cc3de8e0d0422168c88285bf0f4202bc16e816300ae0f1c83190310db6457c05b813101ea09946538ad915b62b5c33f823a80f70b7402b807b03c340c40a1906301921d7c706821d0b1622fc81985bf108a194c0e085d90ea601143148334838340c40a19063078e07041ec911283833c643508d8a823b12842538c2080f70b742df87a10aca1ef4706906320620b3c064821d01c203740f8834680af015c687805705ba01ec60b811d0b16306c2da816320662fb41d7867f20c602dc59481c120021dac3dc90670c1e305208ec05720c604740f0874b04a1078603d805705ba04742578c1f13ca20a480d8bed1832202c00f8bb6823b015c16e807b183e058c60b867f182a12741268d0f165101ee101805702c60eac1539063016e16fc1e3917b20620b740f085a51a1e1f4c7ab807b1fa21e0c3b38217028604743038d34842f27d420c89a683c3080c02b9033105203fc0f082508407015c0b182a720c603242df83c722f640c4706816f040620a40aa8281093e16940f083ed0c0e09542b684c30d7206b48428591006e0b3c42d8445222617d47c4831d1ed245f45608e648407015c0b183ab054e418c05b820317f619fc5ff835707263f443c187672002343c590420380ae44f402b81630756418c05b85bf078e45ec3cd87830f0a1d9c79285a51a1e1f4c1018419167e3d1441f8b3b0e962cda101cb39189a462c5e3405780ae234c15141c98cca0e641d482ad042d015e19180570ae60ebc16e84b7054e080c0e482350cca09fc17b81bf003e126447a831284070c8c16e84b707260a9c02b8573075e413478f82030b260c4c24c8663042f0cf486a405791760c8c17b86ab1052078402b85670d7209642c141cb8ca63a1a08ec7bd0b7e1694421811d116636a20e0c2a705422ca20b1c2dd02bf072c0b18e0d0b7e418c81886bb0262) (ReplayFast.packedGroup 6 0x1dfc3b380a103b207ac87a867b0cfa0fc413d82bf058202e2151c117092216541998336827304e47a2429d87361a6a12cc01f000508c6186869a83e709340f984730116153c118811704b215440a5841084b31dd4118c24d03e611cc29c86650876022c2a78003053615041aa83ad074619342cf82670aa107ce796800283bf16bc0eec1c5091506f615c81bd0005064e33986b903e209ac780418d9c0637e416e8df28227044c02d41898b120ac208dc8cd1061032e7268e5305ba396204bc073032616940d783811a6a0664073809b0546025a05dc38706fe07ca039c07306be40bc065807306ba066405d86b90be2194c77d40bb80e601f40c980bb0c0e4152065c0730326063405d875f01364152039c199073e01cc05883610bd6000c06581890d7217c40c68efb0c7a046a0c6c39306f615fa0c4c7fd00e505a67298e2f043637e2065c07306c2000c05885eb00fa0e7c0c681990326108c3298169019614340c48f9b214906262868ffd083e14c20b4c6b90be239940a1d1251c1d046e7048e3704363972065c4b909ea161443f40bf9c5a393410d8df280e7077403940a3849a077a039c07311a60e7c0c6833106c6032c1d380bf09160cdc1c882a904b20f442a7878502363c943af8325014614a205fc3630286063405f414381b21e3a065c36300e6234c03e807f031a156c26c8143016e032c466895f02d2046c29782c70a81050e46984d9017f194c3818d59036e3722039c39f031a0cc403981430ab612041bb865d053a08c43ac876704f640c405f4143831a0e7c1b1833100e6050c072878e82870e9c0a18189075e0ea20c4c5ad0b2e0e440c48366875f050c0ff8703197d0ea62ac82591ca2150a1d3d0310b8d0e7e0c6839f06c601f479c878f0c0e161c90d439f86c2116c0cc807f08961aac3ba87fd081610e435c843b05fe0e4c75a4029886a00a203ac07500510e6e25080288727154c014438f886600a21c5c43700510df62a4802886f7151c0144379885e00a21bac42d00510dbe2158028867b10a401442dd884e00a213fc4250051046613f833c820f0b7408c40db820e036a10ec5630439085e257821682570e94095436d8b3e1eba172c16f05c900ae79e802a81430a84050415f82be022a1a6c61f1fa9058e0b1808a83c717040f142b38b4a34d401b8f36855f10c4014420d8566171c1a688210f160f440dfc2af0cd505860b080cf041a06fa1b3c0490cca43520a1c63702850d3641f85cf0e0e154205fc0bf09b10ae612682b8868f0abc15682a715550d062aa802880f73d841cd812706c20e1403d433f88a602c42d9833706b23cb42a786a90aae167482f86631e3e14a213fc27f1b72141c77e433d9b623b3c2818edc8673197c2c843338296105a167c53f059e22c215ec3cf1cd1068e02f82bc82cb017c8b78f7302c905f60d1817d01fd0c8e014852b1ed21d4a080d21d0645029e08081050575010e1268043014e0d32197c0290ca61d4a191c0290c96106c3a942bb833a0aea190c58f0a42148c197431d82f605fc676408d88d6111404680ec862f0c5c0c18179193d0c5e6dd817519d90c4e004801101010c3e7478e810d1e390a0efc1df11b9029e12680a71f52239a0adc15b00510c362538028850700e403190930b760c3414183a1010243842f6809d00390c362ee80f08507107c2f982828383076c11c81c082cf059c3028dc28617104c01440c98192165a14bc29706b20d541a189da852f0a5c4c7407780ee00a2128c2510051095612a8028860b1d4c01442ff87f200a2129c66503e904662458f2d0a9e04642d58117076e19447b083310b6646dc19b41198916094c285833708a60a84796854f073216741a186a92366046442685b284a70b0c1ad848b046a0a84796854f073e1dd419b85290bde167412987f90fc20dd206ac55d0051012e06a804a85ef0d648d942ef91aa0df2164cf9d001e00448a642bb991203fa158c58d0bc5090e2d184af151508fe222865b0485086620692510815079e1e290ea819303242cc80b1057616b2064c2cd03ce0ac42be86ab02de03243ba85a90e560fac085821883cf08fc0f38598847f0e5c1a882bb236616b48ff853a83cf0b3408b80b106be16b40f38458831316742cf853b1e7a0faa0b4c75f0982025a058c169073a3c7c058824d209a077446d80ab0592433c2c38585035603b408882e107a6065c0c490b1047e2324034852d0c9e414489386fe85c30eec49d41f3a15a0f9a043c39b010d07ae0f586af0cd207ca11cc36d078a08e406a88cd0dea1a1441c42df8b3e1ebc6eb883e85670e4c1cc8480856315f419c82ca811f023c1c54291878a0bbc14842539e4a1d741cc86ed22ca094a149c293083d025e03e809684a3094415882b285b71c0410442d1895e11f4274909c856b3e647cd42699bfe082415a82d124aa0c3c1af8268856b0edc15a83310ca10b4692a84a3056a112c3ba839f0ec6304433985cf12261242167ce610d16398a15ec3df010109a61eb82b50ec61dd418280ff0b9e19cc13484ab0906121c1cb91b30b3e437c239881d20b61eac6ae426984d2116c254836f05560c9424e8f4a84d30e64489843907de462c355849d087a206c2998773012606ac82d810b0d720b841258e6a83cf079c15584c683e307c49238af283e319943318ab08393)))) (q (q (q (ReplayFast.packedGroup 6 0x30aa035c01f05620934117801f00160714154401d8006198415480ad2139002e001801d0142045c00584af0166345c056806b032a03bc46682b88143028408b89f1022e02844c8824d134a000c51b82031395028608180a101c60eb400e85370006080c26d910f1c361e1a081c0a101c60eb400e85370016093414d898906aa1b7c407878b07a20e3413340a1820609344d981030d7e28341c880e3075a0a6c0018203001627641a583d10f061d9c68b82670b46093405089c707d20bac4ce82d90ca6064a081c1030246198407183ad00160934001829b0406345c05689a105a20d2c3cc89ac8247038c1d6824d00060a6c7a082031341040e001820301c60eb48c48665053626341b887890ff60a744e840e380160ac41268973130e25c400f8a3712ed00760018281001703fc0058103003902461828df102890076329801d000605ac00185a5022e15e40ad830501d2038c7c98d2f05720e041bf83830532146c843800f0b760c84929401d8006037c07280eb00fe01f4697806b047600741c1809082070804005800301fe045c1268563020603ac07485dd0bae0ae4329817d05b234bc69a86730702065c0c58123045607c2000c1b700021d0c0e84193869e08da0bec0030aca15e2081c0ff0016040c0be8002820703fc00581930006159408186530af20952062c0c51d9a33a419e8eae8207000c2d2856300de078c0cb81af1f82040a0f1c0030ac601bc7e0832a8327000c07281951a69062e1de806f212e3fda0bec18b06e634d20a3ceeb071e33ca005c00b0006080c0a3416da10e3f0437f4147822e0d8a0a2ccf31dee0de476b412399fa3b8c19e8ec2822333cc75c80291ded023e047859081fb0e3c1c58eb280d7044469a400b81fe002c072806b032a34d4001406b81d621e4001401584b23ae2005c06b01fe002c07e80030ca60ac42b2801504aa17742e881170572048c14282890df9048e00186530562159400a82550bba093442b811b8ce607c478540fd8016468407f8003001601ac2b280fd00de194c001824d083617cc0fb8203194e14341358f1081fb03fc005806b000615942e985d9083617fc2fe82c8802b102c3848014818b0314752837519a503161c781f280d703fc0d0800b056205f407e816d00d601b400180ff02fa09342d2820305b204843298579194e19cc35c81f104d6064c12c8ec08017000c07f82b1022e09342dd85630572080416380eb01d2038c0d081470016001c12080c50235002e2b1817d02a2002c3848653037616ec0f186730d72048c7cd862f194e0c8c2928144858f11fc00142018406000a062c58f0312031410083c50531051633981f102890b062fa840308890afe1cd830d18410ac608b88d305710aa608b824d0225083e1b58653198d035e10780d68547312444380f484f7049c359426588821a9212cc2dd1dad091e19b81350ab1090e3488f0a846b091c1ca90128427194c128420d9aa6352c16e8d488413484418f41ff8bba33e20faccd504fe337a0f5c08903d507ce66e827f19d1032606482ca83d7119422241e58b762baa0ecc03b081a17cc20f41c7800a103a0ded0931b1203ca0dac0ff038a14a20afc15f06ae06d441088af0929057e1e4815e83730e6c78b41b587922d1c4578f4516823cb458a80d50d561b84407878b1c9e057e0af81c5147106960db822e82bb0d643298077198d053667b8eef06ea3b6a08bcdff0005041e24d84d5094a3d242d740fb87b6376c0c1817907ea325205cc6670461021e0438a3d0172297c2a780fb149e0a840838701154629ec332834b03e9041e2a785bd010e28f405c8d27151e199c19486b9219103ee2a78087147a02e452f80fb0cf2118453d82ad0696071c55140fb810e28f405c8a5f0a9e03ec3808aa3065229ec332918b055a0d2c0dc40fb8a9e16f405c8a5f010e28f41ca82091a4e29ec54b8a8f055a099455140b9944e02e453d8355010e28f4155854f1546199400f8a8f064a0f3412b40b9810e289c2a784611c4e1c04121863f04120534339822f0426293c53781ff1c7d021e687854e80970ef4025402d8ca60e6c1858ec68007022c04380b9005a000c19b81c50762126a05cc003005a0ec404381f304b2022c07f80b90722071417b84528173021c0168003049a022c24581c5076216ba043c259049a022c04385b109021244241848b0172045a043c2590116021c2ca833700b60ccc08b4087800600b41d8824d04b2173c0f98673010e045c0d240878116000c1268087020e1362043c0030746093412c85cf03e616741cc86eb103a1d8469c81e504ea03fc40d87c3102a1d9c01682c3014201641ad808705f2042c3538aaf037a0bdc22e402d805a03ec0ae808b09b1057607d815d011618720aec24d04b203ec0ae829b03e616740ae808b045e171c32640fb84b2093433985cf005a07cc07d805b034b131438186a91e2a195478540fb805a093412c85cf01f607cc1d681a50b2a1564225833b221e1e243fd8681018d06960da84c50b72083207dc1b5005a09640f984c5049a1204248849308ae0cec106402d80060934083824d04b2022c1518117005a16c424180b988ae03ec243402d822e07cc12682590b9e022c151859d07321bac40a876701420fbc14d8117046a16741cc86eb103a1d843f58d39005a069437183b3102a) (ReplayFast.packedGroup 6 0x382c176812b0c2d014e02980551aa9014e6a680531c61037e0018eb91cc234846aa8e391b863604017808304ee075c07c86f70e5a41b406040c788ea1a7201cc41f0be6424c0738063000600e469481f901020a0c2f685630312084205fc00301e901ce0018e6101ce01cc05f8f0b018e17ac09881c11bfa0adc2d640c780e6000c3988702817f34847308e0b04da0724125845680ef01dc04580be80ef022c0018e611c1633cc114845f1e1633cc0c0807702f623bc7468d81209615bc2b887030a32182c256919720b502fe70580031cc203840738d2104da092c2d7848b038a41b424084fb05cd02e675c8ed704fe3baa00ac0151ded0296052837900523aa2052cce105ba335a048c33d1da901e625780fe804f009c03c81ec80d73ab4764833d19cd019e33883e920a10146028827f06ea3342028cea3071e336a00ec0bf04fe05a2005cdff0b4a4134005801d00b62a9c5a983ad055a014463381c504062fa440380b90f11014600e8dff00b6002c55385bd000612bc0568d1721c203d40ca81c5142d00760058dff0b7a16948268003003a12bc0568d17003e438407a810b032a01440338a3f038a26ba033c665055a019c0e2840113a9019e2008a6080a30144598401d9bfe16948268067003a2cc2033c00b01ca1694826870b00d603fc063806701bd01ae005806b0b4a413438586730b7a03a42b28baf02423c6c3d080a501ce0dfc0b680911ece073c27b40e98b4a413438580030ef61ae473582ad027d007600580e51bfe0072033c5a5055a20fc1a48257012606b408584008017019c00540e58b4a41346ff806b177e2c6c5ea82ad107e207405cc7fb017101ae6ff85a5209a3d1c049806b16622d0c16f8b4880d7080c6ff806b184a037e0e28a9080d73cb488185bd00d615b4439406b9e8e026c0498f2d0f3a1694826870b0dc637fc2de8003092e03740358a7d185a052c83f8b7f09660f1411f859080d70b7c8cc82ff18d5002e83180b7039a37fc2d2904d00162cc402d8051977e007651b8ada801718840b183ab054e40447e887830f121d9c3fd800b003a06e45a4401d87560a9c20c825318e1002e5ee84191635000e001801d00a2002c158824d00d6031e0e28a3e80d7000c00582b100d63cb400e8051038a07f45304003822e016c001801d022e01440638c25095e01ac2de824d1662002c7968873177e14dc38840c7803a045c0288c2d00a2093400e81171662199c24e8adb018e1fe4792832500b501ae08b806b00b60144126801d022e01ac59883991866002c17b8ada80d70ac403580870562014400e824d147e0e440058aa705ee28a2035c1c50015007603580030b76002c158824d21c2007406f81c5045d037e00185bb00d60934870867301bd007600185bb00d609348708673003a037a071c90509c617cc160800f1f35037e00580d50ca63bda061ce811cee0e3c663406b822e01ac15c40b3867a3b7a050cdb5071e36aa03bc1751b8501ae035800b06b2000c329800b00d601dc05980a10abe045c06f80c3057e3392061c00b02de030c00140df800601ac00580770abe037a050c0030abe002c035807706a6028406fc00b02de045c00f8d17041e1f2483540a18006002c035807706a6157c0b781170142083c061c0e506260aca050c00b0006194c035835300ee05bc08b80a106d20ff466340a18006157c005865300d601dc059816f078604a41d18f4701423764177815901ca095480b86468167000c07581fe80d7000c329824d018602cc00181170abe2b64035839b15ad01ae329824d000601ac061c4af0bba046a035c06b001605bc08b8e8106d6007c6ec80c315a902ce03580030ca6157c005816f0562045c0598e81038a0dac043801f1bb2288c061c2ff1d5502ce00582b10736071451240a18b4a1f4a035c00b06ae0cc4028816f022e0ae414b82e515b60ef416186cb064e2302028c0b300d6002c02881c50a96045c050406b801601ac08b82e5018601ac0058051038a000c27e816f022e093402d85bd01be099c0568d171a4e0dfc0858139177a0b441ff866f1776106c83a830b1cf9037e03580b30536002c02881c5022e016c3328bb921be20743fd82308187045c035823501670144035800b022e093405981c5162102ce0058051038a045c1268b3500160d44001854b022e09340e286ab062a0e5c59786e1100a3c948e586e701862caa028c06b0006002c2a582b1049a02cc1ab8051148628c43558315010e1b844028f2523963f3c0af80c38cc202b41688d1680a3093403580b300060ac400583572022169427e816f022e030c43080e306d6286c16c865302ba379c06f80e501d6068c0f48d411a223a046d0839b02660142071c00b06ae0ac414d8fd10f121fec0dc8a5c8187000c12682b10186038c330822f015a345c168810b0385038e00180b300d60934158800b06ae030c2d2816f022e0dac16c825d1bd246946f340c38016152c38840b3822e0ac40358a57049a28d4005854b01431c4402d406b8562000c79680a1010e12d40358f4701d2024c1e1810b003e093433980b302922a542cd8a9d0b6a127421e8c7f1902249a059c2b1022e093451a812d00b5028603580031e8e024c1e1810b1e5a007c0058117038a016c05086a9018616748bb40a1822e09346118b2f0732437c40e87ab06da)) (q (ReplayFast.packedGroup 6 0x3407f8d17095e000c05680f5006e03c402e801f0eea343c04585a3115a493c23d87a307fe07ec220843f0042217c435836b0bf22b8c1358e848117003407f801f00561dd4687839b135627a44bf89d11e922832043c00d0b4213c202dc0e504a90126687800c8087010c05e80a48087061405e8c96803737fc006c0490782003400d80b102de022c00183a50156016c134865105ce0324202812b23fe42041c480870d96230440987350086037a043c00d0be202c40b7808b00063fd42b5848f1cba36f4152813708b9016e024800d016205bc381902f00b61ae42f8856b091e3c0a02dd1ff00350126006801b016205bc024836523fe0a1a024c3bb009101663208017802e3e6a024c0b102de006c486800d816205bc024800d03b604e40068049003602c40b7902f0129005e001806304c1003600d80ab00b202c40b7808b00063584810805b002e006c0438157001a3e3c02f80ec810f006c17082ed05cd016600d80ab00060eec045801b067e01241d080b11ac20b8402c81b3035641348408ee105da16142c986612382021c1238179026a17a42a140878006021c2cb85b708960a946cb4087810e023c04982a50d5214ea049c65300063662047c6530006050c6cd40878ca602cc6e2405b8092006c058816f0eea076c38181391f72025202cc0b102de17342284017803608f41d08049016205bc00b81db062204e200bc01705c2006a00bc01b0742003c0038017014608f41dd82e8809308e400dc01b0092016c3ba8673000601643298e6100921244155844a8093016402480b102de194c045809304d21dd4339816701261dd402483b70006023c04d808707f616a446580cf047d021e04380590ca6000c04987750ce63982043c0930092021c04787750ce6000c1db865100b20aac075872b0ca604fc32982f101663c1a075c0930eea19cc02c80b102de194c0d48d8102fe15c477b408f812601243ba867300060edc32880590ca60b9c82d80871a4219cc02c865300063984075824b1c15021e043808e81d7016432982ed139a04f2049c01b00061c0c2408653160a113202cc01b0b9e1dd4324805a8093024c02482ab05421162024c0490eea19cc2e7865302910126049801b0006016c02483770e061994736821f1cde0162049c5ad0922006c24087750906167c04384ab0d56024c047c49109560e5c058847305ee115a043c491003612043ba84830b3e173c05880031e5a358423984930d52155c1a2905e803702c404581dd016205bc075808b010e006c1e480b102de172c88787851e4a19940478fce810f0f24058816f0266046c045814b066e19940438107079202c40b780030e06172c0478e471cda367473883190c4604c208dc3c9010e40bc045814b066e041c058817102f20f24058816f00061c0c0478d6f1cbe13ac73840878792041c058816f010e1c0c08d408782520e4404585c7078a041c1e480b102de000c2e087030b96391c37d83d106ca1afc3c287871e4a1c4c0a5833702461dbc4008086829707140584129825202c2083c3c9037d02c60a580ff1e3e052c24d85af0cca02c426a82ad011616cc1d680ff0b96041c32688010b3a15320a5c14d09ca3cf4058814a829b02c4329814d0b9e19cc3818f0a829b02c486791ff0297194c38185f10d723c420a4c0031cc102c63ba80ff0006408c3ba80ff016219cc2e787fd0ca604fe35c813d8be23c1a09cc0030e06172c1b48e46826716bc0948480812b1c0c00181b303b602543d440938eea173c372881d0f56416c049891906da121a098c3ff00061e8c148412d800603ca094c08b03b9048e0918325011606d2075c08b066e071424d408f811e071407f801f0c75023e045808f0d5603aa091c08b03bd046e04580030c0a0b1208bc0030379042e81a80e5800600ec0724103800e001401a885e81d73cb428240a5814a326a074c3bb0ca102f60c18d9e80e3000c25780ad0cee1a92019c0331f72042c3818003090a0e0405e4033a04e158c2dd90e102a600cc0ce870900e100ce7dc80eb0bb6158c0a9809701c2229c019858f098204f43af407182a603ac32985631f7216ec87080030bb603a40d0830506ba0d7c0818117001e00140348d0f05b2046c1de823f00e1046e339811103e207546ed834710a9045e28d88c082070c6c8ae40ef80523afa075cfb901d6158c08581030e06000c077410b86be1c0a081c0eb0ac6194c2b080e905e63e4c44985f1029903be1da80970ca103ae43381531f261b2c195835f043a1c0a074d02711261ae2072c04101e9037e0a98ff280e3000c0b081590a4201c2068ce4d055e3952052c177198902460528eb7012233c2059c6a90875025624780d10f89023e354808680f3023c19c40779d7e02cc67c402b800612bc05682670056183c68b80f506fe19dc01b86c880d70b242ff841a80a30144035407386d6030a029c65300a641ec070801500e63ae46aa800320f6398471c818f00be039c6f18d211dae495c705407380a641ec00a818f05aa01dc2ee8f0a80a741ec070800300a6190c00a8d551b8601e40b78073012e08542ee8e21106609d4181800080f303846aa80e71a42000c73082d500ee382c03c809502ee36048c28e8c80a7039c070801500a6037c0ca80031cc234846aa8ed720da38e404186350fea088410d8e8d20d6) (ReplayFast.packedGroup 6 0xcc0598139007900ce0198653017a032401ec15301ce33e40778efe8067039c0948003006607ac04685fd007a037c021841d02ba194c01080dd213e039c094804900d605d46e4406b99fa321c0d28ca0808700cc01e80df01ce054c3298076807b039c0a9832f03d617f42fa81291762000c073808d0112054c45a841b00da096c7b48111024200f403580fe807b039c02140338ca600f406f803302be024a04bc1290092044a019c033007a037c049c0e702a601da019c03d01be00cc010859101ce107420d8f9d0bfe004426184ad01b500f6019802102ce16440a980e7000604440838121060a00f4696908700871a3418b403d82a6039c1828f930252029c088802101ba000c25c8523213e0aec01e812f0092010c15d82ed03e203ec089406b89a6025c049403382ce16440a980e7025205ac08380a7060a04040b68033083634b484385f30bfa09cc035403382a6039c182852300660684269836282db054c07383050252029c0b685230576068426983d3012e069a0b6c0e70252029c3fe84c2820317dc25d84bf020105ae0a980e701be05ac2ff815d00ed05ae099813501be054c07384c300223e7403b4167809204a43394153825211c462485f5026207ac0a9815982723f6a0a9c0e7025224a40a98c4908e217d40f5812300420564675837d02fe3244271813f001505660c1817b1afe022c271415388e217d40f58c49114604fc0a984b90355055633c80a38e76028c72983791979048e094813501290436091813502da0432039c5f900e500de6958d73006e0efc0aa828e82a33bbc75e827f1db505360de8254824f36d40b88d7c824b04c40a641219c9a39640148cbc823f0c746c140bb89da1024443840b0be6351412840878176021a089c22f038a044a08ace391aaa09e4782400d827e04cc00640d18d2a1d4410540cb8d223bda05dc0bb06de0abc75040bb9d560b7476340a58c463df204bc133027e00340a881a1006602ec0bc40938266025409f800d0a363e6c12486450c0e055c1bf91a880d7034403d80950126068405280cb0222106c2f988230bfa02c4024806b0166025a068c1210125032e38488a3024e054c05dc12b06c5029604a807b000603cc07a815b00d2021409282a28147051439d868d1db20de467a409783e2000c14a409580f60c140ac817d02421ff40b5833480f7022c00640399dbe3bfc16e8ebe801b025c03e8003030200e403d809501c2039c7d18f93083e0454006841507e609b40518347155a0a8455c40a38006107c20a80e7001a09b40f88e608137034472c407b80f602560c280970ca600e420f8de1041101ee00180970ca600e40c0807d01c2039c0ec8f9d083e378400685ff0be6105413682090006059c03d86b6807300e404d80948073025c01c80950396028c09583e28147060444380390ca63ac40c088870006194c06583cf007202540738d1d01c208340b78047014602940e9818714ed029617f845515b200548eb818c814700e43298181110e000c0658737013b01243394095807206040c280030546194c043ceb11dca09fc76740398302000c01c836f05ba021c0c282a3111d021e01c8095012e026c04383e30006194c15e809c810f060404d88870072025404383cf02560276051830b07262b64619834300662fca043c003010d026e0738bae810f194c0654039814a039c5d7807d00fe02540528653030200e4043841502e602ec1e78673013a026a05dc221031a38bc3138794813b039c03f80e1012e01f4001893b073a18cc05d8385013a0bea04dc39315b1021e04a8181014a194c01c80e7013600540438049035a34a43158ea11a363b6c12784cd023d021e0c080e70ca600e404d807f000606bc13681b30e4a021c92484bd042106ce098812705ea13cc2c78210835f025c0d681bb04f634a20d6c01503e20636113818c8073000c729400d807200320d5d2590019019e033800c8017002c00641a983ca00320d1c2810019067e159800c82cb0594006419d8eee00320c9c21900190336066800c83170b6c0064189842e00320c2c7a1001905ae0b5800c821b04340064181a1c2003202bc057001905f62bc800c82f31854006416d8bbe00320b4cc510019059e35a800c82c73cac00641619e8600320afc51700190576623800c82b3440c00641579a5e00320a9c7c7001905367fc800c829734d40064149a03600320a1c461001904fe2dd800c827b174c00641398ba2003209bc55f001904d62b2800c8267158c00641318b420032095c701001904a6257800c8247179c006411b8bca0032083c5e3001903ae2f0800c81bf177400640c98bb60032063c5d9001902f62eb800c8167175400640b18b4a0032055c5a30019029600690e10f4202941578232814b000c15186531d41028e1c98c2a812b025c04a86531cf9025600690e1012e0dbc16e809501ce026c3298e7681372ebc4434095801a025c00187a1054639d2049c19f012e0672046c6590119023e73482431de1022e2de800c80e3079c006405d801a16ec257800301ea02a40798255051611dc23485f30bea0b3c5e580c680571f2c6774021801a03fc25785a300061dd4015801f04ce02b468b838106fe0e0c07a80f1006e01740108745203607840388ff30ca60ad41468535108e0d941874021801a03fc25785a31ff2))) (q (q (ReplayFast.packedGroup 6 0x8c006809d017e02bc09a902a80470274223827f07ee04d4099816f001a000c0cc807d032a063c0198653005e36c473e80f904de0544011816120561ae405786c504ca015a011c27f0ca6000c7298e7d079e36c4052902b0d72484476e825f1a0247341838e2f04422b2200cc00d0162046a009c01304fe0e3c65c4013996e0dd47244009800a1a440068003059e32f41c783751c9a394c0049086800f001c00680030ca60b3c0798d0900260952004c00d00060022009c00d0006001c05f80ad0545002607982a31a120172003c009000e00340018653017241ec1674009801a000c1a6808f001a000c1a682cf0076103c2fa85f3000e1a2409588d3069a139c0018e611e0e215419483cf038a004c74640078012001a009c19900410026006800300120d34167803b081e139c348808f000639942fa85f3002615b401086890256034c05a40139cca066472186ef0da6399a004c00d0006194c16780070d22393413f907b1ca5001e00680030d72194c1678015000e00240cc818f008e36d4194826b036e242426f8d4e80130034010800900be1f24093400981020024007c035033d001e00680031cca1a447774005801a001c0028051001e40d402080450295003e003800f000a0034028810d027a042c05f80e509ba41140e74007801a00146798eeb06ea3b5a002c00507ee194c088800701be3c2a003c653028e001600380531f2600dc0028e3903ae013400c822300ea09c41128e6114da004c316826302c63604690841b1a5a36248438fc10c62370c6aa81150ad20c2407c808301a100667c98e39002200f420e90171b8615a418480190ea21d547d28739004a13f409f8511026e05048228a6d1b0234847059029004618442f981ef1f360b343e440258022405c2b48f931c7210746e180190eae1c7401c84e9004a3602002c037000e48ac7d18005206a06a42318148806f194c75c400780a6001c75c922b10220034756803701f9001e451813f0086064c00380051f3622d42f9840909c2033201bc133006e03fa029ccd1208633ca021c0e30e1100e67ce8039083500f6099813502ba3e7401cc5f3038d00de6d6817519a100ce0068116805f35e413f8d76805304f4086401783ea0e3c1ba8ea6802b00340018e54802300440d1800d024a02ea007c011001e068c102400f801a004405f8015001e084a00ac13101563122008c6530022003400b815a80230034772800d02b600540088d5301b2062404e80ca802b194c0068087000600540de813f0006003432980870c8200a40c084150e7500560068653002a107c0434015816e0052014c0b7001a000c079801780f6019a00ac00d0259004600680030135003e006800301d604fc0de400d802200cc09480030052003c8378017053e41ec0068415026e019c39d400f805200440988129002a0814091802f0116041c01e81290076103400882c1001e0202017c011005204a400a820502460084001817301be00bc06a873a805f004400a812900521bbc0b482050166037c019814b001600dc08c4015805204a401780df013a01ec010865300aa0052017c003005e059c036402f805e00a4094809d00a500be01480e10ca6004426280330006348c7348d591d7e020c1278455005e184c39180988053194c019800301da010c01c80288087004401981290006005c14f85fd10b2010a01cc039000601642f9861f0c4a005c05180df00f1016601c8033000603b40088129120a1034003800500d6010c01e88a30ca60162035c859116a15dc2fe806b01be01b6329807880d748e479880a280b304a401c80110006048c010809d02aa047a01ec13102b100e6019800301da0044094805910b6194c26f8123004200e47d3803d120a02241368fa70262022c2c884dd00da051201ec12910b60044098840720a22334045904880730164329802980d60c12008c6530006059c01c801101be016403c401180723e4c0b38129002210240198003005239846868e4d002e048470e8e5908aa19040709093001a34ec7318293004209e41a08b92805300e40b3812900221024019800300b201e439d80b30192005c14f85fd108200a4006819e805304443468ebb005233d201cc16702520044204803d060a005404a80210072015608e812b012d00f60b381290022102400180df00f201dc070809101be04e405e8129002210240b3803300a604746918ebf1dbe35641278455005e015404689fb007a40946e481b7009228e2046c03301be348c0708d590106026438f8729025202346e481b701820a94511409181be000c734408d831e14540828164811304a483c40799e163c343468e68802300cc04580110be601e437e837f02ad01e6094800301be027400b86530e760254033c0d50041004600880df00cd004600880bd00cf016404640118006414404480cf0252003c7b1806700220f1404585f70066024404680ed23020e241c180790a26130a048c521210d022628d808d01be022432980770a3602340198091032a052a048c51b011a02f4019808b0bea04a42b68841033d0236044905111a604a4329830500f600840c58097013a0052044c12902f901b613e81f080b300cc02c40178066005a035c0df00ed010e09f81311f5500f609c80bd000e362a019c0330272054c073813f007a48ac0598090807b) (ReplayFast.packedGroup 5 0x6000802480170204002c0110003194c00680010266045c763813502de000c72a800b19ca095407a804f14da411c7008005006a009a005c18f00f606643298031026600340019031037a00bc005800d000204cc3298003037a005400483cf003600b453c8ad702760a94155834f17e22dec596804b177500b6006802c807315b40084037801a043201ac2451ca900ce0bb80c2805f36d46d5827f1b610096009856c801f003c7c88013017e010420785f71fba31240459044801f003c012401d803a2362007c18f00260c4c0078420805300bc6be4025883a095200bc0a1193900260048e808027005c0068003002602b40784013802e003401481350ca60094009800d01b2437412a4029801a000c09b81bc802f00340018137037a005a011c00d000603cc07880630ed1005e011800d013a04d409880290ca6005405c82550206005c04080d900c23aac7638d4f1c66081c796804905b23802014c00d026a039400b8131002613740194023801a004c0988029004613740728033881a17d461f859080470034086812b026a00cc01186530102018c07f8f2d06d60b940044023801a000c09b8022806700a401a8653001a000c09b81bd00b500a60068135004b02fc0818017801a000c36e4013801a00a2004ce7704fe39f2000c653002604d4004819500fe0004536874f19de0092000c133002e004c0008009032a063c019800d000606f400680031c9a1a4405c40338066427c04e8e770eea28746a481b71b5500ce06c809d001a000c019819d1c9a39dc017858f088200e43af810924360e041c291c707ba00dc6f94009801a04cc001814d026a00340728cef001100e61e78e76806f089c1698abe8003194c0098001000603a2000c013026a003400080e519de0024018c135001a0394677874f14da0654012c2fd000d00068a483030026005c0b78003004a06540c78e4d000203640a540019cee36ac6a483cf036e23dc00040258266003400180bf01e609540378069045a3e1c322832b0df2053c20a81f10009004e09a8003001a004c15181990266008a009c00d033202fc00181330026411c011c6530299004e0068199017e02a409a8013206a0022009c199000a00340018133037a004a00bc133002e00cc13f83f7001a000c32980b90d22394a009c6910025005e0068133000606f40068023017e0274223838f04fe0fdc0b78025018a005c646803105c6133c3c98733006e064464c80f9021e0b3416b803f194500de6468003001a03cc05f844702de066c661806504de03dc04f4017801a008c1fb8025018a0e3c13f819719860fdc00682550c363da43698016804b)) (q (ReplayFast.packedGroup 2 0x7c02481b1013a00740f880b8800300340038011001e005c00280210066000412a800301ea03cc042807306d220a400a4007800e0044006800300260a8a003c08b002200340728007005602b43a440078116004400d8467003e001a00cc005004a04fc00c4025806e00e200dc01300210056180806901ad) (q (ReplayFast.packedGroup 1 0x40c400280090046018c1968d09001601c44734009800a0084008800d001e001c017817102ee004400c80c7000a00340098007000600a400491850a4e) (ReplayFast.packedGroup 0 0x653000e0034001800501e60954684814300010016008800d001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29050 : (runProg 6 (evenMask 217) (s29050,get4 s29050 0) p29050).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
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
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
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
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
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
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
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
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [24, 60] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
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
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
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
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z6589 := (m.poolC false [34, 57] [12] 0 0 (by decide))
  have Z6609 := (m.poolC false [39, 53] [12] 0 0 (by decide))
  have Z6611 := (m.poolC false [39, 53] [60] 0 0 (by decide))
  have Z6631 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6679 := (m.poolC false [53, 57] [60] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h52 h56 h60 h64 h72 h78 h80 h84 h100 h103 h120 h124 h126 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s29050 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),Z3854,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z942,Z5023,Z942,Z942⟩,⟨Z1737,(R Z5672 u103 103),Z1737,Z1737⟩,⟨(R u113 Z2513 113),(R Z7540 u52 52),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R (R Z191 u84 84) u100 100),Z4231,(R (R Z191 u84 84) u100 100),(R (R Z191 u84 84) u100 100)⟩,⟨Z1172,(R Z5266 u126 126),Z1172,Z1172⟩,⟨Z1975,Z6611,Z1975,Z1975⟩,⟨Z2803,(R Z7706 u52 52),Z2803,Z2803⟩⟩,⟨⟨(R u65 Z441 65),(R Z4507 u126 126),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1359,Z5418,Z1359,Z1359⟩,⟨Z2198,Z6918,Z2198,Z2198⟩,⟨(R u127 Z3300 127),Z7824,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u16 Z582 16),Z4930,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u93 Z1485 93),Z5537,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2308 45),(R Z7278 u52 52),(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3879,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z994,(R (R Z5198 u84 84) u100 100),Z994,Z994⟩,⟨(R Z1815 u100 100),(R Z5717 u103 103),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2552 113),(R Z7577 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u78 Z281 78),(R Z4296 u84 84),(R u78 Z281 78),(R u78 Z281 78)⟩,⟨(R u56 Z1205 56),Z5293,(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R u56 Z2036 56),(R Z6778 u64 64),(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R u113 Z2933 113),(R Z7735 u52 52),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u78 Z498 78),(R Z4548 u126 126),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1402,(R Z5444 u100 100),Z1402,Z1402⟩,⟨Z2229,(R Z7022 u52 52),Z2229,Z2229⟩,Z3373⟩,⟨⟨(R Z616 u80 80),Z4953,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u93 Z1531 93),(R (R Z5564 u103 103) u126 126),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2356 109),(R Z7347 u52 52),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3656⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4083 u100 100),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u93 Z1082 93),Z5217,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u109 Z1906 109),(R Z5754 u100 100),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2613 113),Z7633,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z321 u8 8),Z4351,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u29 Z1267 29),(R (R Z5342 u84 84) u100 100),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u109 Z2122 109),Z6829,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u60 Z3009 60),Z7760,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z536,Z4602,Z536,Z536⟩,⟨Z1421,Z5474,Z1421,Z1421⟩,⟨Z2247,(R Z7122 u52 52),Z2247,Z2247⟩,Z3467⟩,⟨⟨(R (R Z773 u77 77) u80 80),Z4972,(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,⟨(R u127 (R u93 Z1592 93) 127),Z5603,(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u127 (R u109 Z2420 109) 127),(R Z7382 u64 64),(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4201,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1132,Z5241,Z1132,Z1132⟩,⟨Z1950,Z5796,Z1950,Z1950⟩,⟨Z2734,(R Z7673 u52 52),Z2734,Z2734⟩⟩,⟨⟨(R u72 Z386 72),Z4442,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨Z1333,(R (R Z5373 u84 84) u100 100),Z1333,Z1333⟩,⟨Z2170,(R Z6855 u64 64),Z2170,Z2170⟩,⟨(R (R u60 (R Z3078 u52 52) 60) u64 64),Z7788,(R (R u60 (R Z3078 u52 52) 60) u64 64),(R (R u60 (R Z3078 u52 52) 60) u64 64)⟩⟩,⟨⟨Z558,(R Z4666 u126 126),Z558,Z558⟩,⟨Z1451,Z5514,Z1451,Z1451⟩,⟨Z2272,Z7174,Z2272,Z2272⟩,Z3531⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4997,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1656 u80 80),(R (R Z5630 u103 103) u126 126),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R Z2483 u80 80),Z7512,(R Z2483 u80 80),(R Z2483 u80 80)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3861,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z960,(R Z5030 u103 103),Z960,Z960⟩,⟨(R Z1759 u100 100),(R Z5678 u126 126),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u113 Z2517 113),Z7549,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4246 u126 126),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1181,(R Z5272 u100 100),Z1181,Z1181⟩,⟨Z1987,Z6748,Z1987,Z1987⟩,⟨(R (R Z2836 u103 103) u120 120),Z7713,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R Z455 u77 77),Z4519,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1380,Z5424,Z1380,Z1380⟩,⟨Z2210,(R Z6953 u52 52),Z2210,Z2210⟩,⟨Z3320,(R Z7835 u52 52),Z3320,Z3320⟩⟩,⟨⟨Z594,(R Z4937 u84 84),Z594,Z594⟩,⟨(R u93 Z1493 93),(R Z5544 u100 100),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2315 109),Z7309,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3617⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4056,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1001,(R Z5202 u84 84),Z1001,Z1001⟩,⟨Z1822,(R Z5723 u126 126),Z1822,Z1822⟩,⟨(R u113 Z2556 113),Z7583,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u72 Z286 72),Z4326,(R u72 Z286 72),(R u72 Z286 72)⟩,⟨Z1212,(R Z5305 u126 126),Z1212,Z1212⟩,⟨(R u56 Z2044 56),Z6801,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u60 Z2958 60),(R Z7740 u64 64),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R u78 Z502 78),(R (R Z4558 u100 100) u103 103),(R u78 Z502 78),(R u78 Z502 78)⟩,⟨Z1409,(R Z5454 u100 100),Z1409,Z1409⟩,⟨Z2235,Z7082,Z2235,Z2235⟩,Z3382⟩,⟨⟨(R u78 Z715 78),Z4957,(R u78 Z715 78),(R u78 Z715 78)⟩,⟨(R u29 Z1554 29),(R Z5575 u126 126),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 (R u78 Z2362 78) 109),Z7353,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,Z3674⟩⟩,⟨⟨⟨Z87,(R Z4091 u103 103),Z87,Z87⟩,⟨Z1101,(R Z5225 u100 100),Z1101,Z1101⟩,⟨Z1925,(R (R Z5762 u100 100) u103 103),Z1925,Z1925⟩,⟨(R u113 Z2617 113),Z7643,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u72 Z328 72),(R Z4364 u126 126),(R u72 Z328 72),(R u72 Z328 72)⟩,⟨(R u93 Z1292 93),(R Z5352 u84 84),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2144,Z6834,Z2144,Z2144⟩,⟨(R u127 Z3043 127),Z7771,(R u127 Z3043 127),(R u127 Z3043 127)⟩⟩,⟨⟨Z543,(R Z4615 u126 126),Z543,Z543⟩,⟨Z1425,(R Z5482 u103 103),Z1425,Z1425⟩,⟨Z2251,(R Z7131 u52 52),Z2251,Z2251⟩,Z3489⟩,⟨⟨(R u16 Z787 16),Z4979,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1606,(R Z5610 u100 100),Z1606,Z1606⟩,⟨(R u16 Z2442 16),(R (R Z7387 u52 52) u64 64),(R u16 Z2442 16),(R u16 Z2442 16)⟩,Z3715⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4211,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1142,(R Z5248 u100 100),Z1142,Z1142⟩,⟨Z1957,(R Z5809 u126 126),Z1957,Z1957⟩,⟨Z2752,(R (R Z7677 u52 52) u64 64),Z2752,Z2752⟩⟩,⟨⟨(R u72 Z395 72),Z4451,(R u72 Z395 72),(R u72 Z395 72)⟩,⟨Z1344,(R (R (R Z5380 u84 84) u100 100) u126 126),Z1344,Z1344⟩,⟨Z2177,Z6860,Z2177,Z2177⟩,⟨(R Z3181 u64 64),Z7800,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z562,(R Z4687 u126 126),Z562,Z562⟩,⟨(R (R Z1464 u84 84) u124 124),Z5521,(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨(R Z2290 u100 100),Z7206,(R Z2290 u100 100),(R Z2290 u100 100)⟩,Z3538⟩,⟨⟨Z895,(R Z5004 u103 103),Z895,Z895⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5641 u126 126),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2487 u80 80),Z7517,(R Z2487 u80 80),(R Z2487 u80 80)⟩,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3866,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z983 u84 84),Z5037,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1763,Z5693,Z1763,Z1763⟩,⟨Z2522,(R Z7555 u52 52),Z2522,Z2522⟩⟩,⟨⟨(R Z244 u77 77),(R Z4258 u84 84),(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1196,Z5279,Z1196,Z1196⟩,⟨Z2001,(R Z6758 u52 52),Z2001,Z2001⟩,⟨(R u56 Z2856 56),(R Z7720 u52 52),(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨(R u78 Z486 78),Z4527,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1389,Z5432,Z1389,Z1389⟩,⟨Z2217,(R Z6986 u52 52),Z2217,Z2217⟩,⟨Z3331,(R (R Z7841 u52 52) u64 64),Z3331,Z3331⟩⟩,⟨⟨Z601,(R Z4941 u84 84),Z601,Z601⟩,⟨(R u29 Z1502 29),(R Z5551 u103 103),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u125 125),(R Z7314 u52 52),(R (R u109 (R Z2328 u77 77) 109) u125 125),(R (R u109 (R Z2328 u77 77) 109) u125 125)⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4066,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1014 u52 52),Z5209,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1829,(R (R Z5730 u103 103) u126 126),Z1829,Z1829⟩,⟨Z2575,Z7600,Z2575,Z2575⟩⟩,⟨⟨(R u78 Z290 78),Z4334,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1229,(R Z5318 u84 84),Z1229,Z1229⟩,⟨(R (R (R Z2077 u100 100) u103 103) u120 120),(R Z6812 u52 52),(R (R (R Z2077 u100 100) u103 103) u120 120),(R (R (R Z2077 u100 100) u103 103) u120 120)⟩,⟨Z2965,(R Z7748 u52 52),Z2965,Z2965⟩⟩,⟨⟨Z512,(R Z4570 u100 100),Z512,Z512⟩,⟨Z1413,Z5458,Z1413,Z1413⟩,⟨Z2239,Z7088,Z2239,Z2239⟩,Z3413⟩,⟨⟨(R (R u78 (R Z721 u77 77) 78) u80 80),Z4961,(R (R u78 (R Z721 u77 77) 78) u80 80),(R (R u78 (R Z721 u77 77) 78) u80 80)⟩,⟨(R u29 Z1565 29),(R Z5590 u103 103),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2384 45),(R Z7364 u52 52),(R u45 Z2384 45),(R u45 Z2384 45)⟩,Z3680⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4104,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1114,Z5230,Z1114,Z1114⟩,⟨Z1940,(R Z5769 u100 100),Z1940,Z1940⟩,⟨(R (R (R Z2678 u84 84) u100 100) u124 124),(R Z7651 u64 64),(R (R (R Z2678 u84 84) u100 100) u124 124),(R (R (R Z2678 u84 84) u100 100) u124 124)⟩⟩,⟨⟨(R u72 Z334 72),Z4403,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨Z1316,(R (R Z5361 u84 84) u126 126),Z1316,Z1316⟩,⟨Z2157,Z6843,Z2157,Z2157⟩,⟨(R u60 Z3055 60),Z7777,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨Z547,(R Z4630 u103 103),Z547,Z547⟩,⟨(R u60 Z1429 60),(R Z5492 u126 126),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨Z2255,Z7148,Z2255,Z2255⟩,Z3500⟩,⟨⟨(R u16 (R Z802 u8 8) 16),(R Z4983 u103 103),(R u16 (R Z802 u8 8) 16),(R u16 (R Z802 u8 8) 16)⟩,⟨(R Z1628 u64 64),(R Z5617 u103 103),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨Z2466,Z7496,Z2466,Z2466⟩,Z3721⟩⟩,⟨⟨⟨Z139,(R Z4216 u100 100),Z139,Z139⟩,⟨Z1146,Z5253,Z1146,Z1146⟩,⟨Z1963,(R (R Z5826 u103 103) u126 126),Z1963,Z1963⟩,⟨(R Z2783 u120 120),(R Z7686 u64 64),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R (R u72 Z403 72) u80 80),Z4470,(R (R u72 Z403 72) u80 80),(R (R u72 Z403 72) u80 80)⟩,⟨Z1349,(R Z5385 u84 84),Z1349,Z1349⟩,⟨Z2183,(R Z6868 u64 64),Z2183,Z2183⟩,⟨(R u127 Z3243 127),(R (R Z7807 u52 52) u64 64),(R u127 Z3243 127),(R u127 Z3243 127)⟩⟩,⟨⟨(R u16 Z566 16),(R Z4921 u84 84),(R u16 Z566 16),(R u16 Z566 16)⟩,⟨(R u29 Z1471 29),Z5526,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R (R Z2294 u100 100) u124 124),Z7241,(R (R Z2294 u100 100) u124 124),(R (R Z2294 u100 100) u124 124)⟩,Z3564⟩,⟨⟨Z926,(R Z5010 u126 126),Z926,Z926⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5655 u103 103),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2505 49),Z7524,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3767⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3875,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z988,(R Z5049 u126 126),Z988,Z988⟩,⟨Z1791,(R Z5710 u100 100),Z1791,Z1791⟩,⟨(R u49 Z2532 49),Z7568,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z270 u8 8),(R Z4278 u84 84),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1200,(R Z5286 u103 103),Z1200,Z1200⟩,⟨Z2031,Z6770,Z2031,Z2031⟩,⟨(R (R u56 (R Z2865 u52 52) 56) u64 64),(R Z7726 u64 64),(R (R u56 (R Z2865 u52 52) 56) u64 64),(R (R u56 (R Z2865 u52 52) 56) u64 64)⟩⟩,⟨⟨(R u78 Z492 78),Z4535,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1394,Z5436,Z1394,Z1394⟩,⟨Z2222,Z7002,Z2222,Z2222⟩,Z3341⟩,⟨⟨Z611,(R Z4946 u84 84),Z611,Z611⟩,⟨(R u29 Z1509 29),(R Z5557 u126 126),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2332 45),(R Z7337 u52 52),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4077,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u29 Z1057 29),Z5213,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R Z1839 u52 52),Z5738,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u113 Z2603 113),(R Z7618 u52 52),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z314,Z4343,Z314,Z314⟩,⟨(R (R Z1249 u84 84) u120 120),(R Z5329 u84 84),(R (R Z1249 u84 84) u120 120),(R (R Z1249 u84 84) u120 120)⟩,⟨(R u109 Z2110 109),Z6820,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R (R Z2995 u124 124) u126 126),(R Z7754 u52 52),(R (R Z2995 u124 124) u126 126),(R (R Z2995 u124 124) u126 126)⟩⟩,⟨⟨Z522,(R (R Z4584 u100 100) u126 126),Z522,Z522⟩,⟨(R u60 Z1417 60),(R (R Z5465 u100 100) u103 103),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2243,Z7111,Z2243,Z2243⟩,Z3427⟩,⟨⟨(R u16 Z732 16),Z4968,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R u93 Z1582 93),Z5599,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u45 Z2397 45),(R Z7377 u52 52),(R u45 Z2397 45),(R u45 Z2397 45)⟩,Z3686⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4194,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1120,(R Z5237 u100 100),Z1120,Z1120⟩,⟨Z1946,(R (R Z5781 u100 100) u126 126),Z1946,Z1946⟩,⟨(R u113 Z2713 113),(R Z7667 u52 52),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u72 Z380 72),Z4427,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1328,(R Z5366 u84 84),Z1328,Z1328⟩,⟨Z2161,(R Z6850 u52 52),Z2161,Z2161⟩,⟨(R (R u60 (R Z3073 u52 52) 60) u64 64),(R Z7783 u52 52),(R (R u60 (R Z3073 u52 52) 60) u64 64),(R (R u60 (R Z3073 u52 52) 60) u64 64)⟩⟩,⟨⟨Z554,Z4651,Z554,Z554⟩,⟨(R u60 Z1433 60),Z5510,(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u60 Z2259 60),(R (R Z7162 u52 52) u64 64),(R u60 Z2259 60),(R u60 Z2259 60)⟩,Z3508⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4989 u126 126),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1647,(R Z5623 u126 126),Z1647,Z1647⟩,⟨Z2473,Z7505,Z2473,Z2473⟩,Z3735⟩⟩,⟨⟨⟨(R Z162 u8 8),(R Z4222 u103 103),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1167,(R Z5260 u103 103),Z1167,Z1167⟩,⟨Z1971,(R Z5845 u126 126),Z1971,Z1971⟩,⟨Z2787,(R Z7696 u64 64),Z2787,Z2787⟩⟩,⟨⟨(R u1 Z408 1),Z4487,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1355,(R (R Z5401 u84 84) u126 126),Z1355,Z1355⟩,⟨Z2187,(R (R Z6873 u52 52) u64 64),Z2187,Z2187⟩,⟨(R u127 (R Z3259 u125 125) 127),(R Z7819 u52 52),(R u127 (R Z3259 u125 125) 127),(R u127 (R Z3259 u125 125) 127)⟩⟩,⟨⟨(R u16 Z572 16),Z4926,(R u16 Z572 16),(R u16 Z572 16)⟩,⟨(R u29 Z1477 29),Z5533,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2301 45),(R Z7259 u52 52),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3572⟩,⟨⟨(R Z933 u84 84),(R Z5016 u100 100),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1723,(R Z5663 u100 100),Z1723,Z1723⟩,⟨(R u113 Z2509 113),(R Z7533 u52 52),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3858,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z943,Z5024,Z943,Z943⟩,⟨Z1755,Z5673,Z1755,Z1755⟩,⟨(R u113 Z2514 113),(R Z7546 u52 52),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u1 Z195 1),Z4234,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1173,(R Z5268 u100 100),Z1173,Z1173⟩,⟨Z1976,(R Z6631 u52 52),Z1976,Z1976⟩,⟨Z2806,Z7707,Z2806,Z2806⟩⟩,⟨⟨(R u65 Z446 65),(R Z4514 u100 100),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1360,Z5420,Z1360,Z1360⟩,⟨Z2199,Z6949,Z2199,Z2199⟩,⟨(R (R (R Z3316 u120 120) u124 124) u126 126),(R Z7831 u64 64),(R (R (R Z3316 u120 120) u124 124) u126 126),(R (R (R Z3316 u120 120) u124 124) u126 126)⟩⟩,⟨⟨(R u16 Z583 16),Z4931,(R u16 Z583 16),(R u16 Z583 16)⟩,⟨(R u93 Z1486 93),(R Z5540 u126 126),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2312 45),(R Z7279 u52 52),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3881,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z995,(R Z5199 u84 84),Z995,Z995⟩,⟨(R Z1817 u103 103),Z5718,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2553 113),Z7578,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u78 Z282 78),(R (R Z4306 u84 84) u126 126),(R u78 Z282 78),(R u78 Z282 78)⟩,⟨Z1206,(R Z5296 u126 126),Z1206,Z1206⟩,⟨(R u56 Z2038 56),Z6797,(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R u113 Z2934 113),Z7736,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z499,(R Z4555 u100 100),Z499,Z499⟩,⟨Z1406,Z5445,Z1406,Z1406⟩,⟨Z2230,(R (R Z7026 u52 52) u64 64),Z2230,Z2230⟩,Z3375⟩,⟨⟨(R Z617 u80 80),Z4954,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u93 (R u78 Z1532 78) 93),Z5566,(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,⟨(R u109 Z2357 109),Z7348,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3660⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4086,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u93 Z1083 93),(R Z5220 u126 126),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u109 Z1917 109),(R Z5755 u100 100),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u113 Z2614 113),(R Z7637 u52 52),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z322 u8 8),Z4352,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u93 Z1281 93),(R Z5345 u84 84),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2133,Z6830,Z2133,Z2133⟩,⟨(R u127 Z3037 127),(R Z7762 u64 64),(R u127 Z3037 127),(R u127 Z3037 127)⟩⟩,⟨⟨Z539,Z4603,Z539,Z539⟩,⟨(R u60 Z1422 60),Z5475,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u60 Z2248 60),Z7125,(R u60 Z2248 60),(R u60 Z2248 60)⟩,Z3469⟩,⟨⟨(R (R Z774 u77 77) u80 80),Z4973,(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,⟨(R u93 Z1593 93),(R Z5606 u126 126),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2421 109),(R Z7383 u52 52),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4202,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1133,Z5242,Z1133,Z1133⟩,⟨Z1951,Z5797,Z1951,Z1951⟩,⟨(R u56 Z2748 56),(R Z7674 u52 52),(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨(R u72 Z389 72),Z4443,(R u72 Z389 72),(R u72 Z389 72)⟩,⟨Z1335,(R (R (R Z5374 u84 84) u100 100) u103 103),Z1335,Z1335⟩,⟨Z2171,Z6856,Z2171,Z2171⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7790 u64 64),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z559,(R Z4667 u126 126),Z559,Z559⟩,⟨(R (R Z1461 u84 84) u124 124),Z5515,(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨Z2275,Z7181,Z2275,Z2275⟩,Z3533⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5000 u126 126),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1657 u80 80),Z5632,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R Z2484 u80 80),Z7513,(R Z2484 u80 80),(R Z2484 u80 80)⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3862,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z962,(R Z5031 u103 103),Z962,Z962⟩,⟨(R Z1760 u100 100),(R Z5682 u103 103),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u113 Z2518 113),(R Z7552 u52 52),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4247 u126 126),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1190,(R (R Z5275 u100 100) u126 126),Z1190,Z1190⟩,⟨Z1998,Z6753,Z1998,Z1998⟩,⟨(R u56 Z2843 56),Z7715,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z459,Z4520,Z459,Z459⟩,⟨Z1381,Z5425,Z1381,Z1381⟩,⟨Z2211,Z6954,Z2211,Z2211⟩,⟨Z3321,(R (R Z7836 u52 52) u64 64),Z3321,Z3321⟩⟩,⟨⟨Z595,(R Z4938 u84 84),Z595,Z595⟩,⟨(R (R u93 (R Z1499 u77 77) 93) u125 125),(R Z5545 u100 100),(R (R u93 (R Z1499 u77 77) 93) u125 125),(R (R u93 (R Z1499 u77 77) 93) u125 125)⟩,⟨(R u109 Z2318 109),Z7310,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3619⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4058 u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1003,(R Z5203 u84 84),Z1003,Z1003⟩,⟨Z1823,(R Z5725 u103 103),Z1823,Z1823⟩,⟨(R u113 Z2557 113),(R Z7587 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u78 (R u72 Z287 72) 78),Z4327,(R u78 (R u72 Z287 72) 78),(R u78 (R u72 Z287 72) 78)⟩,⟨(R u56 Z1214 56),(R Z5313 u84 84),(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨(R u56 Z2047 56),(R Z6805 u64 64),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u60 Z2959 60),(R Z7742 u52 52),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R u78 Z503 78),(R (R Z4559 u100 100) u103 103),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1410,Z5455,Z1410,Z1410⟩,⟨Z2236,Z7084,Z2236,Z2236⟩,Z3384⟩,⟨⟨(R (R u78 (R Z718 u77 77) 78) u80 80),(R Z4958 u103 103),(R (R u78 (R Z718 u77 77) 78) u80 80),(R (R u78 (R Z718 u77 77) 78) u80 80)⟩,⟨(R u29 Z1555 29),(R Z5579 u126 126),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 (R u78 Z2364 78) 109),(R Z7356 u52 52),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,Z3675⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4095,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1107,Z5226,Z1107,Z1107⟩,⟨Z1930,(R (R Z5763 u100 100) u103 103),Z1930,Z1930⟩,⟨(R (R (R Z2675 u100 100) u120 120) u124 124),Z7645,(R (R (R Z2675 u100 100) u120 120) u124 124),(R (R (R Z2675 u100 100) u120 120) u124 124)⟩⟩,⟨⟨(R u72 Z329 72),Z4378,(R u72 Z329 72),(R u72 Z329 72)⟩,⟨Z1304,(R (R Z5353 u84 84) u100 100),Z1304,Z1304⟩,⟨Z2145,(R Z6838 u64 64),Z2145,Z2145⟩,⟨(R u127 Z3044 127),Z7772,(R u127 Z3044 127),(R u127 Z3044 127)⟩⟩,⟨⟨Z544,(R Z4616 u126 126),Z544,Z544⟩,⟨(R u60 Z1426 60),(R Z5483 u103 103),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u60 Z2252 60),(R Z7139 u52 52),(R u60 Z2252 60),(R u60 Z2252 60)⟩,Z3491⟩,⟨⟨(R u16 Z796 16),Z4980,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u16 Z1612 16),(R Z5611 u100 100),(R u16 Z1612 16),(R u16 Z1612 16)⟩,⟨(R u16 Z2450 16),Z7492,(R u16 Z2450 16),(R u16 Z2450 16)⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4212,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1143,Z5249,Z1143,Z1143⟩,⟨Z1960,(R Z5817 u103 103),Z1960,Z1960⟩,⟨Z2754,Z7679,Z2754,Z2754⟩⟩,⟨⟨(R u72 Z398 72),Z4452,(R u72 Z398 72),(R u72 Z398 72)⟩,⟨Z1345,(R (R Z5382 u84 84) u103 103),Z1345,Z1345⟩,⟨Z2178,(R Z6863 u52 52),Z2178,Z2178⟩,⟨(R Z3182 u64 64),(R Z7803 u52 52),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z563,(R Z4702 u126 126),Z563,Z563⟩,⟨(R (R Z1465 u84 84) u124 124),(R Z5522 u100 100),(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R Z2291 u124 124),Z7208,(R Z2291 u124 124),(R Z2291 u124 124)⟩,Z3542⟩,⟨⟨Z896,Z5005,Z896,Z896⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5645 u126 126),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2490 49),Z7519,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3868,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z984 u84 84),(R Z5040 u126 126),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1770,(R Z5700 u126 126),Z1770,Z1770⟩,⟨(R u49 Z2528 49),(R (R Z7556 u52 52) u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z247,(R Z4262 u84 84),Z247,Z247⟩,⟨Z1197,Z5280,Z1197,Z1197⟩,⟨Z2002,(R Z6763 u64 64),Z2002,Z2002⟩,⟨(R (R u56 (R Z2861 u52 52) 56) u64 64),(R Z7721 u52 52),(R (R u56 (R Z2861 u52 52) 56) u64 64),(R (R u56 (R Z2861 u52 52) 56) u64 64)⟩⟩,⟨⟨Z488,Z4528,Z488,Z488⟩,⟨Z1390,(R Z5433 u100 100),Z1390,Z1390⟩,⟨Z2218,(R Z6991 u64 64),Z2218,Z2218⟩,⟨Z3333,(R Z7845 u64 64),Z3333,Z3333⟩⟩,⟨⟨Z605,(R (R Z4942 u84 84) u100 100),Z605,Z605⟩,⟨(R u29 Z1504 29),Z5552,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨Z2329,Z7315,Z2329,Z2329⟩,Z3637⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4070,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1042,Z5210,Z1042,Z1042⟩,⟨Z1831,Z5732,Z1831,Z1831⟩,⟨(R u49 Z2590 49),(R Z7606 u52 52),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u78 Z291 78),Z4335,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R u72 Z1230 72),(R Z5321 u84 84),(R u72 Z1230 72),(R u72 Z1230 72)⟩,⟨Z2083,Z6813,Z2083,Z2083⟩,⟨Z2992,Z7749,Z2992,Z2992⟩⟩,⟨⟨Z516,(R Z4571 u100 100),Z516,Z516⟩,⟨Z1414,Z5459,Z1414,Z1414⟩,⟨Z2240,(R Z7089 u52 52),Z2240,Z2240⟩,Z3417⟩,⟨⟨(R u78 (R Z722 u77 77) 78),(R Z4964 u126 126),(R u78 (R Z722 u77 77) 78),(R u78 (R Z722 u77 77) 78)⟩,⟨(R u29 Z1567 29),Z5593,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2386 45),Z7370,(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3682⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4114 u126 126),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1117,(R Z5233 u126 126),Z1117,Z1117⟩,⟨Z1941,(R (R Z5772 u100 100) u126 126),Z1941,Z1941⟩,⟨(R (R (R (R Z2679 u84 84) u100 100) u120 120) u124 124),(R Z7654 u52 52),(R (R (R (R Z2679 u84 84) u100 100) u120 120) u124 124),(R (R (R (R Z2679 u84 84) u100 100) u120 120) u124 124)⟩⟩,⟨⟨Z340,Z4404,Z340,Z340⟩,⟨Z1321,(R (R Z5363 u84 84) u100 100),Z1321,Z1321⟩,⟨Z2158,Z6845,Z2158,Z2158⟩,⟨(R u60 Z3056 60),Z7780,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z548,(R Z4631 u103 103),Z548,Z548⟩,⟨Z1430,(R Z5497 u126 126),Z1430,Z1430⟩,⟨(R u60 Z2256 60),(R Z7152 u52 52),(R u60 Z2256 60),(R u60 Z2256 60)⟩,Z3501⟩,⟨⟨(R u16 (R (R Z803 u8 8) u14 14) 16),Z4984,(R u16 (R (R Z803 u8 8) u14 14) 16),(R u16 (R (R Z803 u8 8) u14 14) 16)⟩,⟨Z1639,Z5618,Z1639,Z1639⟩,⟨Z2467,(R Z7500 u64 64),Z2467,Z2467⟩,Z3722⟩⟩,⟨⟨⟨Z141,Z4218,Z141,Z141⟩,⟨Z1147,(R Z5256 u126 126),Z1147,Z1147⟩,⟨Z1967,(R (R Z5830 u103 103) u126 126),Z1967,Z1967⟩,⟨(R (R Z2784 u120 120) u126 126),Z7688,(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩,⟨⟨(R (R u72 Z404 72) u80 80),(R Z4474 u100 100),(R (R u72 Z404 72) u80 80),(R (R u72 Z404 72) u80 80)⟩,⟨Z1350,(R (R Z5388 u84 84) u126 126),Z1350,Z1350⟩,⟨Z2184,(R Z6869 u52 52),Z2184,Z2184⟩,⟨(R u127 Z3244 127),Z7809,(R u127 Z3244 127),(R u127 Z3244 127)⟩⟩,⟨⟨Z567,Z4922,Z567,Z567⟩,⟨(R u29 Z1472 29),Z5527,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2297 45),(R Z7247 u64 64),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3566⟩,⟨⟨(R Z930 u84 84),(R Z5012 u100 100),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5656,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2506 113),(R Z7525 u52 52),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3876,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z990,(R Z5195 u84 84),Z990,Z990⟩,⟨(R (R Z1812 u100 100) u103 103),(R Z5711 u100 100),(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R u113 Z2549 113),Z7571,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u78 (R u72 Z275 72) 78),(R (R Z4282 u84 84) u103 103),(R u78 (R u72 Z275 72) 78),(R u78 (R u72 Z275 72) 78)⟩,⟨Z1201,(R Z5287 u103 103),Z1201,Z1201⟩,⟨Z2032,Z6772,Z2032,Z2032⟩,⟨(R (R u56 (R Z2866 u52 52) 56) u64 64),(R Z7731 u64 64),(R (R u56 (R Z2866 u52 52) 56) u64 64),(R (R u56 (R Z2866 u52 52) 56) u64 64)⟩⟩,⟨⟨Z495,Z4536,Z495,Z495⟩,⟨Z1395,Z5437,Z1395,Z1395⟩,⟨Z2223,(R Z7003 u52 52),Z2223,Z2223⟩,Z3352⟩,⟨⟨(R Z612 u80 80),(R Z4947 u84 84),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1527 93),(R Z5559 u103 103),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2334 45),Z7340,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3652⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4078,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u93 Z1070 93),(R Z5214 u103 103),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1871,(R Z5741 u126 126),Z1871,Z1871⟩,⟨(R u113 Z2604 113),(R Z7620 u52 52),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z317,Z4347,Z317,Z317⟩,⟨Z1254,(R Z5335 u84 84),Z1254,Z1254⟩,⟨(R u109 Z2115 109),Z6822,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R Z2997 u126 126),(R Z7755 u52 52),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z531,(R Z4592 u103 103),Z531,Z531⟩,⟨Z1418,(R Z5466 u100 100),Z1418,Z1418⟩,⟨Z2244,(R Z7112 u52 52),Z2244,Z2244⟩,Z3460⟩,⟨⟨Z750,(R Z4969 u100 100),Z750,Z750⟩,⟨(R u127 (R u93 Z1583 93) 127),(R Z5600 u103 103),(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R u109 Z2409 109),Z7379,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3688⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4195,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1121,Z5238,Z1121,Z1121⟩,⟨Z1947,(R Z5790 u103 103),Z1947,Z1947⟩,⟨(R u113 Z2719 113),Z7668,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u72 Z382 72),Z4428,(R u72 Z382 72),(R u72 Z382 72)⟩,⟨Z1329,(R Z5367 u84 84),Z1329,Z1329⟩,⟨Z2162,Z6851,Z2162,Z2162⟩,⟨(R (R u60 (R Z3074 u52 52) 60) u64 64),(R Z7784 u52 52),(R (R u60 (R Z3074 u52 52) 60) u64 64),(R (R u60 (R Z3074 u52 52) 60) u64 64)⟩⟩,⟨⟨Z555,Z4654,Z555,Z555⟩,⟨Z1440,(R Z5511 u100 100),Z1440,Z1440⟩,⟨(R u60 Z2261 60),Z7163,(R u60 Z2261 60),(R u60 Z2261 60)⟩,Z3512⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4991,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1650,(R Z5625 u103 103),Z1650,Z1650⟩,⟨Z2475,(R Z7506 u52 52),Z2475,Z2475⟩,Z3737⟩⟩,⟨⟨⟨(R Z163 u8 8),(R Z4223 u103 103),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1169,Z5261,Z1169,Z1169⟩,⟨Z1972,(R Z5855 u126 126),Z1972,Z1972⟩,⟨(R u56 Z2791 56),Z7697,(R u56 Z2791 56),(R u56 Z2791 56)⟩⟩,⟨⟨(R u1 Z421 1),Z4490,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1356,(R Z5403 u84 84),Z1356,Z1356⟩,⟨Z2188,Z6875,Z2188,Z2188⟩,⟨(R u127 (R Z3260 u125 125) 127),(R Z7820 u52 52),(R u127 (R Z3260 u125 125) 127),(R u127 (R Z3260 u125 125) 127)⟩⟩,⟨⟨(R u16 Z576 16),(R Z4927 u100 100),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u29 Z1479 29),(R Z5534 u103 103),(R u29 Z1479 29),(R u29 Z1479 29)⟩,⟨(R u45 Z2302 45),Z7265,(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3574⟩,⟨⟨Z934,(R (R Z5019 u100 100) u126 126),Z934,Z934⟩,⟨Z1729,(R (R Z5664 u100 100) u103 103),Z1729,Z1729⟩,⟨(R u113 Z2510 113),Z7534,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3859,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z957,(R Z5027 u126 126),Z957,Z957⟩,⟨Z1756,Z5674,Z1756,Z1756⟩,⟨(R u113 Z2515 113),Z7547,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u65 Z221 65),Z4235,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1179,(R (R Z5269 u100 100) u103 103),Z1179,Z1179⟩,⟨Z1983,Z6679,Z1983,Z1983⟩,⟨(R u127 Z2828 127),Z7709,(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4515 u100 100),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1368,(R Z5421 u100 100),Z1368,Z1368⟩,⟨Z2205,Z6950,Z2205,Z2205⟩,⟨Z3317,(R Z7833 u52 52),Z3317,Z3317⟩⟩,⟨⟨(R u16 Z584 16),Z4932,(R u16 Z584 16),(R u16 Z584 16)⟩,⟨(R u93 Z1489 93),(R Z5542 u100 100),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2313 109),Z7284,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4054,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z997,(R (R Z5200 u84 84) u103 103),Z997,Z997⟩,⟨Z1819,Z5719,Z1819,Z1819⟩,⟨(R u113 Z2554 113),Z7581,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u78 (R u72 Z284 72) 78),Z4319,(R u78 (R u72 Z284 72) 78),(R u78 (R u72 Z284 72) 78)⟩,⟨(R u56 Z1208 56),Z5298,(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨Z2041,Z6799,Z2041,Z2041⟩,⟨(R u113 Z2939 113),Z7738,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z500,(R Z4556 u100 100),Z500,Z500⟩,⟨Z1407,Z5447,Z1407,Z1407⟩,⟨Z2231,Z7039,Z2231,Z2231⟩,Z3376⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4955,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 (R u78 Z1534 78) 93),Z5567,(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,⟨(R u109 (R u78 Z2359 78) 109),Z7350,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,Z3671⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4087,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1091,Z5222,Z1091,Z1091⟩,⟨(R Z1920 u103 103),(R Z5756 u100 100),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2615 113),Z7640,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R Z323 u8 8),(R Z4362 u126 126),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u93 Z1286 93),(R Z5347 u84 84),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2136,Z6832,Z2136,Z2136⟩,⟨(R u127 Z3038 127),Z7769,(R u127 Z3038 127),(R u127 Z3038 127)⟩⟩,⟨⟨Z541,Z4604,Z541,Z541⟩,⟨(R u60 Z1423 60),Z5476,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨Z2249,(R Z7127 u64 64),Z2249,Z2249⟩,Z3472⟩,⟨⟨(R u16 Z783 16),Z4974,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u127 (R u93 Z1594 93) 127),(R Z5608 u100 100),(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u127 (R u109 Z2424 109) 127),(R Z7385 u52 52),(R u127 (R u109 Z2424 109) 127),(R u127 (R u109 Z2424 109) 127)⟩,Z3712⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4203,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1134,(R Z5245 u126 126),Z1134,Z1134⟩,⟨Z1954,(R Z5800 u126 126),Z1954,Z1954⟩,⟨(R u56 Z2749 56),(R Z7675 u52 52),(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨(R u72 Z391 72),Z4447,(R u72 Z391 72),(R u72 Z391 72)⟩,⟨Z1336,(R (R Z5375 u84 84) u100 100),Z1336,Z1336⟩,⟨Z2175,(R Z6857 u52 52),Z2175,Z2175⟩,⟨(R Z3179 u64 64),(R Z7797 u52 52),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z560,Z4675,Z560,Z560⟩,⟨(R Z1462 u124 124),Z5516,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨Z2281,(R Z7187 u64 64),Z2281,Z2281⟩,Z3534⟩,⟨⟨Z883,(R Z5002 u100 100),Z883,Z883⟩,⟨(R Z1658 u80 80),Z5633,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R Z2485 u80 80),Z7515,(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3863,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z979,(R (R Z5034 u103 103) u126 126),Z979,Z979⟩,⟨(R Z1761 u100 100),(R (R Z5685 u103 103) u126 126),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u113 Z2519 113),(R Z7553 u52 52),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4248 u126 126),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1193,(R Z5277 u103 103),Z1193,Z1193⟩,⟨Z1999,Z6755,Z1999,Z1999⟩,⟨(R u56 Z2844 56),(R Z7718 u52 52),(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨Z475,(R Z4522 u103 103),Z475,Z475⟩,⟨Z1383,Z5426,Z1383,Z1383⟩,⟨Z2212,(R Z6976 u52 52),Z2212,Z2212⟩,⟨Z3323,(R (R Z7839 u52 52) u64 64),Z3323,Z3323⟩⟩,⟨⟨Z599,(R Z4939 u84 84),Z599,Z599⟩,⟨Z1500,(R Z5546 u100 100),Z1500,Z1500⟩,⟨(R u109 Z2319 109),Z7311,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4062,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1006,(R (R Z5206 u84 84) u126 126),Z1006,Z1006⟩,⟨Z1825,(R Z5726 u103 103),Z1825,Z1825⟩,⟨(R u113 Z2558 113),(R Z7591 u52 52),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u78 (R u72 Z288 72) 78),Z4328,(R u78 (R u72 Z288 72) 78),(R u78 (R u72 Z288 72) 78)⟩,⟨(R u56 Z1216 56),(R Z5316 u84 84),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R Z2052 u8 8),Z6808,(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨(R u60 Z2962 60),Z7743,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R u78 Z504 78),(R (R Z4560 u100 100) u103 103),(R u78 Z504 78),(R u78 Z504 78)⟩,⟨Z1411,(R Z5456 u103 103),Z1411,Z1411⟩,⟨Z2237,Z7085,Z2237,Z2237⟩,Z3385⟩,⟨⟨(R (R u78 (R Z719 u77 77) 78) u80 80),Z4959,(R (R u78 (R Z719 u77 77) 78) u80 80),(R (R u78 (R Z719 u77 77) 78) u80 80)⟩,⟨(R u29 Z1556 29),Z5587,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2382,Z7357,Z2382,Z2382⟩,Z3677⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4102,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1108,(R Z5227 u103 103),Z1108,Z1108⟩,⟨Z1931,(R (R (R Z5766 u100 100) u103 103) u126 126),Z1931,Z1931⟩,⟨(R (R (R Z2676 u84 84) u120 120) u124 124),(R Z7646 u52 52),(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R (R Z2676 u84 84) u120 120) u124 124)⟩⟩,⟨⟨(R u72 Z331 72),(R Z4390 u103 103),(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1307,(R Z5354 u84 84),Z1307,Z1307⟩,⟨Z2150,Z6841,Z2150,Z2150⟩,⟨Z3045,Z7773,Z3045,Z3045⟩⟩,⟨⟨Z545,(R Z4623 u103 103),Z545,Z545⟩,⟨Z1427,(R (R Z5486 u103 103) u126 126),Z1427,Z1427⟩,⟨Z2253,Z7140,Z2253,Z2253⟩,Z3495⟩,⟨⟨(R u16 (R (R Z798 u8 8) u14 14) 16),(R Z4981 u100 100),(R u16 (R (R Z798 u8 8) u14 14) 16),(R u16 (R (R Z798 u8 8) u14 14) 16)⟩,⟨(R u16 Z1618 16),(R Z5612 u100 100),(R u16 Z1618 16),(R u16 Z1618 16)⟩,⟨(R u16 Z2453 16),Z7494,(R u16 Z2453 16),(R u16 Z2453 16)⟩,Z3718⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4214 u100 100),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1144,(R Z5250 u103 103),Z1144,Z1144⟩,⟨Z1961,(R Z5818 u103 103),Z1961,Z1961⟩,⟨(R (R Z2781 u120 120) u126 126),(R Z7681 u64 64),(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨(R (R u72 Z400 72) u80 80),(R Z4462 u126 126),(R (R u72 Z400 72) u80 80),(R (R u72 Z400 72) u80 80)⟩,⟨Z1347,(R Z5383 u84 84),Z1347,Z1347⟩,⟨Z2179,Z6865,Z2179,Z2179⟩,⟨Z3183,(R Z7804 u52 52),Z3183,Z3183⟩⟩,⟨⟨Z564,(R Z4703 u126 126),Z564,Z564⟩,⟨(R u29 Z1468 29),Z5523,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R (R Z2292 u100 100) u124 124),(R Z7209 u52 52),(R (R Z2292 u100 100) u124 124),(R (R Z2292 u100 100) u124 124)⟩,Z3543⟩,⟨⟨Z906,Z5006,Z906,Z906⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5653 u100 100),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2493 49),(R Z7521 u64 64),(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3873,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z985 u84 84),Z5042,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1788,(R Z5708 u100 100),Z1788,Z1788⟩,⟨(R u49 Z2529 49),Z7558,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R (R Z268 u8 8) u14 14),(R Z4266 u84 84),(R (R Z268 u8 8) u14 14),(R (R Z268 u8 8) u14 14)⟩,⟨Z1198,(R Z5283 u126 126),Z1198,Z1198⟩,⟨Z2003,Z6765,Z2003,Z2003⟩,⟨(R (R u56 (R Z2862 u52 52) 56) u64 64),(R (R Z7722 u52 52) u64 64),(R (R u56 (R Z2862 u52 52) 56) u64 64),(R (R u56 (R Z2862 u52 52) 56) u64 64)⟩⟩,⟨⟨Z489,Z4531,Z489,Z489⟩,⟨Z1391,Z5434,Z1391,Z1391⟩,⟨Z2219,Z6992,Z2219,Z2219⟩,⟨Z3335,(R Z7847 u64 64),Z3335,Z3335⟩⟩,⟨⟨Z606,(R Z4943 u84 84),Z606,Z606⟩,⟨(R u29 Z1505 29),Z5553,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2330 45),Z7317,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4071,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u29 Z1044 29),Z5211,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1833,Z5733,Z1833,Z1833⟩,⟨(R u49 Z2591 49),(R Z7612 u52 52),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u78 Z293 78),Z4336,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R u72 Z1235 72),(R Z5322 u84 84),(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨(R u45 Z2084 45),(R Z6817 u64 64),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R (R Z2993 u124 124) u126 126),Z7751,(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨Z518,(R Z4572 u100 100),Z518,Z518⟩,⟨Z1415,(R Z5462 u126 126),Z1415,Z1415⟩,⟨Z2241,Z7091,Z2241,Z2241⟩,Z3422⟩,⟨⟨Z724,Z4966,Z724,Z724⟩,⟨(R u93 Z1580 93),(R Z5596 u126 126),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2393 45),(R Z7371 u52 52),(R u45 Z2393 45),(R u45 Z2393 45)⟩,Z3683⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4115 u126 126),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1118,Z5235,Z1118,Z1118⟩,⟨Z1943,(R Z5774 u100 100),Z1943,Z1943⟩,⟨(R (R (R (R Z2680 u84 84) u100 100) u120 120) u124 124),(R Z7661 u52 52),(R (R (R (R Z2680 u84 84) u100 100) u120 120) u124 124),(R (R (R (R Z2680 u84 84) u100 100) u120 120) u124 124)⟩⟩,⟨⟨Z343,(R Z4415 u126 126),Z343,Z343⟩,⟨Z1323,(R Z5364 u84 84),Z1323,Z1323⟩,⟨Z2159,Z6846,Z2159,Z2159⟩,⟨(R u60 Z3062 60),(R Z7781 u64 64),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨Z550,(R Z4632 u103 103),Z550,Z550⟩,⟨(R u60 Z1431 60),(R Z5501 u126 126),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨Z2257,(R Z7158 u52 52),Z2257,Z2257⟩,Z3503⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4985,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1643,Z5619,Z1643,Z1643⟩,⟨Z2469,Z7501,Z2469,Z2469⟩,Z3724⟩⟩,⟨⟨⟨Z157,Z4219,Z157,Z157⟩,⟨Z1148,(R Z5258 u100 100),Z1148,Z1148⟩,⟨Z1968,Z5838,Z1968,Z1968⟩,⟨(R Z2785 u126 126),Z7689,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R (R u72 Z405 72) u80 80),Z4479,(R (R u72 Z405 72) u80 80),(R (R u72 Z405 72) u80 80)⟩,⟨Z1353,(R (R Z5392 u84 84) u103 103),Z1353,Z1353⟩,⟨Z2185,(R Z6870 u52 52),Z2185,Z2185⟩,⟨(R u127 Z3245 127),(R Z7811 u64 64),(R u127 Z3245 127),(R u127 Z3245 127)⟩⟩,⟨⟨(R u16 Z570 16),Z4923,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u29 Z1473 29),(R Z5530 u126 126),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2298 45),Z7248,(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3569⟩,⟨⟨(R Z931 u84 84),(R (R Z5013 u100 100) u103 103),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5658,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2507 113),Z7526,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3877,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z991,(R Z5196 u84 84),Z991,Z991⟩,⟨(R (R Z1813 u100 100) u103 103),(R Z5712 u100 100),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u113 Z2550 113),(R Z7572 u52 52),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u72 Z276 72),(R Z4286 u84 84),(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1202,(R (R Z5290 u103 103) u126 126),Z1202,Z1202⟩,⟨(R u56 Z2033 56),(R Z6773 u52 52),(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨(R u49 Z2901 49),Z7733,(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨(R u78 Z496 78),(R Z4546 u126 126),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1396,Z5438,Z1396,Z1396⟩,⟨Z2224,(R Z7016 u52 52),Z2224,Z2224⟩,Z3357⟩,⟨⟨(R Z613 u80 80),(R (R Z4950 u84 84) u126 126),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u93 Z1528 93),(R Z5560 u103 103),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2335 45),(R Z7342 u64 64),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3653⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4079,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u93 Z1076 93),Z5215,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u45 Z1873 45),(R Z5745 u126 126),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2605 113),(R (R Z7622 u52 52) u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z318,Z4349,Z318,Z318⟩,⟨(R u29 Z1255 29),(R (R Z5338 u84 84) u126 126),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2116 109),(R Z6823 u52 52),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R (R Z2998 u124 124) u126 126),(R Z7756 u52 52),(R (R Z2998 u124 124) u126 126),(R (R Z2998 u124 124) u126 126)⟩⟩,⟨⟨Z533,Z4595,Z533,Z533⟩,⟨Z1419,(R Z5468 u100 100),Z1419,Z1419⟩,⟨(R u60 Z2245 60),Z7115,(R u60 Z2245 60),(R u60 Z2245 60)⟩,Z3463⟩,⟨⟨(R (R Z771 u77 77) u80 80),Z4970,(R (R Z771 u77 77) u80 80),(R (R Z771 u77 77) u80 80)⟩,⟨(R u93 Z1590 93),Z5601,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u127 (R u109 Z2411 109) 127),Z7380,(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4196,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1122,(R Z5239 u103 103),Z1122,Z1122⟩,⟨Z1948,(R Z5791 u103 103),Z1948,Z1948⟩,⟨(R u113 Z2720 113),Z7670,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u72 Z383 72),(R Z4431 u100 100),(R u72 Z383 72),(R u72 Z383 72)⟩,⟨Z1330,(R Z5368 u84 84),Z1330,Z1330⟩,⟨Z2164,Z6853,Z2164,Z2164⟩,⟨(R (R u60 Z3075 60) u64 64),(R Z7785 u52 52),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨Z556,Z4655,Z556,Z556⟩,⟨Z1442,Z5512,Z1442,Z1442⟩,⟨(R u60 Z2262 60),Z7164,(R u60 Z2262 60),(R u60 Z2262 60)⟩,Z3528⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4993,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1653 u80 80),(R Z5626 u103 103),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨Z2478,Z7507,Z2478,Z2478⟩,Z3738⟩⟩,⟨⟨⟨(R u72 Z172 72),Z4227,(R u72 Z172 72),(R u72 Z172 72)⟩,⟨Z1170,Z5262,Z1170,Z1170⟩,⟨Z1973,Z6589,Z1973,Z1973⟩,⟨(R u56 Z2794 56),(R Z7699 u52 52),(R u56 Z2794 56),(R u56 Z2794 56)⟩⟩,⟨⟨(R u65 Z434 65),Z4494,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1357,(R (R Z5406 u84 84) u126 126),Z1357,Z1357⟩,⟨Z2189,(R Z6877 u64 64),Z2189,Z2189⟩,⟨(R u127 (R Z3261 u125 125) 127),(R Z7821 u52 52),(R u127 (R Z3261 u125 125) 127),(R u127 (R Z3261 u125 125) 127)⟩⟩,⟨⟨(R u16 Z577 16),Z4928,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u29 Z1483 29),Z5535,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2303 45),(R Z7266 u52 52),(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3579⟩,⟨⟨Z936,(R Z5021 u103 103),Z936,Z936⟩,⟨Z1735,(R Z5667 u100 100),Z1735,Z1735⟩,⟨(R u113 Z2511 113),Z7535,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3860,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z959,(R Z5029 u103 103),Z959,Z959⟩,⟨Z1758,Z5675,Z1758,Z1758⟩,⟨(R u113 Z2516 113),Z7548,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u65 Z226 65),Z4236,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1180,(R Z5270 u100 100),Z1180,Z1180⟩,⟨Z1984,(R Z6747 u64 64),Z1984,Z1984⟩,⟨(R u127 Z2831 127),(R Z7712 u52 52),(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4516 u100 100),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1370,Z5422,Z1370,Z1370⟩,⟨Z2209,Z6952,Z2209,Z2209⟩,⟨Z3319,(R Z7834 u52 52),Z3319,Z3319⟩⟩,⟨⟨Z593,(R Z4935 u126 126),Z593,Z593⟩,⟨(R u93 Z1490 93),(R (R Z5543 u100 100) u103 103),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2314 109),(R Z7291 u64 64),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3616⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4055,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1000,(R Z5201 u84 84),Z1000,Z1000⟩,⟨Z1820,Z5720,Z1820,Z1820⟩,⟨(R u113 Z2555 113),(R Z7582 u52 52),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u72 Z285 72),Z4323,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R u56 Z1210 56),(R Z5301 u126 126),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R u56 Z2042 56),(R Z6800 u52 52),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨Z2946,Z7739,Z2946,Z2946⟩⟩,⟨⟨Z501,(R (R Z4557 u100 100) u103 103),Z501,Z501⟩,⟨Z1408,Z5449,Z1408,Z1408⟩,⟨Z2232,Z7054,Z2232,Z2232⟩,Z3378⟩,⟨⟨(R u78 Z714 78),(R Z4956 u100 100),(R u78 Z714 78),(R u78 Z714 78)⟩,⟨Z1553,(R Z5570 u126 126),Z1553,Z1553⟩,⟨(R u109 Z2360 109),(R Z7352 u64 64),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4090 u103 103),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1095,Z5224,Z1095,Z1095⟩,⟨Z1924,(R (R Z5759 u100 100) u126 126),Z1924,Z1924⟩,⟨(R u113 Z2616 113),(R Z7642 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z325 u8 8),(R Z4363 u126 126),(R Z325 u8 8),(R Z325 u8 8)⟩,⟨(R u93 Z1287 93),(R (R Z5350 u84 84) u126 126),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2138,(R Z6833 u52 52),Z2138,Z2138⟩,⟨(R u127 Z3042 127),(R Z7770 u52 52),(R u127 Z3042 127),(R u127 Z3042 127)⟩⟩,⟨⟨Z542,(R Z4614 u126 126),Z542,Z542⟩,⟨Z1424,(R Z5479 u126 126),Z1424,Z1424⟩,⟨(R u60 Z2250 60),Z7128,(R u60 Z2250 60),(R u60 Z2250 60)⟩,Z3488⟩,⟨⟨(R u16 Z784 16),(R Z4977 u126 126),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u127 (R u93 Z1595 93) 127),(R (R Z5609 u100 100) u103 103),(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨Z2435,(R Z7386 u52 52),Z2435,Z2435⟩,Z3713⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4210,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1140,Z5247,Z1140,Z1140⟩,⟨Z1956,(R Z5805 u126 126),Z1956,Z1956⟩,⟨(R u56 Z2750 56),(R Z7676 u52 52),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R u72 Z392 72),Z4450,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨Z1341,(R (R Z5377 u84 84) u100 100),Z1341,Z1341⟩,⟨Z2176,Z6858,Z2176,Z2176⟩,⟨(R Z3180 u64 64),Z7798,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z561,Z4676,Z561,Z561⟩,⟨(R (R Z1463 u84 84) u124 124),(R Z5519 u126 126),(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨(R (R Z2289 u100 100) u124 124),Z7205,(R (R Z2289 u100 100) u124 124),(R (R Z2289 u100 100) u124 124)⟩,Z3536⟩,⟨⟨Z894,Z5003,Z894,Z894⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5638,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2486 u80 80),(R Z7516 u52 52),(R Z2486 u80 80),(R Z2486 u80 80)⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3864,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z980,Z5036,Z980,Z980⟩,⟨(R Z1762 u100 100),Z5688,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2521 113),(R Z7554 u52 52),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4254 u84 84),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1195,Z5278,Z1195,Z1195⟩,⟨Z2000,Z6757,Z2000,Z2000⟩,⟨(R u56 Z2850 56),(R Z7719 u52 52),(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨Z483,(R Z4523 u103 103),Z483,Z483⟩,⟨Z1388,(R Z5429 u126 126),Z1388,Z1388⟩,⟨Z2214,Z6979,Z2214,Z2214⟩,⟨Z3325,(R Z7840 u52 52),Z3325,Z3325⟩⟩,⟨⟨Z600,(R Z4940 u84 84),Z600,Z600⟩,⟨(R u29 Z1501 29),(R (R Z5549 u100 100) u126 126),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2322 109),Z7313,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4063,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1011 u52 52),Z5208,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨Z1827,(R Z5727 u103 103),Z1827,Z1827⟩,⟨Z2574,(R Z7599 u52 52),Z2574,Z2574⟩⟩,⟨⟨(R u72 Z289 72),(R Z4331 u100 100),(R u72 Z289 72),(R u72 Z289 72)⟩,⟨(R u56 Z1219 56),(R (R Z5317 u84 84) u100 100),(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R u72 Z2071 72),Z6811,(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨Z2963,Z7745,Z2963,Z2963⟩⟩,⟨⟨Z509,(R Z4564 u100 100),Z509,Z509⟩,⟨Z1412,Z5457,Z1412,Z1412⟩,⟨Z2238,Z7086,Z2238,Z2238⟩,Z3386⟩,⟨⟨(R (R u78 (R Z720 u77 77) 78) u80 80),Z4960,(R (R u78 (R Z720 u77 77) 78) u80 80),(R (R u78 (R Z720 u77 77) 78) u80 80)⟩,⟨(R u29 Z1564 29),(R Z5588 u100 100),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2383 45),Z7363,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3679⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4103,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1111,Z5228,Z1111,Z1111⟩,⟨Z1937,(R Z5768 u100 100),Z1937,Z1937⟩,⟨(R (R (R Z2677 u84 84) u100 100) u120 120),Z7649,(R (R (R Z2677 u84 84) u100 100) u120 120),(R (R (R Z2677 u84 84) u100 100) u120 120)⟩⟩,⟨⟨(R u72 Z332 72),Z4402,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨Z1309,(R Z5358 u84 84),Z1309,Z1309⟩,⟨Z2156,(R Z6842 u52 52),Z2156,Z2156⟩,⟨(R Z3049 u124 124),(R Z7776 u52 52),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z546,(R Z4627 u103 103),Z546,Z546⟩,⟨(R u60 Z1428 60),Z5489,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u60 Z2254 60),(R Z7146 u52 52),(R u60 Z2254 60),(R u60 Z2254 60)⟩,Z3498⟩,⟨⟨(R u16 (R (R Z799 u8 8) u14 14) 16),Z4982,(R u16 (R (R Z799 u8 8) u14 14) 16),(R u16 (R (R Z799 u8 8) u14 14) 16)⟩,⟨(R u16 Z1623 16),(R (R Z5615 u100 100) u126 126),(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R Z2456 u64 64),(R Z7495 u52 52),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4215 u100 100),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1145,Z5251,Z1145,Z1145⟩,⟨Z1962,(R (R Z5821 u103 103) u126 126),Z1962,Z1962⟩,⟨(R (R Z2782 u120 120) u126 126),(R Z7684 u64 64),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨(R (R u72 Z401 72) u80 80),(R Z4463 u126 126),(R (R u72 Z401 72) u80 80),(R (R u72 Z401 72) u80 80)⟩,⟨Z1348,(R Z5384 u84 84),Z1348,Z1348⟩,⟨Z2180,Z6866,Z2180,Z2180⟩,⟨(R u127 Z3242 127),(R Z7805 u52 52),(R u127 Z3242 127),(R u127 Z3242 127)⟩⟩,⟨⟨Z565,(R Z4704 u126 126),Z565,Z565⟩,⟨(R u29 Z1470 29),(R Z5524 u103 103),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R (R Z2293 u100 100) u124 124),(R Z7237 u64 64),(R (R Z2293 u100 100) u124 124),(R (R Z2293 u100 100) u124 124)⟩,Z3563⟩,⟨⟨Z907,Z5007,Z907,Z907⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5654,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2494 49),Z7522,(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3874,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z986 u84 84),(R Z5045 u126 126),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1789,(R (R Z5709 u100 100) u103 103),Z1789,Z1789⟩,⟨(R u49 Z2530 49),(R Z7560 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R (R Z269 u8 8) u14 14),(R Z4270 u84 84),(R (R Z269 u8 8) u14 14),(R (R Z269 u8 8) u14 14)⟩,⟨Z1199,(R Z5285 u103 103),Z1199,Z1199⟩,⟨Z2030,Z6768,Z2030,Z2030⟩,⟨(R (R u56 Z2864 56) u64 64),Z7724,(R (R u56 Z2864 56) u64 64),(R (R u56 Z2864 56) u64 64)⟩⟩,⟨⟨(R u78 Z491 78),Z4533,(R u78 Z491 78),(R u78 Z491 78)⟩,⟨Z1393,(R Z5435 u103 103),Z1393,Z1393⟩,⟨Z2220,(R Z6995 u52 52),Z2220,Z2220⟩,Z3339⟩,⟨⟨Z607,(R Z4945 u84 84),Z607,Z607⟩,⟨(R u29 Z1507 29),Z5554,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2331 45),Z7320,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4075,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u29 Z1056 29),(R Z5212 u100 100),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1836,(R Z5736 u126 126),Z1836,Z1836⟩,⟨(R u113 Z2602 113),Z7615,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z300,(R Z4339 u103 103),Z300,Z300⟩,⟨(R u72 Z1241 72),(R (R Z5325 u84 84) u126 126),(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨(R u45 Z2089 45),Z6819,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R (R Z2994 u124 124) u126 126),(R Z7753 u64 64),(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨Z519,(R (R Z4583 u100 100) u126 126),Z519,Z519⟩,⟨Z1416,(R Z5464 u100 100),Z1416,Z1416⟩,⟨Z2242,Z7092,Z2242,Z2242⟩,Z3424⟩,⟨⟨(R u16 Z729 16),Z4967,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u93 Z1581 93),(R Z5598 u100 100),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2395 45),Z7372,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3684⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4190 u84 84),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1119,Z5236,Z1119,Z1119⟩,⟨Z1945,(R (R Z5777 u100 100) u126 126),Z1945,Z1945⟩,⟨(R u113 Z2708 113),Z7662,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z352 u103 103),Z4426,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1327,(R (R Z5365 u84 84) u103 103),Z1327,Z1327⟩,⟨Z2160,(R Z6847 u64 64),Z2160,Z2160⟩,⟨(R u60 Z3068 60),(R Z7782 u52 52),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨Z551,(R (R Z4643 u103 103) u126 126),Z551,Z551⟩,⟨(R u60 Z1432 60),Z5509,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u60 Z2258 60),(R Z7159 u52 52),(R u60 Z2258 60),(R u60 Z2258 60)⟩,Z3505⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4986,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1645,Z5620,Z1645,Z1645⟩,⟨Z2472,Z7503,Z2472,Z2472⟩,Z3733⟩⟩,⟨⟨⟨Z161,Z4220,Z161,Z161⟩,⟨Z1154,Z5259,Z1154,Z1154⟩,⟨Z1969,(R Z5841 u126 126),Z1969,Z1969⟩,⟨(R (R Z2786 u120 120) u126 126),(R Z7691 u52 52),(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩,⟨⟨Z406,Z4486,Z406,Z406⟩,⟨Z1354,(R Z5398 u84 84),Z1354,Z1354⟩,⟨Z2186,(R Z6871 u52 52),Z2186,Z2186⟩,⟨(R u127 (R Z3258 u125 125) 127),(R Z7818 u52 52),(R u127 (R Z3258 u125 125) 127),(R u127 (R Z3258 u125 125) 127)⟩⟩,⟨⟨(R u16 Z571 16),Z4924,(R u16 Z571 16),(R u16 Z571 16)⟩,⟨(R u29 Z1474 29),(R Z5532 u100 100),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2299 45),(R Z7251 u52 52),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3570⟩,⟨⟨(R Z932 u84 84),(R Z5014 u100 100),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1712,(R Z5661 u126 126),Z1712,Z1712⟩,⟨(R u113 Z2508 113),Z7532,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3878,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z992,(R Z5197 u84 84),Z992,Z992⟩,⟨(R (R Z1814 u100 100) u103 103),(R (R Z5715 u100 100) u126 126),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u113 Z2551 113),Z7573,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u72 Z277 72),(R Z4294 u84 84),(R u72 Z277 72),(R u72 Z277 72)⟩,⟨Z1203,Z5292,Z1203,Z1203⟩,⟨Z2035,Z6775,Z2035,Z2035⟩,⟨(R u113 Z2921 113),Z7734,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u78 Z497 78),(R Z4547 u126 126),(R u78 Z497 78),(R u78 Z497 78)⟩,⟨Z1401,(R Z5441 u126 126),Z1401,Z1401⟩,⟨Z2225,Z7017,Z2225,Z2225⟩,Z3372⟩,⟨⟨(R Z614 u80 80),Z4952,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u93 (R u78 Z1529 78) 93),(R Z5561 u103 103),(R u93 (R u78 Z1529 78) 93),(R u93 (R u78 Z1529 78) 93)⟩,⟨(R u45 Z2337 45),Z7346,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3654⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4080,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u93 Z1077 93),Z5216,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u109 Z1905 109),(R (R Z5753 u100 100) u103 103),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2612 113),(R Z7626 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z320,Z4350,Z320,Z320⟩,⟨(R u29 Z1266 29),(R Z5341 u84 84),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u109 Z2121 109),(R Z6828 u64 64),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2999,(R (R Z7758 u52 52) u64 64),Z2999,Z2999⟩⟩,⟨⟨Z534,Z4599,Z534,Z534⟩,⟨(R u60 Z1420 60),(R (R Z5471 u100 100) u126 126),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2246,(R Z7117 u64 64),Z2246,Z2246⟩,Z3464⟩,⟨⟨(R (R Z772 u77 77) u80 80),(R Z4971 u103 103),(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,⟨(R u93 Z1591 93),Z5602,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2412 109),Z7381,(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4198,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1128,Z5240,Z1128,Z1128⟩,⟨Z1949,(R (R Z5794 u103 103) u126 126),Z1949,Z1949⟩,⟨(R u113 Z2726 113),(R Z7672 u64 64),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u72 Z385 72),Z4435,(R u72 Z385 72),(R u72 Z385 72)⟩,⟨Z1332,(R (R Z5371 u84 84) u126 126),Z1332,Z1332⟩,⟨Z2166,Z6854,Z2166,Z2166⟩,⟨(R (R u60 (R Z3077 u52 52) 60) u64 64),(R (R Z7786 u52 52) u64 64),(R (R u60 (R Z3077 u52 52) 60) u64 64),(R (R u60 (R Z3077 u52 52) 60) u64 64)⟩⟩,⟨⟨Z557,Z4656,Z557,Z557⟩,⟨Z1445,(R Z5513 u103 103),Z1445,Z1445⟩,⟨Z2269,(R Z7166 u64 64),Z2269,Z2269⟩,Z3530⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4995,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1655 u80 80),(R Z5627 u103 103),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2482,Z7509,Z2482,Z2482⟩,Z3739⟩⟩,⟨⟨⟨(R u72 Z178 72),Z4228,(R u72 Z178 72),(R u72 Z178 72)⟩,⟨Z1171,Z5263,Z1171,Z1171⟩,⟨Z1974,Z6609,Z1974,Z1974⟩,⟨(R u56 Z2797 56),Z7700,(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨(R u65 Z440 65),Z4496,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1358,(R (R Z5410 u84 84) u126 126),Z1358,Z1358⟩,⟨Z2197,Z6887,Z2197,Z2197⟩,⟨(R u127 (R Z3263 u125 125) 127),(R (R Z7822 u52 52) u64 64),(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩,⟨⟨(R u16 Z578 16),(R Z4929 u103 103),(R u16 Z578 16),(R u16 Z578 16)⟩,⟨(R u93 Z1484 93),Z5536,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2306 45),(R Z7272 u52 52),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3589⟩,⟨⟨Z941,Z5022,Z941,Z941⟩,⟨Z1736,(R (R Z5670 u100 100) u126 126),Z1736,Z1736⟩,⟨(R u113 Z2512 113),Z7536,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3831⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29050 ok29050)
