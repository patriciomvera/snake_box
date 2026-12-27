import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s40413 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 141304358772929) (lf 9076545771971115532324) (lf 57349)) (node (lf 319523) (lf 16912449603) (lf 319523) (lf 319523)) (node (lf 16980091061) (lf 138552156323916) (lf 16980091061) (lf 16980091061)) (node (lf 8523604055) (lf 127557845606488) (lf 8523604055) (lf 8523604055))) (node (node (lf 7305658333200028598407) (lf 3457321) (lf 1098969576328527910) (lf 7305658333200028598407)) (node (lf 90673421184014633310388236) (lf 7526956208386795044880) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 40136939708425) (lf 8855446073854818779212) (lf 40136939708425) (lf 40136939708425)) (node (lf 6912794663) (lf 972852292208689160) (lf 6912794663) (lf 6912794663))) (node (node (lf 1187857) (lf 3408225) (lf 134155988795440) (lf 1187857)) (node (lf 16308936883) (lf 98966247473176) (lf 16308936883) (lf 16308936883)) (node (lf 130856783495310) (lf 1130494775867523092) (lf 130856783495310) (lf 130856783495310)) (node (lf 13503521126143666995246) (lf 1098955282677366796) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 118209782161559) (lf 963849490866135056) (lf 1108015258624950352) (lf 118209782161559)) (node (lf 9076653868811560468630) (lf 1008918473160097820) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8191327264458147414166) (lf 138001057775664) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8523800631) (lf 1044936278552281108) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 1597575) (lf 3260675) (lf 7969822192339821985828) (lf 1597575)) (node (lf 1026919682161262724) (lf 1135001675037114412) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1581121) (lf 8264961094718503436332) (lf 1581121) (lf 1581121)) (node (lf 123709958095064) (lf 1108015258624950299) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 900803497552822404) (lf 3359031) (lf 1071947978161913894) (lf 900803497552822404)) (node (lf 1062952877763625100) (lf 100065222246416) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 128107668906181) (lf 828747552714588168) (lf 128107668906181) (lf 128107668906181)) (node (lf 1080992019110461640) (lf 1044943974328483848) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 3288473609) (lf 3162479) (lf 1062950674377605176) (lf 3288473609)) (node (lf 93091568025198314593337380) (lf 7527082313574408159256) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12396716473473078722576) (lf 127553751924758) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 16040911023) (lf 140753058758668) (lf 16040911023) (lf 16040911023))) (node (node (lf 5972893719) (lf 1080947480969371672) (lf 1153056760375722092) (lf 5972893719)) (node (lf 4362543129) (lf 117659287601196) (lf 4362543129) (lf 4362543129)) (node (lf 14564384969) (lf 17181138992) (lf 14564384969) (lf 14564384969)) (node (lf 7986913369) (lf 9003074038853966594068) (lf 7986913369) (lf 7986913369)))) (node (node (node (lf 9463472261) (lf 3244301) (lf 9076689887159191650340) (lf 9463472261)) (node (lf 3825524773) (lf 1144013272338382900) (lf 3825524773) (lf 3825524773)) (node (lf 1630403) (lf 8265006131814288850990) (lf 1630403) (lf 1630403)) (node (lf 1892547) (lf 1044916486537379848) (lf 1892547) (lf 1892547))) (node (node (lf 42334217805837) (lf 3178821) (lf 101160438923312) (lf 42334217805837)) (node (lf 131403384938639) (lf 7527082309176361648144) (lf 131403384938639) (lf 131403384938639)) (node (lf 51132727140421) (lf 140747891343368) (lf 51132727140421) (lf 51132727140421)) (node (lf 62129722466349) (lf 9076861008551869251592) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 14161191059) (lf 3424633) (lf 8707755023276515573828) (lf 14161191059)) (node (lf 9002857885867424759956) (lf 12885426204) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14832836757) (lf 972867687720615972) (lf 14832836757) (lf 14832836757)) (node (lf 141303419347177) (lf 1153011674090078222) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 119307280507029) (lf 139648916504604) (lf 119307280507029) (lf 119307280507029)) (node (lf 94905178124558540946620442) (lf 105565196386356) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 104576584825608356753915930) (lf 138001863278660) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 14020088513050675347548) (lf 8707610882799672016918) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 1543626759) (lf 3473693) (lf 1108013062688784420) (lf 1543626759)) (node (lf 7181017131) (lf 963880282359513160) (lf 7181017131) (lf 7181017131)) (node (lf 12027736550504451858498) (lf 9371954894725486215220) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 16443580645) (lf 9076536749378697986056) (lf 16443580645) (lf 16443580645))) (node (node (lf 918828891447050372) (lf 3490125) (lf 127556636950576) (lf 918828891447050372)) (node (lf 4362477613) (lf 8265105194513416765456) (lf 4362477613) (lf 4362477613)) (node (lf 130306960629901) (lf 138004279689228) (lf 130306960629901) (lf 130306960629901)) (node (lf 139104396091565) (lf 7305649320498383061004) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 12147957909) (lf 3441023) (lf 8707836089169320017990) (lf 12147957909)) (node (lf 135802102669491) (lf 1080959575597105180) (lf 135802102669491) (lf 135802102669491)) (node (lf 48934106488855) (lf 882796796832153638) (lf 48934106488855) (lf 48934106488855)) (node (lf 8389566579) (lf 1153003977911222292) (lf 8389566579) (lf 8389566579))) (node (node (lf 1269899) (lf 13422362691) (lf 1269899) (lf 1269899)) (node (lf 9224227824150015983770) (lf 109964048269376) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1810525) (lf 1130533262130511942) (lf 1810525) (lf 1810525)) (node (lf 14093884496544365527102) (lf 8707836062781040951318) (lf 14093884496544365527102) (lf 14093884496544365527102))))) (node (node (node (node (lf 155659) (lf 141303419248833) (lf 891802890870849572) (lf 155659)) (node (lf 1400995) (lf 17047249022) (lf 1400995) (lf 1400995)) (node (lf 4362592303) (lf 138552827412566) (lf 4362592303) (lf 4362592303)) (node (lf 1827031) (lf 140754334449752) (lf 1827031) (lf 1827031))) (node (node (lf 4899151881) (lf 3457325) (lf 828753596270444582) (lf 4899151881)) (node (lf 95119232770189) (lf 774698303697944592) (lf 95119232770189) (lf 95119232770189)) (node (lf 48933703852101) (lf 9372026971011221946454) (lf 48933703852101) (lf 48933703852101)) (node (lf 15638257831) (lf 1098953083654111240) (lf 15638257831) (lf 15638257831))) (node (node (lf 1140973577) (lf 3514795) (lf 140753326932016) (lf 1140973577)) (node (lf 8929043885775664726162) (lf 112160387203096) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 44535388905489) (lf 1130511268542185492) (lf 44535388905489) (lf 44535388905489)) (node (lf 132507192090799) (lf 1044936278015410188) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 963853893275631750) (lf 1135014318145765392) (lf 1099005866923688024) (lf 963853893275631750)) (node (lf 31339772813337) (lf 1080981565829988380) (lf 31339772813337) (lf 31339772813337)) (node (lf 9076798001593970114710) (lf 138001997414448) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 140204310421719) (lf 882786896194338836) (lf 140204310421719) (lf 140204310421719)))) (node (node (node (lf 1335443) (lf 3350935) (lf 9002839860469435924516) (lf 1335443)) (node (lf 6912598055) (lf 878301994572759086) (lf 6912598055) (lf 6912598055)) (node (lf 141300197728441) (lf 7896125292435443646508) (lf 141300197728441) (lf 141300197728441)) (node (lf 140752589652184) (lf 1108016360619688046) (lf 140752589652184) (lf 140752589652184))) (node (node (lf 1006739467) (lf 3391803) (lf 8707836071577133973542) (lf 1006739467)) (node (lf 61026184060967) (lf 117657408552976) (lf 61026184060967) (lf 61026184060967)) (node (lf 1044953874296258756) (lf 891797947497889800) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 7449976939) (lf 1062924286098538504) (lf 7449976939) (lf 7449976939))) (node (node (lf 79724190736521) (lf 3309935) (lf 1153040264211398712) (lf 79724190736521)) (node (lf 101716973740197) (lf 8264961083723387158552) (lf 101716973740197) (lf 101716973740197)) (node (lf 1728659) (lf 747687708499165220) (lf 1728659) (lf 1728659)) (node (lf 62129856946257) (lf 6125057700878335901710) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1677893641) (lf 548892) (lf 1677893641) (lf 1677893641)) (node (lf 101717107974297) (lf 139649520484396) (lf 101717107974297) (lf 101717107974297)) (node (lf 119311441666201) (lf 1130512370469748792) (lf 119311441666201) (lf 119311441666201)) (node (lf 206716105818200) (lf 738672805482364950) (lf 206716105818200) (lf 206716105818200)))) (node (node (node (lf 10000375941) (lf 3260687) (lf 1062939679261327396) (lf 10000375941)) (node (lf 3825524745) (lf 963877534855512118) (lf 3825524745) (lf 3825524745)) (node (lf 11953940561512800755778) (lf 8855355985369596788782) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 1925283) (lf 7231799291609604079624) (lf 1925283) (lf 1925283))) (node (node (lf 81000834017453136398098436) (lf 3293509) (lf 1071957873766367280) (lf 81000834017453136398098436)) (node (lf 1071961176664260750) (lf 8855301925681393827856) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 59928551661581) (lf 738675560435449868) (lf 59928551661581) (lf 59928551661581)) (node (lf 110016824881924623630630988) (lf 639588116121894924) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 1220629) (lf 3187075) (lf 1107993268392165444) (lf 1220629)) (node (lf 1499191) (lf 15033171996) (lf 1499191) (lf 1499191)) (node (lf 16443482309) (lf 1130533259848810532) (lf 16443482309) (lf 16443482309)) (node (lf 140753663541484) (lf 78070694674446) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 101715094446217) (lf 11677491246) (lf 101715094446217) (lf 101715094446217)) (node (lf 1548443) (lf 123157382692916) (lf 1548443) (lf 1548443)) (node (lf 2056413) (lf 138004280148036) (lf 2056413) (lf 2056413)) (node (lf 114852565098911132447113276) (lf 1062931982679670806) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 4764917767) (lf 3260709) (lf 1153051257985663012) (lf 4764917767)) (node (lf 11745452171) (lf 1080976071694614604) (lf 11745452171) (lf 11745452171)) (node (lf 12027736550504384708614) (lf 8265105215404137693238) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15906676933) (lf 7231871349203642138632) (lf 15906676933) (lf 15906676933))) (node (node (lf 1215980696489771014) (lf 3342673) (lf 118753162035248) (lf 1215980696489771014)) (node (lf 62125695672337) (lf 774702701744455704) (lf 62125695672337) (lf 62125695672337)) (node (lf 8707854107422429315212) (lf 140747891376140) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 130307497500845) (lf 1153011673955860492) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 47830433718291) (lf 89619861569552) (lf 140753059233862) (lf 47830433718291)) (node (lf 101717107859607) (lf 900819985864507420) (lf 101717107859607) (lf 101717107859607)) (node (lf 103367511432038939215151126) (lf 137999850012710) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7852564533) (lf 738671708118220820) (lf 7852564533) (lf 7852564533))) (node (node (lf 4362313753) (lf 14362632278) (lf 4362313753) (lf 4362313753)) (node (lf 4362575901) (lf 131954281152576) (lf 4362575901) (lf 4362575901)) (node (lf 8389369933) (lf 140754334302278) (lf 8389369933) (lf 8389369933)) (node (lf 141304358887647) (lf 140753058840598) (lf 141304358887647) (lf 141304358887647))))) (node (node (node (node (lf 1106053) (lf 9482770506746634698944) (lf 1062939679261065252) (lf 1106053)) (node (lf 6778363941) (lf 819749701120606252) (lf 6778363941) (lf 6778363941)) (node (lf 8523341871) (lf 139653010145376) (lf 8523341871) (lf 8523341871)) (node (lf 6510338137) (lf 138004683096174) (lf 6510338137) (lf 6510338137))) (node (node (lf 110511187370119) (lf 3457327) (lf 9076626837863919976486) (lf 110511187370119)) (node (lf 130304812884133) (lf 918813493921284112) (lf 130304812884133) (lf 130304812884133)) (node (lf 12101460473106039095364) (lf 698136016694919176) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 16577781959) (lf 7305739390291907379208) (lf 16577781959) (lf 16577781959))) (node (node (lf 5435957263) (lf 3260771) (lf 7305793459875714990136) (lf 5435957263)) (node (lf 29140480991253) (lf 138548666662936) (lf 29140480991253) (lf 29140480991253)) (node (lf 62128917192777) (lf 1062934734143586324) (lf 62128917192777) (lf 62128917192777)) (node (lf 17114734831) (lf 8707745985290935238668) (lf 17114734831) (lf 17114734831))) (node (node (lf 963870385950048390) (lf 13087473688) (lf 1071986469256413292) (lf 963870385950048390)) (node (lf 3825655833) (lf 1135039055815114780) (lf 3825655833) (lf 3825655833)) (node (lf 53332287348761) (lf 15570526256) (lf 53332287348761) (lf 53332287348761)) (node (lf 140204310323383) (lf 1044943975133790228) (lf 140204310323383) (lf 140204310323383)))) (node (node (node (lf 872488965) (lf 3514795) (lf 7969876235535350530084) (lf 872488965)) (node (lf 100617059360903) (lf 1135002774548742190) (lf 100617059360903) (lf 100617059360903)) (node (lf 140750441922748) (lf 8265105209906579554348) (lf 140750441922748) (lf 140750441922748)) (node (lf 106994141370981130044981282) (lf 630578719991365640) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 11476787339) (lf 3350935) (lf 1071984265803972646) (lf 11476787339)) (node (lf 34637770711055) (lf 139647641436176) (lf 34637770711055) (lf 34637770711055)) (node (lf 1044953874296242312) (lf 972862740790706184) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 16040943787) (lf 8707836055084459556872) (lf 16040943787) (lf 16040943787))) (node (node (lf 9731948684) (lf 3441009) (lf 1108013064030961720) (lf 9731948684)) (node (lf 103916265447589) (lf 8855355973274968883224) (lf 103916265447589) (lf 103916265447589)) (node (lf 14564352197) (lf 828752501791981604) (lf 14564352197) (lf 14564352197)) (node (lf 1657386792662171728) (lf 7305649321597894688782) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 48929945329673) (lf 98966985670684) (lf 48929945329673) (lf 48929945329673)) (node (lf 101717040857240) (lf 109962840309806) (lf 101717040857240) (lf 101717040857240)) (node (lf 123709622395033) (lf 138004280049720) (lf 123709622395033) (lf 123709622395033)) (node (lf 206715971371064) (lf 738672807629848598) (lf 206715971371064) (lf 206715971371064)))) (node (node (node (lf 13221666949) (lf 3162391) (lf 140748494864420) (lf 13221666949)) (node (lf 3825606665) (lf 1144021519950659638) (lf 3825606665) (lf 3825606665)) (node (lf 11953940561512599404548) (lf 9371954891426951331886) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1876069) (lf 6789140484234552836104) (lf 1876069) (lf 1876069))) (node (node (lf 95117487743109) (lf 3227975) (lf 891820483057057840) (lf 95117487743109)) (node (lf 35737416622125) (lf 8265042144118633463824) (lf 35737416622125) (lf 35737416622125)) (node (lf 100344827939109294114947084) (lf 137998104920076) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 132507057873069) (lf 7305577262904345001996) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 10182728842672787832836) (lf 3416479) (lf 1099005865581510724) (lf 10182728842672787832836)) (node (lf 65424633258023) (lf 918828887084204060) (lf 65424633258023) (lf 65424633258023)) (node (lf 1098999269854691524) (lf 1130537657895387172) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 16577896691) (lf 8781478919489890746382) (lf 16577896691) (lf 16577896691))) (node (node (lf 828746454143238280) (lf 13087703092) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1564827) (lf 105565330604086) (lf 1564827) (lf 1564827)) (node (lf 2056415) (lf 1107993270875504708) (lf 2056415) (lf 2056415)) (node (lf 9445872513900345131196) (lf 1044936278686498838) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 11208302727) (lf 3211559) (lf 828753594659766310) (lf 11208302727)) (node (lf 26941055131661) (lf 1135039058432458864) (lf 26941055131661) (lf 26941055131661)) (node (lf 127008023060679) (lf 9371954895824997842998) (lf 127008023060679) (lf 127008023060679)) (node (lf 15369543845) (lf 1044926382142177288) (lf 15369543845) (lf 15369543845))) (node (node (lf 96216999387275) (lf 3178841) (lf 17180524592) (lf 96216999387275)) (node (lf 1466419) (lf 900803493189877784) (lf 1466419) (lf 1466419)) (node (lf 16040681615) (lf 828747553117241358) (lf 16040681615) (lf 16040681615)) (node (lf 8855504637150434525356) (lf 1044926382410612748) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 10256632912558071889926) (lf 13087408144) (lf 1108004263508508752) (lf 10256632912558071889926)) (node (lf 135801968418967) (lf 1008911876090232860) (lf 135801968418967) (lf 135801968418967)) (node (lf 122610110881943) (lf 1062940781927301158) (lf 122610110881943) (lf 122610110881943)) (node (lf 16443662517) (lf 1044926382947483668) (lf 16443662517) (lf 16443662517))) (node (node (lf 6510092317) (lf 15033720928) (lf 6510092317) (lf 6510092317)) (node (lf 8389107765) (lf 117661166649416) (lf 8389107765) (lf 8389107765)) (node (lf 15101305037) (lf 129752774836304) (lf 15101305037) (lf 15101305037)) (node (lf 9445881521099733975230) (lf 7231871364596804927524) (lf 9445881521099733975230) (lf 9445881521099733975230))))) (node (node (node (node (lf 1597573) (lf 3187075) (lf 140748494602276) (lf 1597573)) (node (lf 125906229436549) (lf 963864889196724268) (lf 125906229436549) (lf 125906229436549)) (node (lf 12819292335) (lf 7527055302971760164908) (lf 12819292335) (lf 12819292335)) (node (lf 12986944728738600517712) (lf 17181769883) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 110511187435657) (lf 3391797) (lf 1044942876830105638) (lf 110511187435657)) (node (lf 1062952877763674276) (lf 1143993478645252112) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 110514274869385) (lf 1130493675550572552) (lf 110514274869385) (lf 110514274869385)) (node (lf 132506789404873) (lf 1153022668803866632) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 44531361882121) (lf 3195245) (lf 891813886658396216) (lf 44531361882121)) (node (lf 64325255864357) (lf 9297933715856727310360) (lf 64325255864357) (lf 64325255864357)) (node (lf 12396716473473078755400) (lf 738675561106538518) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 140203773485231) (lf 1071933684510752780) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 31337759301653) (lf 819744752580083736) (lf 140753864818804) (lf 31337759301653)) (node (lf 4362543157) (lf 100067101294636) (lf 4362543157) (lf 4362543157)) (node (lf 6510288921) (lf 138004682096688) (lf 6510288921) (lf 6510288921)) (node (lf 1144050111280365750) (lf 8707836061681529323540) (lf 1144050111280365750) (lf 1144050111280365750)))) (node (node (node (lf 1409392645) (lf 3227913) (lf 7969885242734605287460) (lf 1409392645)) (node (lf 1035923583015338118) (lf 963869287243235380) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 581699) (lf 9298239971626505338924) (lf 581699) (lf 581699)) (node (lf 1876163) (lf 666607514862911496) (lf 1876163) (lf 1876163))) (node (node (lf 24740957921293) (lf 3473729) (lf 1153051258119880742) (lf 24740957921293)) (node (lf 91277957943850287122169870) (lf 8264916043329066860560) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 13758980235) (lf 1130533257969762312) (lf 13758980235) (lf 13758980235)) (node (lf 62129722712109) (lf 1099005861554978824) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 1543675923) (lf 3277173) (lf 1153051259327840312) (lf 1543675923)) (node (lf 134702591025301) (lf 11543085084) (lf 134702591025301) (lf 134702591025301)) (node (lf 14161584277) (lf 1130511269615927332) (lf 14161584277) (lf 14161584277)) (node (lf 1657386792527724592) (lf 8707601871202370748430) (lf 1657386792527724592) (lf 1657386792527724592))) (node (node (lf 48932092846089) (lf 131952334995484) (lf 48932092846089) (lf 48932092846089)) (node (lf 499755) (lf 131953073193006) (lf 499755) (lf 499755)) (node (lf 761931) (lf 140749837656120) (lf 761931) (lf 761931)) (node (lf 2089211) (lf 8781388851895389683734) (lf 2089211) (lf 2089211)))) (node (node (node (lf 1006706695) (lf 3424537) (lf 9076770951952484466724) (lf 1006706695)) (node (lf 1333096279248764936) (lf 1080969474624847936) (lf 1333096279248764936) (lf 1333096279248764936)) (node (lf 15369609413) (lf 7527172400960118521908) (lf 15369609413) (lf 15369609413)) (node (lf 7852564549) (lf 7969732104954111623176) (lf 7852564549) (lf 7852564549))) (node (node (lf 774698310208405636) (lf 3457353) (lf 1062957271447273520) (lf 774698310208405636)) (node (lf 3288719377) (lf 8265060158517142978576) (lf 3288719377) (lf 3288719377)) (node (lf 130305886871693) (lf 85221547048972) (lf 130305886871693) (lf 130305886871693)) (node (lf 139104396091621) (lf 7305586270103599759372) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 10268876947) (lf 3539325) (lf 127556637032518) (lf 10268876947)) (node (lf 93696104730989123407855638) (lf 819750793317302300) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1098999269451923604) (lf 91269867372582) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 16577880243) (lf 8781623034677966864398) (lf 16577880243) (lf 16577880243))) (node (node (lf 972878684850667656) (lf 12885450816) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 2056371) (lf 123157516910646) (lf 2056371) (lf 2056371)) (node (lf 1728667) (lf 972886381565771846) (lf 1728667) (lf 1728667)) (node (lf 2089087) (lf 8707754997987748134934) (lf 2089087) (lf 2089087)))) (node (node (node (lf 13355835527) (lf 3326247) (lf 972868784883105830) (lf 13355835527)) (node (lf 59926672416781) (lf 6346364587667236257808) (lf 59926672416781) (lf 59926672416781)) (node (lf 8486466154191170060422) (lf 9371954901322555981888) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7449927751) (lf 828737101985349640) (lf 7449927751) (lf 7449927751))) (node (node (lf 11745239183) (lf 3440987) (lf 1108004263508508720) (lf 11745239183)) (node (lf 7717969971) (lf 1080947480969052184) (lf 7717969971) (lf 7717969971)) (node (lf 130856783528134) (lf 140754333843470) (lf 130856783528134) (lf 130856783528134)) (node (lf 1957999) (lf 891789696731316236) (lf 1957999) (lf 1957999))) (node (node (lf 100615582834835) (lf 810737552788455440) (lf 134155988795472) (lf 100615582834835)) (node (lf 9076653869361651925158) (lf 963880277192015900) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135804116164807) (lf 1130537658029604902) (lf 135804116164807) (lf 135804116164807)) (node (lf 16443547829) (lf 127553281327124) (lf 16443547829) (lf 16443547829))) (node (node (lf 6510092305) (lf 16107462768) (lf 6510092305) (lf 6510092305)) (node (lf 12953559221) (lf 139651399532616) (lf 12953559221) (lf 12953559221)) (node (lf 16980353229) (lf 138005084799056) (lf 16980353229) (lf 16980353229)) (node (lf 141304359002337) (lf 1044926384021225508) (lf 141304359002337) (lf 141304359002337)))))) (node (node (node (node (node (lf 90117) (lf 141304224686305) (lf 1153012775078117412) (lf 90117)) (node (lf 417827) (lf 16913031292) (lf 417827) (lf 417827)) (node (lf 16980091053) (lf 139651667968076) (lf 16980091053) (lf 16980091053)) (node (lf 15101321431) (lf 138004280311896) (lf 15101321431) (lf 15101321431))) (node (node (lf 1122313) (lf 3522857) (lf 1107976775717486630) (lf 1122313)) (node (lf 90673421238059478307651596) (lf 7895891089861657165840) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 48933703852103) (lf 9298167931624653324364) (lf 48933703852103) (lf 48933703852103)) (node (lf 16040927463) (lf 127552476020744) (lf 16040927463) (lf 16040927463))) (node (node (lf 1140973581) (lf 3440993) (lf 135255500439600) (lf 1140973581)) (node (lf 12282388627) (lf 100065759117336) (lf 12282388627) (lf 12282388627)) (node (lf 1071978770662473870) (lf 85222083657748) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 13503584177088541540398) (lf 140746883989516) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 118209782145171) (lf 1080953530431176720) (lf 140753326932048) (lf 118209782145171)) (node (lf 1515577) (lf 1135019264605519900) (lf 1515577) (lf 1515577)) (node (lf 9076798002144061571222) (lf 107762541953072) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 7986798679) (lf 8707691946493453205524) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 1204363) (lf 3293443) (lf 1044936279626022948) (lf 1204363)) (node (lf 8412526040113556504708) (lf 1144008874291871788) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4362543153) (lf 8265006130714777223212) (lf 4362543153) (lf 4362543153)) (node (lf 1153045214564942040) (lf 1108015261108060268) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 900803498022609030) (lf 3408183) (lf 1107976775717748774) (lf 900803498022609030)) (node (lf 1433647) (lf 105562780467216) (lf 1433647) (lf 1433647)) (node (lf 119310502109321) (lf 1130504670667014152) (lf 119310502109321) (lf 119310502109321)) (node (lf 128108541542600) (lf 8707754990291166740488) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 5435957257) (lf 3211631) (lf 1071957873766563896) (lf 5435957257)) (node (lf 93091568025198314593337364) (lf 7896017195049270280216) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 101553901350691461164236816) (lf 138004279771158) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 17114718383) (lf 9076861010750892507148) (lf 17114718383) (lf 17114718383))) (node (node (lf 31337759301641) (lf 1134996726496591896) (lf 31337759301641) (lf 31337759301641)) (node (lf 532537) (lf 123156845821996) (lf 532537) (lf 532537)) (node (lf 14564384921) (lf 17181925424) (lf 14564384921) (lf 14564384921)) (node (lf 7986913337) (lf 9076861015148939018260) (lf 7986913337) (lf 7986913337)))) (node (node (node (lf 10000343173) (lf 3162383) (lf 1153030367264423972) (lf 10000343173)) (node (lf 2617548809) (lf 864791194952532022) (lf 2617548809) (lf 2617548809)) (node (lf 1663171) (lf 7527172397661583638574) (lf 1663171) (lf 1663171)) (node (lf 1892515) (lf 8707529810309797806088) (lf 1892515) (lf 1892515))) (node (node (lf 80999653353768227677749252) (lf 3195205) (lf 972878680487821360) (lf 80999653353768227677749252)) (node (lf 855780147877691534) (lf 9297969740255699828752) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 59928820162629) (lf 140754333794312) (lf 59928820162629) (lf 59928820162629)) (node (lf 68726792429613) (lf 1153051256106614792) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 12013723795) (lf 3449251) (lf 9076689904751377694788) (lf 12013723795)) (node (lf 9002839869819446395028) (lf 13422362652) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16443449541) (lf 127554355945508) (lf 16443449541) (lf 16443449541)) (node (lf 1153054011731837160) (lf 7969741115451901263886) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 101715094462601) (lf 11544059948) (lf 101715094462601) (lf 101715094462601)) (node (lf 1564861) (lf 109963242962996) (lf 1564861) (lf 1564861)) (node (lf 1827037) (lf 972885282054144068) (lf 1827037) (lf 1827037)) (node (lf 14020088513050675347516) (lf 882787994900496406) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 2617368583) (lf 3490077) (lf 140753058955300) (lf 2617368583)) (node (lf 11745468587) (lf 1008916280780783688) (lf 11745468587) (lf 11745468587)) (node (lf 12027664485213765386246) (lf 8265006136212335362102) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 15638241477) (lf 1153011673687425032) (lf 15638241477) (lf 15638241477))) (node (node (lf 918828891648401540) (lf 3178833) (lf 1062958370958917680) (lf 918828891648401540)) (node (lf 3288702993) (lf 8855401004873196158992) (lf 3288702993) (lf 3288702993)) (node (lf 1062970472097464516) (lf 1062934733606715404) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 132507057627309) (lf 738667310071709708) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 12147925125) (lf 3473791) (lf 1062977068696698950) (lf 12147925125)) (node (lf 105015777091751) (lf 1135002771930857500) (lf 105015777091751) (lf 105015777091751)) (node (lf 65426915254295) (lf 1130511269750145062) (lf 65426915254295) (lf 65426915254295)) (node (lf 7852679221) (lf 738671705970737172) (lf 7852679221) (lf 7852679221))) (node (node (lf 1946329101) (lf 13423370312) (lf 1946329101) (lf 1946329101)) (node (lf 1548349) (lf 112163071557696) (lf 1548349) (lf 1548349)) (node (lf 6510321741) (lf 1130534361642156102) (lf 6510321741) (lf 6510321741)) (node (lf 141304358953199) (lf 9076770944255903072278) (lf 141304358953199) (lf 141304358953199))))) (node (node (node (node (lf 286731) (lf 1157564759124345056) (lf 90165322580004) (lf 286731)) (node (lf 1466531) (lf 783720904101576748) (lf 1466531) (lf 1466531)) (node (lf 8523358271) (lf 139652339056726) (lf 8523358271) (lf 8523358271)) (node (lf 17114587351) (lf 129757942603884) (lf 17114587351) (lf 17114587351))) (node (node (lf 79791760533807327459983364) (lf 3506477) (lf 1044936279760240678) (lf 79791760533807327459983364)) (node (lf 130303739125925) (lf 783705503086903312) (lf 130303739125925) (lf 130303739125925)) (node (lf 44535120437257) (lf 9298240000213807661152) (lf 44535120437257) (lf 44535120437257)) (node (lf 16577847527) (lf 1107960283043069960) (lf 16577847527) (lf 16577847527))) (node (node (lf 26939175854089) (lf 3539297) (lf 1108016358136594480) (lf 26939175854089)) (node (lf 1482805) (lf 117657945423896) (lf 1482805) (lf 1482805)) (node (lf 62128917192781) (lf 85222083919892) (lf 62128917192781) (lf 62128917192781)) (node (lf 140203907735783) (lf 8707691942095406694412) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 963870386017198226) (lf 89620398440472) (lf 1108013066178445400) (lf 963870386017198226)) (node (lf 3825655861) (lf 1080987063388209180) (lf 3825655861) (lf 3825655861)) (node (lf 1777753) (lf 10402529328) (lf 1777753) (lf 1777753)) (node (lf 140204310421687) (lf 1044942875622146068) (lf 140204310421687) (lf 140204310421687)))) (node (node (node (lf 1597587) (lf 3416479) (lf 9076626836764408348708) (lf 1597587)) (node (lf 3691307015) (lf 864786796906020910) (lf 3691307015) (lf 3691307015)) (node (lf 106115624304824) (lf 8265060173910305767468) (lf 106115624304824) (lf 106115624304824)) (node (lf 843877) (lf 140753998405750) (lf 843877) (lf 843877))) (node (node (lf 9597722763) (lf 3440955) (lf 8781623047872106397734) (lf 9597722763)) (node (lf 61026184060943) (lf 123154966773776) (lf 61026184060943) (lf 61026184060943)) (node (lf 972888033719779464) (lf 1130512367248523272) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 16040960235) (lf 1071931485487497224) (lf 16040960235) (lf 16040960235))) (node (node (lf 79724123619464) (lf 3342703) (lf 1062977067757174840) (lf 79724123619464)) (node (lf 101716973740181) (lf 7896071238244798824472) (lf 101716973740181) (lf 101716973740181)) (node (lf 16309215443) (lf 1130494776941264932) (lf 16309215443) (lf 16309215443)) (node (lf 62129856946225) (lf 738668407435853838) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 3825410069) (lf 1597468) (lf 3825410069) (lf 3825410069)) (node (lf 106115288719513) (lf 98967723868206) (lf 106115288719513) (lf 106115288719513)) (node (lf 15101272265) (lf 101165472284728) (lf 15101272265) (lf 15101272265)) (node (lf 206716105818168) (lf 6789140491931134230550) (lf 206716105818168) (lf 206716105818168)))) (node (node (node (lf 11074117765) (lf 3326223) (lf 1071946878650286116) (lf 11074117765)) (node (lf 3825606693) (lf 1008906378532012067) (lf 3825606693) (lf 3825606693)) (node (lf 11953832472922519257092) (lf 8265105211006091182126) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1990851) (lf 8707538817509052563464) (lf 1990851) (lf 1990851))) (node (node (lf 95117487743115) (lf 3342661) (lf 1098979471933243440) (lf 95117487743115)) (node (lf 1071961176664227982) (lf 9298023783451228373008) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 100344827939109294114947140) (lf 747682759690207244) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 110016382146554406048989228) (lf 639588118269378572) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 29139004465171) (lf 3219847) (lf 1044953873959813188) (lf 29139004465171)) (node (lf 31339772796951) (lf 16107044892) (lf 31339772796951) (lf 31339772796951)) (node (lf 14832672917) (lf 1071946881670430756) (lf 14832672917) (lf 14832672917)) (node (lf 140753663541480) (lf 972855590743572494) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 119307280490633) (lf 13087653934) (lf 119307280490633) (lf 119307280490633)) (node (lf 2056381) (lf 131953475846196) (lf 2056381) (lf 2056381)) (node (lf 1810587) (lf 1062957274601717828) (lf 1810587) (lf 1810587)) (node (lf 141304224719085) (lf 140747555078166) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 4765048839) (lf 3309861) (lf 9076897052742051069988) (lf 4765048839)) (node (lf 15772016811) (lf 1080976073842098252) (lf 15772016811) (lf 15772016811)) (node (lf 14430052551) (lf 8855401025763917086774) (lf 14430052551) (lf 14430052551)) (node (lf 15906676901) (lf 7305658325498614562824) (lf 15906676901) (lf 15906676901))) (node (node (lf 9961448974183116652550) (lf 3359063) (lf 15569911856) (lf 9961448974183116652550)) (node (lf 7583834161) (lf 783709901133414424) (lf 7583834161) (lf 7583834161)) (node (lf 1062970472097415308) (lf 738675560569667598) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 139104127393965) (lf 747674507178983436) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 30238247673863) (lf 9663963152) (lf 9076861042636729712710) (lf 30238247673863)) (node (lf 135802102669479) (lf 918834384642424860) (lf 135802102669479) (lf 135802102669479)) (node (lf 119311441748167) (lf 1130522264866586662) (lf 119311441748167) (lf 119311441748167)) (node (lf 13724936101522781798452) (lf 1044925283435839508) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 6509797401) (lf 14362001475) (lf 6509797401) (lf 6509797401)) (node (lf 8389140541) (lf 138551351017536) (lf 8389140541) (lf 8389140541)) (node (lf 6241755165) (lf 138003205521488) (lf 6241755165) (lf 6241755165)) (node (lf 141304358887615) (lf 9076861016248450646038) (lf 141304358887615) (lf 141304358887615))))) (node (node (node (node (lf 1138821) (lf 1157564758318907584) (lf 1071946878650023972) (lf 1138821)) (node (lf 88255274414894044026257412) (lf 864785697394393132) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12953575607) (lf 138554572243056) (lf 12953575607) (lf 12953575607)) (node (lf 6510338129) (lf 138005085749364) (lf 6510338129) (lf 6510338129))) (node (node (lf 84122371432581) (lf 3309873) (lf 1153022670817132582) (lf 84122371432581)) (node (lf 130303739076749) (lf 1008885487810871312) (lf 130303739076749) (lf 130303739076749)) (node (lf 12101460473106039095304) (lf 698139315229851656) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 16577781927) (lf 828737103596027912) (lf 16577781927) (lf 16577781927))) (node (node (lf 44533509398543) (lf 3309923) (lf 882806687403638840) (lf 44533509398543)) (node (lf 64324987412517) (lf 139648178307096) (lf 64324987412517) (lf 64324987412517)) (node (lf 53331750363153) (lf 1071941933398343700) (lf 53331750363153) (lf 53331750363153)) (node (lf 140203907735727) (lf 8707754992490189996044) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1253401) (lf 774708756306296856) (lf 1108015266275442796) (lf 1253401)) (node (lf 466999) (lf 1144046255204073500) (lf 466999) (lf 466999)) (node (lf 5973401673) (lf 16846225456) (lf 5973401673) (lf 5973401673)) (node (lf 140204310192311) (lf 8707754996888236507156) (lf 140204310192311) (lf 140204310192311)))) (node (node (node (lf 1409359877) (lf 3547567) (lf 1044942876695887908) (lf 1409359877)) (node (lf 127005875364007) (lf 819754099167117364) (lf 127005875364007) (lf 127005875364007)) (node (lf 140750441922744) (lf 8855446056262632734764) (lf 140750441922744) (lf 140750441922744)) (node (lf 1892581) (lf 8707493781512778776584) (lf 1892581) (lf 1892581))) (node (node (lf 7453250302387237781643) (lf 3375425) (lf 1108013062823002150) (lf 7453250302387237781643)) (node (lf 61026049777679) (lf 7379472327789397770256) (lf 61026049777679) (lf 61026049777679)) (node (lf 5167996939) (lf 127553751810056) (lf 5167996939) (lf 5167996939)) (node (lf 9224444023324234301610) (lf 8781623031379431981064) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 9731948680) (lf 3457393) (lf 140753059119160) (lf 9731948680)) (node (lf 103916265447573) (lf 9298077831044803428376) (lf 103916265447573) (lf 103916265447573)) (node (lf 16443449555) (lf 828752499644497956) (lf 16443449555) (lf 16443449555)) (node (lf 1657386792662171696) (lf 738668409583337486) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 3825410057) (lf 105564055535644) (lf 3825410057) (lf 3825410057)) (node (lf 105565532897432) (lf 112161863598126) (lf 105565532897432) (lf 105565532897432)) (node (lf 1008925627905540248) (lf 1062950677531951160) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 1024123) (lf 7969732112650693017622) (lf 1024123) (lf 1024123)))) (node (node (node (lf 13221798021) (lf 3211543) (lf 1044953871812329508) (lf 13221798021)) (node (lf 1333096279248781348) (lf 918839888039215168) (lf 1333096279248781348) (lf 1333096279248781348)) (node (lf 13758963909) (lf 7527091336166825705524) (lf 13758963909) (lf 13758963909)) (node (lf 7852630117) (lf 7231862342004387381256) (lf 7852630117) (lf 7852630117))) (node (node (lf 112709673787525) (lf 3260743) (lf 107757508788272) (lf 112709673787525)) (node (lf 26941189365777) (lf 8855337954478412857360) (lf 26941189365777) (lf 26941189365777)) (node (lf 100344827939109294114897932) (lf 828747552983023628) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 139104127639757) (lf 666609716033650700) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 10182836929063844724740) (lf 3441021) (lf 1108013064836268100) (lf 10182836929063844724740)) (node (lf 65424633159703) (lf 963864884028997660) (lf 65424633159703) (lf 65424633159703)) (node (lf 990910679371776148) (lf 1130538757407031332) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 16443662547) (lf 9002839848374808018958) (lf 16443662547) (lf 16443662547))) (node (node (lf 972861642219094152) (lf 12215148598) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 2056383) (lf 109963377180726) (lf 2056383) (lf 2056383)) (node (lf 1826971) (lf 140750642962500) (lf 1826971) (lf 1826971)) (node (lf 9445872513900345000124) (lf 1044942875756363798) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 13355786375) (lf 3227943) (lf 882796790993518630) (lf 13355786375)) (node (lf 26941055082509) (lf 1144052854756982908) (lf 26941055082509) (lf 26941055082509)) (node (lf 118210990497927) (lf 9372026953419035902006) (lf 118210990497927) (lf 118210990497927)) (node (lf 9003074085041038983332) (lf 8707610875103090622472) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 9731956875) (lf 3277145) (lf 127557845057584) (lf 9731956875)) (node (lf 3691421747) (lf 918817891967795224) (lf 3691421747) (lf 3691421747)) (node (lf 14966907023) (lf 127553751859214) (lf 14966907023) (lf 14966907023)) (node (lf 9298240007368015970476) (lf 9076545758776975998988) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 10256777027746147745798) (lf 774708755769425936) (lf 140751984590928) (lf 10256777027746147745798)) (node (lf 135802505322663) (lf 1135012667535654940) (lf 135802505322663) (lf 135802505322663)) (node (lf 135804250415303) (lf 1130533259983028262) (lf 135804250415303) (lf 135804250415303)) (node (lf 16980549861) (lf 8707610881700160389140) (lf 16980549861) (lf 16980549861))) (node (node (lf 4362280977) (lf 15033172035) (lf 4362280977) (lf 4362280977)) (node (lf 4094009373) (lf 123158724870216) (lf 4094009373) (lf 4094009373)) (node (lf 16980386013) (lf 138004547862608) (lf 16980386013) (lf 16980386013)) (node (lf 9445881521099197104318) (lf 7305658340891777351716) (lf 9445881521099197104318) (lf 9445881521099197104318))))) (node (node (node (node (lf 1138823) (lf 3195139) (lf 7231952429390097743908) (lf 1138823)) (node (lf 810742502000967812) (lf 1008900885470511148) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 17114325175) (lf 8264925065921484406828) (lf 17114325175) (lf 17114325175)) (node (lf 141302345490649) (lf 17181925608) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 684626317392527492) (lf 3424565) (lf 891803991053746214) (lf 684626317392527492)) (node (lf 1062944631225090188) (lf 94567664025616) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 128107668906183) (lf 747682759421771784) (lf 128107668906183) (lf 128107668906183)) (node (lf 132506789388489) (lf 1044942874816839688) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 3288473613) (lf 3244397) (lf 1044943977549709368) (lf 3288473613)) (node (lf 64325255864341) (lf 7895990173451506008088) (lf 64325255864341) (lf 64325255864341)) (node (lf 12396644407632368042000) (lf 1130493676490096662) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 16040943791) (lf 140746884251660) (lf 16040943791) (lf 16040943791))) (node (node (lf 48929945346069) (lf 864780748853870616) (lf 140753999036534) (lf 48929945346069)) (node (lf 3825639449) (lf 105564659515436) (lf 3825639449) (lf 3825639449)) (node (lf 5973286937) (lf 134150821412912) (lf 5973286937) (lf 5973286937)) (node (lf 1144050111280234678) (lf 1062977065341255700) (lf 1144050111280234678) (lf 1144050111280234678)))) (node (node (node (lf 4630618117) (lf 3326217) (lf 1044943976207532068) (lf 4630618117)) (node (lf 1035927981061849222) (lf 1008905283517022260) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 614467) (lf 8264952088618760306734) (lf 614467) (lf 614467)) (node (lf 1876131) (lf 7231790284410349322248) (lf 1876131) (lf 1876131))) (node (node (lf 42333143965709) (lf 3506497) (lf 1153052357631524902) (lf 42333143965709)) (node (lf 96218744414351) (lf 8855211853688846254096) (lf 96218744414351) (lf 96218744414351)) (node (lf 1925323) (lf 1071941932593037320) (lf 1925323) (lf 1925323)) (node (lf 68726792478765) (lf 1108013060809736200) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 3422740499) (lf 3252619) (lf 1153052358839484472) (lf 3422740499)) (node (lf 134702322458773) (lf 11677319196) (lf 134702322458773) (lf 134702322458773)) (node (lf 16443400341) (lf 891802896575283236) (lf 16443400341) (lf 16443400341)) (node (lf 132507192107241) (lf 8781388847497343172622) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 84628054252196339615170568) (lf 131948912074780) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 516147) (lf 138550143057966) (lf 516147) (lf 516147)) (node (lf 778315) (lf 140754334187576) (lf 778315) (lf 778315)) (node (lf 2056435) (lf 9002749780780306956310) (lf 2056435) (lf 2056435)))) (node (node (node (lf 1543577607) (lf 3375389) (lf 1062977066414997540) (lf 1543577607)) (node (lf 1400875) (lf 1135012670153392192) (lf 1400875) (lf 1400875)) (node (lf 13758931077) (lf 8265060178308352278580) (lf 13758931077) (lf 13758931077)) (node (lf 7852564517) (lf 1044925282630533128) (lf 7852564517) (lf 7852564517))) (node (node (lf 918813498284261508) (lf 3539273) (lf 140750642249776) (lf 918813498284261508)) (node (lf 7583703087) (lf 8855355968876922372112) (lf 7583703087) (lf 7583703087)) (node (lf 130306960629957) (lf 137998105182220) (lf 130306960629957) (lf 130306960629957)) (node (lf 132507057823949) (lf 675616915288408076) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 12147925139) (lf 3359103) (lf 1062958370958999622) (lf 12147925139)) (node (lf 93696104703966975552176150) (lf 900815587817930780) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1098999269854576788) (lf 137999849750566) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 16309182643) (lf 9076861011850404134926) (lf 16309182643) (lf 16309182643))) (node (node (lf 972878684850651272) (lf 13087801408) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1400987) (lf 131953610063926) (lf 1400987) (lf 1400987)) (node (lf 2056395) (lf 1130522267014070342) (lf 2056395) (lf 2056395)) (node (lf 14093884496544902529118) (lf 127553415806998) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 11208417415) (lf 3375401) (lf 127554489286694) (lf 11208417415)) (node (lf 59926403915789) (lf 6420151563962208682000) (lf 59926403915789) (lf 59926403915789)) (node (lf 1646665) (lf 8855355999663247949896) (lf 1646665) (lf 1646665)) (node (lf 7449927719) (lf 882780298319101960) (lf 7449927719) (lf 7449927719))) (node (node (lf 11745222795) (lf 3490139) (lf 140751984590896) (lf 11745222795)) (node (lf 92487031301390908245950482) (lf 1134990677302804504) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 122059348295822) (lf 698140415546802196) (lf 122059348295822) (lf 122059348295822)) (node (lf 69826572574767) (lf 76971183046668) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 118207768879251) (lf 864780748316999696) (lf 135255500439632) (lf 118207768879251)) (node (lf 9076653869361651925142) (lf 1135017065582231580) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 135804653068487) (lf 1130538757541249062) (lf 135804653068487) (lf 135804653068487)) (node (lf 1135041812513980596) (lf 1062930883168043028) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1297089471120080912) (lf 16107044931) (lf 1297089471120080912) (lf 1297089471120080912)) (node (lf 12953559213) (lf 117661435084876) (lf 12953559213) (lf 12953559213)) (node (lf 1826911) (lf 138005219033168) (lf 1826911) (lf 1826911)) (node (lf 141304359002305) (lf 8707610890496253411364) (lf 141304359002305) (lf 141304359002305)))))) (node (node (node (node (node (lf 155653) (lf 141304224686273) (lf 828752495148138532) (lf 155653)) (node (lf 1351843) (lf 17046986878) (lf 1351843) (lf 1351843)) (node (lf 1564735) (lf 123159664394326) (lf 1564735) (lf 1564735)) (node (lf 1843423) (lf 1130533263338471512) (lf 1843423) (lf 1843423))) (node (node (lf 40133852274697) (lf 3375405) (lf 140748628820006) (lf 40133852274697)) (node (lf 90673421238057828838834188) (lf 8855121781696298680336) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 44535120453641) (lf 9371954907919625748556) (lf 44535120453641) (lf 44535120453641)) (node (lf 16577798375) (lf 1062924286098276360) (lf 16577798375) (lf 16577798375))) (node (node (lf 26939175854093) (lf 3473761) (lf 17181769776) (lf 26939175854093)) (node (lf 16308953267) (lf 105563317338136) (lf 16308953267) (lf 16308953267)) (node (lf 53331750395977) (lf 137998641790996) (lf 53331750395977) (lf 53331750395977)) (node (lf 140203907735787) (lf 7231952416195958210572) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 118209782145159) (lf 1080971122617221136) (lf 140753863868496) (lf 118209782145159)) (node (lf 35737953558581) (lf 1144026463994478620) (lf 35737953558581) (lf 35737953558581)) (node (lf 9076770979996205891734) (lf 138001863180336) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 7986667575) (lf 9002839851673342902292) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 1335435) (lf 3318163) (lf 8707691955289546227748) (lf 1335435)) (node (lf 1368103) (lf 810743601377476654) (lf 1368103) (lf 1368103)) (node (lf 11806208975238779568176) (lf 7527172396562072010796) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 140752589668572) (lf 1108015258960576620) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 900803498022609028) (lf 3424567) (lf 140748629082150) (lf 900803498022609028)) (node (lf 26941189349415) (lf 109960827043856) (lf 26941189349415) (lf 26941189349415)) (node (lf 128106595131529) (lf 882790748243132424) (lf 128106595131529) (lf 128106595131529)) (node (lf 131957033582792) (lf 9076689871766028861448) (lf 131957033582792) (lf 131957033582792))) (node (node (lf 44533509398537) (lf 3244399) (lf 140749837041720) (lf 44533509398537)) (node (lf 93091568007182266614972436) (lf 8264952076524132401176) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 1761491) (lf 1107970730551590934) (lf 1761491) (lf 1761491)) (node (lf 9372026984762366017710) (lf 6051198666989325418510) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 48929945346057) (lf 1144003925751349272) (lf 48929945346057) (lf 48929945346057)) (node (lf 466969) (lf 131952938975276) (lf 466969) (lf 466969)) (node (lf 123709622509769) (lf 882806692436803640) (lf 123709622509769) (lf 123709622509769)) (node (lf 7986683961) (lf 1153055654958497812) (lf 7986683961) (lf 7986683961)))) (node (node (node (lf 11074084997) (lf 3211535) (lf 972867685371740196) (lf 11074084997)) (node (lf 3825606695) (lf 900819991971561526) (lf 3825606695) (lf 3825606695)) (node (lf 1728707) (lf 8265042160611307880494) (lf 1728707) (lf 1728707)) (node (lf 1990891) (lf 9076464691784659927048) (lf 1990891) (lf 1990891))) (node (node (lf 81000833945388945089052676) (lf 3227973) (lf 127555697311792) (lf 81000833945388945089052676)) (node (lf 1071961176664260774) (lf 7527136352371890192400) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 44535388872717) (lf 698136016963354636) (lf 44535388872717) (lf 44535388872717)) (node (lf 59930162339885) (lf 1153056753664835592) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 14161207443) (lf 3506553) (lf 127556502814788) (lf 14161207443)) (node (lf 9002857884217955877012) (lf 13690830876) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14564237461) (lf 138004279885860) (lf 14564237461) (lf 14564237461)) (node (lf 1153054011731837160) (lf 1153012773601722382) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 119307280507017) (lf 13087637548) (lf 119307280507017) (lf 119307280507017)) (node (lf 1548467) (lf 112162266251316) (lf 1548467) (lf 1548467)) (node (lf 1810643) (lf 1130522266879852612) (lf 1810643) (lf 1810643)) (node (lf 14020088513050675216444) (lf 972859988790083606) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 4764852231) (lf 3522845) (lf 9003074047650059616292) (lf 4764852231)) (node (lf 11611234443) (lf 1080973874818842696) (lf 11611234443) (lf 11611234443)) (node (lf 12027736542807803314182) (lf 8265042165009354391606) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 15638241445) (lf 747672308155727880) (lf 15638241445) (lf 15638241445))) (node (node (lf 1171471) (lf 3211601) (lf 1107994367903711280) (lf 1171471)) (node (lf 7583703085) (lf 9298239956233342550032) (lf 7583703085) (lf 7583703085)) (node (lf 990904631520952460) (lf 1071941932861472780) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 139104127590605) (lf 1044925282898968588) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 810731505810817156) (lf 3506559) (lf 1099005865715728454) (lf 810731505810817156)) (node (lf 105015777091735) (lf 1144013269854748700) (lf 105015777091735) (lf 105015777091735)) (node (lf 65426780905495) (lf 1130512369261789222) (lf 65426780905495) (lf 65426780905495)) (node (lf 8389566565) (lf 7231862348601457147924) (lf 8389566565) (lf 8389566565))) (node (node (lf 85837127663780156267462668) (lf 13690830915) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 4362575925) (lf 117660629778496) (lf 4362575925) (lf 4362575925)) (node (lf 8389402717) (lf 1130537660177088582) (lf 8389402717) (lf 8389402717)) (node (lf 141304358953183) (lf 1062977065475473430) (lf 141304358953183) (lf 141304358953183))))) (node (node (node (node (lf 286739) (lf 1157564759124345024) (lf 972867685371478052) (lf 286739)) (node (lf 1351717) (lf 878297596391964716) (lf 1351717) (lf 1351717)) (node (lf 4228309039) (lf 131956428636256) (lf 4228309039) (lf 4228309039)) (node (lf 2089183) (lf 138004548878444) (lf 2089183) (lf 2089183))) (node (node (lf 84122371432583) (lf 3359023) (lf 8707691956389057855526) (lf 84122371432583)) (node (lf 130303739125901) (lf 819734300642738192) (lf 130303739125901) (lf 130303739125901)) (node (lf 48933166948361) (lf 9372081019704308629600) (lf 48933166948361) (lf 48933166948361)) (node (lf 16040911047) (lf 140746615554056) (lf 16040911047) (lf 16040911047))) (node (node (lf 44531361898505) (lf 3162467) (lf 140753461166128) (lf 44531361898505)) (node (lf 31339638579237) (lf 123155503644696) (lf 31339638579237) (lf 31339638579237)) (node (lf 53331750395921) (lf 127553751908372) (lf 53331750395921) (lf 53331750395921)) (node (lf 16175194343) (lf 8781478918390379118604) (lf 16175194343) (lf 16175194343))) (node (node (lf 7896026202252887867526) (lf 10939990040) (lf 9076861052532334362712) (lf 7896026202252887867526)) (node (lf 4362543159) (lf 1135030259721961500) (lf 4362543159) (lf 4362543159)) (node (lf 53332287348809) (lf 16844980272) (lf 53332287348809) (lf 53332287348809)) (node (lf 135805995245751) (lf 8707745989688981749780) (lf 135805995245751) (lf 135805995245751)))) (node (node (node (lf 7158066364012550996100) (lf 3449251) (lf 7305793448880598712356) (lf 7158066364012550996100)) (node (lf 6912663591) (lf 1008901984982138926) (lf 6912663591) (lf 6912663591)) (node (lf 1153027620231151800) (lf 8855355984270085161004) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 876647) (lf 140754334695542) (lf 876647) (lf 876647))) (node (node (lf 11476770955) (lf 3473723) (lf 1153040263003439142) (lf 11476770955)) (node (lf 25841409253391) (lf 131951059927056) (lf 25841409253391) (lf 25841409253391)) (node (lf 1044945627757707400) (lf 85221278613512) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 15906726091) (lf 1107960283043332104) (lf 15906726091) (lf 15906726091))) (node (node (lf 79724123619464) (lf 3375473) (lf 1071984267011932216) (lf 79724123619464)) (node (lf 134702591025331) (lf 8265006119719660945432) (lf 134702591025331) (lf 134702591025331)) (node (lf 14430134419) (lf 90170355744804) (lf 14430134419) (lf 14430134419)) (node (lf 62129856716849) (lf 6789140487533087719438) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 5972893717) (lf 94568939094044) (lf 5972893717) (lf 5972893717)) (node (lf 106115288703129) (lf 100067235512366) (lf 106115288703129) (lf 106115288703129)) (node (lf 15101272217) (lf 138001057972280) (lf 15101272217) (lf 15101272217)) (node (lf 1693418338862694456) (lf 7231862349700968775702) (lf 1693418338862694456) (lf 1693418338862694456)))) (node (node (node (lf 13221601413) (lf 3195157) (lf 1098968476817162276) (lf 13221601413)) (node (lf 3288637449) (lf 1008906383028650038) (lf 3288637449) (lf 3288637449)) (node (lf 97926681079912863791333380) (lf 8855446057362144362542) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990819) (lf 1153003977105915912) (lf 1990819) (lf 1990819))) (node (node (lf 112709673787531) (lf 3162439) (lf 1107986671322202160) (lf 112709673787531)) (node (lf 8781505959233624260750) (lf 9371810759746200797200) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 100344237589254090412032012) (lf 1130494775330652172) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 139104396091627) (lf 6051198665889813790732) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 29139004497941) (lf 3375485) (lf 8707836088069808390212) (lf 29139004497941)) (node (lf 31339772698647) (lf 16912449564) (lf 31339772698647) (lf 31339772698647)) (node (lf 16443482261) (lf 1130534359360454692) (lf 16443482261) (lf 16443482261)) (node (lf 140753663525096) (lf 140747018207246) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 119309428007061) (lf 12080930868) (lf 119309428007061) (lf 119309428007061)) (node (lf 1564851) (lf 138550545711156) (lf 1564851) (lf 1564851)) (node (lf 1827027) (lf 1130533261996294212) (lf 1827027) (lf 1827027)) (node (lf 141304224653533) (lf 7231952421693516349462) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 9597689991) (lf 3326245) (lf 1153055656032239652) (lf 9597689991)) (node (lf 8633859947400709554314) (lf 1144031966183538774) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 15503794375) (lf 8855446061760190873654) (lf 15503794375) (lf 15503794375)) (node (lf 16443547845) (lf 747672310303211528) (lf 16443547845) (lf 16443547845))) (node (node (lf 1215997189231337482) (lf 3424599) (lf 129749620490288) (lf 1215997189231337482)) (node (lf 7583703057) (lf 810731499300290584) (lf 7583703057) (lf 7583703057)) (node (lf 16040681671) (lf 1130493675953225742) (lf 16040681671) (lf 16040681671)) (node (lf 9298240007368016167116) (lf 747674509326467084) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 47832447000599) (lf 10939924496) (lf 127557845057616) (lf 47832447000599)) (node (lf 135802102669463) (lf 1008906378532012060) (lf 135802102669463) (lf 135802102669463)) (node (lf 119311441748119) (lf 127554490163238) (lf 119311441748119) (lf 119311441748119)) (node (lf 16980549875) (lf 8707601874500905631764) (lf 16980549875) (lf 16980549875))) (node (node (lf 4362313745) (lf 14362894422) (lf 4362313745) (lf 4362313745)) (node (lf 4094074925) (lf 139650862661696) (lf 4094074925) (lf 4094074925)) (node (lf 8389369885) (lf 15570526288) (lf 8389369885) (lf 8389369885)) (node (lf 9445881521099734106334) (lf 747687701318516772) (lf 9445881521099734106334) (lf 9445881521099734106334))))) (node (node (node (node (lf 1204357) (lf 1157563658807279808) (lf 1098968476816900132) (lf 1204357)) (node (lf 99517413499013) (lf 918828892922937388) (lf 99517413499013) (lf 99517413499013)) (node (lf 12953575599) (lf 139654083887216) (lf 12953575599) (lf 12953575599)) (node (lf 6510321745) (lf 135255500742774) (lf 6510321745) (lf 6510321745))) (node (node (lf 110510650499205) (lf 3277107) (lf 7305793449980110340134) (lf 110510650499205)) (node (lf 130304812884109) (lf 1080943082922541072) (lf 130304812884109) (lf 130304812884109)) (node (lf 119310502125765) (lf 698140414741495816) (lf 119310502125765) (lf 119310502125765)) (node (lf 15503777959) (lf 1044936277746974728) (lf 15503777959) (lf 15503777959))) (node (node (lf 1140957193) (lf 3342691) (lf 1044942878038065208) (lf 1140957193)) (node (lf 64324987412501) (lf 7527046284777389129752) (lf 64324987412501) (lf 64324987412501)) (node (lf 62127843385361) (lf 1098963531162615828) (lf 62127843385361) (lf 62127843385361)) (node (lf 16175194287) (lf 127552744718348) (lf 16175194287) (lf 16175194287))) (node (node (lf 1677910037) (lf 783715955561054232) (lf 140753462165614) (lf 1677910037)) (node (lf 3825655833) (lf 95669054717996) (lf 3825655833) (lf 3825655833)) (node (lf 5973401625) (lf 129752774836272) (lf 5973401625) (lf 5973401625)) (node (lf 135805189939383) (lf 127553281589268) (lf 135805189939383) (lf 135805189939383)))) (node (node (node (lf 2483101701) (lf 3178761) (lf 8707745998485074772004) (lf 2483101701)) (node (lf 819750800901554310) (lf 864790095440904244) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 140750441906360) (lf 9298167914032467279916) (lf 140750441906360) (lf 140750441906360)) (node (lf 1925349) (lf 1044913188002447368) (lf 1925349) (lf 1925349))) (node (node (lf 1155085) (lf 3408193) (lf 140753058971686) (lf 1155085)) (node (lf 91276186993368266130636814) (lf 7527046280379342618640) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1679563) (lf 138004279656456) (lf 1679563) (lf 1679563)) (node (lf 1941613) (lf 1153040260990173192) (lf 1941613) (lf 1941613))) (node (node (lf 9731932296) (lf 3482023) (lf 9003074058645175894072) (lf 9731932296)) (node (lf 101716973625493) (lf 8855401009271242670104) (lf 101716973625493) (lf 101716973625493)) (node (lf 14564352149) (lf 1130504672546062372) (lf 14564352149) (lf 14564352149)) (node (lf 13577312605488510795824) (lf 7969732108252646506510) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 5972893705) (lf 112163272884252) (lf 5972893705) (lf 5972893705)) (node (lf 105565532881048) (lf 117659421818926) (lf 105565532881048) (lf 105565532881048)) (node (lf 778333) (lf 1130533261190987832) (lf 778333) (lf 778333)) (node (lf 1040507) (lf 1044925283570057238) (lf 1040507) (lf 1040507)))) (node (node (node (lf 7231862348606289805445) (lf 3227927) (lf 8707836070477622345764) (lf 7231862348606289805445)) (node (lf 1333096278577676296) (lf 963875884313002048) (lf 1333096278577676296) (lf 1333096278577676296)) (node (lf 112713432342661) (lf 8264961099116549947444) (lf 112713432342661) (lf 112713432342661)) (node (lf 7315693637) (lf 7305649318299359805448) (lf 7315693637) (lf 7315693637))) (node (node (lf 112711552868493) (lf 3293511) (lf 972885277557686320) (lf 112711552868493)) (node (lf 62125695688749) (lf 9371846788543219826704) (lf 62125695688749) (lf 62125695688749)) (node (lf 130305886871749) (lf 882790748511567884) (lf 130305886871749) (lf 130305886871749)) (node (lf 139104127639725) (lf 675616913140924428) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 10182836931263069331460) (lf 3473789) (lf 140753059217476) (lf 10182836931263069331460)) (node (lf 93694038668630720082395158) (lf 1008900880973791260) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1098999269854691476) (lf 140748495478820) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 16443662515) (lf 1153022669206519822) (lf 16443662515) (lf 16443662515))) (node (node (lf 972878684850667668) (lf 12214362166) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 1466539) (lf 112162400469046) (lf 1466539) (lf 1466539)) (node (lf 1728715) (lf 140754334285892) (lf 1728715) (lf 1728715)) (node (lf 9445872513899808129212) (lf 8707745990788493377558) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 10134610055) (lf 3260711) (lf 891803990382477350) (lf 10134610055)) (node (lf 59926672416805) (lf 684626310076760080) (lf 59926672416805) (lf 59926672416805)) (node (lf 15503909063) (lf 8265042170506912530496) (lf 15503909063) (lf 15503909063)) (node (lf 1892455) (lf 9002758780282980319240) (lf 1892455) (lf 1892455))) (node (node (lf 96216999387271) (lf 3342681) (lf 1062968266563715120) (lf 96216999387271)) (node (lf 7717953587) (lf 963853888912588824) (lf 7717953587) (lf 7717953587)) (node (lf 16040648847) (lf 138004279705614) (lf 16040648847) (lf 16040648847)) (node (lf 9298226494919463764140) (lf 828739301008605196) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 84023517546404981246148614) (lf 774698305241579536) (lf 129757942218832) (lf 84023517546404981246148614)) (node (lf 135801968320663) (lf 1144019866924613660) (lf 135801968320663) (lf 135801968320663)) (node (lf 119311441649815) (lf 1071947981182058534) (lf 119311441649815) (lf 119311441649815)) (node (lf 139104664461493) (lf 81369229557780) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 6509764625) (lf 15033983072) (lf 6509764625) (lf 6509764625)) (node (lf 8389107757) (lf 131954818023496) (lf 8389107757) (lf 8389107757)) (node (lf 1810637) (lf 130852286480464) (lf 1810637) (lf 1810637)) (node (lf 9408965512754617893054) (lf 747687703466000420) (lf 9408965512754617893054) (lf 9408965512754617893054))))) (node (node (node (node (lf 1204359) (lf 3219847) (lf 7305739405685070168100) (lf 1204359)) (node (lf 1026919682631049378) (lf 1080958479508570156) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 17114325167) (lf 8264952087519248678956) (lf 17114325167) (lf 17114325167)) (node (lf 141302345474265) (lf 1071986464089030764) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 7379382255801213173892) (lf 3473717) (lf 1044943976341749798) (lf 7379382255801213173892)) (node (lf 1062952877763674252) (lf 95667175669776) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 119310502125705) (lf 85221278351368) (lf 119310502125705) (lf 119310502125705)) (node (lf 1080992019110461640) (lf 8707745983091911983112) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 5435957261) (lf 3309933) (lf 8707755016679445807160) (lf 5435957261)) (node (lf 64324987297813) (lf 7084360455804573614104) (lf 64324987297813) (lf 64324987297813)) (node (lf 12396716465226405969936) (lf 882790749182656534) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 17114718439) (lf 1044953870201716748) (lf 17114718439) (lf 17114718439))) (node (node (lf 1677910025) (lf 1008895936929988632) (lf 9076870070726705397868) (lf 1677910025)) (node (lf 466997) (lf 109962706092076) (lf 466997) (lf 466997)) (node (lf 12691792317210438467608) (lf 138005084799024) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 1112522164304265398) (lf 1108013061615042580) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 4630683653) (lf 3178765) (lf 8707755005684329529380) (lf 4630683653)) (node (lf 8486322024707295297670) (lf 1080962877555081268) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 680003) (lf 7084369475098456277038) (lf 680003) (lf 680003)) (node (lf 1925351) (lf 7305577260705321746440) (lf 1925351) (lf 1925351))) (node (node (lf 42334217707533) (lf 3522881) (lf 1153056755678101542) (lf 42334217707533)) (node (lf 131403384971431) (lf 9297933711458680799248) (lf 131403384971431) (lf 131403384971431)) (node (lf 1663115) (lf 1130534357481406472) (lf 1663115) (lf 1663115)) (node (lf 68727060930637) (lf 140753058725896) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 10134659219) (lf 3375481) (lf 1153056756886061112) (lf 10134659219)) (node (lf 6936804533563976614036) (lf 12080021532) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14832836805) (lf 90170356006948) (lf 14832836805) (lf 14832836805)) (node (lf 141303419363565) (lf 9002749776382260445198) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 84122774184073) (lf 138549404860444) (lf 84122774184073) (lf 84122774184073)) (node (lf 516139) (lf 139649654702126) (lf 516139) (lf 516139)) (node (lf 1007711) (lf 1130512371275055172) (lf 1007711) (lf 1007711)) (node (lf 2056427) (lf 9076536757075279380502) (lf 2056427) (lf 2056427)))) (node (node (node (lf 2617319431) (lf 3391773) (lf 1071984265669754916) (lf 2617319431)) (node (lf 3154485291) (lf 1144019869408149568) (lf 3154485291) (lf 3154485291)) (node (lf 8412634141899923931268) (lf 8265105214304626065460) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 6778560549) (lf 8707601867903835865096) (lf 6778560549) (lf 6778560549))) (node (node (lf 7527046280383705464964) (lf 3391821) (lf 108857020432432) (lf 7527046280383705464964)) (node (lf 62126769446959) (lf 9298077826646756917264) (lf 62126769446959) (lf 62126769446959)) (node (lf 121509793800333) (lf 972862741059141644) (lf 121509793800333) (lf 121509793800333)) (node (lf 132507057823917) (lf 738667307924226060) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 99516071190661) (lf 3383707) (lf 1107994367903793222) (lf 99516071190661)) (node (lf 93696104730989123407757334) (lf 918829986595848220) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1761367) (lf 828753601303609382) (lf 1761367) (lf 1761367)) (node (lf 9224480056519836713138) (lf 1153052356020912142) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 237595) (lf 13422362659) (lf 237595) (lf 237595)) (node (lf 2056363) (lf 138550679928886) (lf 2056363) (lf 2056363)) (node (lf 1663131) (lf 127556637646918) (lf 1663131) (lf 1663131)) (node (lf 14093884496544902529086) (lf 1062931982679932950) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 13355901063) (lf 3408169) (lf 1062940778772693030) (lf 13355901063)) (node (lf 90671650296583557193433100) (lf 7084234350616960499728) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 44535120453701) (lf 8265105225299742343240) (lf 44535120453701) (lf 44535120453701)) (node (lf 7986798663) (lf 891787497708060680) (lf 7986798663) (lf 7986798663))) (node (node (lf 11745222791) (lf 3318163) (lf 129757942218800) (lf 11745222791)) (node (lf 12282405043) (lf 94568200896536) (lf 12282405043) (lf 12282405043)) (node (lf 130855441318030) (lf 738675560972320788) (lf 130855441318030) (lf 130855441318030)) (node (lf 69826438324271) (lf 127552744456204) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 100615582834823) (lf 900799095143424016) (lf 17181769808) (lf 100615582834823)) (node (lf 9076626847213796245654) (lf 1144024264971190300) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 135804116066455) (lf 140748629434406) (lf 135804116066455) (lf 135804116066455)) (node (lf 2023543) (lf 1071938082557001748) (lf 2023543) (lf 2023543))) (node (node (lf 1297089473536000016) (lf 16107724912) (lf 1297089473536000016) (lf 1297089473536000016)) (node (lf 16980123837) (lf 123158993305676) (lf 16980123837) (lf 16980123837)) (node (lf 6510338135) (lf 17181139024) (lf 6510338135) (lf 6510338135)) (node (lf 141304358904033) (lf 8781397866791225835556) (lf 141304358904033) (lf 141304358904033)))))) (node (node (node (node (node (lf 90119) (lf 141304224555201) (lf 882795691481890852) (lf 90119)) (node (lf 1368227) (lf 17046683715) (lf 1368227) (lf 1368227)) (node (lf 4362592311) (lf 131955757547606) (lf 4362592311) (lf 4362592311)) (node (lf 17114603743) (lf 1108004265991782488) (lf 17114603743) (lf 17114603743))) (node (node (lf 4899086345) (lf 3391789) (lf 7231952430489609371686) (lf 4899086345)) (node (lf 90673421238059478307602444) (lf 9663905808) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 48933166964745) (lf 9371954913417183887446) (lf 48933166964745) (lf 48933166964745)) (node (lf 15638257863) (lf 1071931485487235080) (lf 15638257863) (lf 15638257863))) (node (node (lf 44531361898509) (lf 3490145) (lf 1108015258624950320) (lf 44531361898509)) (node (lf 16308920467) (lf 109961363914776) (lf 16308920467) (lf 16308920467)) (node (lf 62127843418185) (lf 882790749048438804) (lf 62127843418185) (lf 62127843418185)) (node (lf 16175194347) (lf 828739302619283468) (lf 16175194347) (lf 16175194347))) (node (node (lf 819738705199775878) (lf 1134996725959720976) (lf 1062977069904658520) (lf 819738705199775878)) (node (lf 3825655861) (lf 1008923970718318620) (lf 3825655861) (lf 3825655861)) (node (lf 9076798002144061472918) (lf 108862053597232) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 69826975031351) (lf 7305793440084505690132) (lf 69826975031351) (lf 69826975031351)))) (node (node (node (lf 1597579) (lf 3326211) (lf 8781478931584518651940) (lf 1597579)) (node (lf 3691372583) (lf 819750800632234030) (lf 3691372583) (lf 3691372583)) (node (lf 141300197744825) (lf 8265042159511796252716) (lf 141300197744825) (lf 141300197744825)) (node (lf 140752589668568) (lf 1130538762238869612) (lf 140752589668568) (lf 140752589668568))) (node (node (lf 1138699) (lf 3359035) (lf 1044953871946547238) (lf 1138699)) (node (lf 26941189316623) (lf 112159850332176) (lf 26941189316623) (lf 26941189316623)) (node (lf 128107668906121) (lf 1130511267736879112) (lf 128107668906121) (lf 128107668906121)) (node (lf 131957033566408) (lf 127552476282888) (lf 131957033566408) (lf 131957033566408))) (node (node (lf 5436219409) (lf 3285391) (lf 1044953873154506808) (lf 5436219409)) (node (lf 93091568025198314593222676) (lf 7084369463003828371480) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1990867) (lf 140754333909014) (lf 1990867) (lf 1990867)) (node (lf 1974385) (lf 6051207674188580175886) (lf 1974385) (lf 1974385))) (node (node (lf 48932092846103) (lf 1335324) (lf 48932092846103) (lf 48932092846103)) (node (lf 106115288719541) (lf 138550008840236) (lf 106115288719541) (lf 106115288719541)) (node (lf 123709622509721) (lf 1130511270958104632) (lf 123709622509721) (lf 123709622509721)) (node (lf 7852466233) (lf 6125057705276382412822) (lf 7852466233) (lf 7852466233)))) (node (node (node (lf 13221568645) (lf 3244303) (lf 127554355331108) (lf 13221568645)) (node (lf 3288653833) (lf 963870386754863158) (lf 3288653833) (lf 3288653833)) (node (lf 1613893) (lf 8265060175009817395246) (lf 1613893) (lf 1613893)) (node (lf 1925315) (lf 1153002877594271752) (lf 1925315) (lf 1925315))) (node (node (lf 81000834017446539126980612) (lf 3260741) (lf 1062950674377408560) (lf 81000834017446539126980612)) (node (lf 1071952929991475342) (lf 8265006115321614434320) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 59928820162573) (lf 698140415009931276) (lf 59928820162573) (lf 59928820162573)) (node (lf 68726792233005) (lf 6051171644292049518604) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 7748434236364146507923) (lf 3539321) (lf 1062957271447371844) (lf 7748434236364146507923)) (node (lf 9002857885867424645268) (lf 14362001436) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 16443449493) (lf 1062939682415673380) (lf 16443449493) (lf 16443449493)) (node (lf 132507124990184) (lf 828740400520232974) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 119309428007063) (lf 11678277678) (lf 119309428007063) (lf 119309428007063)) (node (lf 1548459) (lf 117659824472116) (lf 1548459) (lf 1548459)) (node (lf 1810635) (lf 127556503429188) (lf 1810635) (lf 1810635)) (node (lf 14020088513050138345532) (lf 127553415544854) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 2617434119) (lf 3277089) (lf 9076861023945032040484) (lf 2617434119)) (node (lf 15772000427) (lf 1008918473160097827) (lf 15772000427) (lf 15772000427)) (node (lf 98531217821732469624815622) (lf 8265060179407863906358) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16443613413) (lf 6789149491433807593480) (lf 16443613413) (lf 16443613413))) (node (node (lf 9961448974183116652550) (lf 3244369) (lf 140750776483888) (lf 9961448974183116652550)) (node (lf 62126769446957) (lf 10200776728) (lf 62126769446957) (lf 62126769446957)) (node (lf 1062970472097464460) (lf 1107970729880502284) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 139104127590573) (lf 9002749775282748817420) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1237015) (lf 3539327) (lf 1108013064970485830) (lf 1237015)) (node (lf 135802505339063) (lf 864791188308672540) (lf 135802505339063) (lf 135802505339063)) (node (lf 103367511432038939215151174) (lf 91269867634726) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8389566517) (lf 7305649324896429572116) (lf 8389566517) (lf 8389566517))) (node (node (lf 1946361873) (lf 13691805772) (lf 1946361873) (lf 1946361873)) (node (lf 4362575917) (lf 123158187999296) (lf 4362575917) (lf 4362575917)) (node (lf 6510321693) (lf 1130538759688732742) (lf 6510321693) (lf 6510321693)) (node (lf 141304358953151) (lf 1108013061749260310) (lf 141304358953151) (lf 141304358953151))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1157564759124213952) (lf 127554355068964) (lf 77978150488493595035746308)) (node (lf 3557138469) (lf 810742501865848876) (lf 3557138469) (lf 3557138469)) (node (lf 8523341879) (lf 138553498501216) (lf 8523341879) (lf 8523341879)) (node (lf 1843297) (lf 130857454231662) (lf 1843297) (lf 1843297))) (node (node (lf 110510650499207) (lf 3440943) (lf 9002839861568947552294) (lf 110510650499207)) (node (lf 103915460010125) (lf 864770297587531792) (lf 103915460010125) (lf 103915460010125)) (node (lf 48933703852041) (lf 698134917183275016) (lf 48933703852041) (lf 48933703852041)) (node (lf 16040911015) (lf 7231952413996934955016) (lf 16040911015) (lf 16040911015))) (node (node (lf 3288473615) (lf 3195235) (lf 140753998102576) (lf 3288473615)) (node (lf 31339638579221) (lf 131951596797976) (lf 31339638579221) (lf 31339638579221)) (node (lf 62127843418129) (lf 138004279754772) (lf 62127843418129) (lf 62127843418129)) (node (lf 132507192058031) (lf 1044942875085275148) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 963870386017198214) (lf 10201096216) (lf 1153056759033544792) (lf 963870386017198214)) (node (lf 4362543159) (lf 1144037459110920220) (lf 4362543159) (lf 4362543159)) (node (lf 6510288983) (lf 138003205521456) (lf 6510288983) (lf 6510288983)) (node (lf 140204310323415) (lf 891794095449096212) (lf 140204310323415) (lf 140204310323415)))) (node (node (node (lf 1089541) (lf 3482023) (lf 882795692287361060) (lf 1089541)) (node (lf 88859811120685952352403462) (lf 1080959579020197934) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1153027620231151800) (lf 9371864818334892130348) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 843811) (lf 630578717843881992) (lf 843811) (lf 843811))) (node (node (lf 13624254603) (lf 3522875) (lf 1062977066549215270) (lf 13624254603)) (node (lf 61026049810471) (lf 138548129792016) (lf 61026049810471) (lf 61026049810471)) (node (lf 1044953874296258696) (lf 137997836746760) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 15906726059) (lf 1044953869933281288) (lf 15906726059) (lf 15906726059))) (node (node (lf 79724123619464) (lf 3408241) (lf 1099005864776204344) (lf 79724123619464)) (node (lf 134702322573477) (lf 7896107267041817853976) (lf 134702322573477) (lf 134702322573477)) (node (lf 16309182611) (lf 137999715532836) (lf 16309182611) (lf 16309182611)) (node (lf 62129722499121) (lf 7231862345302922264590) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 31337759285257) (lf 95668450738204) (lf 31337759285257) (lf 31337759285257)) (node (lf 105565532897460) (lf 105564793733166) (lf 105565532897460) (lf 105565532897460)) (node (lf 14564270233) (lf 127555698122808) (lf 14564270233) (lf 14564270233)) (node (lf 206716105588792) (lf 7305649325995941199894) (lf 206716105588792) (lf 206716105588792)))) (node (node (node (lf 11074183301) (lf 3277077) (lf 1107975676206120996) (lf 11074183301)) (node (lf 3825508361) (lf 1135007172595253302) (lf 3825508361) (lf 3825508361)) (node (lf 11953940559313576148996) (lf 9298167915131978907694) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 8929278100447367282850) (lf 738665108900970504) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 112711552835723) (lf 3211591) (lf 140749836845104) (lf 112711552835723)) (node (lf 3288719405) (lf 7896107262643771342864) (lf 3288719405) (lf 3288719405)) (node (lf 100344827885064449117683724) (lf 85221546786828) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 132507057873101) (lf 7231790286609372577804) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 29139004465157) (lf 3391869) (lf 1062977068562481220) (lf 29139004465157)) (node (lf 65424767508503) (lf 17046683676) (lf 65424767508503) (lf 65424767508503)) (node (lf 16443285653) (lf 1098968479434702884) (lf 16443285653) (lf 16443285653)) (node (lf 7986913395) (lf 1044936278149627918) (lf 7986913395) (lf 7986913395))) (node (node (lf 119309428007049) (lf 12080144436) (lf 119309428007049) (lf 119309428007049)) (node (lf 1564843) (lf 139650057355316) (lf 1564843) (lf 1564843)) (node (lf 1827019) (lf 1071964473856475204) (lf 1827019) (lf 1827019)) (node (lf 9445872513900345131228) (lf 828744800177422358) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 10134560903) (lf 3162407) (lf 1153056755543883812) (lf 10134560903)) (node (lf 1417261) (lf 1135030262339436640) (lf 1417261) (lf 1417261)) (node (lf 13490512007) (lf 9298167919530025418806) (lf 13490512007) (lf 13490512007)) (node (lf 16443547813) (lf 7969741112153366380552) (lf 16443547813) (lf 16443547813))) (node (node (lf 1215997189231337478) (lf 3490135) (lf 135247849717808) (lf 1215997189231337478)) (node (lf 91882494649641645491191824) (lf 864774695634042904) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 13624729743) (lf 85221681004558) (lf 13624729743) (lf 13624729743)) (node (lf 9298240007368016167084) (lf 7969741114352389636108) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 47832446984211) (lf 9664225296) (lf 1062968266563715152) (lf 47832446984211)) (node (lf 135801968418983) (lf 1135007169977434140) (lf 135801968418983) (lf 135801968418983)) (node (lf 122610110881991) (lf 138004279902246) (lf 122610110881991) (lf 122610110881991)) (node (lf 139104664576181) (lf 7969741118750436147220) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 6509797393) (lf 15033172003) (lf 6509797393) (lf 6509797393)) (node (lf 4094074909) (lf 112163608428616) (lf 4094074909) (lf 4094074909)) (node (lf 1843421) (lf 16846225488) (lf 1843421) (lf 1843421)) (node (lf 9445881521099734106302) (lf 6789149506826970382372) (lf 9445881521099734106302) (lf 9445881521099734106302))))) (node (node (node (node (lf 1335429) (lf 3162371) (lf 1107975676205858852) (lf 1335429)) (node (lf 125906229502117) (lf 918841537910636588) (lf 125906229502117) (lf 125906229502117)) (node (lf 17114341567) (lf 139654889193596) (lf 17114341567) (lf 17114341567)) (node (lf 6510288977) (lf 138005219967094) (lf 6510288977) (lf 6510288977))) (node (node (lf 110511187370117) (lf 3375413) (lf 882796791798988838) (lf 110511187370117)) (node (lf 846771849111306380) (lf 1134986279256293392) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 128106595147973) (lf 738675560167014408) (lf 128106595147973) (lf 128106595147973)) (node (lf 9076870068535266164902) (lf 8707691939896383438856) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 26939175837705) (lf 3178861) (lf 8707746009480191049784) (lf 26939175837705)) (node (lf 31339638464533) (lf 7895981166252251250712) (lf 31339638464533) (lf 31339638464533)) (node (lf 62128917192721) (lf 140754333892628) (lf 62128917192721) (lf 62128917192721)) (node (lf 17114718443) (lf 1062926485121794060) (lf 17114718443) (lf 17114718443))) (node (node (lf 13745439023113) (lf 810737553325326360) (lf 1108019664321953908) (lf 13745439023113)) (node (lf 4362543157) (lf 98967589650476) (lf 4362543157) (lf 4362543157)) (node (lf 6510288969) (lf 138004547862576) (lf 6510288969) (lf 6510288969)) (node (lf 1144050111280365782) (lf 1062930883168305172) (lf 1144050111280365782) (lf 1144050111280365782)))) (node (node (node (lf 4630585349) (lf 3211529) (lf 891802891542118436) (lf 4630585349)) (node (lf 1035927981531652258) (lf 918833290969448500) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 565315) (lf 9371954890327439704108) (lf 565315) (lf 565315)) (node (lf 1990885) (lf 8707502788712033533960) (lf 1990885) (lf 1990885))) (node (node (lf 42333143932939) (lf 3440961) (lf 9076861025044543668262) (lf 42333143932939)) (node (lf 91277957943850287122169894) (lf 7895981161854204739600) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 15772262603) (lf 1062934733338279944) (lf 15772262603) (lf 15772262603)) (node (lf 68727060930667) (lf 1062977064535949320) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 1204243) (lf 3506545) (lf 9076861034940148318264) (lf 1204243)) (node (lf 134702591025317) (lf 9371954879332323426328) (lf 134702591025317) (lf 134702591025317)) (node (lf 16443400389) (lf 882795697320525860) (lf 16443400389) (lf 16443400389)) (node (lf 1657386792661942320) (lf 1044925283033186318) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 5973155865) (lf 123156241842204) (lf 5973155865) (lf 5973155865)) (node (lf 499763) (lf 123156980039726) (lf 499763) (lf 499763)) (node (lf 761939) (lf 1071957876786708536) (lf 761939) (lf 761939)) (node (lf 2072827) (lf 8707601875600417259542) (lf 2072827) (lf 2072827)))) (node (node (node (lf 1105927) (lf 3277079) (lf 8781623046772594769956) (lf 1105927)) (node (lf 1333096279248781320) (lf 1008913531800387648) (lf 1333096279248781320) (lf 1333096279248781320)) (node (lf 13490495621) (lf 8265006135112823734324) (lf 13490495621) (lf 13490495621)) (node (lf 7315693605) (lf 738665111048454152) (lf 7315693605) (lf 7315693605))) (node (node (lf 112711552835717) (lf 3342663) (lf 127556502716464) (lf 112711552835717)) (node (lf 4362477615) (lf 7896125277042280857616) (lf 4362477615) (lf 4362477615)) (node (lf 112713566560397) (lf 1130511268005314572) (lf 112713566560397) (lf 112713566560397)) (node (lf 130307900154029) (lf 7231799293808627335180) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 99516071190675) (lf 3506557) (lf 9076861041537218084932) (lf 99516071190675)) (node (lf 93696104730989123407855654) (lf 1135001672419213340) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1098997070428668052) (lf 140754334023716) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 16577880275) (lf 127552878936078) (lf 16577880275) (lf 16577880275))) (node (node (lf 7969822186296669536392) (lf 12886237248) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1466523) (lf 117659958689846) (lf 1466523) (lf 1466523)) (node (lf 2056403) (lf 138001997496390) (lf 2056403) (lf 2056403)) (node (lf 9335178535360133824700) (lf 1044943975268007958) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 11208351879) (lf 3309863) (lf 91264834207782) (lf 11208351879)) (node (lf 33538393350157) (lf 83572547584016) (lf 33538393350157) (lf 33538393350157)) (node (lf 14430036103) (lf 8855446067257749012544) (lf 14430036103) (lf 14430036103)) (node (lf 7986864231) (lf 1153012773199069192) (lf 7986864231) (lf 7986864231))) (node (node (lf 9731956871) (lf 3391835) (lf 1071975465952673840) (lf 9731956871)) (node (lf 3691405331) (lf 1008889885857382424) (lf 3691405331) (lf 3691405331)) (node (lf 16040845455) (lf 1062934733740933134) (lf 16040845455) (lf 16040845455)) (node (lf 9298240007367613317292) (lf 882782497342357516) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 10256777044238889312262) (lf 783715955024183312) (lf 130857453862992) (lf 10256777044238889312262)) (node (lf 7010591510958326464662) (lf 918844280247222300) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135804250415255) (lf 1130534359494672422) (lf 135804250415255) (lf 135804250415255)) (node (lf 16980549813) (lf 972858889278455828) (lf 16980549813) (lf 16980549813))) (node (node (lf 6510092313) (lf 16107044899) (lf 6510092313) (lf 6510092313)) (node (lf 8389107741) (lf 138551887888456) (lf 8389107741) (lf 8389107741)) (node (lf 2072797) (lf 138004682096720) (lf 2072797) (lf 2072797)) (node (lf 141304359002353) (lf 7969741127546529169444) (lf 141304359002353) (lf 141304359002353))))) (node (node (node (node (lf 1335431) (lf 3227907) (lf 828752496758816804) (lf 1335431)) (node (lf 1026915284114751620) (lf 1080971124496269356) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1144019871287656622) (lf 7527091331768779194412) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 1153045214564942040) (lf 1130537662727225452) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 900799099506311300) (lf 3522869) (lf 127554489548838) (lf 900799099506311300)) (node (lf 8707709974640019669132) (lf 98965710602256) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 128106595147913) (lf 137997836484616) (lf 128106595147913) (lf 128106595147913)) (node (lf 131957033582820) (lf 9076680864566774104072) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 44533509398541) (lf 3342701) (lf 127555697508408) (lf 44533509398541)) (node (lf 93089501971846011145191444) (lf 7379508360984463310872) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 12396716473473078755344) (lf 1130511268676403222) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 140203773452463) (lf 1062977064804384780) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 3825410071) (lf 1080953530968047640) (lf 9076897092324469669996) (lf 3825410071)) (node (lf 3825639449) (lf 112161729380396) (lf 3825639449) (lf 3825639449)) (node (lf 15101272279) (lf 138005219033136) (lf 15101272279) (lf 15101272279)) (node (lf 1144050110474928310) (lf 140753058824212) (lf 1144050110474928310) (lf 1144050110474928310)))) (node (node (node (lf 4630814725) (lf 3195149) (lf 9002902910864219226148) (lf 4630814725)) (node (lf 3288653861) (lf 1135006073083625524) (lf 3288653861) (lf 3288653861)) (node (lf 1614019) (lf 8264961095818015064110) (lf 1614019) (lf 1614019)) (node (lf 1990887) (lf 666607517010395144) (lf 1990887) (lf 1990887))) (node (node (lf 42333143932933) (lf 3547567) (lf 882806686598234160) (lf 42333143932933)) (node (lf 131404458746023) (lf 7084333429808762830864) (lf 131404458746023) (lf 131404458746023)) (node (lf 1679437) (lf 1107970729612066824) (lf 1679437) (lf 1679437)) (node (lf 68727060930605) (lf 8781713103371979554824) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 12013707411) (lf 3408249) (lf 1044943978355015748) (lf 12013707411)) (node (lf 9002857885867424759972) (lf 12214255644) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16443482329) (lf 137999715794980) (lf 16443482329) (lf 16443482329)) (node (lf 141303419363561) (lf 9076536752677232869390) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 101715094462613) (lf 138551552344092) (lf 101715094462613) (lf 101715094462613)) (node (lf 417835) (lf 100067638165556) (lf 417835) (lf 417835)) (node (lf 778267) (lf 107762542051396) (lf 778267) (lf 778267)) (node (lf 2072701) (lf 1153011674626949142) (lf 2072701) (lf 2072701)))) (node (node (node (lf 4764803079) (lf 3440925) (lf 1099005863434027044) (lf 4764803079)) (node (lf 3020251147) (lf 918844288233209928) (lf 3020251147) (lf 3020251147)) (node (lf 1630279) (lf 9298167918430513791028) (lf 1630279) (lf 1630279)) (node (lf 15906709733) (lf 9002749773083725561864) (lf 15906709733) (lf 15906709733))) (node (node (lf 918828891648401546) (lf 3457357) (lf 972886377069330480) (lf 918828891648401546)) (node (lf 62125695688721) (lf 9371864802941729341456) (lf 62125695688721) (lf 62125695688721)) (node (lf 130305886822541) (lf 127553751842828) (lf 130305886822541) (lf 130305886822541)) (node (lf 139104396091597) (lf 7231862344203410636812) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 10268876933) (lf 3408255) (lf 1044953874094030918) (lf 10268876933)) (node (lf 101717107957927) (lf 1008901980485435420) (lf 101717107957927) (lf 101717107957927)) (node (lf 65426915254343) (lf 1130504672680280102) (lf 65426915254343) (lf 65426915254343)) (node (lf 2007157) (lf 8707538824106122330132) (lf 2007157) (lf 2007157))) (node (node (lf 1269907) (lf 13423108168) (lf 1269907) (lf 1269907)) (node (lf 2056347) (lf 139650191573046) (lf 2056347) (lf 2056347)) (node (lf 9224371956932425629850) (lf 138004280164422) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 14093884496544902398014) (lf 1044953870872805398) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 13356032135) (lf 3424553) (lf 1071947978161651750) (lf 13356032135)) (node (lf 90673421238059478307651620) (lf 7379382255796850196496) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 48933166964805) (lf 8855446071655795523656) (lf 48933166964805) (lf 48933166964805)) (node (lf 7986798631) (lf 74772159791112) (lf 7986798631) (lf 7986798631))) (node (node (lf 783705509597364358) (lf 3375457) (lf 130857453862960) (lf 783705509597364358)) (node (lf 12148170899) (lf 95667712540696) (lf 12148170899) (lf 12148170899)) (node (lf 130856783528078) (lf 747682760227078164) (lf 130856783528078) (lf 130856783528078)) (node (lf 69826438291503) (lf 1062926485121531916) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 118207768879239) (lf 918841536031588368) (lf 1071986461069115472) (lf 118207768879239)) (node (lf 9076653869361651826838) (lf 963882476215304220) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9076798002144061571270) (lf 140754334040102) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8523800663) (lf 828743700665794580) (lf 8523800663) (lf 8523800663))) (node (node (lf 303139) (lf 16912769148) (lf 303139) (lf 303139)) (node (lf 12685058221) (lf 131955086458956) (lf 12685058221) (lf 12685058221)) (node (lf 8523620447) (lf 17181925456) (lf 8523620447) (lf 8523620447)) (node (lf 141304358904001) (lf 9002758795676143108132) (lf 141304358904001) (lf 141304358904001)))))))
set_option maxRecDepth 524288 in
private def p40413 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2bde388880e95df2bdc0fc81f503de2bba0f9d29703e607b45735297960a079c5a05295821e040c77d52938156036a948c1e101b53b26088811d024e3b22947c32b02c94a36104826500594a2e20a842aa51303dc09948199032233423252878a4e1d7249cc01f0c9d21a63408465887211923b5c43900d6119a32dc65b04261dac434892712714a1617e83e09c6b044471a52838f461e848935281840e1a3c327482590ee209446a8468a4ff078c0d48a74a4fb129434e527b8c0a13ea93cc68f00e208e293bc0a1014601b40985275a4ca238a939c8cd129220d2937c2630585496603684fa89b71c8c07f84fa89ab193c3dd87570bbd0cb6333873d0f961bb419684db0dde135492c880d0fd2150c31052599002150c92c44d589be1f2c333873d102a202c20b83fb0f7213541ed842b052e49bc1028053044149c6341869ea4df0fec19b8296a4b714fc90c432d8cce1cf43e586ed065a496a435c1ff10d6084a936c409084925064a987ad105b20b44a0526b85b6089c83d52698bca1f02933c4370899118621c8460a4cb252446649778b96177427247c38f661f0a3a9c06f0139136608a812302423bea196c32d0fd21ee43a986670e7a1f2c37686ef01aa035c14984d9019e1384146829512ee497629985de92ef1fa40ef89770c7e192c326802d0d3e4972931c06d24c301cc27d525d992649566c88cfb9a8608fc6b647c18f661f02649c07724bd29fe53f8c95032a324a53fc1a9033a33ea53dc7b307e21f0a4bbc3d70ef6151c19e89770b5a0eb440a497787ae1fac3f18977074e20542cf85ab14f60e04103868f0c9e0084391823894f71a9405181df06d2062403a82c314f525de38e897694f736446f68d0d196635b4679812703520a9c53d4977a4aa1a7c92e864f003e026c53f84ad0e4613d46c88ded1ada33cc09382a712ed49760108441013612b453f432d8ea61cf433387cb0dde1bb4405861d065a177427280d50a8e16b492e525f80fe13ea92ec5ab14fd4956103868f0c9e008411d4a7f8d4a028c6c88dc71bda343453f8cb2865b1f2c39e880b0c3a186c406921b07f6199c06a84d9051a49543bd85330bbe0f4c196842aa4ab1eec92a432d865a478419c83e10b56028c3528def1b2632d46e48d0f14ff049c0d4848b14fd1d4e39e86670f961bb43a9880b0be249623a9c6670e7a1f2c37686ef0fd21fac3a981df0792172c2ec85dd0c42139440a80d7052610ac92e877b0c7e154c0b281c90d3e36446a1824d196549761e4842b0bb2172c19c85528ea71fac3f487b90e7a199c3e586ef0dda497426c84e1051a0a5431085df07c220543a9842b065a1dea92ec6670e7a1f2c376925b8bea486226ac7cb0e7a135426d854324b21fa429b85dea4b3202c92bc6050c4149563a985de81c71ddc3e940df81be004c07152538bea114c27252518ee61db4327524f87ea1b1c3e347d58f72105c30388010fe21a2c1fe85f30faa1aac21a45b98c0e493a269c2630591133e26785b909a546ce2f486bd2365493e3dc8801249b105c3f94b7183ea2cb60f78ae695ef2dc457b81ed16592dc60f381f316e1492e2fc87d4886b1edc3e987d50ea2199c3274433840a011433783370441029621a83c30865028e052801101452076007881d103549268d688fe90b3250c42c523b8afa48ea923d0f3218a1e948815245883a1fd2921c20706d208ea920c5250b0548fe2b98478a47b081c3448238a4770dd490e523981620aec07f52378cc21a7a91ac75106da1e72919c30507c148c62fa84e6a45f0bf41bc522d9186113a915c13d03191fd63dc87f4a45310fc10280530059489e29285dea44b17d42ef522392962132490c94912414886338805308b9487e47e88c8a43b1d443ce486d827e0f82414c82910d902ce0f080b291e7249c479521b8be2486625a84e4a42f008c0c85215925a1ce2909c693047508f6103823ca42304f40c3520f82b2057c016520d8c8a1dea905c5f50aa548263dc860d0e461fca903c2070d2a08f2902c8c5240724ec420520187fa10c28ffc8c71237249c427489f9276246a419c833113d47f63db87d4a3f7252c46151f98d2a08ea475c95d11d547de4a88886a3eb46bc48048ef921223ba435c8c911fa21aa8f9c5f909d147c61fd91dc8fdf1ee43f751ef8ece0fc43e251ed841e403a8f5c6ab0ddd24ce4998734a3d3226c4a1895292b7256c4ae8896a3cf098c16246a78c661e62352c6a50c661a9a4a7c83112ad20ae4a786bf105624bc39c493392b62574496482f905e24ca8e6c3f3239947968d6894ca3c70fec21551d787de475a8f0c3ad2355477e104820b07c14776131829ca3b706040e951d98f6e100c37587d6a3871ecc8e151d78f6617b43b387c490bb254442e51d5a38a109244cc9511131474e22184450bbd474619491c8a36346c439c51cf8d7e0a0a8e6c5ed0d7e1f1a8e5c2fd2393098c1ff83e0a38f1ecc1cc8767084a1f0c8e2d1af1169470e2f687c4a38305840ed486f929221ba8dfc967084a22f641988bc921b20644868630a37b46e43f051bb857246e64b18891926a2242446c95d111946de09e802ca36b14942aa51b38e6a1f1c8d8c92f235f25444a751ad92ba256a8d5c3f9085546a61ff829890c7256c4ae88b2906320c443151a7896e138a8d2c6b307b6177a8d1c4bb09f1) (q (ReplayFast.packedGroup 6 0x158409c803903c6119c467894b109a0542981c04125f20282916c6a50872081c344924304761a8c96c8fb106920dac328865f209a01a482790490e9e19f42b292e3119e234c4a58927121e215c0ba800d26064142177d01f05de48b49af536b89921cec824535f8326028402181ab1ed148b625381b720890bbe80f82ef0ca248b425384a5208a40bc32a935f20914da607592d711a14d7e3d29051209e1d049b1522d8d461a2444942efa03e0bbc7d8922d26be4d929b3c66126c71a1434f535f894e4114991c2070d124c8c11d53538baa173c2bf522da6ca081c344823b0d460dd4330904f15831e8c82642ef85de224e7fa9363203d15361ea82c285df40dc034935f1dc6407c21c82070d124d5411d8239205e0d2417784a7208a15849a98f690086224c04d904508321a248058423205e3b8c1ce87a7209a4144330854d0d3e1d0482484eb09922b148f08ac0912740dc9aa902f094e4114771803b026210e403485610582412c33c8467245a233a226c69f0c9e09ac38482c885df4d54817803b0d12081c11c82a308721a9435187270cbe4124264844d119223f4449900b04f2108c177535fa03e4d7c9b2cff526c70914805532f9186252c035932ea6bf407c103868904764d7c253904526c63ec4991c37526454d8e81b935f094e4114344820704720a8c80f89298ac201a421c87a7209a4144330869f0e4e1d0439f9049209619e4354892908cd4d7e3448207047208ec20c8041203e0284805842326bd4d863d1904ea6bf2f848f0839d17854d761e382c2a6b7104c1bb83c508554d6633c9357a60a412a9aac6892633129498c5353807a04e4227817511824bbe4a4885080174bbc005535186da06329a7c5d50afd4cfe21f804d267d4ce62a28547267240ba9a6c57706da062a9a5c4b509fd4d2635486caa68f1a7c352866309554b56343844109364b529a2c6412687190c016534182123cca99fc4df08b9137626e84d70bbd15e62bc85dea47f1104342849b247d4cf633c8464a5df0484805400ba08e002c9779332a65317cc92b52ef8ca2081c344823b0d3e1a8c1a492ef209e4ca480f92431f624cf4817865526374c6c824533d8942125c82288cd206d4bbe34492eea67706040ec53398cb2413298ec05f25fd0dce1b7837307c1002e0059046919b069433e88cc8017002c98e93358d124cca995c94b121e18c2005c00b26654c463d0904c80174cac0059311266e40bc82286872646407c92193351f614c4699b902f006e411499c8ff500ba4c44461894b106e06d404553398d0e4bbe10392ef04754cde343849726314cd60d2805b086e00dc0458837245b252c91652ef86d625f6994901e80174cac34384412092126c23c86a30d4a4b642ba85730c76198c8268fb1209e40bc3a7805b086e002c11c933280171c9c151871520961aa433b8701124624ac4a588b1121e212c318800b12fa03ac977492991aa1c0447e8928a65740dc994901f26564cce7fa932d848e402a466c05f0872158423388cd11a62524493883510ae4cb2998c8c312964cbe4678868a657017c21c82070d12490c11d8fb106920dac82792e30aca23344698949124e20d442b932b208a0694996c08b000a05d2995c05f260e0674045532984a2402a993c65f0d3d4c9682584f51e654c7632f931ca6471e94827532186d608ea915c55d0ac23ec40df922aa63f1d0434f531d8d3e4c6e3a09050a633198c3515311886e4c4298bc0f902654c5613583e0a62700dc9795311806e113a981c6310e7e4c0a987c68924854c362a2844f205d4c2e103823aa6131a24103837504754c1e01b80331ed2151481753058e7e4142981c6a920954c0681b90450872158423152ff887219f42af8466a5fb47ec46752fb9162235a97cc193039e07248228f690ac204e497352f78b9e138a2b8c6450e4915b62b8856d0bbd4bd61b6904ea5e710dc32c844e8b0f1e9c82645858b0a17342c352f18b464902977c0f91e654bb63a8866d0c9d4bae00480e8a5cb4b8c9728174a5d303cc09852e78872119c0b992e5a59e234a971c67d0aca119a970c1c525bf01bc050437f8d2201cc23c437d86fa0f341bf40dd808204a406e52dd80c205ca96dc5250aad4b6633086a2a4b71f2c92d86eca5af24ec42352d58aea11e2969c0150022061a968c01103114b3e4938856868f129c0514343868e0f141a152cd8c1211ac2bf52cb8bde180c31051f980fe47e2964c6050c49482630687110fd9063e20e92088317063c00e818aa58f0814025821a963b0e941d18b1ca58b12d427d52c3827a0592960c5ef0def16ac31046f38dee18d437952bf8f6617a405e924f0d8e0a0c95ec955111324d444452bb84ba0ae295cc671044514e629c85dea56f02ac06c52b58ea21dea1b0c36706c20f82959c5ef0c414ac620c8376a55f193401652ad827a0622955c633254b18d439252958ba213ea8dec2b90f6a46f2443d2a5110d3d2633491ea9d971d4494c4ec99d924a54765811b1e914aa605580fea54f18242ef40dd815603723cfc7b90f6e203a3cdc79b0c7e1e7a952c95112bd4a8e58781f518194a865a581e7161d4a7e20a84d2a53b170c2e384f8a52f17bc92b462996e24a5a313c6290b86189a457c967078222fc457529b86b22584452c94311494a6634587e30f314a5e58681e71691) (ReplayFast.packedGroup 6 0x211c82288c383424c0a423d00b1e66043c7d882a70d024be410084a70d4a2c1c0ca8f69108e08bc1a4835307620ecc82783330d0a1a8c31b879910a3105c3ff8430908f10e44388873129624ec461884701ce000c57843258272066c01e81528347411c0d1800a83731d443cb41a383463fd49968e568347395c0648057003e01ec03b81a300f63ec4428904500ee3ccc0648689206e015c00f81090ac2069469f8d3d064a06e40018f69119a0ec41d9823706560ccc20a82a307c20af48259369267923361a4836b119a413a428c07b1f620674064930700ee3ccc03d8fb10d1240dc02b801f02120c9621c8d3f1a7a022c41d88b111ae4b8c99e904f20960dac1d883b3046e0fe420a82bd07c20cac1808f690f3a15740dc41a39e663ec43448e57206e068c9a381091f62395c79981a3208a064c3448133064a0d2411b82a326b24c0a192cfb1119a413c1b58aa0837300cc428808a8347064c34493070212022c41d8851116215742b288d7209e4cf41b5904b0f3a1e6c11b86370e261a7a064c0c902ab01c444940c9a03e395c1928e5700ee3ccc064810b2015032681b8e5701920554822807b1f62158480f81b900ae414400292e70cf2068c8255051a06e395c0648155208a01ec7d8901f0372015c045883b1162235c98041a38d124c149a34155a03e055403d832482ab407c1248ff5203e3ec40d193070872015c03b8f330212022c41b81551296230c5784b2b8cbe1aac39d86f095e34ce49864929869205c20aac43900ae20dc41d894b1162230c46b8155094240bc227889d8c561192428c83b1162235c231c43908c5055634492d902a90326064807b0ab73fd480f82491cad032672b80c903b2015c80f8e571f6209247fa80771e661a240c9801f260e022c41a8949108621442ad80771e66015c1a492eb02e1156e11b82a301dd032680f80c9064b09247fa40c980ee4d02005d0470016395c0648101064a1a1c24f8af125b2028c04f904d0326070c0e4804700823ec47b4902f1dc6156c8ff889c909b4b6442648418396010c04e4325819204040058e571082411c0058e57019224a408081930386073c595809f094a0c92595c00b1cae411c06489290386073c0c98101008e0c96192902e9083210404d49299656129c494901f208a4c8c9b24929a03e2cac2539365203e3ec481b90450d12081c11c82a312512cae080809f10830104771811b201503260058e57208e21040644b1f840e47e258bd04f25b24c42420c687093e2bc496c93370d4a1a8c81787270ca2197c21b9049162e028401780411dc6132422788c9118a23f449d891d10822c7c13c900a963f1b2c06386a901524c9258bc1cf0392155a578d01f0d0e127c3518661209a2134427c7a720892136826901f247e4d822adc02f008e4bcc81745578aae17142ad481b88460b9459591e3162d0bbe1fd829682ab3da480f904d06860c6c58f40c9a06e002c72b904705de05540c9884d1f624c3c7fa80c9094e1294822902f1036026c02181ad1ed1206e340806b032610e404a81ad1ed204f440d8467119e252c461884f1dc600ec979904d06724b0a427c06b0252402c79982a725f6061a064c84d1f62064c9878ff50d4a402c05080411dc6010c7b48047205e00bc00a868100d610e40f1884f08ce233c46a894b11fa20fc43b80c906924b4a064c68100d6080411782a9059e412c9b580c8909f15740c4484d909a129c0d09044909b064c0508043032a3da20aad0470016395c177903715e2129c2529045205e055419281c30136005402180411dc6206c54192db0a4a19842a985c30bea15fc540868509924c6c34f481b8aba157c97a818c864b41140058e57206e10e47d880690ac20c94100868108ce233c4a588c310362134427809b005e010c0208f691dc604e40078151016e112a427c06925f10c9681b90451f62158403490470016395c21c8ff5064a081c344823b03920d241b58f69209e04e49724155a08e002c72b903705de2bc4252902f094e411404c922d2662402c9878ff50d0201ac771803b087241441d8830b02aa0ce4915904d08ce4bf497941558d0201ac771803b08723da40f18155109e249c46984670aba062a828c06b06da4bec82782a925fe412c467894b11864bcc826905126db19849afc73f24e14cc6823800b1cae40dc1778af1094a40bc9168ee30076025404c84a7208a10e47d880690ac20c943408467119e234c4a589271186213442b92f3209a22747b4833907620d24591c175026e059244ec03b0272078c0a84325a06e41147d8856100d2411c005838308723fd4103868904760d241b5904f0b0a4b8c46982550f42249c440904d10ae24d40ba889d027604e41928f6906722c8a916d03705de2bc404c84a5205e129c822812920163ccc032922d1fea1a0415393031f624cc497d83b106164d7c9088f68a6bf019421c803d25e641349af8467119e23444a5893b109a211c0a9800901cd4d7e2ae855f209e1a1490e52fb8d0208041a4836d045e413c43c92fb25fd4cc6799806526614c0e03284390ac2119c97388d1001224ec42380e6a45b411481b82070d12490c11d8fb106d615842c28b0a95e348b47d881c30142010c0208af0a45b48b47fa868100d64c0c771935f0142010c578cf691dc6078c578535f8872073c0e490451ed2))) (q (ReplayFast.packedGroup 6 0x493a071c7b701c51f563ea85b88f931ecc3e4421383fe084a0f2c1dd03c9112621b8448889710dc2254451886e1142117c201045d119e21c84668fbb1ed43ee47df8f6a1f7a3edc7b50fb523de3d991cc917f1ecc8f747c58f661f12234c43908d11f1e3d987c68fc31ed43f04865917e21922e0c9090b81238648489069163242447048279162209a425c8b1109520ee458883a904723f441148d591fa235246fc93511bd236649a88d8910324d4440489b9286226a43fc94310fd22a64a888a89043254441048dd92a22372450c95d11410bee49382fa90cf249c43348e79276239a41fc94b107d205e4a488168c63245431848ad922618c2455c9110c61170647d85c0915323dc2e043c191560f0244ac8ad0781208645483c085f7225417d400f9042003a40fc81f001d205e40b800e9047208c0074827904e003a91cc6450ddd48b6032933ca443167c9654347839e0d1a1bfc44106fd484e243931ca413081495c5207840e49e28fcc7bb250d47663dc920890d301ac43451cb8f6e492a8e1c41523c5413e3dc924ca09b01ec921504b80ee48e20a3c1df028d1d763dd875c84db082413647ed8f721fb23f8c7b90fe11fce3dc87f28473081c11c4237840e08da111c205044508861028220843b081410e421f840a087a11ac20704691ace3de86b28fa71edc3e947d18f6e1f423e7c7b70f9d11e622084788613082c184421b840a086a3ebc7b70fad41261fb91c288bb10fc22e488380f6220a0aac60d02a909563488254a08f01ec987504580fe481a81bc43f244140be2fc91d8a03f0f541e78378a0170ec41fc83b29feb00b432082389f6302847b4c01503110a86333925a85370a6c1e382a09e67171c27f4ee3808e1104336845d0a9214dc27e4e578e2a1d1a42bc857124e212269fc0f9026134f624e84410ae60dfa5b0c1e316c12c862e18b178b8e13ea578c669267d24ae20c91ca847701c410392790d1e0af415f823a924b01c40ba4879916221e211dc23b12470d7c1f0491983c60312487c4b509cd23e6345870091db011c25192e091b71aac8d148c991a2224e96b80ee9107081c1ba921290e317542c4485586d2062a427c20706d61a4c11b484d896a13e20bac20702e9161e21c85868a9715c43cb45398a9614e2227c437089d1c063f187968333081c0cc40fb81f600b22c3c56108cd15f62b385c111da250c47c419986d247e20bac693264105563919244801b04e40cd81748017402c005847b0332003472b815500e6411c2bd8f69266e40bc21b86870afa073c4648af1014115f6823800b08f605543438199001a395c039857b25b24cdc2ab457b839234fa006d32d001915e62bd85788ab701f496a45018a6a177a249c4f30bbd0956220807d0afa11e2006c155208e1a1c005847b1fea01fc0cc820704760dac22f800d0706095444188bf11b62c5c249400d801602240aa807f208e1a1c0cc92431f62016c23d92d9209a081c11d836b209e1d3c1a482390546110423c855d266e1a94351902f0e4e1c54328865f086e412c82486770d521c044918925129624ec48788550019068e2fa855483330664822901f0a02161a0ccd04702aa068c03981988347068c2ad450182aa002c23d90470d0e4b620d1c155001611ec823868700fe407c3518661209a213c823800b08f60554343884c8333407c343800b08f648fc0d1400d8c6200340ba41558332015c81b8439208e21c472b806f00e201b47d88ff51e66080434081550d061a14825904f056615941a9850082ab402c4388e5702aa411c0059037263240bc23f9045039e0d1c080847b0d46197c82486a5033201b479980711fea015c9ab8875854e1a0443a892b1162212c0774155833221c40aa8e5690eb1aa4395870090e3411c99a8d3c904b252c48c4501904a08ba27ec4b50bbd13ae27e85cf0a01066681b8439001611ec823819910e24114243847f09d6395c8178ff5008e4c64035868101421a140c981c30392413c7d88f690abe04e41a9817510ae249c46984689087252442148718872002c23d90472016224c0e786a520a202843938f69002a011c020902f1dc6232433a86890d061a147fa904b209e0804154887500d63ec4590822f10e2252c48c931b245709e432a84c926912c861a4818690eb0804034813906a615941178875124e215c0ca81749193002c23d90470d4a1c9c35186510cbe412413c84c91642232447e891d0d961aa49ab4893a016411c72b88930d12091c7fa48939126395a8ffc1c7269906660cc9036a0a3072c69fc043014134f681b8893a08e002c240902f0cc6229a0ccc19911252c86331902f0ca200f42284af180823b8a560c7fd12fb181c3124009801205c20ccc4eb03324112466c0f9014513ae0059047090e11fc72b9355205d066680f904709d6411c344901f001611ec0d18fb1208e1a2480f800b08f625f472b93550d461a9496c902f0cbe413482488cd0142010c0208f6906863b8c18d84c90332032459048cda09a18dc805901f03963da41a1842306362f0405287ff0b461e5a275c4eb209e23343308ac0919b411c344800b114f11ec351484792ba229c1e044eba612411a0d1d04f25b22b02064c5f509d5002e00580c900e6395c03f93328193002c82390370192068c0388ff500da3ccc80582a70d0201bc7d88057021e) (q (ReplayFast.packedGroup 6 0xacc83080eb06a64b5c97640c5801e002c4a880c51e6e3cd498284831e6125468e7804711d301c405048c98d0a1a8a062c00f0016029c0628951014604048e780470cc6117425f92fb25c604c457888c909063fdc82a887520ae1a0c35148c980c2002c7f9930d207a0a9c425c72f09af03bc28f884b11d103168e7804700e60282007c0c509ae072c0e7800f1e4a3cb44648f370d124b641a193071e7923267968f2b048a3ca2007c4d7039e072c7d580c5001e029c531932502020234998924d00ca4ce47f788c920094ce6275868325b20d0c5e18387072e2f4c9ad8be0a6633d9c80e8f690d124b641a1903f260f0c6c5e14a638396010453180711eca002c27592430d1e278c11c93070e2a033425e8bf517de13ec285860517e531f638a823889af3eac26b8f31014e3c9c79a8561018a31f297ec03d25e5135e9988fab018a4c9404684d7249b1a2411c92fd09d5135e0628fab266249340e484d6919321a415388c889af2c8426b524f9f663e9c30b924ea49b4ce49269020a673002c49d92d4a6673ecc2af8fbca6633eac062800b12764cc2992d32500153eae06280a700e60dfc4a1894b2666073c1be8bd324563eac81583531fdd4cd605780daa667031403992e51286002c91f9331a5aa414a992c11115494bf638a86a4818b002c06291cf0396073c97e932525714cb639f869ca5fb01cc4a1894b02dd031606292fd26063cda97ec07312863cda971d00d090640227b2c071013d3b8e34281b8818b031477181cb03923d92925c20700593d96005895125fa4d549254ee39dc603149814ee39eca03140058111039e408c2a1834325c6023454f8ee31ed54b8e27581cf087e003c020800b0b5a4cb422e863325c64cc438a823902dd4cc6606850517fd4cb627580a72486408c0078041013e03349159307840e1a3c985802d0606051a7b2c0c5001e010400589510cc611742fa84d789d6490c34192d90aa903160078041014e002c039837f1286252c97284790c66117426b84ff0c0a0314531c1cf02df48ac81140c59f6a414c83086170ac63012007c00b014e003c98381cb0326073c0628a6302de3d940e5932589d62c84921868326234b642ac4f659dca002c007930714c6029c0c981cb039e03140b79033098a2c8490c8bee82df01cc1bf894312963cdc1be8fb500c240cc5f88bd302de3b9421b80a90076277607489dd2649031653180c51e6e4c1479740c5a65a3eb4030931108fa3b7c7b280a90072078c0748845109220fc43380c50a0a07ea988c061205a3b84988803b098a02a4062883d108603a27d6cfaf08fa3eb2996c0731286252c7728ff9015208040318fb5206610dc01d8f6b027203a4992d2d7103d4c8e2ea84e4a60f002c531800f239e4c1a990c5610ac6410298ec8e711894b5630b8bf2a39f473c039894325aa414a63ec00b0c2e24ec63e531b88ba19b42aa53119dc2078c7b3530f8cd2243a986c61720714c261c98bd2a50f4a1c811400f8016003c531930782622a92982c07312854c0634184ea801f4c04039800f260713ac3419318a603003c4a180470cc611742fa84eb0d061a7439d890ea5fb40742419020a5f73ecc2418fae801f029c00592fb00e601c40078f36a5f7011c098809e801f25440e790230396064c81d843900ca3ed47728ff91ed60d3409c80a9007208040b892cf001d4be61c9839d177d2b468fd844a913b227493340a795a2029a97ac06f03112b460378ad112864bd27b4cff3203a09148044f2f9e6211f47974ad195a2029e0378f69014d2b4656892f5814e011c02181c525d72c84921855295a3029c00a806f031201bc972800b014e0054023804125ea071404992eb247e298c56852f580de4b549758188a5db21cc11752eb838a414a95cd2b920754b562449032814f029c037800b25aa250c04f80a125c204040e1893b2042407430b848318fa157c8158883249e3fba973c58f0b322cba96dd2db10d14b963468478a5c7403c81d925b08fa2bc481952dba4ea1482568c61715a14b56053806f20464b2e0e180a0a57f1cb482e495d8e4e1cbc4ae8f38a57311f4819528f8cd21172943c7a520c1496e397905aa48717342ea84fa9d8f10641bc4c7fa50e4032613c8090149298e088811d1d8d25464a89052814f01bc005809f01424b8408081bd0262490c1038883129613ac49d868f04724c2c151871502f2496c8e78a631e6a40e482c80650cfa119446892d701d6029c01686390d42414a531c61718fa298c63f802d0196309c1729009250f157c80b525b964210fc01680cd097a117427d866d0b9a1552921c00b248613ac49d924b249a0e0c30b922b24b63fb42118c75014a49e639f86a4a4b70914804924f90d2234447385210e4e1a92925d24b249b3fdc122900ca497120c80482451fe5490e4a1922aa47f495c3028f32a457403c1228ff8a3df1a3c11c51cfa39e40e423e9030a39f1224241902ca39b148430785b2a367181496251a58692062a771c31b20bd2c5e48d800e92bb197c34e4951890640ea4a5c69508f1252608881271e55250e34384789277495c3028b16926b1264771487580c621d232dc1ff0cb5249e3d991b28a971a2c2a5491587ea4afa196c6ab0659244e3de91a492230fd48e749098e5648aa483c43f25d923f621c92e2827f04fc94748fb8f66) (ReplayFast.packedGroup 6 0x1cbc29188d081df1e9c3d2906b20de198439f869e800b002c088837f00ca147c038800f08f607f425190232066403c19690610d26220c11c930b1f6a0a8c1a4819f01de211442492d723f64b3c468817108ca0014315844e865b003c2519033001604441bf806508f619f43d1846520be418c46888e71f4e0cb492d905b098614727d3cecd06fd07f6005811120a64a1c30b8693110608e41519023201e108c0fe4f39a4ea1192433c5d30bba13ea0fecfb5033e3ca40fe886710913b3622f84ea98ff18f4376437f801e0dfc76646b18d62295e056826c86ff31fc28f8071040e002c30b837f20761a2411c930b08323e9c79c901d0846295a79cd047124a3ce27d3cc7f0016003c30b837f0b16473252bc7a70f4a40fc82190410cc23b8c3a8869f0ffe11343fe8a5686ff162c28f800f093e3e9c1bf9023036e4a1c3d3905f205a418a1bfc58b033224947da837f1f713e9e00581131e77003c04c8fbe9e733ebc0d0932116153ca603080ee9d9b3b3481d84a720713b3624e849f20a531fe007900911af127c807451f8016252428f800f11ae254679a893b894e3cda46bc00b001e11ec28f8f291e5621cc79888d70c2e4b6a46bc72f0e5a3cdc79c8f691e7521ce24f8f368a3f21cc032800b001e11ec088851f1fda3fe425384a51fee3fc430b88d70a42239447191fb24ca1194916862b1ffa3da422484c31ff5235e005872f0e5a3fec7b48ffc8a3f002c088887300ca147c007847b10d2234496b8951094e129463f886911ae21e4088900d200e185c7d584c3202224ec7dd8fa892771a04032893b05663da48094951801e11ec439800b10d2234496b811100ca254263fc2a701dd2b8632a80a9007609e4063920524cd018e153811300c602a401d84c501d62114421883f11c6031c172851c90e7003c4398ff3093e3fe2439c51f001e002c43984a7093e4c3481c8ecd001e147c43984a7093e129403792ad25d521ce007887320761274829487380c6002c088800f08f621cc30b900f1f6a0a9c0d080ef1092210c43388e303fa0bac290487382de018c00581110a3e003c23d8617201e0a9c0c5800b06920db4830867f0f4208bc82f906310e6239c290925b065a4afa49dd1a5045d147e0078099001604445708c7f094e127c7fb8ff30c2e24ec2b0855f1f4e40040e18fef0f4e147c7ff4c7f9ff22b860078ae1039e072463f849f094a4baa7b4c6830cbe1cec34f4c7f95c2073c805905295c3002c088800f013211ec0b784a7093e12947b4886915c223444738c7f0c2e4034122902098ff002c7d5893b0a42130c3938c7f048a1cb481290270cbe49c263fcc7f1ece4042570d007048a406a49dc93b15c1473e3939366a39b002c088930d01323ef649d8aaa965f2cbc7de5057a63a1472816c0c5247e2c32805c00f0132002c0888fbf8016185c4ae8aaa9f7715847dcc1a116153eb630b800a9f5721a493a851a9ecf1a149934f3d834215845414f2f88360f82291c8e70a453b362c58faf034224ec5864b2f9f723efc0628fba94c70ce42a8495d8c0a4b0228fc51f20051d5e2f785528a3f031427540a78eae1e72007c0a700e2003c38144d7814201040984169a4ea1472074c15b028d03163a888f8814f03a47958169260a3cc479480a71e4e0314007886911a2239c05181010016135c0d0851f1e69135e798800b165e15842758f350d0625748e640e982d24c14062800f014e03a47d38b0703423fdc2758b210d4a16cc39f92c881d3135c005800f014e03140b480a302024c14531886911ae21e446892d7119e47ec3408065160e13ac34189dd25b20d2411782a7202a06540d080e91ec64034001854525e6401a531c86911a2239c0518101249e147e35285b30e4e147a26bc169260a3fcc80482a7014e003c06280a302023ebc58381a109ae40e24eecbf102da2f4a0b4cf37014e03140b48fb5001e028c080903b1ff2018443488d125ae254607782a7201d147e307852082d3031400780a700e6028c0508101005e0104021816886ff414c2b1906083f740342b1901682d33ed40308b0717e227840b489dd0152065476640c5801e002c0fd80c51e5201c44a5837f1e5d031605381fb1e4e0314007800b00ce3cdc9828f311e5e1a043318921097e028c08088c90b661a9479f860f0e4e159423492750a3d07ee00781fb00e21c0e05080410262028a1bfc047014107ee00780a3020207ec1bf80c5014e002c2d9860f14c611f4381895126063fc24a8c00b08fa1a0403286a5014604049819007054e03bc4a892d711a221cc234816d045d2486023886f8cc61172381c0650d4a1c9c7d68fa7008e198c98c868108ba232434184bf1f7a3ee428f82b311c621bc9328921045e11a43c3870294c7003c06281fb014e028c080837f1f5e3fcc80482a709af018435287270b66183c00584d712a206547b38545205a130c81e87412085254657f88758e2a13aa0fdc37f0016029c00780c52456408c7da80a302023fe44a880612572150c0fd8ee515e2403c81d82a701de416c96b887511a221cc82e8469045e15941a48a6320c107ee03092b9015203a442488670b6615143078f6b032a078c0fd4a638d16402c1d885450f3a1d641a249518d0240ea1bfc00f014e01cc1bf894325ca11e433a8fb500c20284051804102023fe477280a920ba)))) (q (q (ReplayFast.packedGroup 6 0x3c8c08f81511fd6455c21b803b098a2c8c44e8f5b0152018440b807300e245ac85b847d00c5205e0a88feb1e4600244b79137039e441c2bd80a11f46011409c906703fe09cc40b883d018d2276004896f226e073c0a88feb00da15ec0508fa3008a065444e906696472c5c00441518012054458bc4a723250546004910725c201140a890668ea707143a9496fa20e25bc125906692df464c8838e271c4625bc12290b6956719bc1104a838d124b62004c009232526062e1858280730ffc8ee4009807200248338665093e1a1c35148c381aa032244ac16123690d2e0bd81468073464c8b5918d0072120c8c040399c46389c004906712de42dc022866504420d2c01c910711863d6c036812901422254791834b22d60024833918d066a070c7d18feb0b0a078c2b08b78918745ac7118e270012419c4b790b70d0201141a580390202463488382a7118609147f5913712eb01bc965496f808a01c440f46598cca087a1a5d16b069600e4047800920ce01148838e271c4612a440f8665216e088432c8895848a44da32cc34b22ae11ec004906708660cd48cf8fa30cb200f444a4009a20e00240a88fea889f14949534009801246340b391810696464c49085f5089e120c8b58b2f2609113e92b92d4869712948c940e78bea243a004c34b1fd646348ab81a1220e08fc85b807123261a24985834904720a8c01f865d041a00e48c0848900123d6c0948f230536032444e8273098a02646124009a31a12240d0803902020024460844e8013018442192ef0012039a49dc5ef0aa624a62e68620913b455c10691071e460a6c0648273098a2c521a5c151220d00e601c806f220e389c711815120ce01145919137048a24a20a8c23f0496464c85b9047226d00e601c8f23008205448b580731276464a0a8c151231a3d6c44e918082a300e479180411fd64634883806d013e026c23d834b216e019c0a8916b0ac21a0423388cf23f6091489b81c91f4608fc8339193086612948cf92fd22ad0d2e03680391e46010404d80ab040e0d2c8b584410d2a2c7c016823908320c0c1bd81c912d714a40a3434b80da147c8ce80391e46010404f847b1fd646347138e2300d2158433c8467119e47ec8c984a5103e455c833865d007e499c25f929281871a0c9964039a31a00e47ad80c3069521ce022829a869701b405a9107013e011c022915720ce0a6c139887302362aca061c0c322d6054624f9192818746347f580c308be15842c29193016a12948ab91810192131456b40c38236441a01cc0c31fd6054404b809112d63e8c09c8039069525ae8838e271c46072489b824b048a419c494d193103e42da1a5c091220e0414054834b1f46078c543481f8d1219949858239044224ac10f434b8326018488381c9226e25ac4b78245103a464c85b88530d1224a498541518186441c0828feb231a05448b585851e79066e338822082a302d424c9157230203242628aa68187441c08280b51fd6463406181510b0a01cc04e80450086419c14d8fa304e6066c53c4151954a166c2c98a828187441c08280b501863e8c02181c9226e108c551815104ef0fec2158271879e0a720a8d107020a3fac2118aa302a2419c7108e25153609dc138834b23c2086a1a5c405082a104c20b8a9d15422ac4155834b115e1f720a8c105016a0834139829b1535030e0c99107020a02a47f58061016a04e401c81e302a2419c14d81ff04e625d40619203103d05467f58139231a011404f807322d616140a884390ac2260458b4b2f8c124902591c06f0386026a52bc04504352546304934a9277127c04f489d8c2e04442c5845f1f792256997844e9127004c07f48738912460242ac1292551212601f844e9037205440584270fe9161e34a80f90471150690c84b50b8613e211ec2c10d1e08f228fc2c123dd14062978759028d0cce2a08500800b00140d3c9490015003e0348586800b001428f800f08f62124798885510e63c9c03488931e6a15840d389251e7e23f446992cf09d633b467580710d1e08ec9858349001a3c94021833303422c8a0d3c00510923cc44398f2711263cd42b0851f10aa3cb40d384eb1e5a01c434782391e560afc79b889510362cd244ac73f1e81224e0078005127521ce002851f001e25444418f3f1e6e411c3d28f2c90ab003c0028f3b12a1212e1d5842a9093003c00288728f471abc52b4783882610b2315c03b098a0dfa291c88911290dfe28e88e511c647ec932889c865b0bf419e43058d2608e2135c54f067d07f618291f882ef09ac32741718b9a175427f4169828e00b2002c51f000a24941bf80650016003c23d8169094e411c0b888d108ca118c3c193330ac241620b8c0710d1208e41518111112505a6005851f000a24941bf806500e2003c23d8ecd0d1e481c98582a306d205a423284630f0641820b4c11111a24b5c7948fb481df070c42a400580160dfc28f8071001e11ec0888005094e1a24252823926160a8c1a480ef0efa220c76686f91ed205a4818900d1f66415479484c30e5e210c471851c82d30444032861702d2401480d90250986212a0b4c0650f4e06dc59785611e52215c0bb40ef801e11ec28f837f000a129c2528689001604440328fa71ed203bc8189059201a415433e84c30e5e05a423240ef9ed2185c077902b200a406c81292ff0986) (q (ReplayFast.packedGroup 6 0x2fcc0f88b42a3431e2c3c8916b8dba1b44327512d812604d285bc40b13bf180496a49dd872e49b2195c9df17f22f841fd8b4306562fcc0f58b0710962f4c20785ff0bce1e043ef895f235e27745fa89e3075a42dc5e18bb123ae40ac4028bf693c702942158805079a2fdc45f9341209127761958bf313be2fe45f083fb168607ac583884b17a617fc39389dd082a2ec437d90b70d4a278a85bc40f07060eb49268bc293bb2f845a189df17f20cac5f981eb160e07bc55287270bfe0fec4258bd3081e1e043ef8961114a257c3da81dd085647841c18bc30d4a0fbc179882106ae4ddc12d822526f1212e209884a8657277c5fc8be107f60cac5fb8807234217cc5fa87d30ebe27745e98e15882610c24eed27717621bec89b87810fba258441680a507061eaa195cbe126d22d0c2f683f713be2fe41fd832b238610ac6138bb1226e104c5fa86fb17a61e043ee895f235e1f1c35a916b01aa09da195cbe1168617b41c1832b17a60e9c5e18767117e254c41687b10b164a5a195c9dd17ea0e0c5f08b4313be2fe49b4912d160e103c3c090b717861a949ba842726ee4dec112832b124a05d403b813286570e0c70b8e1523920bc419583571f3a22840d69370a6f7098c9bcc0f905854dde5d882db044e440c427907aa6eb49dc88282db176127761c18be11686277c5fc912d160e0fec40492770862189c5d891370826162c5e98781044e4dcc1ae859f13b94dce4509371927a1eba85bc5ed216d4dbe3b39304a25b44b45fa936b901216b4313536993be2fe45a18be107f62a940f38b07225a2fd44048c2724ee3cec5d88bd305b21e041139365a21e213c842512d8bda0fec89691c308562ec489b83cd08261bec5e987810fba257c8d7904923ae4d063af9207178544b61c183ab075a2f4c5e187810ece3fac45f49e38692089c1c9908b25fa44b24efcbe107f6277c81c8bf293bf2f8420b8b4307f6278c4ef860f03d607bc2f38b07154a2144218842b23c21fec1c18bc317ee1d9c45f8953105a4d043d5858b0b1e1df45f8860b0a4a206c2bf858309ea070c0bf817b266204aa9b0cfa320162f4a8c6c9330e6a16ec8c6892ea6b3255441792aca6af18644708944a69b1bec49353478bfe402a9a0c3830f614cfe20191a0a6630344998533d84c603e4391841d05914ce61cb82eb08494cce37d87e0a663032c016532d81e602ca992c5cf09cd4c8631386210c0e20328ead1d50f894c7635e8fbd884a47143e344cb9f7a132a986c6070ff2188a983c16703a54c1617992b987e24ae28d0c5f323414c0e336845ca60308dc822871d09d54bf63478236a5f71c4c20e82c500ee0b22977c7810fbe40b43d552ed8be64732975c71505894b8e121907aa5b708c407a82c2a343200c8d052d58efe1f7a965c94d117d4afe16d9104a5730c8c44d89530f894ab61768738a54f46c43e05287882e0fec3fd8430a4ef0fec81552738a4a160292dd04902c21d7c1a0524f844e0d5a926c2f30f02089c1ab88a512c2402a91fd1e1245b05841e68340a457169c92b520782c20d02902c5ef239b16b492b51b780ee00b28d5c6fb1265469630285ef0c490a961528356a3431b848fe519f92ae238430c519d8dc6464e06a829c926724cc3f0518d91ba13428c0cb4317c207a4583516b97ea1af45f751578d7e23dc95e827ea26f10445d8510787fa40aa85bc2f307e21d9c45f814d23d20c8a835c95f235e22fa833c34520870f5414c5041879e0a6281fc0b503c940e620b880108612e463638b90a0631eb4816c82d12c140ae20a8430a04f1054164501d8f0e1f7a805c40f20031e043ef4ff38c063fca7fed05b258e3c7a7f9c59f0c453fc634482369fd71eac41689529f7f011405048ef91de25927dec8b112ad3eee337821c9f73475c3b38fb592a63ebe41687b09f4f199c3bd86450dd93e8e20983a723553d6e027821a9e83199410e4f3d843a086c319801104713cee20983ab085d3cde0de92ac9e631994796c045043d3c9e792849f03020282792c49f26093c8e03a91b69d9b04f42c1423d80ee08f2711c50f1c45147e03b851e9d8319c4029821e9c4f012c10f4e23a65e499a0a8c49b0d4900260048ec102a2441c7119193049a389a676c04f19d9212632e88489c4f419c332927095c72b4c2358ae29c4b104c8f04e2382a2464c39f91a08adf15bc2b585de892713bc2494e2191ce20e2676c66519d70cd41104b798cba499a59ac4b70d652cbe17e837a907b198c25086a2902f1a1c24b92d882a346740048ec102a2464c41e8b2f1e46012c40b4b2fa32600bc0048ec1220e091c128824d022e42dc89b9067208e014c0278feb22ae3e8c02d8197011620e4473918100123b0408b872d098a1472591c68709361a8a58bc6890d4520f641e916b00123b0499b9157091646024b7c6950471227633c805f006204640318464907b00247608485230105460048ec102a2205e833824d220d05460048ec1102e44dc0a890b7048e441a40bc0091d8209448834151a33a441c8c080091d82389c71181252326199440f90470442015c03f80771fd60cd48b58f5b1f4612140198197245a018e939808a8013002458b8063008200244b79137039e441c050807300e201b485b823f20ce464c33293010d45018e8c0800912de44dc0e78063008e128c93b4063a20e) (ReplayFast.packedGroup 6 0x11dc962539387fa47f29c8c3f9075a10ba9c7c07704694e3616a825d0d824e260608282a70f097411382b6a70b2c7c275538383020dea77ec2e517f2086c963804f1dfa078c7bc537f85ca44129bdc4170ff610ba9b2c3ab25154d861f6820f073a0c9a499c50b126547b6335821ea3d310548f05181900e47f28abc6a522e915c631f85709ffb17a43e34bf985ca47b25fbc7b50f020bcc45787de97eb08c41d84bd3900246925e1c94120912ec603d823493c7406488485b98cd60872195c227056903b619580ed074a2c1a076c5b917ea46045f080ed26d62fca076c32b0b722fd40768bf723022f842f28383014a1ffc5fc85ff073a2f0c1fc936112be46bc4f1483386220792195d1e912a6226c4a691ad065646045f080ed17ee16e45fa883317622fcc8ab87ff17f217fc5ce8b071ffa402c5e9841307ea10ac8f083c51786083c3b3832107761f7c3be877f06f606045f851e98b722fd48c08be106562e740768bf710662c1c5d88bf31ffa179445f8bc307f2278e4f18b42a2af0cac5ce918117c203b45fb8833160e16e45fa8bb117e602947fec5e507ea0eb41d58bc317a60bcc1078767117e2fbe8f4832097632c1c5ce83f51012309c1d683ab17862f4c179820f0ece0c8444b889b235a254c9bd8bef0be22ec43128bf90bf6402a419c5b917ea46045f088332706309c5f94ff3a6f6253c0f24bb18be22b02419c32b173a03b45fb918117c220cc5e983a71ffa2f0c44d876712a641245a14833a3022f842dc8bf51fe60cac5ce80ed17ee0fd48ab883317860fe45d88809270d2ec68158bb1044e0b3c9b24833a6fe1d9c1798832a2af1df43c2878117e22fe430584170ffe1fc27fec3f5074e455c5e1937f0ece0c9a7f9c5990b2a2fcc5f888090bc317bc7f945b986562e740768bf707ea46045f086bf1ffa0e0c2dc8bf9270a2f0c1d683a70bc22c1c5e98bf30f024e2441687af0b2a48845f8538992c2254c80585b50f8d4e161c187c38d7e0fd43b387c312a6255444d888926e94dfe0a68b428b7316e45f985e1178603b45fb8ffd06562e7435f83f50bca1f1c4aa888912a6226c1c1876726e94df626885bb0c314dd6172820f04fe44de1df83208bc346045f08ffd075a4e122dcd18117c203b45fb8ffd0656178440085b9178640061fc902a8b7346045f085b90df203b45fb832b173a1afc1fa876705ca40043e145e1973a44dc5fc86bf07ea4dd43e385e10bca2fcc4bec80112f94dd65d8937d127e44dc5fc86bf07ea097416a8955111209fc20b8383041e40045e186f9075a16e45838bf30c1a16643fa877d0f5d455e1d39374a26f2ec416a86bf07ea44dc37d937d12be1f842da90010f8d3ff60768bf706562e748c08be11ffa10ac20a8413082e2f4c5fc915712be4df68d788f71685455e3c0937c9ffb46045f080ed17ee0cac5ce86bf07ea0fe45a18bc311ee255444482e5041e3ff48ab8287154a097405a8d3f17614df65d8913726ef1bec3ee530985e60e2c190500192aa20bc3994ffd841e2d0c35f83f511ee02e49bb40ed86562e7407683f3168503b68c08be107fa0cac5ce8ffd100e20145f98bf527062c1c0768bc3075a4df43528fa326124312076c0ed23022f847fe880717e64e0c58385f9065640029bec2d5085610545d85001861620145fa87fb07fa2e7435282e5073a083c800902325e70874337866b0fad40065fc83ab201e2f4c10e87810c6e18cc3cc91029ffb03b48c08be107fa0cac5ce91cb0dbe1b947fe8bf327062c1c8008bf9082e10bc1d686a5043a2f0c1079062a00346045f083fd01da3ff45f99383160e3cec5e985f926fe3ff45f985ff01da46045f083fd0bf21f4c3af840f07164bba7fec0ed0bf24b22076d18117de03b45f98be11e7f201c259c5f3259103b65a180ed12be0cac5ce918117c20ff40f58b0709662ec479f8f3b17a61034218841717f217fc8004f3f976220143fd8bf517f21b0428582d50df617fc89b893289670ff481587fb10962fe49a38bd281db0cac5ce938923022f841fe885d23ee23749be8807100a1fec5f98bf517f2178c360850b099e134422384b327162ec420a8ffd271a17dc5a181ef03ca07ac5528149007a4bcc58380f90ab2155c460842b1096478429281cf10862f4c3cd8bc3025603b49638781063a3cfa9c6c32b173a4e249be918117c2201c5f985e3100a2fd4360850b11ba47dc9c58bb11ffa133c22387fb10ba46045f08bf907fa17dc5a181e503d605245838559109614945e9879b0d4a1e048cb4ffda3022f844038bf3100a1f2c5a1918117c210541958b9d03d62c1c8f08bc30d4a083c7fe538b84ba0b54141537da3022f841fe937d270317dc3e9537d86562e748c08be107fa029444c875f26fa2c1c9c085f3270f4e0c5f9538186562e748c08be107fa4e049c38bf2a71303045a153878ebe22648c08be106562e74052937d270b2c1c9c1c1eb16854e063af889910ba0ff44038b43018217ac0f280a526fa2c1c0a6937f81c62f0a9bec3831e760eb45e98bc305e6083c190537b8d8e17a43e453798bd223ea96ac4b509c546068c092d4a6ef4af414351cd8e2a03e427f51818bde47342109180a6eb083c5e1534190064b22195c32b08424d048c0483386461eb44198946a65b12f4996537182c207429b4c23125614d06902832b25ab))) (q (ReplayFast.packedGroup 6 0x139c65684c7023e2ada48ec81704f2011c0218ae1123a341c08d81e31512024c574823f049606546b08da51b8e411c68e4ae18b96177402384e90086011413c84c9249633f4685872f185a08fc67f868f18f9205e64780470086337c341881715c2129c96c4ae18b9617642a948a7a0ae499a1a3c347035e2b8466f868319be283400b801907920f6c14e83d1048e09341288ccb19922c5411c8665114d2b86123851f1995244e1268d42868f17742e584e7068e045c13c808307920f6c14e8913156f04d455a4913898e37b21a3c24d068d205e2e585d90ab10d1e1a3808327a628341e483db053a077c2e585d903c248a4027866504a2205c36d8558902f091c6ae434784a206bc341811704f2283400b801907920f6c14e83d10a3e08e440b8665068e229e322844c902f147c04183c907b60a742ee85cb09ce04bc00584c715690d1e28f86830032077c0f092290cca4a041098cf11b4a13244538ae084270f5c2ec8175102d06be506801700320f241ed829d0bba174c1e885cb07ae17644898213058a0d1c1268251162a06bc6a58e0f156e36da58ac3d70bb2332466f8cd3156f19943448175156d06be2e585dd141a174c2ec891307b60f4410982c5068e093412881af09d20b241e4829d022e36fc13c80f915692ade32788178db61d720d7c01700320f5c2ec805300a233246a18d3119fa1a243318175035e193c3ae92d9102e11ec69d889d00150d1e1ed83d104260b142e585d30bba17644898a0d002e00641eb8347156e111c48e824b19663284344866302ea193c3ae881709f12ade1a38c8f04f20f241ed829d07a2084c16485dd0b9613a465284c901f2247c55a434787b60f4410982c901f2283402293d10b96177402384e907920f6c14e83d104260b1458a85d30bb2306448e8cd50496371c6d28925208e0d1c6e88d1d1b86160c2b18b53185202ec55b4c19941a01149e88047005e1cac6df86550d5237d43654b158bba172c6728cbb04f2011c02184e91b9e344c264924a923f323c08f8cac923b24740298047192d247665280451a6d20a61b492d2835f077c0c981af032e34c468c8369030d084e48e821310524f4c11c86891a8520a6109891d27a6093411c86891965084e48e8213199208fc90f42138b961774506804709d20f241ed829d123a35d49e880470e56084c69b84c9183230b4154935f1a51084e023823f0426132470e4213847e195c021872b0d5200bc60c8b510d9630b416c891f156a20a4049935f04262c540a68cfe9aeb352c11f8d74923b28341e483db053a17740ef85cb03c248a402784e9123a373c6728d13099209e4925c1e316a135d66ba923d1c1d24762e585dd03c2077c91484e9141a011401783c907b60a7448e8c8f048e487e66582390d12337a48ec72b04f2492c264865512123064616891d0552487c933935f1936122c6b3535f84721a243a3524b994a091c70ecd6104721a246e34df5923a362e90f8450941b0f241ed829d279e4d7c1e483db053a077c1e881e11b164f849e88a0d058a081c4e2802c942b093465b4a0da7a228540ef81e1141a4f746fa8e1d055235c47fac2071fe937d65068a150bba077c2e981e1098e37d427c82a90882492c6b353dd941a077c0f08ce319ca0aa46658207005a10fc6df53d1a7ba4f4467153e18bba172c27353dd84e609e46a34d8b87920f6c14e85dd0b9636546c58ccea6bf0f241ed829d0bba172c9af8d95199e4f746c5c4e71a5a09ec50a84c71b154f7e1218c9ca7bb0f241ed829d279d4f6e2e993d7888213ea9e7c1df03c24f5a9afd3cf07920f6c14e935f0bba172c27393db199608fc664865919bd4f6e0ef81e104f228546df84c72452359c9ecc23f0015206623d8818a7af087c1028639005928560ef81e1142a285c0164dbf9b7e131c2618cd49b7f33642648dbea7ab33ec25293d3a7a608fc1268c9aa7a734a41238c96a79f0f241ed829d26be077c0f08d71279e00b410293d2a79f0f241ed829d26be35c49e793d3847e351a9afc5dd03be172c0f08207005a10fc31c84e926be338c9e9821f1a8d4f4e21f8dcb04e6285c2628df0a6bf172c2ee843f09d24f4c13a8a1727aa337c2e585dd087e13a413a8a1727aa18e49af8ce8a7ab10fc26484c71b7d4f4e31c843f27a609e450b84c9043e34da9e9c21f199128360ef81e1141a282c01653d184ea33229e7c639043d038e2fb840101c54f160fc93c48db70cdc10e46cf8d9e1b6c32751a78412081c16142878dbe17e429285a108a60a1c2a891a724a122a62ff87b503ba179c45453cd84d20b229e5c43f0886138a238c6d90d9a193a1dcc76f0eea193a143c69908e212a2140c28707720a02438c60910e2140a9e4c5ff17d94f1e55193c583de2d029e1d1451d4e12048ac53c188fa122c74853bf81ee11dc27553bd92c24eee41687aea77303d409953b7878e4ed29d9c3e705a24eca165c723058f0b2c1e782c6a76b03e438a82c891f7178c8cf88faa767097414153b18dbe138a9d7c7fd27531c4c9d453ad8efa0de29c1c79327054eae0bf81d8a75310743f944d1818213429d3c5f30c0e1fe431253418be64d029d2c2e108494e8e4048626a30317cc8c053a18df2089420a82c4a73f1a4c11b539d8bca22fa9cdc95f235e496a48ac25d05a624529ccc52d028d4e5e3528bf8a72b) (q (ReplayFast.packedGroup 6 0x1c67b8b2b123a26dc65b41538ece054a595cd7100ee00ba48ec00719ee02d448e40078bba02d45958cb70ba6039427d8073000d2cae07285dd016a174c58b925f005d2c5e6b889b7848e365248ec06d000d048658b891c822b048408a89b6962b17b41fb87c6936f00bc03c8b149317077c0f080ed012a02640168b2b1366262c0fb89b69657275c591c1e9131925be03f896e95c7222445c412182420456571873b005e17742e98b23022a497c48f4b238bba174c9304b17950e07c45554ae38e7600bc03b806d022a247e6b682471b2104862ee85d309fd04560178011022a324403b8cb307920f6c48f829d0242327248fccb3005e045464880790db5048632c93d2822b00bc0908ca9193a01fc64d82a707a203941ed82c30229048622f80e510cd0456072810302562a72081c02f0242333c08a8103193a01b467741218242046c0878c8f00da331248ed3c7158d246607681179b8e045c6ee411f8c7218ec016411788fe3802017c007023e00bc7b48dec805f001c08b85dd0b9600bc1038ad109ca047c7b4851f123a24641ed81df079207846e384c510ce1104016804500860a5c6a18d0d04e6492a48cc11f123e001a414d3d70059047e4148ded005e045c10385dd03be174c0f0811f008a2b8a08fc91d005e045c41489190bba172c1038ad109ca0f6c1e483d1052e2c544b782c919be371c07c811e95c700b456fc44109f12466137891915af01149e7491999be09cc6a148298bba00bc08b80070ba6197c3448ad709f1045e08b891d19f620a4003891d005e045c67d89190cbe2c5456bc49f0d452b460ef81e1087e011c0164a8388fa371a414c00707920f6c08b8297005e197c48c8b2b0e7649f44bb4117822e07840ef92290bba172c272802f123a001c41481e103be0814022802d088217742e984f9123f3da466f482983c2077c1028045005a48a43358a831ac201142e585d9105210cc11083350ab120a61228da4822f359c017891d03be172c2ec81e1047e09146f6800b1b5648a467684330ab100be48e802f022e001c36dc5dd0ba6161e7b484f8834b1cb428e41178bba077c2e581e119be32cc6f68ddd0062045c242805f034a161c1398d43040a48a427284ad1b8e297c016804f1a1a2b4441b808b048e09440c981971ada20a46d7458799be32cc6f68ddd022e069402f8485006217740ef85cb03c209346a18205245213942568dc716ee309452f802d009e08546868c59029a1b6a0d2c1df03c213146148dc6805f24740ef81e1034a32cc614891d034a37b42c38e0f0e5a32cc08b8cdf03c2077c2208b17040e00b40178dc7091613141268d43009e343456b891f1a412b5e0cc8c2c923f016c0cb8c948db71b6c0454587923a069465981171bda337c0f081df08822c5c103802d0bba172c2c384e51b8e13141268d43009e343428f812f03c62a422c3c0070d5606940f081df08822c5c103802d07b60f243349229052e116c378873d1c3106960038f69000e197c0f081df08822c5c103802d005e1a5448e85dd07b6174c1e885cb0bb24cdc2728c7d033225bc59181750592160c4a18587123e045c0d2869f0e8237f20d2c47b034a373c6e18dd11a3a1cb42b18ae30e82374a0d2c5d30bb2160c1e887f5034a337470384c515ad069623d83d10ba61fd456f8ce71c523494262872d00b6069464ac51d1c42022a56fc47b15ae13146728cc70e5a158c571874119d12b5e56b877f15bd247e2e985d90b0617742e584e5191e32b46528c95123e32c465f84c50ac62b5a63ec91d000e31f465d874104a236e265dcb170d2a4c9c0034c7d800e197c58b869518fa1a7a650c2970de5325e464858298fb1d046604b17992e326c58b80070cbe24740ef85cb0bb2078412293d318fa328264bc007162e197c48e81df0b9617640f0824704a24f4c6ae8c7da45233b45918552985b09446d7482990523482614d22912252c5e6598b171239306690686ee96a71a2434f4b17848e35b208bc125022e336258ac5dd0ba613e2531c6ab2501247648e8d9091fb172c2ec855303be172c2ec8a6302c9018e03188fc95c3077c2ba8188956f085414b4a8983be078432592ae950713144f34a0d83be07849a2491d800e246432f8105820a1a7a48cc5dd0ba62356341868709f121de23e80ec902f18f437a46db95a220da234c65f0d45113643b88d508d106be24780ec820b1d046d04007941a04140038d8300a6011c6968c9d035e090c6c88d590cc6128458b41af808e32740298d2d00a2172c2ec84570aaa090c6c88a831ab1001e0828ccf1b2a28341e483db053a172c2ec84470caa13240d7827b1a5a013c2a9804f088e172c2ec8007043a19bc2ac4007808a327410c8007090236445918d86800f013c6818045193a00bc93388c51196480c41d844d022a022c0038918889b013c681804503523272109c66f0db506be2e585dd088e13a40828ccf1b2a0f241ed829d09922e7a08fc11f098a2ad2082c1af07920f6c14e8a0d020a372c1098cb7008a010c68893d10b9617742748ce31be213149254347839e2332109c1af07920f6c14e8a0d002e0064705824d1a8e19942ee83db07a2091c1288d711b661a2411c82130c9e1acc28f844c820b014c0238a151a8d031e0548105018d06be1e483db053a28340d78347102e09e42ee85cb123a) (ReplayFast.packedGroup 6 0x193a6d5c5f508a633cc2a84da582c2346267fc79119fd36862fa84e29b2b175427c4d87858a35b416444b7896e12e41364d838d221e724dbc5cb0bba26dc2734177a3be05dc1f04d75880e2f626b8c04b0cb135762048d5c9adb01dc9854d678e22183420d91a10fe935860b083b29abb101c61f4d5586020f826a5c6370c661e726a3c3e123be099c3274adf88862b7a689c3ff1a25350e10b829a9a7718343f64d37844e4212698c071046934a613183ff0152474414b4d25877e0ada690c45309c5347610a829a9a33114c2d785569a270a64688c32907c1342e19a829a9a0f1c7c3274cff8f16193a59ac267166933f644493b299ef1af428791b119e133ce2ea84e299e31af47fe4cef84c646a2673cec1043e01142584ce588de13aa671c3d5053d1c1e383870d0c9d337e30484fe99bb0ffc10b8cd984c60a6266ac7090e1e193a669c5151c45333e20792ee8c5711f43154ccb88224cca649c4b5192530963318c24942b017c50a4cc988364e0a3e1c39d0f852276242889c998f165c97342fb84060bea64ac40f19293316302934a991f18146474cc18be2243a5bcc03f16f12b8603e8ae0997f0ff49bd4cbb891a4c4a65bc06f1e6d32c62f9930c995b0fac8e34c29888230a2654c3fd230124862528920929701fc4a54ca580a6482264ed13704f9326e81b8af1052d325e20081610eee0d0264ac6012039324e98784e4992320540c74c8f8be2187a1a8d1ad0fc21f742df8351108d31f616e926c985b20149004ad7858a0b2405591b692730ffc821833e91ab235427f49138dd6472a46ad2a900f213e21aec41d0e261fba1adc35d07760d6a422cf250c12127c49085f50a4a13f241fc5f5096a113a082c1df03c2041240ec04d01c11b4603a81908c5f01b463e419781aa1bb209cc5890c4a16ca090c6e301b504560108938821707c45734105840a012c01640c78ba60f441eb85d90eba1f2c3f840a9800e00c608280a9123e031c0c4802f00fe041405480c7031200bc48f80770061031e4898d90806302a42ee85d30062140a054c105024232ca018c6ab020a0f5c2ec891f0d1e045482686d1049a37746798d211a8610e402f810b0cd606240178cdf0042004401880a92502088410f8335066e09bc686875d032e04e442782a301d6211496b883f103a234441c80c70c5e285404584bf1b8e11ec81b46d1820a364208acc2d1b210416368865f020a062408a93628da317742e988d507ae17640828189005e004432c865f04420084102869f0da2193c3b8875c8313012c0c4410582422a0c344810515123302082c121150604143448d551513197c98f41058d12197c126810495074f4c6ac93df1a59262e0278556923332cc6b682431a8520a66ee84811b8d1c065418dec8b0f06040ea4121991e04820c4c66b0526087a090c18907a2161c1e4842b07b6174c2e583d7005e010456b8a0d15120484050809b08f631f441486250c42129c2d29255261608e41bd8701059120a636d898a824300bc020811f141a2b5c1e88587079210ac2ee81df0ba6078448c802d040e495441484a7024124661e88587079210ac2ee85d30882324c64b897083130f442c383c90856077c0f0806f005e010456b8c9524aa081c4418ad1005a11040c481c5123232420c4c44100de077c2e985d9031202842bf85a50db524660e2809912313256037802f008217740ef85d3192a061c04d8f27192f31f427d4c9580de00bc020811f141a0f442c383c9085617742e981c5024220a604f86a118fa1cec27f46db93b626ac0f889f48243077c2e985cb03c20264310812113e227d401645878ba6176441481cf0386323c36d820702ea2b442c18587192a252c48c4c95840e077c0f08099012e2834016930b075625c4649c9db03da26aa090d3c50241161e0e785d3038617640ba85830bba3c942c346db9052070c0e785d30bb21b6c649865f093e325c7924c938db620a40e781c90b9617647008553191e20a40e785d30b962b4424c862101da165c4f846db991e077c0f086db192648a492a4c93991e20a40e7886718fa1b6c648c4a9013e03b4023811698fb04a40174ad785262b5a541ca831bb931660f98a76905320a40088041005d23f63148a76823f077c0f0811e9053323c63e8c590142026c01781291052495425388fc905317740ef85d303c2081c4144c7d98b2323c0508ad1040e31f2647c5dd0ba6498a63ec4a527aa364262cc5dd0ba619ac10f829324c600ba595c3db0792078406d80df00960a6250ac48108c9247624080ec800f17742e98a1509f6001c6718b2b009a10fc48e8d47185235c411f8d949853077c0f0820700fe00b2612c49701852dde02480e0965724742e585dd09c6001c6718b77165632da5bbc3db07920784020829901c12cae48e8d47049a365258bc299136d28566ca891d1a8e001c67183db07920a644db8129142926de2ee85cb03c2037c06c804d09c524760038ce30bba077c2e581e1009624746b889b72452138c9488d95165604a458b4b2b800e338c0f0804b0bba077c4db820527b600b24dbc9b70bba174c27d8d9500da32dc48e82471ae12c5e1238cb6936f01cc65b8b17123b17742e98c93000e338c02582050bba077c2e981e1005a110427d800719c6078402585dd03be081401684410ba6147c27c4007816a))))) (q (q (q (ReplayFast.packedGroup 6 0x53f636a86e719fd1d563aa877aa9f718343278cff0e3a1fd23adc75b0a5a0c22a7cc4030dd6524c81754f78dc2524c3e854cba9ee532c62b54f787320e2c63154f585e60c82799c5c31e6553ce3dd830707c153c61eb91f8a9df17dc8fe54ed901649daa63c6e1100a531aa6ec2f329b953ae3db85f70a4a168c2498580a9d3168c2aa54e787e233c2a60c3bf05e25302a72c04101b5538e3198724829f05b40a754e186060deaa53c0b5041a257ca538296a9bf0fec21854dd8f6a1e0415754dba35a277aa6cc79302a9535e35a8732a9ab1ad43af87d6a9a71d443cc54d18d6a4e4a9a2c41b26891d8e3b187690c61533e343864ea99b0f141bd54cb871e3152a64d1ad1995148e18b830f0a4609f2a61c3ed29854e063af9380a98f17dc9c943c191360f02628d439187e103c6284311862209f2a62c5290a4e0c22a61c85b10c2211c4448826a9830de411282b6904f0efc186827c829f103c3c3929b1929052e0a5814f104d30663338c18a97f18340c0879325e152f611882c2a9770c0c1f054b984c64774a5bc299296b012ca59c665044152c68eb8bc8a95f25348eb513b8df644eaa56d1d7295747944ef54a98cc21a7c31f877aa94f096c41054a58cca0a6aa51c82f0e6d52860c0860925e1527e0218164a93b083435a8298a93718cc3bd5499a73e4bf43fa419b80a6066aa4bc6610ef552562f692b8a9270a7414c949180962acaa47c7772909504e02580490679321e643941318e1321e3c08785190d52363fd818ea91712ac258846d0d3d522620a8c2c9a0f0f9c13f47198e32341aa43c3e705055216200944b0fad221e4438284a907009c00c80d8a9031a6423684ac89d317d427485d50ab151fea36804506792de623d8b7899031c549a545b78d8e32022b4c5b70ad151f63328661068551ee0b68c04a70b4e1416354798c8a18f43ce54778b421494a3ac4532415086610c8342a8e71a4c3ce54718412081c162545d81f65172a37c60b0fe951b619e944f043d51ae95e8284a62b1ef498a54698e361c8432754678a4a1684a32c5f508a61542a31c65f0d3e518631e86eea8bf50c403d82c2a8bb0b1c9e68231005935563dd8d54a8b701240258342a86350c416454598d1e4c2a913c5f5244d515e25a925291df17e436f890e8acf23bc2b354558a5a177aa29c20504160cfaa28d1e527e5389ea278e270679513e19e866f068151361fa8283257a1f22a25c33f0cd6373a25bc4b707c151262fb86df0fad46362f580bb23190d46208888d06a1511e03a8186855f10348d688a1055e211aa22c15b068150d620b9434a887097413e501d881a4072a20c4170ffe4e428ddc6fb082246ec665543f89862de2a1ec4110df60ae2a1dc4b51b414fde9fb827ca87310342088c709e4f089c793543788223042a1ac7ff24a950163419404a31b143c16f84110df64632971d00f25c63a0aa19d2fd21094fde10693f6a8631c8498582c2a6d305f49b4432f87aa0cbc14c542f8f021eb2a16c7b707fe344c14c85cb066e1f5a989c40d262550ae7469085048640629f3c3ff042a4f9aa14c68f0e49509e1ff87750dce1f42a12c8050149508e40280e2a7df1a149f78798a8430b641768c4ca83f0944123908aa83b0914734541b88da13aaa0cd16b282f36e4327541590160292a09c77f18d1504639181550d26361aa07c2fd06ed04860908296a81b010404d50cd8f0a4332a05c4b50a0550266c08d5b0492327aa03d2710d3e501634287f4a807089c1c99070a80311ac9ffc60909f14ff6113839120e14fee1ea8296a603182498053f98d3e49c434287eea7ef052419e53f58a2a1cda9f9c41113bd4fc6342879d27df18dc34f53ed84ce36e29f5c2270722399a9f4c06f03194f9e0208296a7cb085c49c4f2787263c9a9f1d2fd273e1fba9f0c2c905861a3c9efc0712615334e32e803f19a536ce20e8db2a7bb3a346989084a7b7180466553d78d6a139a66ec6dd19b94f4e388874aa7a30f5419e53c78c0230129c1c60908361e4c9995377a5fa4dda9bdc5e9098e1f1a438c07b10e14dde822938f09d547468e88c6ea6bf0fac3e253458f261fd2999c7110fe94c962df87de96ab0fa41f38b54a63f17dc3eb53138f024dda157c2af0fb94c3e1e68c9699c70ffc671833c8b0f0ea42c34db38e3e1c646d9530d8dc60a6a980cd950b014bbe25d87170d654b9e23584aaa5af0ea417e8c96a55f474c21a527d8fae1d7c3d552038bee10049014d198eee3462930c777205d497e20d92558e22410a925c60d2695487e36f91caa41b1fdc071520988021b7c2fc92038eee1f5a8e8c227189d47260268552a38f11ac27551b7841636da8d8c4c9222546862e1932486a30d4415b518180da027a89bc6bf04ba09fa15ac8a1111a089c1c682b4a08718343f94935926a154a80ec2f1108d0abe1df82af06ad03ee07e80fa9ffb077c17f91c89e8f16a40ec4f37842a05741a14f279e8e4e3c8384e29841a0cf2711d38f2601253e4a790489c43058419e42b5a49e0efc15a4e1d842a4a4a70cc07b0471383e2fa8d209c17114c0644df188122eda6eec1610685374e1c78bd882ef0f541e383db02ed37460ab802c8ebb0c043ae4dcf867e0d04027821e9b9720bc45c4dc78d7e30aa6dfc5e90bda2e026dcc4bb0d6536de17f802c9b670ffc8e491df0602) (q (ReplayFast.packedGroup 6 0x183456f8741120e13e42ea85c7096a03fc19d86a30c8650141e183cf053247e409a80e102c647228fcc9211ba2154a483c687266e1a8c31d87790aae058cac245398e22564407c8e2301e603dc3068adf0fee14e427c91a30baa177425a8907095e026409480950e8e554cab691f90c861a5c016878f2aff0bfc0ad818b028d241eac887ff2b261a6438895910c1a14e427c80ff0e8212d42e385d5234603cc07b8adf0956115c09a80e107fe55fc14c83cf04124a343fa815b120e1552abfc5c70baa081491482892832056cabf4539ab221ffc29c95938132042a8fcc7ff07fe55b41d98549052e0f54946815b0679152610291f90ee245aa29cc4ef2b2203cc07b860d0e222b7c3dc95930962114c22b95950d6a02a429c8549026a062407083ff051a0d141e69550a3f31ad405487b9040a36dc8b583cd0fce47e2acac7110e8d54fea9f81f10b1e2d1a2a4c5490a6e124aac9c46d08d6564407b860d0e222b7c3ff8741266e1a6c085816103a647042ab83a90ee218343ce81910fea00a41e79416ab231ffcaaa558f866e156219dd037067556361e683c3039e0cf249ac9350aa9562e2f285e70bc62e0aac4d383075216caac3c77123f1388e03b8e228677154c19d8550ab0b056c01640ff8b8e17543bc86630aa1004e009801101fd497629f925cab07165caae558182c2154aab6c3ff2ad951163b894449a8f0ffc6a3557f8ee21552abecb9b17d60fd47da87c496af2d5c0f88425169a22d48d7935eaaf707c44d351b1a3624482abcc02d079a051aabbc5fd174155d65a185051689388e3068e23060a106c3fa557397c607c45a2557183e22cec16b92e2a0cf0ffc833534fa69e13e249cc6610cca18eca3e89391ba204d2793c1f116763c9c59f410b82162c140f58b40a9e7193402580e1005a0ffc14494f2821707dc085556f8282124a6dbc3ff051608546db556d8f72106c8ef8d669ba3010c6e880a0aad7010c1a24939a8b624e4070554587465512aa5d53d2a952d5e1f483e707d62d5aab4c1c9038605a2ab3c0732acb011404f5181a302558e05e80b91689558667f87f4a3032a9c0608a869a2301148c0433186623442797c7b905fa3cbaaafc1c3028d55768298eaf0486429aaadd07b1d060924862555985fe055c0a3555780ea01dca075555a78a2a8c0f88a86aaa71d1c25486690de955468ef8db79b6e0f82aa7c073026555361ea8146a1570aac15390aaa1ef0f343fa42b3856643da874c227211143568748e8109164352aa5cbaf059e2e6aaa4c59701d9551e2038356aa8b0e4c5e85543a6f22abaaa0c9151735493e206924eaa7f163c5f2553d85ae0b845ca45038baa140aa9dc82d0b321eba793c2d71e4d54e62fe88faaa6f12d406a9230aa6b141c39c553389fe177c2939468a37f102c8df89dea99353249c54e15881630424f1cbc91c2a105ca6f89e2856f0b3c15b45698ad222fa70ace1517914e1e17286fb270d0ade12e82b69c2b385460852cb8762029270acc0d1c2a278c93b8bd9176e0b6c37d92ca93c730344f183fd2a1e54b45d1553185b60b9460d4e159c2a2f22a97d2c7019154ae1d580a4a9a3172ca6880a89c2b54ac1fe8e14aa5b083c1729018aa57303470a83fb13c72e8c10782e52032278c76085b9258e03242db55298bee49443e9552784661c8416354c9a9922212952d2710d064a92a92cccb23ca33c2a4ac7672929548e1798c8aaa430e8c867550187c20d7c1614f679ece2f628f5c65f23d551ee337877aa097412c1b94115aa020454327489380da224c04e46d1a8661b427b3d47b16190dc61b88f6698a33144a8d4e3189b238c408d8e7e98a344eca898c50aa3f106c1d75513882e537aa83c045013550ce011801d01fd045608a802701fd44ee89d951aa8430f0c3e9513ba27631441fe841708613d9e0a18f66a277544ca8d4f678eb20c22628cc112a3644ec1fe8c0d0c523cec7b3927718a249dca1083fd1e762edc5ec86fb0f024c4c4b08963114a2244692c22707263494927407b846a34c403d81d09ecf44ec1fe86291e7630345ec8ba32a0e50cc20a93912a1e2f24107878120c641bc7b39068a8670ff45d195071e762f645db825d05be1bec2079432aa3b07745a455078d6a1b048e58bfca8674c4c4b18891105e0ae40888734a59744341139432a30b541c965513ba276546a60ccc192309546e5f381ed169154668df8c94a38b4714936513ba276303aa8bc59527b652c63bf93bca27744eca8992772a2e0e0c3148bb717b20eb45e494b11691545e1d58628a277544c60683fb085e104c93b8bb717b20e4c113913b25fa424aa89cc0d0c5202941d68c0f2a262e8aa8ad2bd0501544e3e18bc8a49b05fc03681d8870f0e1c208924ca9870f34713452383ba530c29181e4aa230ed486754b1a962541c4a644e99f7616e49638ca51eb613a2a87cfbb0b721f42a86c2b3210932b635f8cacaa17083418f42afa35a1ed499282ae810311dc040550987d61f1aa83c3f129bb46b4a6e85bf2015135634884d49b8f0f4c41f4c8b84ba0fb441047c987e21f22641c38906450c4e8fb8821062609fa619d1eb0d56538a2dbc5b7190630d43608c8a8b6f16dc35e8dc68b6f16dc61949138806244aa74c52529d1541620183e0aa0719ac3765501804a007c07f54ff88361834a7d87170fe9) (ReplayFast.packedGroup 6 0xd2aaebd1ad27e5575673f824320ed365630486870d0a3652ae9c9db03e226aaae6cb4f07ce46faae5c6d1026603e409a80ab0c1e03fc443880f02c2480c3bb85af2b0617dc3a086df15e203842ac804b0b9a175427c896f2ae603b428295a9ab524b8a443c3ad23820fe43688135075a10ac1e68405079e02d47d191e9100a03fcae684b5233a221a934c4b50e8e128424d929d09c5221e0b085a32b8e0cf41a086b5041a1d7c9348b4d174e2f746048c1717760fcc64a825d110d49a6934894d12aa46b444495cb07ee574c5d48bbd04ba0a12ae9c9df268e2f5aa0ed41d210e091c747541d84a25072ae8ce7b20e6092485f55cd87f20eb421583cd100a162c20280ff02c2168c2d783410ebe5734ae7c5ff0bfa302aae6c0ed2b16573430c85051802573c4a691ad1806277c5fd55cfa09255d2ae6c8ff120246b48d795cb2092305c4ef8c08ab972d1c4ef8b4e84d709ac19e46d18da243daae4c5451b411b4607f86d10e7a480c307880f0da21c3438a873f075a3e8c11b8e58ab8f05846d08543068157162ff8ab08da31b4487b55c1a4ba0d02368c6d1075a5552368d5552b323e8c368816100f63962acac94b09d51b46aca86d12b7e156cae0937121ed5706aca86d12b7e126c3438f330e8203fc30795c121ed570e2e885db09fd57061d6880f25b256baadfc73f09d556f630485808a07173428155bb80fa11e2adcc01b00220362adbc6950c9d505e1059416ab6b15542a98779009a117266fccdf08f1505e1ea8301282d56ce86b848121c150663278267283155f6abe8eae926b24d42ac55b18baa171c2aa55af88021f5aad6c3cd07860cfaad5c73d2b1956a600595a7847e09347365579840a55e270ec3ff0532387414e55a59f4608f472c55a38c1e203aad0c5af095d567e25784ad0a8a150c21f8457236e0d02aced2e31b260cc2aadd55b1b25566e2e885db09f1562611987968da31b44ac495552b330fe494546d18da25624aaa95979f464e3c72c46d18c1e03fc3a09203101e3e8cac4959521ee05842d186d103a15656ac491c121ed564e3048adeab233e540f18f149de7089c779558f802a0bfc0ad946cab1b480c407557196ae55c2ac4d555075a43daac3c52901d1561618095868d2f11b434b55838dc2480aac0d29d2795556e65a82511b61396672c955a9e6f0ffc10a8f37065e0cf2abed14b0902457aabcc209053155c68618e81049e4032ab6c66b0de92d6e2cb8b5aaabf4e3c1828b2e9b2b36542c4555384ea09cc78b5543aa862a6aa0fce7f049241da9e8c6610cca0cfa9a1c5ff11f543de307862914ee38c60f58a86865f0ffc19743b988020ee43eb44d99c62136408e81271c5d3fde806907904863a0272cd41f1ce2091474a4db78bf2138a453c4c30caa229a5abcb571cde08fc72c4b57849a091c7fb4939866a55b21a5c529069524d681b83428a9302ec59c453988ba005c327412fa826038207fc7110c1a564429c84ff097a171c2ea84eb15be183c07f812f0a921d1c099813100e634f40c484d720a256343fa45498d0e4cdc35192d90c7615640b0816302b616cc9df802c825f127409940ff8e221834ac8853909fe17742e385d509d61ffc3dc854901fe1d1c0978161021504be49a855315e204ba07fc68701fe1a8a2a4c7ff2b2214e4ac981328a73564407980f70c1a1c4456f87b92aa624e43a386b5015214e425a85f5107e13e42ef8479268614a4321853f81a600b229cd5910e2224e43a386b50152554c29c80f91c4603cc07b860d15be1fdc3ff810b02c2168c29f81290126073c947854916ad14fe29c87110ffe564407c89390fee03dc0798e232aa61d1c35a80a90216168c0b0860d15be1ee409a8af103122d5c1ff80d1051a55441e687e7068a1dc429f853309261a5cab889d722d52d5e40b847909f2468c2ea85c70dea1de42ac454987fe2d5c2a493d1052d15263dc82051b6e15243f3869696af18343dc84ef08f2497434890f7068124e6aa985390e22564407980f70c1a2b7c3fb87ff0e823c9c5ab90510216024c0e285a3039e250c49c84f911921a8c2ea87f50c8655e2793c4b51b424cdc27c4b578e2203e471180f301ee03943068adf0c1e04d4aaf8b5701a2042c2d1894309f217542e3957d01da55cc79385052a8a2ebc8748bd0aafb05841ff81c72ada0a641ea8147251955b681b958e96af562c2c5860d01c200540b1804d0216168c4a1819109f207442ea85c7070615643af92d9280a1014aa58b572af9557e306871115be0bf420d958906f224e446440e985fe03a2aa9c7ff0a7216bc08549078752470229cc7112b221834aa984f9096a14e42ea85c7120e1ffc3a3955f02160584049928f0aa5557e3a387ff026a042c5789580aaa714e4ac889070e2203e471187472aa604a40c4958301d9554eac88711120e1d1c35a80a90a7203dc079860d15be1fdc3ff87b92686554c1ff956d2b0a042c14b816101260f54104802d067a14a4aaf5585ab221c443ff87f70a72241c07b87470f72183456f80f30d6a02a49a195530a9211d407695732a7e14148b6556d826a56429a1c5f5107e4864249847908b614a49a1555381e603dc3068adf102e11e4292813523f2042c049802d1ba20d2a8fcc63b0c921bd28e4c66b1e590d2e17f834a902f18cc40b49078a721c44ac880f301ee))) (q (ReplayFast.packedGroup 6 0x1b0435f8adc800311f4261865508ca00049335323a64615629f2c5f1259136ce3dc8db2a79f1064ab05225876a0dea32ec4b52449114632e8450a6eb0cdca48535f8dc654da9a7c24121094d0e24b82548ed71a043b552d383de2d2a216c3f92b5a10b2435c86b1cba3a5c1208e7290d721ac12782491ff521ae8128243211911464358450a4d301c411c523d900e1f4a8dac5ef0b3e46d2914c5ed0c3247d4824414f85e6053a903c3fd100e10c286ac3930f6142ae1d691e1214702947fbc41710153b3617e83a9240d373e4a0935e9b7f0b9c2124db987fa201490f4d958bce2a1a6a3c4e91a33083c0054d138e3a183427c4cdf873246fa663c6e50ee61f5a457c7b504ba22bc6654c9d80ee48f25fbccdf09d52d5e10d821d002218cc9854ad782c2346249cc5e51b7d1e8e1ed80a90d6a0f2414e42a18a860a82368d47115ad1ac61f68c9c8d2f103c5fb437f87da4dd2136c47d06fd04be31c86a281d303a440e810a81d304bc40e86d107f20e9c2138135026603e407b80f3271e09b406a80d101d21a5c30b87a320f237b499886b11a2656a23b8c23f213d1ac63a3828d1b9e55442eb957e8d2f162c097881d0da203fc39f87412af21a5c34c869b0d620a641ea83db07ba4d3c2c593311a8e14bcabf846b259a56f4a69921120cd1a5eabc858b2452331c34b86370c7218cc33086090f324cc4833852d1d9903a6136812f074e1b4409980f9271e03dc09a8427100a0fe440e80ff0c1e1e8c074873f0e8224e434c869b0d620a6454183d507ba41e49988d4702b61dc483346b185121ac46dc85d10f762b7c327493981a20354076869712722d5c43790d492731e8c30785b30c122b7c998815b1b2a419a34bc6650d621a8c343959a81d3034406a80f301ee1a5c39e84f109ea13dc49c84af095a10fc99885a1031614c40744d13842e53cc383493981da24e414c89192aba0f7492e833320cd24e614490370e02344c2eb85c912711a5e3a386b505260a34054955d1aaa373c3cd85b30d2e45ac7a1c43f088212b26e7cd550c122b7caa8916b08ea566a3d1c9a703d62632358c32905120f842e98adf020909b636881350d621d0409980f3103a09b43d184b51c1e55223d1c58b01c20134aa492e71e8509b6368812f074e04cc07c938f026a1ac46b88a830e821cfc07980f7084e20141fc881d01fe183c3d1826d0d36373c9348f5996ae3fda6e7c0e100320124a0b83451b2b1d7ca258f4a84db1a8c31b86390c6a198c3cc826d1b2a034c96a85c92aa136560768f4b1b2a07ac8518b129b2b2ce45a68b4f168a55d49a147a39506190431e86990d0e1e8c13680ed2b3616ccaa88b57009a43523d1c60915be18f43438d9504da566c96995508d6304bc1d386d1026603e49c780f301ee04d421383f9103a1e8c3a386b11b9e0ca4760804b279e0f8407085c925a9373e48c8dce8f471ad43d180a91b9f56746e78afd059e2bfa6e7c1eb16720b3c59d412f8da204bc39f881d1b9d04be097958301fe183c407881d1eb241e64d581eb13213d6683c80ff0da22074ae580f9025e1d047ac80f7247a570406a8fa307fe55e421583cd21564f92a25d3eb0bfe512c1c887b1205a402aa25cae716221e041c98bc2a7cb1a8c07686851e964f949f5cb4f03d62c4a9f2d0a303d602249f58b3aa1472bfc5848781044e1414851534f887e110425552298b161a8c66386410d0e1a143049301266205142bf50aba6621a64a0c83ff288941e636895cb01f2565a7acc66127c904be097873f103a1b446e7c1332b4a042a29dc411139511c62ba95ba84d718249a7412f8da204d409980f3025e480c36f87cb28b60382097c12f01fe568a097c6d107f2572c079826b0d6a02a4238813508560f341e9941328da512c09784e10a76124a238c26b0e821b44ae580f307f211c440e84af026a10ac57883cd025e12d427c8609198e55f4076426bab961d1c13584f31e4e373a6e3c3d11b8d3d2e58181eb167d3d0e2c78599161509ae36895cb01e603dc1fc881d253a373c25a890f25aa4f2c27c804d0b9a18247d191b7031603a4914826a9b9f1b44ae580f307f2570421583cd025d0ace1598f431eb20aa47a542b3a1560acc83c493587ea1f123e6c5e50bce26fa238cdcf0d6a02a4ae5881d01fe183ca61893509de1104407879f08021f2c3e68493089e514c29385310b6652042384935a986373c36895cb01e603dc40e80ff0c1e1d0440784010dbe1f2ca25929d2b3e16cc304852515be24d40b191b6a987373c35a80a90e821b44ae580f301ee207430783f9100a563427784f307f210aca6183d30665530e1fc8135298610aaac6d59f2b1a564c2d9558dab364a74ac7959f0b661824292883f234647e437a802d0ef2058c49a4dcf81fe183cac683f90e8e570421583cd27a2373c2a38e26903b03fc307881d0e7a56ac1d6958cab8f0a2483355abab564702ae0c1350da156ae40e80ff0c1e57041d695aaab83572c40e84f709e21cf407f860f2b8e56341ff91e107a60f441e681612b81571e40e95cb09e21b44079873d01fe183cac683f923c204d41e695c7025d576e59f8c95169d57665e88c9517d955eeabd89d6ab9704cc368488780360044070481d8c1e03fc443880f2412183c07f8887101e572c3688135026602ac0b087772b0620742ab434b82ae) (q (ReplayFast.packedGroup 6 0x566a01dc1250e5e2b4a001c0010bb61ad481b8ec10b92139c06a80030ca60d3c3dc86830d16048c5678ad50efe385a001c34f01da000422985a1206d0006102800104da552432880032ac203ac01d834f1b92364c01b84c324ce0494397905684db03ac000956118a501961238d6e8007000c00095611b25000e0009561088203ac68787bb040a091c7068d6f1bb6000c34a916a800300046ef80eb000236f401b803b1a1e0d3c10286650c5a378432a84c324ce231444f806504de09b46f1866f0e4e49c2136c729269101960008dbd007618b46f084c301d600dc1a7865524ce230433284370f7a1eec1028f410cb20064327868900ca35946f28249066e36a2075c03b1a1e000410280eb0cca55846de826d0c5a3784261959b0cdf1ef43dd86830c9e29ac39f8de88c5b0004ab08d0f1bb61d046f4426d800203acab08d890076343c393872f1bb63782075c0eb04d918ae2ed85d124b109b60008dde81d703ac220803b1a1e0d3c3de83dd0f760f4c2e485d7040a38346e48cb5031219ac67095490c9e364c2628d6f0d1a384416282a9188612741228db128f61542075c441069e1ef43dd85c90bae08140758cb51c221a34327866f282e1542089c073093a34f405092e1039e0dea083c1cf014103ae65a803b0e521ad46e484c31b261be4687834f0b92175c3a38c7b093a48f41a78d0f18f61be41e982052a92339c6b791e705523122032c6750d061a143448de31bce3594354874f0402243201dc0011bae55846f740038f7a1edcab64001800237bc22f959b00021994938873f1bfd00066848d0f069e1ef43dd82051bd6000c33286830c9e006432c803b24e200641ee83cb0e4e1cfc14e80eb0986368c0008cf90a3e21e40328cc281d700646cb8dc50a3e35cc1238cb900cb04a4949403b8f7a1edc39d86ec8007342400184c3098a019470640039bd63424687845f069e000c6ed8e0d1b82364c072851f0e5e35bc63d8245095212b46d8806d039e541c0948e1b00763382001c107000601960c48ce08007041c3938deb1a12117c1a78e0d1b2633840008cf50a3e35bc1238245196a36c403681292a0e36b468840018caa0194089851d04da23944718003104a47ec9328843000203ac31682cf0d95041e6c9862b1a121c9c0838deb1a1e0d3c3a6803b816a0f741e5829d0f761ee47068cf50caa00ec13c851f118230bc6b792650ed615743bf88f91c2d18ae6f5873d1c35041e03281070c55376e3de87b72a053426687845f0f7a1edc6e486651bb634246e64ddb9bb637ae22f959a9bb7371435a8dc90cca1ef41ee87bb07960814341864f0032087c14e8dc90cca08143dd87bd0d06193c00c8221043e147c6b18d0f07ba36141238ca7025238726e2c45f1b83176c94a4dad839e12a26d3c6832b35347e940959a94a31ee47068ee3001100ee01d8a509a131bb439d959a99d71eec3dc869306d61e62027c04f19d526264c486bd12fd21e66bf82471b450d3e23d88791a1240dc1a78d1f090a12046e04d1f995e11f4653434f90f211ec6849037069e32ac6de848b1bad3426684847b0ba2343c76086530d061a943718f269a1f176c2e484e50312138a684c879069e32d46ef84851bdd335e3db87b910152d9e31490f7155521e643c806d0ba20d3c2ed84fa90f301141a7847b01422d9c21f86390c82088423d83cb07b2371443c92d91bbe372423e8dee96cf11ec02280a107960f645b38ddb1a1e066a5b3c47b008a027c6f5802301420d3c1e583d9040a371482881cf16ce4cc4713821a96cf011423d80a1069e176c1ee809f1bd637140e7905125c20f4c05980f12aca557ca078dad16ce11f46b28da9048a36225b3c3cb07a610ac66b8d631b0a34246d38d1f03c6108c1a68b669b5b36346d682451ad137ae022847b07b2175c102802d2aba376e23d8045013e0d3c1ee83cb1b8a3b0481b919d0d4a380c6f784831bbd37166e295751bb611f46f55575891211fc6eb4dc59b7a37042418dc4aacb0f741e5821b044219ac14e555da5c241440a3434f88f60d3caae8b611879343e2a1887896c3011403980a12ace55841ee83cb07a608146e48ec10ce2066c32990372a921a340b080d5233a35bc7088d0f19c2364c16282a91bde1cb45b0555d869e55846e48d23aac20814338954918a735bc1238d92987b558465a4879a0a2073c1a044d584021d3c1a9863110f208ba1a7d5612aba32d402284d50cd619bc7098e0d08f601cc05084470bb60f2c1e985c907b237bc27184890986380c9709051039e34f4691837b1a1e513c6d88e17069e0c6c62944d5aac2557465a847b00e6011405084410f7a176c3dd83df0ba20f4c2e483d9040a552426a864f1c2e1a346f784891c064b840e78d2306f636c41a78c3caac3081433294ceaabb122c6f755498f7a1eec22095b6a9e71eec3dc86930f2d534e3dd87b90d2215cc3cb547b8f761edc19b947aa99f1ef43dd8441299d530e22084d494a313249334a4994a21dfc524549187960f4c3db87b908562032a40d5552a362aaaa2dc10b161a514e5f3944b83d22d2261ecd931ade0f741e982c51c220aa46c98db107960f4c21584231879505e24e80ec8ca71ef43dd8205087e19c432744498ca6130c224523d8cde15428dac3fd24792b96038956495bb19b48da4adb95ba2b943638ada95bb) (ReplayFast.packedGroup 6 0xfec20b89850d3a03b456f842b039e36b24c2c6410c722b7c04c869f1e8525fe27b8855113a1ee43208639088210fc4b885b10d3a03b43808de692e326444d544db89b613da472c2db0e6d22761fd9038908717cc33744f793fa13dc32086470e4a11042218843113a18142f888e509f61ad416080a923a625c40938001088210fc6c48d2f1b0a334c6ad4971800235a49ec8d8c913b210c4fa81011b691cd6174873490871904323872510aa210c44e8db50b5a27d244ec441088603e427d860513ea574c20a8de30249210e220844312e203e427d860515bd13de32086470e4a215422080210032110c21f84f7113a181427d80f914da210c2d8809b0959210e6298021003203b44bf8a6b130a14246eb917d013a210c0e7949092ff191c31c86ed1c2225fc4c4850722e938460108019013e375a6f3c84322f9375e6d685090a2a29aa536c6390c8216ac34e4a4994921e043c28a6c999b000414c489d9bae22744fa86410c8e1c946f38ccd01f203b483c8deb813204ca6f3c4f71bcd227627b89f51bca22746f3c80b22f93796288850514d5378e0e7813289ef191c3208de30c0a1c9427b91070db513de32386411bc618146f2872509ee174c3db8de7080604cc4098c3d0476470a6f3cde31bca13dc00c802701c204c26f2cde30c0a37126f1c7b70c82191c3928441088613ec07c8c5323a617cc6e24a17942e280a414c8291965377e405902a9bb717fc5044dd78c8218e434f4dc59b6a27d26dec6470c72110c21f948309ca03242fc86ee90ab21546214ccd999a26142868a6a9b6b36d44d54ccd8a1633326dac1ef12e1136e30684410042110c01384db09f136b6220843f278536a622091669b4f03fc92a4d8f8fee497a6bbc7f71ad7100c37094ee93a326ac50191d713a1111621f84450bea1562338c441088618343384d658bce178c4da4d5f90d20ec2691c1650ab11f4620186e10fa1347e10782e1200932ae2fc8caa9a17342c13b4d118ff6278a1e0c3c1063d33663708cd88f070e9c3c14a6587f22992687c099095934261c982272121341680a8fff048e397a680c443087e1bac06a91f299f30eb40524cf587d64752673c09903b533462fb855294cb0bf41d3834093b70bf41d3841306ed26464ed81e91321297e52f850b14c9333628b897e997b492430c4869888210fc4344cab888610fc9d84c7b8be2495a629c02100324a440174a17942e29ac3638a1e942f1af435f8a16989308fc853462d8c5a437a621cacf01d930f620a926e94a311045288c3d08fe12248ac4acf959e310c5288c3c98872b3c244847f08f6190431c84410d46456261ec441087e44fc241914496c31c443cc4adfa0f227d2567c47b0c8218e42208acf0d46457a567c47b0c8218e43518ace95ab04a45fb4ad387f62142567c43f22da11f48a54a5188f604be320812e9247182c2ef4451807e114242ac6390c82110421f885491cb17c49e548e38c0a2b7a44fc77f0011227623d88798c8218e434e44cb8bda132c58a4869813212aa42ac69f0951210e30e861b23a520961fc84308d9705942ab46af92e214344f346718e2213e2337c7b90c0e474a329d41d2ba118b687c85651f890d8e1b189228a3b1aac35782c888cb18cc31e86f0869f01c42bd406380b6018a136d5b31d0506c61fa86bf0bca1f1a0d2d31b0aa506262829572824b029421583fd101503ae88f824b21d5019623e932f287d013e35594e30dd900ee16d91aa800717cc8da400180060004329826d1bdd000e03280010ce217242eb80030946013c219803a809f01940008003094a364c0758671087e1ef43dd8db1048a347c6b7400380ca03ac00180010ca6066c7608053206e013c2ed85d1031205840924189879617441ec85d70682150c0c486850d4a15fc3718a511b6a1e9470241899b62364c70182451ade1a4c3d28e16809f000481b806501d619c402985db0ba2175c219804f0346073c092d259014103ae000844709322d82032c00100ca03ac69180010ca6377c3448d89048e3592075c065187a32aa032c45f0f7a000421f87bb0ce2347c00086530312019464f872d196a1a0c65e40658312049439680eb000201943294125824a06243938003069e365c6ed84bf1ab61c9c3db87b91b463eac307880a8313000c0008653069e18b409281a51b2e364c6ad81890d0633446cc889d281221a467688d11a0a239c0d8851d1b1e12fc33741a58002194c31681a500cb1a0c03241a5824a017c00180010ca619d41a782471ade35cc6bb818904a233342328d5f113a234467688e71a0206940d884bf1ad619be25090368c5b117c6d38cb4824b000c09281191b2e06246684003800618b465a80011d821ad41ee83cb053a1b2c33780010ca6176c2e884fb0e4201b442a46cb80023b0435a83dd07960a74acd866f80023b0424c956701aa40da316c00104da194a075cd99048e35da001c00301061ad400086531a46369c25780ea84db55846d340eb800219c42ed85c90bae40dc273955b26ea013c0d1403b809e1552001c0010f6e1ee400184a1007616ac4058e1a8077000401d8671087e1eec10287068077000400184952b35000e04186b50002194c0cd86711d820d3c1ee85db07be0f2c1e985c907b2081481b84e72b92150c06a834100065584aa4868d0e8e00ecace40038006)))) (q (q (ReplayFast.packedGroup 6 0x358c13a84c3185e1e0460f42018002356c6c68d971a5e36646cf8d851b3a080433d86a9098600fc21b89ed8e9e362c45649d19ab636346cb80651b091dae0008d5b1a5e090c64f4139801a1a94034c73f2b35003670d800d13a200046ab85c90bae368c11f8d7f0d124c42006ce1b141227b40008d570ba217242eb86631192003441e86891afe090c66188ed039e04e2006c019141237a470d89ed0cc62324716867d13a2345c0008d570f7a1eec2e885d71c1215fc2af876b00d22984469864f259e1a246bf824300d6330c02389751a4e0d4c006476b9c1228246f484831bfd01a63b584671afe01a48238d269413386c4e885c90bae1a1c96c85590b92175c41e85549407414498849fda66e4b642a849ed9b7600044f68d5693eb18cc3cb49d18002355c4e88dbb13db092c6d149d1803200046ab87bd0f76274466182431c3635fc10386890c9e198c6ea8dff13cf122c07649d18bb61744931857a939714942cf8550937f53441f049b5820a0a624d5c0190832098c17e892b1ffa07843d19413005a555ca5e4985882e51ba471c3f701823fca42ac3d5078e0cf226dc4db174520763db87b910190a0610782808a7f0064066853e8f9b00643358a62820b0064082802e8c8300549684639aae62ff226dcb3903e22e6a0e6cb3903d62bf20e0c3e52671006626d801911c627d200cc0192ba504be40989128043144465e8cca80331f340e08a5107f6105c215881d025e190431c8019039a00848f089cb13fa088434f82db25c602640e78c428f9b20744c289f51bb61f3240ec1c1130a136c220802115bd1f360e68855025e27f43e688ff235a207242ac98513ea04bc4fe81c114a214440768099026a03544f347cd930a27d40e68a510f9a21524c4c3f703c920765048ccb13951f3652881c1130a27d42f285e70bc626d468089be8d5f0b7c20891aa8ce3104c4c4402b874e48ba013c5ff199500860e084db0c82008420a82631086361a010c02b004200640138ff488873d34a86910c888310548f3412f94a207340e083fb09b61904425812f082a098c6c3412f935626144fa867103820fec0e6884b142e136c221844109f218245248ddb13da1f345018a0907ee1abc3ef895f235e27443e3881d0d6a0264097874693db07345148cf92a5602944f685af1abd28a60e681c107f618e400c8027014a10c41d683cf0442048414c47cd930a1f344fa4a1f997a4d1a50bd4c7038127163fd904e93130e9c59748af9d7a090c85a416f82de21e643c824b047e422a43cd0c5048241ea325c411115d150645f858f233d13863b39228888b105c3f7443f81f20b1a111c2e525c50706220843f0382073450b80990b5e12aa0e6c98515bd070607681c1044621e40e68dac8447088c0e08dbd0446136c32084410042110c21f8ad50a8107364c289f50a2227f20e0c22309b61104ac08223143e1ad44c289f501da285c0548acf0ce2088c6dc89c509b6190431c80210886192c27091d317ee182483c812913da03a43a087970ef626242228a49039a070420994cd1095287e26d8441087e150250bc22309b6110400c843f004e03642a049ed89b6190431c86a30e95088e4c289f513da088c50b812f1451285e6f28a5e844727b432086390d46088a323c91d1d51088e3238639044628a43784223a2ea088c4f6812e844728a426d917721d6285c35a863900321cac50f82750016480c1114a6b84f609cc87649ed94a211044c289f50c8218e400c843f004e03844f6907901321a7c25649e793ce142c4fe49ed94a227b451484a7026929464c28dc49453136c32386390e961d1c40286f493db26144fa8db5088210fc255898513ea026483c49c589b61104acd499187ba33324c4c43f1b5236b4242847d1d35261626d88e292ff002cad395d490d347949bc453b849a08fc73844db89b614ec4fa886912e320248d248698a7627d494b85ad12e11fa67f79005048e394236dc4c51e3d14ee29d8db48d5f10442078a288a7741e436d8d6509b61c5435787e90bfe1be429d896511c2215630c88550b1621a229dc53b0fc1215630c8a5101d9210e1d591c28d5f41e437c87e90bfe136c4218715139610443f08961105a1abc28280ed004200ac00c80271fea185c33886410882192c21f809910d216a4256879713da1cfc3bf87af221e091485e48438db6279a357c6db0d5d1fa626d867114111e0e1fc87828e03088414c46db888610fc6d084db0dc61ad465586711412280c36d895f235e17943e383f513891b6e2ff84db0df21f842088715139519be3fd920089ef183496244db89ee215426d86db0bde19ba36dc6410c72110421f85cb12fa25c42d8869d0e0203b226dc9f509b6190431c8441087e371456f89fd0a221a7c68780ec89b713dc42a84db12fe26143f486db0c8218e4303884312e216c434e86250be2285c8ba48438be6210c1e491fc8fd326144bf84db09ee21543f489890c3a17dc40a49898f72474c00393cb142e1fe436d498589b6191c31c86ef12fe1b6c9d384f692ff13dc26d87b910aa191c31c8443087e25fc4c288010ff61bbc4c491d3000e138c50b49898bea280c4fa858b15be168c4e289e72a7227b24c2c63910aa19044c285ef15be16bc34e917c930b25fc27b87b91bfa474a4bfc60d09ed136e27b897f09b6215432086390db6) (q (ReplayFast.packedGroup 6 0x273218cc31912e51bbe4bc863b0c9a0814107877b130e417a18cc9790c761934102877b041e261c836411b823625e41ce83188237046c18cc0a50c9218ec103820502de0d1c812908d047e431a08dc207040a05bc05286490c8618ec3268347292e046c18bc0990d45046e321863b002e00a41028165062e046c18c89b1132e129c0f5869d184e28ea18bc2050356265c18b831b20c90c661028f99023606dc4cb41279cf2090c838411b9f063e8418c8f6c822b005c012810101b2046c6ad8017004a040406c86490c761bbc093811d002e009408080d91d92192431d86ef0c92190c31d864d022a081c10482c50e7643aa093c1010c92190c31d8207041219347648127058a0452093c73d1e05046e6af8017004a040406c86490c76046c0938d650dde358c39d8f149ac7049c103811b1dda08241628f19055228b40f789ae9abf005c012810101b2358c6af8d658236049c78b4d638c9218ec37791f910124f926afc017004a040406c8d5b9dfe04748764d458ece26f269cc017003e009406c802e9a6b082410583fb2af200c41f04a71947a1d9c5384a6f94761d9c5374987930e1d9c4bc4d27aaf627c268dc24d047e39d2090c3fb002e08241028025024255e21dec95512b2222445e9487077a109268bcd0113ad343e103820b1d8d34060f689a699ff26f435f89ac99d733ac67f8f8f09163e1a67fc481090a3e22675ce3d1c7611f471f4ce1947e1afc51e4adb941e1d9c51049a3932e1d9c4d1499f941e264c0a689ac8d671cec16245cf933e1afc4d145c78d9a171c3f985c30b9e47f41e386b28b8f0f0c1e791fd0b8e1aca55ec78f19412aee38987f4912b1ddc44a4ab595b62ad455d86bd1579242616489090585337e375880a99b700041ee8991052e1cf43684cd58c1211ac9624cd385fa0ea41a04ccd87ca337a661c2d124d932d6391929e995f0f4c3f84cab8f1e1e2418247cd88d656f2269c26309a60b0c8ee87cd052d329e3038801082e1fc2651c6b52405328630587ec993f1d9c1cc8dce85231c7438b830485170a2c14883e0943328641078a388123025c048802c8d5702ac024801887a71a2c8fe86ab07a5326613191e707860a62629c6ab0d1a0c12621c0c9194a002a619c5f10c4930be0bc817d0a7d307e30684bb0e2e13fa56fc79d1e5e1e5a00cc0191e452b5600c93ce8a73006429c4acf803250621dcc019077129b600c91b694c70064aa84a61803254a252fc0191ba1294600c953294930064a7e4a29803253ea50bc01929fd282600c945c93fb0064a34471980321c62383c0190e0d03ee00c80fa93db00646d94177803205da4e8c01919fd245e00c8d668da3006436849098032298a466c01922d5224e00c8cd4903b0064907428780320a1a367c0190d9d1f5600c93308f7b0064946464f80324a0224cc01924a110d600c87d487a7006421a43058032193a016c0190059018e01b848100c509ce4058c5082d3011c039849908f220fc22e4069803223b4023816880cf0c141bd8234801b019c006806900023604697824f193d01a600080691946092c64c4069800209341288d34801b09cc006806707a60f2c215881d0f6e1ee4407806924423c923cfc65f068d19ee4e88d888c4301c4828434f8d124f7a1a3c7410ddd09ce03380011a8a36c41258d92813b07345d1406780ce02746c9409f991622d204ec067001a1eec2e883d30b921edc2eb809d068e011c04f866904e601c41a780a1039e18842aa877b23c21e7a139c001040308046a2409f868e176c2e89263013a0d1c02382730bb60f4c2e483d90bae25d42bd80a1013e051c0e784d509ce14fc09491a70c57271c16789c289ab17242eb931a868f019c00083471a8909ce00083dd07960a5c5788990813b019c0008d45013a09cc1a3c24d196909ce1ee83cb00020a5c6a284d5040308fc6b7409d80ce37246f780011a8a080400685db0b921edc3dc80ed0916122465a8e03039e02741a395c3112604a467084e504e613145cf43478e7a30ca04ec3dd07a6233416491a70e7a027400083dd0bb60f2c2e487b709ca328204ec62b07ba17441e983d90bae01041a3809d1b820b0c34a894b124a066498581130b05027600c804107b2175c09480ab2ad202721a3c7b70f720d1c619462b80e618aa26ac01900820f642eb8207069e01c47b28975028e4cc21a3c7bd0ba21edc3dc8725009e1a3496280d500da4aa2100c0671b92019c70685c90bb6138c00083dd07960a640338d451bde09d409cc4c3173d037602080a080cf006400680010f7a0f743dd83cb00ce081c3448ceb0c9e1a9454492d90ca2198c39f82990272327410080ed00ee037426a80011a72093465340dd803217242ed84e30f761ef4103864f0ca233ac1a38df31bf237ec3a78df70002002c0ff84370d5219dc48689171212336c12680dd195d0d1e24584890cf638141a38cb88cf701dc00085db0ba2130c26a8c9904ea47340938ab489ab17242eb857b0ab108060008d8d1a5e36646cb8d851b3a367c0ff803f0d52130c21b867713d904e600686a50e7e570a033c00d027249e434385c90bae27f4a69855b0d0e00041ee83cb266e2a2496c86a3053219441008a091a9a34ac6a48d531a3634e46a882a90cf61aa4033843709a928262e485db09c60f641e983810f7208fc6b48d7b1ae6) (ReplayFast.packedGroup 6 0x1bbe01895788cf716b463d4347934e0d1c33d46cb84160814710434793fe28144f4840b03d2277c4af91af209226343af8205068e05841d483428cf719ec1c789d28cf7269c0f4867b240a269233dc40b0cf6277c4f4467b8816269c1f48209040a257c4b391af117a10944ff8b1520921ad41a391a905c2270a316c607275d18ae38982c48b9f17fc3f045778f6a097437d83508a7315dc2d944df89be282c51582e7145d137e26f8a1305ba287226fc2d105aa296208ac115082e28143268115082e104c321879909be10543158781040e420c11389c689bf137c08a44e3840e081480c934f219d137e20989d289b31cec80944a38bca24d2221c20f059e4062155c6f908860aac1548f4487c714c426e43478ece273208ac1150f6e27fc08a83470c7619343db877b07c60f2c21887b909c61d9c5208115068e18ec32687b70ef60f8c1e584310f72128c40584e30ece13642f283f5001a176c2e485d7040a137c29c85cf1a91137e8fc84df24a514e63b3800d0bb6172429c85cf8d8e348451b4539840e365c11f8d7289bf081c10486b523f21cf43e384df058a25342a88a25235a16849f98a3889c71edc32482051aa2367413a8e1f0f3e384a26cc63b0c9a1edc3bd8205147629bc1078d508947045400685d10b921bda1f1c205068e18ec32681150f6e1dec56d8d511b3a081c11f8d78868f04541e5842b07c60e9c08a83470f7228121a3c64d0f72190c3cc863b0d3e081c10284a3068e35fc11f8d56868f1edc324863b040e0824102873f068e0b1426c8d4d1a56354c1548781144d1366103823f1af635cc3c082751421128e321863b0d461edc3248207040a34bc3b58da32632127c1a3867a87c70454100cd930237081c1028200822b045400b8025003e082410583fd07c200bc0708d39040e081454180a907fa1ad48e587fb1b72007c01785dd0ba619243218207041204a4161872509fd045631d864d022a046c1f189c309460fe421484d90ef6059429c84e30d6a1d342e78fa519c2053467f89b88a73059435a89ff0d7e29c43a684e38c8618ec3519319094e155a26cc11b07c6128c1fc81650852270c08a86b50c92190c31d864d039e1dec2ab931909b214e404c86ef0c4e1d3489d898703de26f226cc4a307f218ec1f1842902360f244e181150c8605a43219319039e1ad43a686270bea18ec326877b0756073c0e18165040a13644358a710d7e27fa26cc643002e1934102802501b204a404c85550a4a1e740028275143218b4076858d13e1128e1f1811b022a1ad431d80170412007c326820b004a0f842ec85cb0bba00bc07084e30d9605943bd84a3039e068a251c63b0c9a1dec35a85dd003e00bc2e58017004a038427184d902ca268c3218207002e007c10280a12632128c9ea8e01035a340a365c017003e0eb422980a082cb005c01481c902c90f8e321863b08560f8c4b9869f07f2283c51089ad0d9625ce103820502dd1b2e10382090416029461387ff0e7e286c8eb8a23058a25342ff8a0b235a10449a387df275a28421f1c11b08560fe41f18115040e0824326820502de0294a4b8995184e1ffc39f82c50d9628fc518820f059e0e7480246cb840a081c0b78643263218ec35186b5002e00943638973147628dc06480d901321b2a4b9c205040e05bc321863b0d46005c0128973013203643b3886a92e7083c102839d12e635148144995840a081c0b789938c8618ec34f49878d8e1afc5344973802e00a40b2897314de26741cf814d1f0925ce0f589a50bfe0774103820b13462654824825d0822253434b91ad13324eb43ef486b90d609ec13c901490d73b9c13a8f008237045408d897310d525e610382051dd638bc1218edc92e70fe44b98207040a2b6ca1582751cc6091c801486b823610c226cc029002e05941028d9b1a2a353c13a899e82370454104820b02360f8410282071505046e08d8017004a040406c84d8823710a41fc86b5040e1934102816f292e0814103831902de190c31d8017004a1a8c34f8987184e25fc09a8a6f0c2e038408d8017005217d422984e30baa16bc691411b840e0814ab841158152477c08a811b08521ace324863b040e08140b7834710d5046e1fc8207040a029408d83ab149e283c4bc942b040e082411f82e50a7609341678a3d1ce61acc51249799466190c10382090c9a08144bc82e5059e28f451282c50e26264c52087991361293e05283ab12e62b6c1078643040e082432682050ece293c4bc82e5059e29c451882c50e26264c3cc8a7313631e047304993840e08141238ff90e763fea4bcc207040a50aa4b9c63b0c9a1dec10382050633341468d908104863a2208dc3f90c7619343bd8319136226b46a2811a86330c6431d864312e61a8c2d5862692e7081c10289730a764b8a4b9c3f90c7619343bd8029002e059410382051ac634144d1814d12e50c66326863b07f21dec18c46cb92f226c218cc99307f20c644b986cb0237081c102811a8d97268c0f58d448633081c1028a3b14de046e1078d04822b02a48ef811507f2190c31d80170052193408d84290632357c3bd86a32632129c04c86ca9327264c4d64d5f8152477c1fc8115023610a44b98d5f1ac9264e50d81eb13253596510863b0c9a1dec3b391989ac708147b54d5f841e356e102906292f307ac4cb497387f2))) (q (ReplayFast.packedGroup 6 0x137c1d489870ed60264103800f195e080432180170412007c326802520f636448798fc713ae0d4c88187990fce298c6938401068d275e52285970b2629349108a4689c7261c4eb8a5909c60b9408d44e3930e137c1d484e3001e290c4eb8a5914ba28ac20e820704120b143f1820525c641ec88181c306a63f1a52ec20724d5275e4c384df0752138c66d800e934f0b3c08d44e39486190c3268a5d0f321e0488184e3040e08fc85944e3840a418226fc98709c6137a4c3c00f0c8604541fd8987134d137e26f89d6934f003c21389be9327383c2ea947489bf081410384df25c6264c210800f198e18ec103864d040a1dec4d38347063207c453744df89be10840078cd9068e205266cc421001e336466dc7fd1a4d3366210800f068e203a26fc421001e137c663c8031a4d137e21081cf001e137c210800f2652204a657c2e1023526561268e769093091c731400f90920454137811b001d212600784e382360b844eb43a18742290c1c8899a8483081c84082412195003e10382052856138c4ca90852032190c31d801f00521a8c98c847b094e127c86d90fb21ce2124035868111824994007846725fe3f2c2ae910f03864d42656c4112379295652e899b14d22952640c76714691dae680876a85df082410282ef02292cd682d90af04863ada591c20f064d2b6e52d86c714a52b3e12e943c8ba70f442e987f295770e7458e4999942626cc0608a52915f22bc83143a1871a0e844cc4a738e22492a4ffc5b124ad1fa61cc8cf4824f081c10287e913fe049a4c5cec1131529c640e921094d717e43eb4a698efe277c2ca93bc949f0854536481f86064e62322c6450de101fe03f881e9483130ca1f872920ad28fe0e788e8947b18cc22e4a3b8c0a1972293c5270cb925062f28767128222fa51cc6610cbe1f3a30fc6070bde1a8c34f85ab0ffa187a51bc3ab0f35063600a8011031928ce0ef87d50f4528c60cd80c8945f05240f240eb81d6002a269c41904c60b0c11887b70806134c3ea81df2975134e20187b70832098c3d1923309a528265358efa856b1064504428b881a0ad2000c001051522562d1889491c717ac4714449891211220a7c389029d271e16a89c6903f000440f45c78fee171a39dc73b23d528b620e8aba8057104c01549cb8bde272a310c4a70c4128a62fc8cc6944f198495a4177879e05da4c8c3cb1321289636b8b3494470004697431387da0c4a291c3f30a4528863db92ae943b1064a804a1b881a3492157c40d055d28661dd94c086a31ed41a84a118c1253aa504d4711411283e20e9410856b0b5c15a4a0b82ba3cda502c707159d27e6206938693d30b9c65649d3883628a2413c3b7104d271e1fa913693830c04a22433180020cc21eed3c52a3505de1ee817692ef20fc43381e103be11dc29f802d08b625da4dcc413185926be305898387fa105c4c149ad8a4a16843e649838ff632bc4e249798c1232024b4c7f7243d1bbe18181792561065e20186eb2325046e4e1811b02cb26b40b2411b8236270c1038209032e25a41e183fb25d61bba4b4c97912d2349a4bcc0170052271c815841519b627020cbc11b138626bc0cb8979130526be103820907860fec37782c301f2260a377c9af145607c41a38a2c82cb100c3778164935b100c4f442ab81aa4c3208dc9c302360aac16b82d912f5260e4b489ac8557046c69382ab267e25a61a389d685570aacabc81970d6a02a40b242ab88060d1c16d8a5882cb082410581651345046e1fd95790d6a02a44b482ab0e82081c104820b040a046c50283e08557081410483fb2af20a5c4b486e3130610c420989d3040e0814113899520061cec12682ab025239da4c1c017004a036a4b4c3fb12d2065c4dc82db130526e616f89f885570aac7ae82a72175268e3db9504933b10741f041978c9218ec1048205052e065cabc479d8f3a275a0b2c6430c76059434f8995840e356c4b6d105047e42d20b2c16512da25a440985f3133a275a0b2c2070c8618ec34f816512da26544b4864914160ea420c8725141e42c44dc8b231345282e4b488130be6190c31d869f040a0ecc5088247047e282c72d4a11840a081c7fc85f3040e14ec505c1cf24ad25b64b484df8ff2349a0b2c99512d2547c4ca83c312d225b4321863b040e0824102869f075e0ed420c84df052e55e43e58a0f141614ec04c8165039e2bc42ab4a0f8c92190c3928205047e41744dc82a905d628ba505c207040a3fe24ffc207040a1fa411f824d1ccd25a6321863b040e08144b4869f13fe2816213816e93ff1edc4dfcd35022925a61fe87b70412082c4df89f9220e105c50284170826192432187250c7619343cc869f12d21e048cd4969944e1bec8ca476b8ed625a24b6c9b112d927c63c082ae93d31b84abc462b840e082431549cd880633624e0c4151a6926c64d889f103de269a357c5ff0d5d26f610382051dba3bac1208ef48b4b169492b49b994b228ac37d8a5c936312cc4038d16935b275c4b681f913e126960e383b2933b26744d349a3935e26e437d89c0933f070c0e78582933b0fa4591922b13d228144c6c3a3237d18ae20e862a92f325e44e34987aaf22a24100497987f6081c22084152af234d47b48200868f48843ce834712e7181c49ac5ad256521ae28380ec8f3b2c8c4d3476b83da25b237bc0b912f1) (q (ReplayFast.packedGroup 6 0x208a4e7c9cf16152766298865c93ab166c3d740d781ae03ea4e7caa91393079c5a344cd888e13324d4c39f1281269e6aa8ade931f269c3e248a985c62e823f4c78117ad187e84594050d3e197c33086630cca423484790871fde1af43b384508c231d9c3f445c1844e0e3416b907089971f4437094270ede08041d086990e8510f6342861e831f20040c7443b84363eec4c5443988361e4c3f84437886e26a421c81eb03e2179c0ee843d08762764503898f0f6a17fc45485c112be255c9a389d5099628048eb9049139e1d7c1fc8ecc899726a421c81eb131e07c44ec8437140e10f421d88a912be4d1c4ea83ab08260ff4217928b100a272401389fa886f26a421c81f113b228142fd84370ace280221bc9a9087207c44ec8a05286a27ec2fe89eb0c22184c0f5898f0f72132c4f285a3086d281650289a9087207c44ec841703d6263c2f381dd087a10ec2e08957141228048eb91e1139d28264d4843903e22764337c4170cdd28164d4843903e2276420b81eb131e1ecc50087fb07fa441c79d93e3139227541138d7c93fb1a6c3a647cf8bee00a43e749f3816a1ad448749e1816a4f5a4ebc3fd0ff61f4a3f9c7f728424952382c41b0f161fd20b2c7b90fe6174c1e181650bbe1ab48fe45c78e0a171a4d8c5a30bea26c24e9c46b096a4ffa3f8c60d0fe127462928cd5096a51d4321925287a71f8c1e949c388ee56f24ccc7df0fc21df437c8998937f168496647f18fe21fd4388881493774de416891c4935f03e432446ab8c1a1aaa33dc75f205d159e2fb86aa86b7089c1ad443993e6159c4ec843917a6281a21cc9a90ace27644d789e512ba19ec21c89bb140110e60ee85ed087126ee40393e48cf719ec4f549af83ba19ec2f589eb12ba10e621c859313c115f62c980ec88731ed421e8439087618043bf857c8cf7167c2b389d90c0631ec4ae8623274627ec4d78a008c4717cc40386228acf19ec2b389e48cf719ec4d481e9131d10de21b883e936312d4227852503c2077c4d0817f08ee49ca4d0c0d9002e116c2a9443783be078421b84391bb2370c23b845b002d159e94b89a10ace281a4d0c9a10bde2b024d0c9b1137616b40f489a08acf167c2c5856713d526f633687ce9367372c39c49b1935212fc4ae81e9131e26bc50085f324ae162c2d393a713d6159c50344cb886e10ec26549af886e10ec4f089e51352141c2654567881610f421c877f13be18042b349ab85fa0ea466449a78ebe1f1c35a8daa93372024a6f499988d64d4ca00499780e6005a4c9d4010fc64b324c3c0990259260e35e8b1489971af426541698d2205a24bdc60d266525de624905292eb0a241984481a2aa12048b4491780f2250a466c5f30fad224eaa98a08903b0624076464d8bee19323eac83f12411e7e1f38dbe8f3b179483593468ed73a3412490848e3306344ba4707848a39aa37bc60510991b3e094940c8d97199c356801e801f003c53844d3801e134a359c00f14651aae00789828c9b003c4d74649801e25da321c00f0d55024600780908c77003c617462b801e314a148c00f052114fe0078caa87a7003c1e94069801e01a226fc00f13551266007853e8033003c00c4435801e2b521dcc00f299d0e860078a04868f003c1dc4317801e2982182c00f14bd0bbe0078a50850f003ca614241801e2922105c00f13a508260078a16840f003c4fe4205801e1c62100c00f0e0d03ee00780fa830f003c4e84165801e2882093c00f122d048600788cc8237003c4494115801e2b4206cc00f1039032600782868137003c367402d801e1f52014c00f093100960078434803f003c1824017805a003e0078987004a1e72007c0c9040e08140b78025001e190c31d801f00521a7c351809b0e821cfc3158d0f28e2326420284150742061c4e18127002e0b8424f84a70b0a2952064c207040a05bc00786430c76193434f873f013618aca3884190f31026e103820502de003c321863b0d3e1d0401282090136005c1d1839d074a265c064899a8137046c1a3826f0229005e0128017003e049c04d8101040e08140b786430c761a8c252847b001e1a7c39f8741200a431c86090c9148242fa064d1a90229009601283a301b2081c10280c902de190c31d8317024d03663b58025840e0814064816f001e192431d80250242036408a82ef2af203540b287410dd9036606c8121040a03241058e20824300941038205019205bc00786490c8618ec1e183cb137e04841ff840114261e7c35180990d66138c56d412187860f2c4df80d9946a00941038205019205bc321863b0d4602641ce8126804b081c10280c902de190c31d802501b204844bd40d981920094103820502de190c31d80d90243048434f40d98192009406c83ff0d9503664d88a5b01920094137811b040e08140b7864d146a525c640839d048240a2012c017004a045450980d912f626cc17180b91379032600786430c76005c1048205004a261c26f820115121a8c8d4899301b21bdc25280c9134e284c4bd899914a60b8c77b8eff09863bea4d3c9930ed51bde26f82050412190c0078201151246a44c989870ed6005c01280d9142625ec4d982e30ded264e10286430c76137c10086a3013208240078a892352005c012813501c2138e0b085af13250d1e65789a714550806102820709c632bc97181c3039e) (ReplayFast.packedGroup 6 0x102c5de4d61829251b26afd2031601356e28280ec9aaf1af4a8442a7854e424a431c38f268e218c661c3e7198526ee1f589ba9aa722f463e4d51826204d407b80a09a9f166450fc5ff143d18ae955862a99b316849204b2b81522cac3d14855808a010c42a93e68ed71dac8679093048e3a623b5c76b04a233626a6c8710c1225bc42783690b1135263b8800a993740dc64d8298937f14944df4d45848e42d2697c46b1a5d26c6304800d136134e63a5874909d6197c23584750d452fbe5288bee9a6b1ef414b47718ee243aa697c5a91a29340e1fd8d030531337e3718cde96571ad45954d2b830226b2693c0d903b50cc619882969a4b1edc2fb844e92471ee44914cd18a4a3342691c65f294934862e192f69a370f540a387bc9a2f182c9a24d15895e12ac33192709a27147c71146a78c6e1a9a687c3ad2969153e947854f0fad341630489b087431824ade858308ea1e341d0481f8306207a150c2a10ab125de4bb90f29a070f3c2184cdba96e0a72629cc53283e094466d47078e0e39f2680c6d71c1d31fe3198c7e8baf17642eb4cff99fe43aa28ec41504c60fec8f88cd30a3a1bb267fd17519e71cac8bb486d83be21b2599c5e50bc62cca438d045271e4bf411a939f10e1338687d8eb5048e42b266dc2451cd933661228e7699a70a7433582968eb727ac36b45d78bae1d6c1f04cc98bb650040064bef8b521f323e4cbef0f91320e179814d190522562fb8894998f182c9d449ed8c161b5437389ed0a7e4912657c5c519e532ae0b0947699431a4434284ae993311ac9804abd8c120ffc38880ff1b4e2af49a28ca1079a1e241d082170ef20d146b0833e9917102c2038bde8d5f145c3574c898bf20d1a5bdc59716f52dce2f285e716e512ee2fb84bb097a00a406c8554939f1f5c0fe89ce9903165c8b94c6b83be51524cec7b904c62672629ce932112091c8604ac58a162b12617c30727312b564f686d095a306140c18016930317144c04a718a4a56f252fc2fd07011b5e37486d7003d12062408ebc94a305fc5384a0b8dc247724ccc5a1133119ee33d8a908ce31e0450d40fb8726493a043c60f29022d9c07d80870c9b210c3ac4087810e183ca4080fb0c1619342b38aae8c9b021c54e860f290203ec5b38a870ce22ab450583ad153e0b6c3264a0b8c1e520407d8993882e478a4c2d2fd273e2612326d1d70ece0e744a98955105a20bc62986170f6103ee043860f29022d9cae28ab10c9a2abc4c991c323d2210c1c18a9f1542103c9a3878105e6333c4b0875f114a0d5c29285a30bee08942aa8c3d02be056407d4993810e2ac4ae2860f16ce520454e8993075a0eac54f83871541264e0438ab10c1e52045b38a870ce22ab454e802712c620bc37d864d155e2a7416d87370e66142c28886b5154e03b42fc85a9121e335492692a88c9b2ac4307948116ce2a1c1fd864c8ce30fec5698ab10c9a282c557464d90962a849a3895f235e2b5430fd049075a47843af922c810f07bc307948107f62d9c043841524ee470c8f4884307062cf459f861f1696145c176864d169a19bc5a793470f0225844b1882d105e17dc528464d84c6183c3df85e50ece4a9c40586b50c1630bca4991008c3f07bc3078b672902021c4218b3f23d22cf45689489169e1e745a6408783de183ca408b670c3e2d34043864d169d021e0f78b3b010e2d2c16fc2df0a2e297a30fc1ef1676183ca408b67010e2d2c16f851704de31ac59e83ad1902105c305939113262d1430f8793030219c230fcb4b16762cfc11383930c3e4e3c97e90452815264e2f282df0a2e12fc35e92a70ebe14942d181611bba155cad88993206d32065a58a5f169d31ae2f288bf129a254c4aa91ad105a20bc0138b4f18a71d9c1ce87370f56312637c877d1309021e0f783fb010e2d34505cc2d0dc220143e883cf0532029419b9492810f07bc5698b4f07f6212c59f934712c221fc4af91af0bca22fc59e83ad0696478405283cd18922d1437182771416033c52d8b4305b2089c043839304ad31261a581ef167e4d1c4b288e10bfe143430c858b0b2e03a4292816101da02441a092cd097a3b2ca004c2fa9722b6ea028a8895ab2a7c3ce8aa095a3098c305841d0e2628b49a2878f1b0d29c60bd801694df166465e4a61a68e1e041c5903094bf1bec01394a312c5296e2d48a5a94bb0e747da4a5b802e02449d54a598f024a6c9a34995932a400a515c8a9148a201c51546458c6e191252ac18706b9294e08d874888db11b46894311a3ee0f94204825d0622322a528d2ad29aa1eaa504c0bd0d820a0a4e7c6e70daa007a454c9cf155222a451589cf15522914504841513360bb46034a4d9492155a504c9cf14122aa251acc890f0231aa504c2d917691d661318a0886e70dcc3ac9472939f30244e78a2b148a4dac51a4a478c6e48e251aca35168e2aa460383f7148d29267d39492948b2aa45228be4948f33dc5fd4a4583da2d1a521c8bd14830e3c63e4a359456273c2d68c7b145528ce1ff8cd29457285c6024a2191ee244695e8910942f2aa40f78b4694271ffc9d44a098e46283c2204a07883a369a502ce0f08f128061ce87b093f7089c9fc90b493d71eec9194763828e005a21bc4370ec5052e21b814a915b10dc45649e5886e4caa318c4370c6122ae21b88aa921b10dc4864823886e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x380e1e794f6938b2ee41738b948cb70be432d414f938a042c0a78b231bde17f42c881eb0c1e0274701866f1699380ea1a88fb0a162d2a6b7c50b233d2716085814f164635bc56983fb082e10ac1c181eb0bc637bc59f8b4b0bfa16443c2850b138a18626b7cfa3029e2b4c591866f03d6178c6f78b4b169a17f42c8850b233e35ba700c7fb01c537fe20d8da69bfb106c4bd4dd984d2376250ec413143a04926e8cfa3153d053e0a790f6846708cc2204d4f9b9e24125c8c2e50501053e5c88b232b9e053c6f7810b0bc616440f58b4b0a16186447f8901235a46bc6e8802716763e8c6b78d4f169935be6b78cf093531dfc4d4414f829e042a6fdc20f1bf303e46fbc005026535ee64a8d7a829f07ac591814f168e1644a4481eb169e2d343bf89a9167a3e8c6aa414f8bc637bc0f58b4f16764fcc4af8961235e22946fb8b3d117e053c5a689b9167d37de0f58b4f0efe3e8c59f816d072137be0f58b469bc703dc6f14dd1992a2cfa6bdd3f317592cb6068807f81f21c542758e5700fe0b1a591c2cb0fa12716a9d8902926f0e7c1f68b2285970b2c0854567a6f2256445e93a485970b2c59682cb0ace24dc3058d7b16221c8c4e24d7b8596159c49b8a13161e35ec57e86c10a1606c46e789549af7159c99e8937859624dc596cb2d14ed24de16585671ba237bc6fb82cb161e159c1658afd0d8202a457380c101f224dc6bd8d25097a04c4099809501c124de360850b1a6e24dc1bf4df784c60ff4587850b162617fc20a85e31bee18642c58d7b220e470c29285f71bf247c414c93750fad37e62fb86b50f9602a42aa85511346115c09f4df791fe46b49a38dcb160537be1658dd11bde1bcc5888b0f0a161af4307880b230537be2b389278c1e53b2102c927040937a62328a889bcf4d1c6e789629bcb0b9410790109bc7023c0994ad58df22b526edcba50d8e304a6ecc4192509375e11983b085970b2c87b487581f221d2680c70f1a01371650f8bdc95ab03e49c249ed81e203d400b46d18e4637122e5c403083a098c7fe89ed0b9602a43d186b501a246a43eb86d1042e1dbc10249ed883a098c4f680392352034410b8ad485970b2c0854dd5a39a04c40998dbd897a36f26e8c56701f21c5409981311b8a4efc06e4b1d87362c726e7c82f06fd371607c91c69aab03e438a938485970b2c2b38dc503d62d2c5a68d4f0cde2d3a6a7c5990a16178c2ff8d4f0c322cfc482882f01f2134c59c86c106ff0b9439c4313913247dc172831306fd34a67fe942d0d6a1b9c0548d291aaa00b407a89089b9703e42694b9183d62d3a509c60b14251e3e07c87151a710b2e3df85670c1e372c3058a13267a16640f5809d16962e449bc850b12ae34dc07c81550596536405a812b0f1e4f7a6e5c7bf0ace183c6e2880b24ee16640f5809d169e2d2c2ff8dc98a1623ea6e2c5671b7736ec20a8dc381f21c546e0d3cd1b7f04c40998dbd808203826ddc4151b3f098c9da4927805a334a2b3c5670fa3367c5844567960e1f44305810b0ace249a6d9c3f30182345e3608d16924f249c0858db30fa136d6a9a80ec9b6750d45888ae7161e36c628589831b5b1af46d4c955105e368e16d8738924f1f44085866f0216249c3e84d178a1634dc445938a856f103415b492783d62d34a1a8b4b0a16249c59f8b4b130a0b6c1139076924f345c37c8fa31ade0b6c49342b7844e0ada3e8cda30fa22c226d1c7d11b3f07ac5a247d18fa22bfc3e889989b2f183c9518aac9a6f178c47088b126f929be16d93fc8fa31f445378b0f0a162c4c587802712c620bc37d88e494df07ac2f18b4b169e142c01385ff14dd1f463e88b0795fe26660f58b3a8fa334dc0858999100a029461683cf0fa2183c04e8c2d082620145818871160d1f4640283fd0fa21b8414e9375053134de085899903d620140528c2d08260e0c1fe8b3f169e4d1c3c0859912c220b49c087ac960f0b3c69b4999960e365c4cc8d9e9b2f07ac307809d169e2d342ff84110b324de447d894d0a0a46b46cb4d9b935a03b2583cb071b36367e5898b03268e1e044b088a51b4614146cf80ec9b474d1c4b288e112c222943c085ff0bc618646bd8d9f935a059c1c9835a960f366c4ccc10b1f46178c5808b11162622fc2ff8411129a255c8d688e1133235ec58385050c3136762cb86188fb717fc65e87da9b37042c2f18d9b03d6178c5a78b3f268e1e042cc839512c2287c452850501da26b40b3835a9b3707ac1fd84131f4610ac59e8b4d07061d9c2cc8d999f6a22fa6cbc99901d92e463608b909b270ff44284d8d9d823d6c2a9439187220d6a6c4c4110f6a548a1b8c37126a536161008d009b03083c13e47798ef2155a2a4c0bd0a9135fe0f58b4a9a871b746a14d7d943e2eb26bdc5970b322c1a6b7c3f71add35ce6b9909e9af31a3c70c42198ef2058c10c4d73848a447a6b7c3f1167935a60f58b4c96331af43608b189acf1af43608ba69a031a643a54cf388222bfa641c50b0a1a2a122a7c0510a9d296625a8d009413103c52c49d185d2282238cc5a113a118ae0e187188ae315c43154c298e5e33ca567c3ef19051eee16a8ace8a4f1eec2934a0b8806282a367c06d0d9d01fe614807e8663470c13184150f460fec19849f1881a27c21dec3e7077900ee208803a89bf0ffc26f4d6588061b843eb4d638812) (q (ReplayFast.packedGroup 6 0x2e3c0608c71071e097416883e7198622d48fb8ca305050c4626d8d79081205d421b82d104ba36042f583109c3f03640e94d81971e0f941cc8cc3116653745ec4d79804a05d421b8b490a462e8c060825d05a20fa42f584091792100417e83a91b6a22d442e91f71c5d18c654281d08a472e8c2f5840905a20974188c0c118221ed42918e5105a20fa40ee885d062207920b2c7f70c1a47640b88f3309d61a440b24437976e48345e48d8f16aa2e8c5a480c1086e22d4a658cc2886f097416891f71b010bd64598a4082eb05d431c414b829618c421b82f5064133a607b801682eb05d45f3471787e653220bac175004a303438b87d910260bac88286a519c703e46f5471787461c5a64cc6fb18fb19c49894b2f87d2263238bc2eb08162edc5a486fb07d210948df88b3117230148d6882f0fba23943be85070e2e2fca596c40b2a3105d60ba8be684cf099c9774a3987061eba137c5af03b505d60ba826f1472303435e8c0e94733044606933d05d6303c5db83eb0bd210241d18fbc84df09bc606465b811a005a137c1750b6e1bcc137430d87ca47dc410830d1a0d09be40a82eb221105d6606817518224cf41374317aa160a5a137cbb7004a2d2418b836f07d209bc3df82dd17b22f241c78a41116622e445b88a1110220b4113825304ae00d432d88951809020607b80808cb70e3c3c295470cb61eaa38bc0990b5211ac9a98e1e877b16a464c436fa5ae2f2218bcbb7062e35d41cc83e905d6109445988a10c1a2f641798227249e0d543be878502ce4bc46024317976e0e641f48b1b116e20b420d860d0bee0ef43fa871d0e2e0dba166c41b08060b34821871d0e2e0c5a4e7c41b245e2cbc6bc87f4859b0b3438e87170fc60dbe20185f71472273a166c60d0836100c3fa82410bee1f5c9f68a3882eb05d4606428187321e7a0bacb2d004a2d2460884db05022f24200817507461e7c96b8d7482eb055439180f90d820b9c060841d07d217ac45a88b910ba47dc41781e5290e54d40a4825b17e60b346728987283605d4985836f1c4d0a060aa872301f2183436082e701820e6414091f7116a24bc3cf95351aea2fcc3c88ce50b5e05c425d84fe97a70f9c6da4b2d96920fa426d8bb701821b049d991f7116a10246da4b1b873231f2542c15702ba005a4b8c26526591db61a187cb19c51b2e0cd84b0877b100c3be824124f9009658683bd0a3a0092311c38b230900964b88b09161e009458886bd14ee143c5739359130502ee37d8670804b2c2405d880724ee00945898a8519521ad47108a768177000c3b68ca9100e119406f80bb0d9633a430280030f6e49743114a85a5422a1228ec3bd0a3a25c458646258be6201c3124aed829240fa28ec51d24422c3228ec3bd161a2cb45e98b090a3a2bb4587451d9e7e181407c851d187a04cc068807125820282576cf3f0c0a2bb458886bd16364b04076850722fe1bec57f4b1b8d7a1f642a580090dba2c6c1fb95250c022c2a576cf3f0fb2013c35a8605258203b42838b110bd238ec57687c7129a46b458593f315fd38ee3ec8fa30f361a948bb917b0df62c6a576c3f107ee2bb25e9cb09161a0ef479f8605258203b43798b0f1ace141c8ab4b2d961a0ef45e98b1290d3085400b43bd877a2c122d2c86913bd10f62ac903720cd0ef662c8b09161a0ef421e85a490e700b44398134931b0b5c4c6443da67e2c442f483eb087a2c4c2058e3b15fe098c9108b0b13be257c8d787c7117e1ad45808039165a46a271dc43d1626102c99f8b1107d6488458589df12ce22f41d18dd585ae10922d2c3bd0b4a2c3267ec6c719fa4de26dac2e1074610922d2c6050b4a2bfc07c8dd48b4b4d0458885a515fa1b1c9bc80c119fb33f44aa45a595d20e8c4dd43bd961a16941de4d5f905a0e743d745a58b4a31624a3c54724ad16965878b050b4a2c2471e860707d633c44aa882f0d7a4cf457f82dd1c7516965828b1116124e9c2d28aff080617cc07c925709a6162c6458b03071e2b9c1f48b130f02357c35a88cd0ebe1eb449e8947235a22f43ee872b0849357e1758db5084916962d286b5080617cc466875f24ae162c57383e91cae0e646af4e5785ba49b47d788b68b4b17cc57383e916260e8c16e91bf0b4a49b271ec7bf163320348d243bd96122c3c5828e3d0f7e2c642f48d5715fa2b9c17380c107460ef271ecb0916222c3c5868b050be638f457e83a30d820b9c1f3840b1b6a1e7a728c8b51985354e1f283991aa536d68df85a591722c2c41785a51b6938f658993a7162138eea9a92c101d9381620987ff0e2638141ae4e2fa7ee0792152c7810716388c17982a48ce3258c4488961114a19c26a9cd5312cd38b648b84fe96371dfc58d46dd8efe2bd221ec7fd0e2247643a4874b0dba10f236cc7f70db1388e1f78696868b0bf41a24ce581ea1c8c6724e2195ce463457f4e1f9a2a500270ec733098e239270dc4030fae480ca49432f865e524a70bc4030dce19843eb4a79a296454c2b18fd2817729e405e80bb15d129e653a80c114f1384e16d8a1a9c231e144a04a5582da2f5250cc77d143128e63b68773041526a62fb948e8fa316444d44745829e1f4236cc5c70e264ea452a85c30db228e43a24e09859e510a702d02b014a0f1c1b582c49b0b09a46df46cd87fa17dc9c987d30db21b343b68d850051) (ReplayFast.packedGroup 6 0x2edc3c082f30f6a0fb412e80fa871320142218c3e81932f9c3b780c90012080c36f94cb075e24241c443e98dbe1fdc2e389690f9e0f0c38587ef0d0a1d0a064c5230bee1dbc00480c9188210641f486df11de18ec45186d901ea08c416382c30e121c3c1e3802928912426652952e87d3032429183e9188122de07893cc87d310646e18008819322dc0048d8f07da17dc3b78e15073224241f4820f05c236d42d18525019222e46c68bf311024034005848f04b124263b782038326080c31c48b78012363c6084523873a1dbc5a4852317cd228e181815912d5148e0048d8f18220fb43db82d10a4646fc31c8d05180903ee41088a301f5223e842939f221d1dbe04e876f0012516c6dc83fd100a17dc3e9875f1b262f24a8e802507da0bcc60887b5081e40ac5db825d108e225c5678b488edf1dbc5ec438987122f9a3b7c0091372516a1c4cd1f17910026606800917450a1e3428a8880130a1c1c4800923d203e43cf876f10a737ac35248278ebe29aa3f0c66f18211e7e9638a5702550e26143800907121dd61d683fd261e10aa38dc4b51b6d0e26004828707120eac337871b176e0a1c337800907120eac16a877518aa32646304775850e0e2433782d507061dd4113879f13f230423cfc20f111e21fc1294775850e00241c483ab17b10e26004828707fa32fc42583890e37306c61b82db0e350e263ba8c3b0712083ca98845a8eeb0b543cf86fb0eea31f462a479f98c21dd61ce820f08b51c6e60d8c99184109be04c826e8c8b17e4487438998760e2c61f400987120a1c1fe81010e36441c3378fa3013a304432282e517b21e043ba879f14d64db49b3800921de1ca4885479f8d4a11ec25f86e515124d8c5a9868721de420c7d590e48eeb2f643c085f90f6e3644881879b0f3e29ac3ba830c8f3f36442fc87b70dca0c3607c860906191916608809d17fa2f6436082e50f0219146f493ef0011191687e910308ca19143cc471b850e1c6c04e866f18220b945ec8c99176d1c6e1c4871b050d00ae1d382fd27a21a7c5a9868500551c6e1d382fd13510e2604e828707121c6c5e485f907fa4bcc1078bf90d4a03e466a8df687131e7c04e434787120d1a3cfc2870e3617e41fe92f3179219bc60882e5041e2fe495290130df62eda38dcba3050e1c6c1fe928b07620a1c38d866f07fa1edc5fe86c101f202a46c28a1c8edf2fe45e4471b8e362e8c5e48bb717fa30441f682d504ba1b0437d820f04fe47dc49787328e4336244af471b9a220a1a2fdc3f327190a1e1438be68aef16541a8452b8b5e36aa22dd0c51e8240121b7c7b5235a22344238a190fb90d1e1cf8c54850f3034143842109b50c3625a89510bbe14ac10342b98bf21ddc0b1845b26450a1ea2582b9050e10840ba8b551822385418687b717b20dbc5e485f905ce03e46e9879f165a22e4602882f12a21be438d872129ae0d1a1b7c2e7070a2cb4491430d850e304470a8b0d057210840ba85f90f6e03e41868bc907520bf4a4287750ede081c4a883a307d10c361cb81c1116646b418686f91a0a4f1c3f0430d81f225441f442f59a0e27cc13e42b9850e0ae41738b5518222edc5ec857705e90ae63698287084205d42fc87b706de2edc12e8c111c2a5474210817505ce2d541868c05057222cc58d42b9976e304437d8e15235a22343f082b90bf60394273c4b509cd0c3612e87b505ce18049ed864b12be259c8fb88bd084a0c344f988268da71084a2d4287884205d42a68b0d12122edc586842102ea2d54602828717b21b4c6e98785148222dc41688530b27164c3d746d3850e2edc5ec8bc9070a10243cf8bd905e622cc4508385180a1e149274287961a10840ba82e7050e0bf41d485f90c1a273ca4283a326ce4312143cbc9176e10241408bb708122c34210817505ce22cc446841b176e12d4306828701ca03dc95d86f90fea1b4c27c428787a60a1c31d8130924726bc602490988421c740ba485395ae2fca38ec7b71a09139e63584e68a7f03cc07b80170932116c27244e78c122544962857108ee1b62063c60b0bf21edc25a934b258a31ac60f84770932139c64982910a7e14ac06389228da71e443698a0487a728a430685f92696307c38e83d3052200a4a7885268a9b183407c854c850f0f241e2841b0bf212d430684fb2696307c4b783810da61f8c14389bd25a9022e23d808a8da71b4c37281868db3126448746c58dca32222a6c723269510de2a68380874302647a34311840605d46b5831102ea0c2ca6583a11aba0f945ec8bb729ba22cc6ea43a18fee3042188c175040635ac012817504061fdc6088311030217dc29285a31aca1dcc1d0431187ca0c421a8c77f20624fca188cbb7131a3012180c77d29410a0e1ea83011211080e5d1817504060a0c188835108160f9c5ec87811b6a22cc8d68ad50fb90fa61f38c0505c246fa1a8cbc9241a3042188cba30616532c1d78d1f14ae3d045ab8e58850700940ba820305060dbc26d8b49073203042f58b550db23854170820f1b6a46fc45a8c0510ba47dc44c81e50d6205243af85f729d10a0e36c8c1084072edc26d81751af20c4421b828316922f646e98b8f0aba0b44060825d07d21e0466188b3116a22844f8835123ee080c17c82f70dfe1bf49d986c513ca214c14592dd06b52e3e16883e9237e3012141cc61186e))) (q (ReplayFast.packedGroup 6 0x274c2184abd9ad22c424e9c0e90c5e192215cd0f716460ae44888abd13a6073255ecb2317c207ac55e8b1097c32c8c5a68abd8d7e02a450249d381aa1e8c50249119afe2c3a15ccb230bf21edc30484b5018e31ac07b80f309320ae400b48ab95fa07d454d47ed84ba0b5448881b0850b25344aa884711120bc471482848a3b0e3c64c851c829f053c585451d871e2f92040c0810a39161e07484ca871f1fb44e98b2313622eac3078c89115607c42d181610b0e5204ab98b3f071e26ec26d84e7157a2074076880f190122ae644884d83e22d323f6c9d317c6178c59189b1175632245f587ed0b4605842c38bd109ce20745f08597143e45cc07f8bec8fdb021caa08aa285f702d4a2b413b915604ec17d45d38e22369c07f860d0ba621343f6841b0a4e360a195c25d059e0caa4fcc60913f20f7c6824cab82c2168c2c349d393a6328e5f28c9983e22d1a4b4c40112d1274e30789d2992717942f38b4c88ab16a422a49d39926516a4dec745161526c65d59555137a07c45a389bd03e22d2c4de8c9903e2183c5a683eb0bca042c16e8409136218e428586bd269a3ef45a7838f08722cfa4decbe917ca32644de858b0216165c27380ec937b183c5f5810b16820fdc4de93c90c261ee468286390d7a36a467849bd96820fdc2f2860f13a618e428589bc93a7042c4d8c9d31361326644a810a992732ac4d844e78a4a182423580990956115c5f784bd01e613ea22ac46b0132335425580f701e61152063c6090f6e17e406384e69913225459149d3813234bc4e94c7d8f72341263bc6092729307e60f82dd05a22e9260fcbe905aa2e6a5d5cb0717552e2606a874288ab115400b4b07960e307c63b8b8898f317940d88511233d31de1d683f910962eb48f08b3b079a105c5de8c71a7364d1a621d47f2381307e5838b891776148c60f4c3b967607bc54e4c1f875a32fc3078c97079a049219fc6b5030f0bf430689cf0efa1ea43af833f04ce085c0c34b8f86a61eba5c4cbaf03e22cea5abc96913512d566b789829663163c2858a1e965b163c50f4aed8c7e526a56ac4b51c1d2b3e0b78a571cb129ae3c2839326e60d6a532d25d06662992518c227111d24ce16a8932943b1dfc5c44a19872a50ba505d4db11fd176e2fa8e0f08a6382c2ea8aed0ab112de2ed84b6940b20fc38cc00d0e3226b24f2c4b513ca383c9a5884d122e1d1a4fcc83f13ca33224f9c58f139b1dfc4e649f18b1e1dfc3ed49338bfe1bec3608932935310044d449e58e1a12d42938201013611646d049cd8df6142c3ed49bda33e33c24d7c499026126a63bb80e32892204a4d0c5170a1a2cc24b3c041256d25468cf8d56855703543718a31055523ae9618049008604aa419c5a31a4d1eb62f687b307da03044879379129a255c4238831106515a63b387ad127a24fc47591af0ad10f06179840d078124ae2fa89a0924718ec4518498921f1b1c060946b26f11d8e04981c90ec5242640589e291df002c2dc8c42918754dc29386d6912f12d42fa92311e924862430c17929c11fbe35a9536813f027c66147e1802a00440c847cf9d2e06a47c146e19746083c5e44645812a023c00b407fa71e34c4096400980121b7c03f451d92e2005a269ce6f03523dba0bac0d11a390326033837680ff01fc00484030f6e03240ba82632b321054694417580fe038c06484d30ff620140ba8c1089a701fc7d180c8868f1edc269892b01ea1aca18bc31705d60b5c626431798820b6c63b407f868e032418b8415001201fc0c98403076210aa1a3c3171b96002218bc0090192531c5e4851d062e002403f84030c8a0d1c5a48bb7287205341f7951d0f6a2f645fe82f329ba17ac606885b112e4c4c0f294a7063d191628e8c10862f00240648413062e2014a6f431797920024064951d0a3a104c03f8193080630445db8bfd08561ed4a1b839f16920fbc0a68c0d0df60b6c5348c050c8a0c5c1df82f10a4a0b6c37d85eb1a9a1b840f2885b235a22343ee943d0efa03941c0813101a24b0a370c2db0df602d470e892d111a50f40728130862f0b6c2f583ef08060c5c0f2885b10c2211c417825b0e661ad4385431785b602d470e892d125e211c44c825b062d19167be92a51ef1147600492870191081e07c8207058d0c4634384ea8193514c03fc00901921b8432280090192100c28e807f100a148c701843080ff00240649583001203243708311139a282c025807e86232f9c5fe8311179116263048a510b11032600486df019102061a58081011a00b2097c963112225844528e128103032c1a58a5110e2020401640c98012100c097851d10960324131841501f230f4a18807102651c3e98980bb85b602ea385c5f71c3505d66068175176d0326606851d025e03245db80090806212c0bac6fb17b24c4c16d8670825f03243ec8009025e05d2064c0c90e1e00243e7870b298e31e23e7c7e102e91dbe13194928e87026409a464581aa1912387c0090dbe304421081750e1735dc00446df81aa1bac322420388a6230a064c5f900120354375890e80130024064920904050bd645a91f705e9148e4028cf88407032410194230011080e1018be682cb1c440b24389a8fe0742101c20328b50ade38a843e81f746e415b40c997462f242fb876f0012032440283fd185a40ac337884b25e6101460883892a3a) (q (ReplayFast.packedGroup 6 0x1e26ab98bf10b161e2440e8c838c32240c485882d117a1ebc6418bed0f022f42641cc8b17a52fc62ff93c914b707c45a747898b1616a4ae788511aaa2d5a318c30d145a183c26d878914b654fcae7863105fa4da40ae800d17e229ac200884c94d728e453581da82bb02640ed815d026518c61868a5b2b9e54fc516860f0c62136a52dccab0f1228b4186860f14b603b42cb8895101e55148944a5b8696026404b8a5b01e204ca3c4c30d0c1e136c2c585a32b9e1e242d78bf116eb4b5c4264b5796962b360f88be88f13168cae7858b0c1e0c3426d8a2d0c6318c440e86190f121ddc9018ddd2392286a318c099026604d407a80f10c621f84443921701c121364268bea82bb03c4542409782ba025c0ed4a2d861a55520fcc1f9153207c456641f983de07e45ba430d96ae0c2c0b68c831f4635541868a2d06162d5c0b68c830c1e02744888abd1912053c2fe854d0e8a26f46e48b0899130c2c0b6854d16450c361858b5702da0fe4641928b0c1e40ac4058cd707063e8c20a93eb1e960c340a78c950f0e2584416858f0f5d0c36185816d061a2c8a641cb5721ed32061c990cc95372ce40f78a9a96af0eb41fc91e916ad31c62ae879b17be0e4c113878522622d4c84840fb98062f5437d80fa97e355cc40e88fa843f02cc1eb80f5093244b400b40e78bea4b5422c80e701a6087c6ee4b57a3c2212c1e6830b04ee15740b08af387121f84a364ab785960a160ef852905092a062a69572945b0c2c65f87fb075a441c0b648518d82142c6a78618896f177425b478991fe24048d691af0f124de45ea8bfb192a300a3c4cbdd182e3254604409b9356182c51687891942026c3058a2d198e1c4c3a3869b10a129ae17e83a9147251fa532c80f2251294e58f930b0d1212ba2c2cb1f0b0a4c2a51cc2fd26d2285c5424a2f8c1e281c6484a1b912a0584901877703a20d0c3f091ec942f07846ec42838f7210747fe83ff01aa0a0c3d1899c85070ffc13180d5016614fc14e8cd30506005a4decb230b1e26f24fec4011b722d5a118c4190462297a059c26901e212e406680b2850703d414145858d261612186c5f90d8a0c3407c83db13cb4f840994851883a1f8c3c48850938f03e466a46c58c6618d43624339a8ce0ce4a3b496d92da418a4d0c5e70bc62bca4a8c48522bd12c625784b1163e3b047ac485182ee361a3aec0452ad51c5e75e8d4522091b26680809b13fa294a32acc8313422a022d2c4a70d4916469ec90a48a7f098c1ff8ab68a3b19543548df50d9105b613b816d175513f62fe8517197a4f6a159c50b12a105b60b6853f09fa183c5b3851d021617f42ae8b1316222b9c2c7841113be1dfc1fb895f12c2259442e91af105a23843e287c70c321d7c35a85911f46062c3cd8b032b0e0acc58485a526f6141457e80ed1bc64ddc0168ef28567183c2fa85db0db216cc8c78e0701d2279496a82cb00e2173422c82b30eba08022c8c60f101628e4052453f82da14740859423162610444ef896511c217f42c78ae70bce186458785110a1603b4584920324c2515c35a8afd016a1c5a28ec10b286a05b40858b0f1c022c441db8fa316050ede2f282db0b1e17f43c283930f5e24f449f8945111a22848d788e11436493c30c8729076e1f1a0b6c10b0a3a3e8c0f58b4f167e10444ef877f02da0d6e1ca8961114a0d6a28ec10b07f2214408587b907f216443a2851d074e00ac1d28daf0c1a12d453291268a3b16440f58b3f02da29aa19fc33f1b4513f62f285e715f50b2e2fa84b50a7d0a163dc860d09f909de28e805300760fe40a783ad2882148c7d191e1079a30245a38c0b18e22f5a0a7cdef161500ee029851d1756301c01d8bfb029e0eb48f08b47079a105c605802712be46bc4c18c97181100ee6038a17168e07ac58583ad050a035413b874323c21ad45f884170a22573c01d8c0a850b2e841fc8b4707e609741d681dd050a30243d988f7129a255444489c7041a0584165428597420b541fc8a17168e0fcc12e83ad0bce077465f82852b9e302c32586fb004e0bc4656895f12ca039442e88e10c3214445f88987016a034c6b081e48b9f4f8c84242cb865a0cf480e8bd6850b16642cb8777161636945f840538a3a014c5178081897e0b2c1d683f9010212fc1659441075a178c1fc8bab010e508c5f085cf0f66104464081dd03de0fdc54d954304ba03041428956945f12fc16583ad07f2183c64480a51fee10aa142c831145e4de41fa86c70509173e5a781ef1561020667c8e2523c20f342e7834b01d2024c04680808b9f12fc2e782ca991312fc44a82ca99032a1c59c8915169910be59c8b4f1696104449943d7826604c4046849885730b4c95d40538a3a0fe415c83ad085e014c1eb8523288230047d1842b18062f541e6934712be46bc92d8b4487af0eb43078c81112a5052029c3ad06960fe41eb80528b9f168c0b08c4281f7104407d85ce80a70eb43078c81282a0fe41d687b700a5320620b91e0905720ac0d8442f885e2a9c0f78b44885f27e41d683f90c1e31f444a880b1b8e10ba635d2d315592f86557865b83de2d32272c0930cb50f5e67c842b079e03a4049808d002e12649964053896a0d2c2fc80c701ee03cc24c8017150a1394049805303a2076c19e83d70ad9274e32181d88573147415c90f716460fe450283d107be) (ReplayFast.packedGroup 6 0x54fc2cb828101d9027e04f8b9b00fa2f040e086170b2e22320e0c09f17d22e6c03e8bc1168211bc5d78db32ae617d40e0860d269604c405a87ed109a0f4c1e485270522116437292d483832fa45a08db32ae60fbc2f381dd10c22fc4010864b01da0bcc04c84530b5e261c0e08bd088df027c5a08be9173601f45e0846f2ae61b0428580c11a6e222c5c8446f813e2fa423980b30132114c2d78987095611bc37a447380fa03b428885d2870b0264229945715aa12ac066857102e20e12140c09908a612ac3dc85250c1651dc140847302b2078425c46f5893214a41c245bf8b2e2df2140c09908a651dc255847301b1027e04f8b570b7e55cc30784db0d8201f427b86f50c2e0a04410cdcf11711bd6205840710c220aca5f953e8b7f027c30b88208b7b179c2f18b44885f168c2734385a8ea11bc06c41c1895611bc491409f80fa183c26d84f703e20f9c5ab81c12ae6215c59d842f1a2e02d404f88270de9027e20485bd0b7e17f465194bf10560bcc1c2809e904f142c36085e305ce209a42bd5730a1601f427b860f09b6215c446c0ed130e4b1c68c48578c1e136c03e84f72ae61b04173885717e205543be83992a6a4eec4984857aae6142c2f188278c32241441795348c2b03b435a8ad48383070430a882180fa174a3c4c20f207507063c481f116ae070459d860f09b60f9c03e84f708f614440068649194617f43e3c619121622f458d41c180fa13dc0e087899bd603b20e0c47b001a07043c3cd051945070628885fd038218623bacd8b115905ce30b954b2019018630b8f350202064c151813307ae001409b817b0aba3ecc794806110ae05ca37ac98701d91b4660f89c4838307042a688608383242c45e840b03811b16167825d1c1209fc05a84c7025a295c0054631a68e256ca7a45d389ee183c6a384da89ef2f040f88b3c88af115c2ab8fbb00a912e62fa85df097224aa25dc5250b4612ec69244a387161e142c944018a52068a195d45127390c5612e81dd0f590c3e12e895f104221740f28315061e0d42078c2d11999039e1c582f31411026e2c7838b1c2101f603e809b0c2a183c04e8c930c1e516c185816d1f46480ca448e010d6a4fac7a58de71221026e03e809b0bc6179c2f29555168a2d341d686c50eee4b5c0b08a1b1e5a0d0a04dc07d0bc6026cac587752ae5026e03e80f1160e026c073832b1c02324a195c07d0bce2d02073c07d0c2a179c2f2860f0842136c5a682d107ce25a490192d716ae1ad459f89b31481026e03e85e70bca026c07387751925039e30780e68137183c210809a81e301f48f4854d0bce1794307809a81cf26a45b9409b93522d3203ec07d061a042a03ec0e700fa106c6d3807d061a0c2c04d8277083a17f430784db16ae03c40768c7916e903c6516863100fb039c185809b04ee01f4078855d0ba503c603e80e70616026c13b855d01e203fc38891d928f2352c37a874881e301f490680e680fb0c34415830b013609dc20e85fd160e183c26d8b57183e01f4076851118f21864426890512061004417882d01e255cc3c287a9104e1ce203eca2d01320c34185809b160e2d5c41580e704ee10742fe855d0c1e136c0789573065616bc0ec81db02ae064403e807509ed0cae18582770f0a2c1c206860f09b60e0c09987af01ca24f4446832a81e336cc2858b410c320f9c521890a81cf1b441d48a2d061a0c2c04d82770bfa10744308b0701e2183c26d93f312be25948d788e10c32207496b884d07ea128c3e3875f0d6a039a368c60f061a136c185809b160e218413b86ef1056218c5a083f301e217f4516841d12ca238430c881d12be46bc4d4884d09461f1c3af86b501ce0e0c3c440f1861a28b4185809b04ee10740788631875216a60b0826e883b1574a9f40f1945a03c404c830b013609dc186815d8b5e218441587870aba1e6c074918e81e30c34185809b04ee1bbc4af91af10c22c1c208860f09b62d5c0d88933109a2b5cab9409b8c1e0c3426d8a2d0c621ee420e809b075226ac5358ca3080217f442680f101da16345038c7916ad03c61d4815c813718c4503809b0c620c340768b570a2220ac2cb80f1194612c62fe87850c32240c41695450f5d03c644a8a2e81371074318860f061a136c51680990b5204cc07a80f10962026ca9f45a98b521b44a9f45a995022d5c3688ca30bfa214220ec631083a369c2d4482b97a207c459f45a98c62183c18684db145a2d5c2d4854d16ae03b4288858b2ae60b94428882b0bfa213444a8ca28b53162c2d48ca30bfa214454048278d6a209a0aec09927720572430ca5b17d91bbeaec81f12bb518c6516863101661bbc43082fd07524da454281d502f2087a430c6ef0c6228b4307830d09b6087c17f8157069654fc65189a5070621841708788896302643a18a53096235c47ac49a583b651fcaa2840114c92186a9f886119451bbe3188a2d061a1bbc1d489a52b0e087a430c78903e257323c4cbed17a21dfc9de8c948ddf28b431880b30f120bf420c9369150a087c1a5886102f21bbc28095889907078c79047898c6228b4307830d09b6087c00a82ff02ae0d2c651879b2a8a51b4200880f227a433c3bf82e117d918c6516830d17e2183c26d863107060ea43c480f101da20742cb8c8281e30264099813501ea03c452980e1009632267ac861712fd)))) (q (q (ReplayFast.packedGroup 6 0x9b2148c0fb0cde00a20a5c07d04be06c40b940fb829603ec0b9802904c33054609860f101654ac3ce8bda8297098407d807d0c1e202c0a58f4114ae3cf438b426181f601f4307880b0296097e07c879e829754b40b940fb82e600a403e83fd0bee052c07d8b4b182a2ee40ee85ff04ba388c5ed83ab25e6083c1ce822b013216bc0ec90210302163c603422b8d4a408a10fc5ff0a2200846be40fb843e052c2fb802907fa05cc03e92f301f6185c68c40fb87fa4e5c2d7822b0b7a03ec1d5822d841e0e7481040fb8bfe0a4450f850b01f62eca115c0990b5e0e1210fc0290bee0ff40b9807d25e60dfa0a5c5f700520ff40b9807d2516212c1c192f306fe052c10f85e70b7a2cfc514820f05ca2fe43c09363202d052e2ff83ed169627dc5ed81dd041e0bcc9a387811c46103c318895f12c2097c13087691132229418f8357045608b40a5421f82e600a41fe85f700fa4bcc1bf884b2516105410f85970e6d0e1651484532915087e2ff8383043e0a449a3878127790a464288bd4843f17dc3db8a2901f212d410f8133052205640e1954d27c10dfe60a81b197f2083c17286a50b5e3eb48064173805201f45e58b3d0e620e145e6817306fe06c4267860d175617d414287ed059602d444b934a8363179c0d8895511be1afc3b985bb0c2615342688bc486ff1cc42c585970b1e03b42738bc682e701f45e58029070a2f340d88955105e25348d686bf0e622f3c0b985ff06fe1dce63c873799c603b21c2c3fd0bee0e1420b87fb13ae441c79d877317562efc9f189fa870b17dc59e85e70e622f2c5e785ff0fae2eac0b9825d05aa1bec2088963237624cc41780e5178a0e1430b8736870b2eac5e78bcb092216bc1c247d78bfe0ff4945884b07062efc9a38781199e25844b1875f105a20bc3eb87af0d6a0dfe30b837e8fc3479401344e189c24a2a3e3c07d172e00a41fe866f10962ea45308b988f0f037c03e8a9f2ac62f142868f1a8e7307bc5a14731953e07bc59e47218132274c673471b813237ac09a80ab01c2012402681d325ce1f82270c3c709c11bd628887a918921cc2372cd5b11f51b1603b8a528bf74e744a9889b0ece0a022e9ca6108862eb2274cbab177e2f3c3c08227059e223a270c0f9204d133e59e8bcb178a36cc5d544918bfe0084076446f9802300c3ce8bd488b3089c8014397873a083c17186b0861f17f45f2428187da083c98441c18872203a0b2c32107762f4a030c20f179900a6aaa81c100c203e407980f705020e5c2f3816500fa183c26d84f72ae62ebc060825d061e00a442686c70ece552ca2640298e2217dc2e387f70fe6476401486850e950c3e06c825d018207749e488611c462f44145801701260c3c2d191da861f10443da83f30bce0774651953f061e277a140d55500c203e40e0839703ba059403e860f09b613dc5d785f513f20b2c651828b050a20ac43087210ddd07061cb816500c2183c26d955516ae03e45d781c117d61fb4060957309222d5c30784db02ca07045f5807d09ee1afc40a87671832460a0e0c06102ca0e5c5ab955501f22ebc30784db01e603dc0e0957301821b042858db30bf6162c44580d911620a0426741c180c203940b2839716ae555407c8baf183e183c26d825d08b218340e0846f09231444076847381e603dc248446faaaa1edc07980f708e611bc07684918596036422985af0a52482a239c5e7120a18642fe878688df12d446c882f0e6e1ce437c86b509f21c6c22f8447092111669e491bb17d90fa62d781d8877b45d48a284c91e290e5e5a0816583e2059217ac8bf17b90b4610f828b82f2228a0b9cbcb179e009c5d54165aaaa05cc0b285bd00fa2cf459c806101ca0bd407c8b3b08120b441cc86111986213445987f724aa476420d877d051620aa17ac1650b7a01f459e8b3900c203945f8886105ea2cec168825d195a1be41cc8863199a330c4158ca31176060447083bd01da20746ce42f581f201820b9c165168a2d2c2858b390d820f9c03e8b3d00c203e459d882116350596aaa816502e621820b2c1650c1e136c1f3807d09ee01841cc80f916760b4493688b5235e4e741f4884c82e7059430784db00fa13dc03080f916760b4466689f9194505960b285fd17e231f465141658c1e136c5ab82e700fa13dc03080e501f22cec204825d23762d3c4f4884d0bf22ada04fd53f0f8d0186aaa860f09b601f427b83ed00c20bd404f8b4102e62ebc12e83972ae605945f5820f121d0e5e0308a73013d05ce030809f1bd629cc22c406182e6183c26d807d09ee0fb4030957305ea4f245a08bed175e0774208825d1c462f4410786c5110a0c068d693f30fbe0c04651417380c211bc04f406180fa183c26d84f70ba613a410780610c2e01f427b82f517da2ebc0b985a319460e74a5893f282e7183c26d807d09ee083c0b9406180c204cc2d1800485eb0e5c23982f5013e01f430784db09ee07c42de8b3b08120b44308816510990e5e2398d6305ea01f430784db09ee07c4ab983e72a7a2cec1cb820f084a2b8c36244b98b2e1382239c09f05ea11be6f58459856e1c546df84eb003612f434a8bf685eb11642fa807d0c1e136c27b81f107ce2ceca9e825d072e083c17a8cc288b3027c0998131011a248c6aa43d382e215c492142918b9a17641774281888e3344a9f41c18b16) (q (ReplayFast.packedGroup 6 0x25344a98149114221fc416840d05b6089c86a825706aa162c041930682572e0c06a82db044e1d0c3528b7b21e641ec0e7938f0255101e1c680bb00522d343b3939d0f3a254c5c2882d01aa43543a185be871f0e341a380bb0052027c1e08b6316b22d743b3939d071603544a98743105a2d6c3d8438d868e2eac01480bb013e0f045a68b3d167e0edc13b4347817600a404f83c107f6183c3ac8dde856714b45f740bb969600a404f866f078202ec1598b4f167e2cec2ff8386856719bc1e08263032e2d3c59f85bd168a142c50f85970b1e2d0c2178b46817719bc1e08b3d169e2cfc8f48b070176009a136c0d528ad027e04f8b4084831d0c6f1802c830f18341ff89cf0482061a04fc09f04da2d1ca5f853f2ae62d5c285809f04da0acc1a38b3b168e0e64185882b075e21c487443478b96027a159cb470bc600a459e838f1356133c4158b4d05d60e3420383eb263909b65ab809f005214fcab9933d167618342fe850b0bc6107430c8905120620bc41688e507461be43d7877d0f0a1fd420d8b3e813f2d0429f957316ae2d3c5f8826d013e2d1c1598b3b1aa6009a159c2b30b2e10bc5a142b38052102c28585e30c320acc47f8b4d235a372c3ef87811055027e1f2850b17e2178c2ae8347013e2cea1a3c02901f20d1c2c68deb16850d1e2858bf10bc6186415988ff169a46b46e586ee84db00a41bf8b570a7e55cc59e83ff068e2d1c1c7834b04c6116400b82eb011a378c23b80ed19361a9413643478a162fc45a785e30052107430c82b311fe2d348d686ef19960d1c59d453f8a7e0a1411545cba67a00a229fcb410052035469f84bf00c217945a78b571676009c4af91af0fde5422274c3a914710ace2f482b289cf17d436c44d187ea243a015c3f900550cbe1ea832e899f1edc2e541b1a9e606c2251cc6b181911ce32a802488b70f9458d42858bea0a1222cc0d10a7d115e1b989a080a71574029444381ee31da1e0c3fb10950eee599802482db0c2c0b64277861609da1bfc0cb12e10dce0c98744863f100ca7b41b187aa0dca0b9c6df0051018601495730dbe2132014c061153600a40b981b1013216bc6f581350e420eac38d42918bfa15020d8c029036201840b980ed052250d403e8b9716722e9c5cf8ba90a0a17fc25c429181da06c4030802902e60a4418f807d172e2ce45d38b9f174a260c6b3850512a625544ab882d105e23842cb87670c321bd4abb4291836201840b9831f16722e9c5cf8ba9174a260c28285ff12ae23846ce41b180c22a6c03081b1052203b42d784e717410a4601485f707fa0a4440287d30ebe01842cb87c6852300a42fb86ab00c22ea42cb85ff052106c601485f70d5601840b9831f06fe03b404c85af262e06c45cf8ba9172a27cc5d243858df61f6a1bfc0290bee1aac1fe806102e60c7c2c68b9f1752141450f884b17310a4601485f70d560ff40308173063e2e7c5d48ba50a0a287c148431f8bce178c5a842138e3234120b9c2130bce17d4030802900fa2e5c54d8173001a2e746828ba10bfa0c7c5d494350d562e945d385110a810c7e030807d153605cc0068d0517422e742cb8b970efe0c7c5d38321873a250218fc061042601f40148a9b02e600346828ba10bfa2e742cb8b970bce0ff46dc8ba502960a460108b9926ca2e52109c061167106c61fe88051e761c6a0b9c4731bd503ee449800a80c300a407d943500c2084c0b9825307da324c0d882910ece22fc4a68953235a226c0f78ab1073a083c9b0832102920efc1dd890f13be2a9ca3b88a8852306c4030817303de2aba0d8c07d042616bc21d806102e6094c0148b4d0bf62cfc69581b084a701f4398417380c200a407d8db92302037c40287870bee0ff403e92f302e5084e03082130e722a92109c59700fa018439882131926094c5f0421380c203ec014807d07fa20146dc950f01be46040b9c20f1dd1018603e80610b5e02640148deb026a1c840b983ab0d8a3222030c02901f650d4076859700fa00a407d821319260a04148831f06fe0eac209884b078e4ed4129806117760e74167845a86ff17fc2cb846f0dca14146e2431f8bfe2f343728bc48523084c64980fb00fa0c7c4fc822d0b2e355414888bf0f3a25345d695d717ad0a461488c08863f165c4fc8bc7045a0a463bf92f91aaa1ebc8168d7a85032f3c60b82538ece297445f422d851608aa109c02901f601f41fe88051b7217dca44866f109602943e982130ebe08b42c585970e3603b2116c4e90ba6110c5de41b1841e2d3c5a3877f0b1e416451b822c82e7086c9638f5b08ad03ee014817301f631ac3e18be107fa01f42fb92f3036108ae16583d6843b1d9c984414b8b2e14442fe9357094503ee07d817307da00a403e814b1696179c107822b17720b3c10e839d04a6304c3b388bf12a6255444d8889064e078c35842539772105c1fe87fb1e762f6c9f184588457083c1f6866f18261d9c45f839d12a6226c140832717b605241d5825f04de08aa0a5c291029605cc07d83ed0052083c172821d272e16bc3e18b4d17760e740ee825d063e0eac5ee82f3044e1034129887b10fa2284423889906ae35043d08280863f16bc6738149041e0fb45a68bbb073a08b40ee825d1a660f042c78bdd297e302210ec07d194a086c7a0821d14ae3eec008898b0c6616bc2d180ed08f2) (ReplayFast.packedGroup 6 0x4ddc68440e781ce00a4040815d06fe09046058173802a0aca0aec0e7005201841e080810bfe0dfc120801505662ed41c38bd681cf00a403083c10aba1e6c2c7809b0102039c3a18c1517be03543c28c030a1616bc8b840e7805201841e080e70822103c5d640e78efe00a403083c10aba1e6c2c785fd013e026c04080990bce277c4b08965114a238430c813501aa032c6f180e902ba142c5ea84cb01cd05760ee8bdb0b5e0a9487c40e99766142c5dc40618136018427b89b100c22eac014809b0102027c2f3858f03e22fa45f686fb0efe1f6c285826d17c50186030809b013e03a45f48baf17da2fac3f091d681d307c404f406181361efc030808101d210bc65140e9813e07c42f3858f10c22d5c4e68bae813700a4040809901360f040748de3013204cc09a85af0e42294c6448d0f0d95026e04f809b010202640b98bab09ee218413b858f27e6257c8d78323069205720b9c0290102026409a80cb01a2027c0f8809b048221844268baf056610448eb94ab1945052e2178bb4813702040148099298e026c2c384f6813700a40408099298e0c2c12085af051605641d781da810303b40408029267a0204014817315a61a94014841723c22b4c04d8bab1796144416d90ea8137165c01483fb082e10ac1c1866f0782027c0c3809b02963ee43378bdd18120b6c1138189930a41ea0a5c09f0b2e00a43378ad318261d9c52e91d6813700a433783c115a6027c2f385fd013614440a5854117b9026e5ed809b1825061e2cb809f1f722eea0b9c1890b2e027c2f38173061626c42fe8b570a22186448091af032e0d240c38322832f17f404f85e70b2e2d5c2888619120620b441587852a8a164a0c3c189013e05cc18589b10bfa179c2cb802916ae144430c8903105a02041d4818682e7027c0f881890b2e020430784f716ae14440b9884d0ece475c9148953061e20b421c87b1071620aa0b9c09f16ae144401484f707de165c2f387bf080605cc030819710560e2c179814b04c2328a0cbc029059a02020c4c02926be027c0f88baf0102065c5e8840d0b2e179c0c4821f096209da10fc09f2ae606240f8819717a200a42cb81dd09ee0fbc1c582f31aee2fac3d991d70ece2504a4a894d12a6255c3be81e3108e226c4bd8d3704b653d41e1949c832f027c0148dff055613dc0c481f10b2e363c5f5876724524e0c187408181da020404f80290c1e087c131828105ea0fec1e091e91bbe065c60a8bdf06022f3a17ac861050300a410f80810c1e0a041fd8ddf0052098c0cb91c3070610541e085ff013e179c2cb82f50a221864481882d0f5e1df43bf87e901f21824a2f92f085eb2f6c1c68bfe850317fc10f8081013e179c2cb82810a22287c30c8901235e0bd4191c02903e221345e891d7209213dc0b0875f14650bd604f85e7143e00a404f81f11b962f42140cacd013d087e10f82f50102027c2f3860f0b2e0c8c40580a5075a0a02191c08100520bd41e0821f013e2ef460a83fb17be1b7c1808bcf007647841d68c71079e085c37391a88603300c28885970bce0fbc1c582f30296302c130c5f70b461494130875f0f6224fc4a2889911ba238419186190292078c2dd84cd0aa509862fb85550a9e154210fc2f5010200a41e0809f0bce183c2cb821f0602202c13080a5075a2f2a180c597013e179c014821f17b60e3436f8bfe85eb2184040809f0b2e179c0f88be909222eba040c0ed005204ac180802926be0bd4014809f26be0f941e08bab01022f146018bd5075a03a402987811a621e6c68440818052027c9af83e50782165c5d585e7071e2f3c5ef83ad010203a413b879b1a621e14684438f8a0a2eac2ff838d082218641c78bbe87cb165c5d585e717e221840c484f70c3210441c7ca0b04ed0bd6014809f071e0f04237802907820c2c04f85e70b2e0a042cb85050bfe0e3430c91f505e90e3e0f88beb17e2062425c4301813e07c401485e70c1e0e3c09594c717e22ebc5f188610312165c208838d0c3220ac18088fe871f27f4155409f8052027c2038099026a03541c78d772b162b4c06880cb04820acc0958deb16821c440148b3b168e2d341f28b3d01fe344c3a482d7052650aa1f2c58f0136327c415877d1bf90e3e2038029013e026409a80d101960904159812b07ca0e3c22c44cb82ce102222ccb3d168203a60748cf8883b13d4ad0438f813e101c04c8029025604d406880cb04820acc1f295cf16762d3c1c3838e87cb00a41f2841d167a0fac07484cb16990f961f2841d96762d3c4c68b46881316bc70f44078052027c2038ad326be55cc0768029013e4d7c2038d772b164cf4569850516822cec5a6840905ae184487880ff1679101e07684070052027c9af8b44880f2d3c014809f0256101c014838d071d101e59d85ff0a0a178c2cb861911fe242c8d688bd27e609dc1a38b3c871b14142f1838c871f2d041e08b3e871b165c50f434787ca0b5c4ee412b84c61c5407c93b508324e1204fc09f169502ee1bf8ce8813f0d1c05d8029013e0f041c6812b0a160e3c5ac8b6f1b5a4e721c7c12b0bc60e34179838b071e107405d8b4c871f0d1c59d412b871a02ec014809f078204ac5b58b6f01aa1d9c9ce874312a62da44168597140104ae1c7838d068e02ec014809f07820fec179838b080e105c215812b0bca10763b3939d2572))) (q (ReplayFast.packedGroup 6 0x31c0f78abf02ba027c0fc80871552163c2fb8d650ebe0e741a8415d813e031c01d81f903de2b2437d80c703de00ec564809f03f200a40438aa90bce183c40989f112262b12063c0c7043e0572097c12f00c1057687b815d21ee2b9c04f8b4f06e61f44129814e84c309840a742778b1e2502119c09f1625087e06380ff007600a404f821f23d2210c3988b4f0f3a2cfa10fc02907f600ec3df80871152179404f8233043e2d3c5a282770dc6212c2c78b3f143e1e74289873109c603b213bc21f007630ec1198b45013e2d3c3df8029010e22a42f28c6b09fa1abc2c68614846700a41fd803b0f7e021c45485e5013e087c2868b4f10962cb459f421f80762a1a07fc03b2aa9031e063810117c2031c5b8821f005203fc0fac80503e9087e063865b018e09dc07f8b71020200a40438c6b168e145c16f8c3b1086098c8f48b3f29f216f459640ffa78a031e07f80c7046636e4402837300c229d401481f58a46087a063c0c701ff2a5c01d8abc818f09dc1198281018e00ec0308173039a01f603e81f507fa17e497980ff029e05b607c9317138e110c26b40ff841e15746fc40c784ee0ff401d816d00c217e42ff809f122207d407f814f0dbe073497982e5018e266437d825d17f232b435292a501ca471a063c03b018e2baa07fc16d03ea163c07f89990736545a07fc55d15d61b7407f93f2850343dc54a8d950052021c55482811086098c8f48a8d29f22cc4548428195162a540138961105a1bec0148087155236542c7877f13e2142c33d87a88467183c1198a8e84ef027c5a7426f81aa47c2136c6eb15a9099e04f892684c30184129ca0503be0f7c1658648818f018401d8af915f62bd401386df018e258c57480e511221eea119c03b28b503a61ff83a9142e13a417e832d26d221a204fc0e9013e03a4aaa41b18dbe0182074c0e9036215340304127882e049c38f823283eb098458041b183ea03a404383fb02aa1c8c07e8441165606c44ce41f584a603a4a4681f501d250d4133826d0c9a00a2136cb2316220eec23982911151099e074943501fa00a46cb8b110f8622aa093c26307f647c43d1875a81fb098c1fd87b90c1a32d40aa872301fa11045128a0f086a412c37489b481d319bc074819302da049c130c1eb1679049e13080e90b320e7c09342619ad203a2120c4b50a4e11b452c41f583ea38c2074c26704c209043dc80e721ee018406a87a301d2053c87b883f00c1099e5888261807630ec13085e50076090404388a90bfa0feca1a860f0946099c0f785170a82163c1db87310c322cfc1d68905120620bc416833e84cf00ec307943509460fec1db884b1541098601d8be0848300a403e94351602073455e87c31221087ea6f83cf063d082e07c897883ab039c1078afc832f1c5415b80f92b29061e15b80f90e2a13ac6f5894a82e70354375840323b903fe6af896081e303fc07881eb02bb018401d860f28b62cf4097816c8297183c55e8db928b503c607880ff029600ec3e893ea8297018401d809f1b722af207fc061007603fc04f80e7160204be18680d5066103fe01d8061013e03fc6dc87ff162202941c1858f024f1d9c7da939c81ff00ec07f8b130b1e1dfc19040ff813e01846dc803b162103a62c7876714ba4e72030c03b06e62c8c074809f161617f45878b0915ce03fc337806081ff00ec07480ff013e10540934061962226f4030412786e62c4c5848b0f0a162c8c58585fd0bc6183c4de81250c321dfc1c193bb120503fe074803b16460dcc0738b0916162c3c57f85e30bfa142c04f812f06e62c2428585e316462c2c33789bd16261dfc1c240e981d236ec04f40e981d203c6a1a809e81d30dcc01d80ff01e2049c074814a82af01bc099414b80760dcc0738ae716122bf457f8b1319e60c5458840e981d2201436680ec825f1504588412781e203fc01d837301ce115c5738b0915fa2bfc5898cf303ba09743d68b11185a26f42098a1f1e9503c607f803b06e62c8c0738b0515fa2c2c57f80f1162503fe01d837301ce2c8c04f94c7029e2b9c5888b1319e652b2074c5051611039e0b68b00813f00ec085409b83aa076404680d8810305cc22a40618bce2d5201dc08119c600ea029c0b5026900ee0308bab005200ec040837f00a62b4c1e084170cde09048f08bcd002a2f2c5df82b3076e2f1a029c08100c200a401d809f00a62eac04c81f109ee2b346f5874301aa344c5f182db0a1641dc6298227075220aa029c029010200ec04d8061013213dc1208de307fe09dc02980ff1b4e077c0ab82350b1e4f4c8ec876b079e338434c91ff0a022b7a04dc7110c1a049c38282670e8e1a6c10540618076020404c809f0bce00a403083fb15a60f0420b866f08560e0c5c4837f04824ddc00a82b301ce026c0748c091b622fea074c30b0b1e0b6c2d78f59296643ca04dc5af0135039e04f85e7029603a41488bba8137304c5ed91d70ece089c179840d129a4c144508149260e0d52030c02901020c2c120815905160ebc137403b81ce2eac01480610782026c0978bcf182a2f7c01d83ad00a61e6c16d8c80825f00a4073808106fe090400a82b3025e09dc5e3412f805201841e080810136039c1bf8241002a0acc3cd874301aa17fc5d5809f0bce163c6bd877f12ca238430c815d0df6142c0978bd482bb0f045e58bdb075a) (q (ReplayFast.packedGroup 6 0x435c24590ea8523146c7388eb709720acc16d822705210ace15986bd05bd146e12390990916427a289d2e30a763fe4286c2471cb5107620e8dea88131204090837f0d4a14343318661039a0f046f185af0aae003c204450d89020484004927126c6073401485039016183440d4481824200241d483ad102a140c286871727e2214c07c83172856443c10b8481010d143628183ad001220541bf809909ca070c352955912da44142978217040e0c5a281c3ad075204841bf8b1f0a1a13940e18d3127be556407c868f0a05143628685118d1235b4099450d801220549bb933d010e1e6c8cd4481a4e234ea23bc69f24e2506a183c74715ee1d32090c12102fe070c0bd81b0824304841bf85a303a60c1c23b80d8860f168c53841ef890203b20accd1b078a0a62090c60900d20dfc0048099011a024c272857b039e0d2c2969399103e346cade8583078a0c1c23a8c9b149a048466d8b610e8d026e2d1809a80d30dfc2868b8926be07bc04980690c6e0884272852f011a0c1c28b863f0c6e1a84145930b02dd01a606a80690dae4684288406986fe07bc2728093011a143406a80090c660884289921902b214a428c80690ef6155228cc3c527f5144e0f780930a1a18cc110808d01aa12d41bf85c50a2607341fd829707aa0f3c215851783861d8a289c4750b121a2c9ff451181aa1e8c461450d81aa04d41bf84e506960354098953726be026407c828b050a337c35280870f3633e418b91028a17002401d4021804214161f58fbc8a03023411c44fd8916229a010c0211be10c5e010831680130084004402580420092139c02104e513de0108f6689df008462844e980423852271c0212a39133e01085b6899b0084a1b44cb804235d225cc02123a112de0108d5c8963008463444a38042292a248c021161911ce0108c1a88df0084627446d8042146a22dc02114cd11660108ad888af00842ce44558042148221ac021187d10460108b6c881b008462a440b8042319a203c02118c90f960108c6287bf008463743bb804230c21dbc02118090e6e0108b86873300844f7438f80422fca1c6c02117b10e1e0108c0c870b008463a4373804230721aac02118b50d460108b24868f008462e433f8042317a196c02118c10cae0108b288647008459b432180422ae218fc02118410c4e0108c34861f0084615430d8042308a180c02117010bd60108a9285e3008428c42df8042311a166c02116bd0ade0108c4a8567008462642a580423102148c02118d90a060108c8484ef00846464271804230da136c0211889099e0108b1d004907b65588b4f03da2fb2130c0ab025253920bbcd430e921d3438686a28237046c0bb82c88467199434f421f878609c2105c07308f107e60108c1083ef13bc2b741ef81aa04d20e6c02117ce03c60e692050042002406381eb181e0f9c3b391d712a6256444d88bd01e107360108173039a07da0eac0990d4907360f781d5039a481401081eb23ae256445e845b1746304499e8bb683df07340f78021180a25cc60541ef804205cc0f781f7a40a303a0f7c1d5039a07bc902802123ae256445e8953105a30345d18c1103ee00843b3839917b21e143d541f78042106c14581f7068e2eda0fbc71304c64bec45b801703e3024c0d841efa40a07ae0108b4883ab00849028bc8839b05cc0e681d503d630240f5840b168e17b4175861083d700841cc872708161dfc4ef8961105a07ac60785ad0bde4c820f5c7670f5507560108bc902e607343ec8727163107360b99205018e008460280210816277c4af91af09b60734a568c0e839b00845c68b8b117e0aac49c41b1805a04d20b9c02125da00220b2c165231244bc3d2919682cb4a0c8c587a72261057601086e0829f00841d1839d18ad052e0108908825f16c4313410b80422ff207fc021174503c61cc820f02c9039e0108aaa804f205401340c780422f2204fc38b29b9021e0108c8680fb00845f3406180422eda01dc021181d00a601089e2804f00846288ac6804300840f881f715ce008401d84212aa90086013807d004200a403080f10416053a010c027018e027c0e6891103d601f40148087025e2c043e18020813f01f404380210f7e099a043c027021501f603e802704c200a203ec07d004e031c0f580e700420cac57f407d804e031c0f58232805343dc013c029004e03fc8e1838323d2031c0f7803b010e2aa4010809f15622a7c3bf8276804f03fc01483fb1096031c0f7803b010e2aa4010809f156230ec6bd832b12be1cc48d7861e8043008487b80610296008401390f7157a01840b981cd0c1e01f4a2d4027818e00840f580e707de43dc03081dd013e183ca2d8abd15fe2c4c48883fd0bf210443da85ff004e257c8fb81b1039a09743258d8905e23d2c20984b703aa0e7418989e11c11008606381ef005200ec01081f901fe49dc42191e9158652240ae41f983de00ec01480871552179c04f860f175652045f0873115620eb4a128c6b0df627c42859261154d0086063803b00520c2c01080ff24ee210c0ae880517c105760148263013e183c40594f903de00ec01480871552179c04f8ab1154231ac5988aa68043031c0ae803b00522f8461d81f5013e07bc01d8ab118d61bec0148087155217f42f3858f13e2008428580ed04da2a9a0aec0c703de00ec56580290076) (ReplayFast.packedGroup 6 0x138408980a48497092c88a4155867e1afc5e54113857a10dc20c8fa325160f141e483cb07f60de41bd82c1022602cc0aa879f026604c40208ad102cb05740024155826212640a28a3a82274a2c1e283fb08320de416081550832181409981311b7e010405784fb02264aca0aac41902ca05540924165a5160ff41fd83011f4610641e2837905821e7c1bd873f0266059422c912a82cb04cc7d184190f3e0dec22c90231f4610641bd879f02661164098804102ca23ac01290c504ea2ce41b9814d1f01059604c81c501da0594981834488b31164002824b074a491c0e2802488b30604281443788324b6a15ec2bd203d0c0639e86f285eb106421b40bd817a116406082f4817b02f405c83008adf06a40ce8f608ad3391c0ca8e4c8aa726548424345a22a449c244911e81c7038c3bb876d068a0eca2a0c5531d5d016602c8f390a81154e2a7848f09063a82247c48f12a1153e753916d090e45622a0c48508d914fe5a281e917c514ee2e289288a5f0ecc1da834587fe0d12293c4a10d4914867b881e31de1146e2af85611fcd099e0128b1d076a44541da80ed04ce447c23e911a8a272b8453f4503874a009226fcbe514d22fb225bc1e9168e29a45a7449d81da141c240cb4b03d22fa220ed1172242131478544078b5640da1f2ca5517f50f8e039849d25c90c7618e8bca86770ceca2d438f8cda233219bc33717c50e169e18385091611f475043859d36121489f433b867616b4000433b867617bc000433ba4ae000219bcb4517f62ecc5978c02864307a40124273873e09ca189c2eb05cf0b9418642dd85ce0c3416e8472860f202c41242e785aa0b9c15242918ece3fac8eb4285904a4b2a141c31300120c82139c6010efe16542b4426d8bde27fa048c017012205f41f442458bda1f2211ec23d01fe1afc01d423d81fe00ec05c95151629066e30292c118f612d49188da1001a0f8a082c63328c1040e6b38b9f0d7e300206bcddb17fd00be08b81df0792105406b89ed01ea18bc017842b009212640128a7f288e0e9c1b4810481af077c0818b2b01ae1e8a081c273022e02a435a83c92b722d9c6548305020602a435a89b715690416541826d0022041208bc285075609141ed841503360b146c38077163e2834344802f009a045c076419b850a0eac1d68245047a13d407682830d4a045c6c8819b19f50a0e1228285082a0f2421883ab047a13d407683ad0e7e045c1418290822f045c0e78828860b202481542919232066c414428587924a2a141c06d022909ce017810507b60f2405486b5162d09161e48415085603e41d681df03c20244122801700ee09b654194b3123e32ca122c0a90d6a0f6c1e48011005e041458b421d9f6a1f020f8cf7b03523a120e8ce33023a3aa2093c7cf036606ac72140fd84c60fec07e80d5052e08340f5800900760fdc13786b5233a2c544a9889b24ee202c1418127018e08741c640fd83e2039c12281d101fa09ca0f8c26307f61b8c6dc8299007608340f880c7048b47a45b341f183d60fdc3b391d712a6226c984838d10862d9a0e8d02f0dd60fec3b741c78ece24da0c3c285059629ca0bbc337076904ae00488148243198c334874c80d30ffc1f08a63149e034428c4001824204ac0e6818707fe05dc0958121000201a41bf8133026a03e407b80d1005a2a1453681d1067a05e481b9377038e314c72c865308fa250c9e0848b0e0d071e1c2826d0b82101a0c3c0010b5105de0908001001202640bb88150d4a0034899814f220a0c5c21184df02ff0e4c1f2417ba4864b940b8417780d20264046837f024204ac0c381cd060a0ffc000809314da0cf481b944f09ca0a2cac389c10a5234c40e2820106764a747998f2502520e3c31c817b02ee35cc875417ba22a426412290d6825700041bf809b00020dfc0bf8a51012620ca090c37f024204ac0bf8a5102f607c2095c37f0242000404d412187f60004215841725160f04043879b26ee0184684838c800301a4148812b00020f041d69435071a002401d806103f2031c49c8622800304ac09081cd07520e0c00481c700fa000420e937700d20e341db84b707fe1e1401d8061021624e416b82270042223c8418d5920ee33d435a81610b5e1f9c65084c70ebe269cae38eea838f107414880010e2218340958121039a0ea49bb806906fe002424080d10a2603dc05d8503150a071c183450d9d3a3aa423e8ea2860f0c1c14992e30a761432289c41d0265140e24080d1083a0a4400087110c1a04ac09081cd07524ddc034837f001203dc05d8a850a06071e48b929d09f21754aac81c72b69140e1838af1052603b44bf8e7109164262240c135083b04840e6837f09ca070cac343299e1e3e2c53c81e3073505de24484c51e3900060958291024207341d493770012107c40780870f3642f4715910f048e08fc762906f01320ca44ba800102ed04ae09582918242120420e80090522213c0e683c100524bf4281441d80124cf4405802903990a46240812100d20dfc0048409039a0a441fd8099011a024c272857b0386073c20e85291a3510765248c9b0aad102613180f9187a0b0c20c83ae852304842408409039a0a4420e44b9985233fc3969190883b144c110804b02690a462048481024201a400483c10052352c40584270c1a1fd420e8513033619ac07682911d06))))) (q (q (q (ReplayFast.packedGroup 6 0xfec1f78013070e2b4c402884b03f200ec1c6809f295d004e00080e700f6031c1f784e3041e0bb4009806104c6210c07e838d0216143c67b803b0ff61c2c0fc86b5013e4852009c07b018e0e7410780db071a104c00986f90df607e43fd860d0fea00ec3be829080270004073807b018e0e7439382a301b60e341d583fb08260bb41f784e3041e004c0be811102122394496892f126246bc43f91d704ae00ec15882ad0ff60dbc0fc401381ce1c9c063839d2866004c058911f0a2a143c08e80ed02163c24067809081631a94a598091016202ac14f8f691e1a0474891417d9e9e3d44952936d0ff63d4c0afc7670075036e151800101ce0bb4113870f03f2083c20b83490e4e000403d83fb0c1a526483d8adb0d4a5014a03923719b6348c331826515aa16bc2ab815f01b501ee00080e723d2018416c817d00f60e320bec26902fa0eb44ed807126e109a61e0800101ce47a411a83ad00c20b64a01838c84bf0acc237420f841e091600080e6841f13bc1fd8f3b15a640ac0fc806105b20e343c08a30813f1e0420787b507160bcc8d688a1013e211c3ee835700c2096c9d040698d6601a20fac387041e08ec01d81f5004a36e457741f5807608ec1c3824504be07d41ee823a84bf0f7407f825f017a040406f880507fa543c171815d1db9097e29183dc848b0e1c11d803b1b720f7205ec101017901ee1d6959902c201eca01423b8076084600480e6817b152405e830e841f00ec00480e703ce07aa0c7c3f504221b0c13f4157831e098c0ab420596a611020c7d2970b56488498b818f00e6252c972843e831f055c13480f9236636fa0c2c08d0a2d060e2a7848f0a81055e017841501f227920a5c19d1c8500be0a5818f005d044e31b89f4805f10540a58113184e470c0c18185240e00bc7d1821b244206e40ab87671bf630e20dccaed0371055e1ce81572051044e0178fa306d610241c1814b0306061420a9207005e1df41028b39041e044c61c420f8ece2f0c2c5862710122e92102c245030a08143b383ab030600940898bff041e2d2a102c14b0306105490381131825060e12284150296060c1028185240e08ec1cf872723861bcc5d3810305ca431a0c1c2050e4e10540a592071f46097c3798ba70306040c1728f4121f9097e017836b1f461022102c205048b052c01780f90c0a4c5c63d8d3d258908160178fa3040a470c1b58408840b06140a58205073e08ee9028024840b052c017877d082a481c0c282050e4e1bcc3b38103226a03e4a939221037108163b383830409083e0a688e2840b040c7f58a7a830b06147d18b3c830b052c7d1818507562c0420a9207179a0e0c017877d041e18b444e8bcb040a2e5a107cfa3029606141d58b01070610549038bcd005e1df41b58113179608142048b96840b23dc4a9882d0f5e48842ca8bc682270eac017836b02963e8c20a899b1012044c10d922106c6189c345896d0f2e129c31b88c8830b052c20a92071f46470c2158c27078e2f2c5e68b9711ee1afc4aa882f01f20b2437c82e50e65052e7d180c7029606142858fa307e2081415581eb02ba1d9c8eb895311360c9c0a682d109210816085814b082a367c07f81850a163e8c3b386c707e207ac0ae8245077e13420fec37326f20d520a5c1fd1f4600240a541fd9c0a07f493b850b1f4654ac13741fd805e1f8c0fe836b087d07f601787e309c105560aa8372838f1cfc40541859f460e7406340f5873a0e941a8402f81ea0024017803a83071c9c3798bcd04be2e9a0b6d0fd0e5243fa0abcbcb041e2e92089c41502d903d64ae8113075603e4098813301ba03d40ab82bc82db0c144048749078e189c3a5865f058a16ac6eb86a281a717cc004402f81f2044c0c283450832367c089816d030a0d140c182f506be0af42f683f707563e8c20c802f08620f1c8138709038e04c409980b501a6126405085290d92051c0fe81490ebe253c0f241c7838e2c5482486b50ebe07f432781330e9a1a6c26b402f9f46044c3cf816d030a0d140c182f506be0af41d5841908520de40178dc0838f00941fb85ed12ae20c40b289531136031c04e81e3038d059610281e4805f10a43cf8131026600bc020823b0142174466c816486f30bd42f683f7083204c409980b501a6126405081df0a52114c98a8147029207944328959162a41244c786b50ebe18840fe86730c9e1d1a0c1cfa306d230f43cf818302ca04ca1a2cfa307560d1413743638e2e3d041aec553285608fc42443458f7e53b20c2c11307563e8c20c87b9068a10a43ff818504df0e1c13780c6868b044c1d58fa3088a0d7493b83870f7e09bc1b982e50d7e4dfc39d910884df1f0c04e4205829a031a017c1e1005e36fa0b6cfa302260eac59e8ae703d648842f78fa302260e0c1d58ca7040a20245a584290ece09bc0b687b10b16495a0b6c93f235e539c0b68b7e84df16543b387c314022ce449f8263235e539c53d86b504de524ca5c8b850efe465a12fc1031bc905b607c816d18f646cc98b83e3198908160f58ca71f4649dc59c820504be0d145c987c316c90d1659e85e1041e1f0c50e906e8437086c9638301808a04d2160caed25b1081620c93b70861061613184370d6626744f5836306060814162418388320da40c28183058630f413489af1b7d0af608983ab1f462fd407a82f48227) (q (ReplayFast.packedGroup 6 0x7d423987670522254c41687ab0f021e141388a1307750a46009837323ae2ce20d3c3ad0026295c08082910622010495b81a68623004c52b8edd023a23bc05e4291875a0a42187c47b08d90c1623d8456860311ec22a42f588f6112a179c47b24cd0bc623d846685df11ec23042e988f6118a169c47b05e103b624680ec85a3142407642c98b3603b2162c51501d90b0e24380ec857f121407642bd890603b20f9c47f01d9040e0f981028483183412042b98ade15a202cc48500b108be340822e838f1f8c0e340cf819e0f72149c03709f909f60c98b1c81e3108407842678252259a119c6890465099616695ae845f01ac226822e84b706540d58fce8497034ca4f4225891203b210fc2e105ae11ca10acc1f0da22eba084c2151eae04247534215824638d2109ca2b148a4e4c4544203a3c20fe40b083ad079a310a0c4c0130922039401d83a5082e1c9c106933d00c20b6c109838d044e080c0c482c88407173c3938ff10d4a085483e86bd0406042a10ac60d15b5084e1d3802b2189083607391e10c51045e063838d03f2083400980ff07da027c08b420d9026203c39382b8822f045c271820c822f253444281f9018e16d430088bf076e07d401d87270012204c073801301fe045c4e882130215045e06381f9129a16d445f81f50e4e204c00980ff00760ff43db8601076e0e343c0840f07160bcc12d821504ba08940308357082a22942eb89610fba1be4813811707c21edc2fb8a111a4a168c2498370841b25341c680c707160bcc0fc840f0f021a5c3ef8961114a0d5c112820d092208548eb81ea842b096c49e892d071a031c1c581f90f0207d401d87270f6e002440980e707fa004c07f82e904ba018420a82c3058a045c37c83e104ca4fd4a62810b01da1eac3af85af28c908361c681f90f02103c1c582f30fbe2584452835902ce24f40c984f713aa366a04fc40f0f0246b4992809e83ef138c0f583f70bda0e340fc80c7117e027c4a641f38a363f7c2b2918a82073f5c8af856322cd021604280ec81af040c06b41f187ea0d0419e875f041a1f1495e827c82db12e40b68cfe83071a1c0b4c1f708f1058e0f98183154504fe0378fb081c7011c16840d3802a007405040d1805a34d2033c4a50d4901562c181690b01014603380d101a6015436f8009225a009479f8b1d042a0142069c0550706019c36f800901a244b40128f3f10aa2c7202ac06701a20154021813480ab019c0688055008e04d202ac0090806019c068933f1e7e1b7c896813f053614640698055012a038c1da875d0f964b2209fc0d10601038e352813e80a3058c02880e282c7058c02a413f804a07c409f80ea83e342fc125901a827f3c24262853e80cf04fc033813082f714a44cb924280cf1edc0698009267e181416980670dce12cc3e593a705de002409f813501a6495c07b905112ba0022033c009027e4e9c06982d31e7e1b7c99f8403119a0a741ea80f900ce14fc012922b066d019e09a829b24ae10cc0bd86a5043e03e407b81f1083a4b8403383772a8907c61de84c709863c3a0bdc743004a05ec29f83a5083a131c8d8417b804a0e947858f051e0e130c29f413f80121814960813e82e707c40b987291cfe06a47ba41739d0e06a47be413f8012034c0bd925701ee1acc0948293080604fc46682d30dbe1edc0b9802504ce0a8e299849284cf03b400480d3080647f479f86df267e0a7c6758e170186120415e81a90a7e0a8c283872b1d5505ee1498009080604fc466837f01a6495c099826713fe48ac1a284e5038a0cbc0bd814684cf04cc00482d30c0a3cfc36f933f057e4b0435280a100e6099a15fc009080604fc3bb88cc852700240698403027e251c466413f85a6002436f86b50daa1b9c149828d015205cc1a4830f060a098417a80090ff20dfc99f84030f6e2574188813f02de252c03884eb002e50a415f886c827f04fc4d184050706002436f80251e7e12dc26f430580120d2435a80a905a64cfc06987b712ba0c121b1c49302650d7e352829e8693002406992c90f6e034c004933f0c0a0b4c37387f90f960bba188c0c306221a72177c6b50152156419385d501760bba1a2c08d25110c9e2948558833303b40cc894319d50c3e259800885df0bbc1e9430582661a9405d956f053d0bd64e587cb0bc10b4e20180090dbe2574168d28f071e1172072c00901c90b3606985f301c90b260c584f71f8d0af60d4850c85731efc0fa42b3874a0e8c1c98b26854739f473f847d1cf5022604480ec853f12b41c280ec81cb2d9c07280e70f7e520406783ad053e32fc16981f925ae0e340fa87270df613bc51586711929039607382a305660184a408cbf03f213347d180cf05a61efc1c681f50df64c4c4b18891105e0ae49fa826501ca03b466a810a85670eb41ee42a385465204158c3ad053d0ab65bb8558853f5664030429180260572074cffd01d109fe2988cae84df1a9c464426b8b5a0092134cf3f00110996360850f0e69083e3038801186508161e283c3244906667208f8b09163e520c1c1e9150d03be077904c82fb2b7422e40ef81de1a54349868f04d503be0cc904701de12bc076904706d211ec315818281fb0fd42b340db8bda0b32067c10101fe004c5b340b1873a0cfa048c39d218901ee1fd94b91ed2197c102401383d601ec06384e3041e) (ReplayFast.packedGroup 6 0x1d400590150246016465d410d80ae3ea402d80332012125c803803700161a1c0418193007a40347b181d700ea405465d88c71196246c41d832501161d9c08690191e562a2427a90112026130c394851c80eb1d4490e8ee30cc248dc00f83a90b8e289a02bc0332012095403a803320124d0c8038037001609540c9803d201a015c091808b106e20e48fd88e719760c048e79014806700f480680330585015e09e805700ba3fb41ba819080eb00cc8048497200e00dc00586870106064c01e900d03b6048c91a9047202a3fb465d805d00b3232c41d808a8067020c0c9803d201a017c0a89007023201642ae85611f52220c7f692e30492198c3429005001608a49b1836d246a3d8c393879b202a00cc089812301ce07d40458deb026a20dc0558075009a488c00b813702a508a601e900d037e3ea42b08058841f048c005405980be064c01e900d00b20ba208cc193007a04648064151807a117c04184470955046680b855f2426016646988f3060900f6807803d2012016472784a70232002c43b9007008e16b42cf800500da028208cc0591c9e129c01e9009144634b40058877200e24840a880550231054602c8e4f094e00f4804800b10ee401c9aa8fed0a8640542a28f6312420544802834306360d440e285a31f5200141a6840d26b60a2c165948082a3016472784a7007a40240a8900710ee002a0a8c19300b2393c25385b3144634b43ea4119907e16ca02cc00b00b23b7408c803d20120afc2509007098a0544107869f0cea285493a830e841f00f480482bf00b23b7408c84a1200e131401b865105e607ce10788c480b300f480482bf03e616c40a884a1200e048c114819d036606a47d490051ec6411c3218fed1e561a0402c84c32022197c23b4229806e0afc02f808b004a20e425f820f91ce0c3a0f9c03d20120afc2509007006e017c041812301ce04cc0f9820f0116206441a4151807a402415f84a1200e048c0a8420f8cf21a04809851f1fd90546393829302a2404433c84d882a31c9c15f830124ea285201ec49b007a393c114800a807b34b401e8a2300e6126c0a881830c3a40620a8c03d1e4a01cc24d85a70e0500f6343849b144634b401e822b1e4a2114039856b02a2083c7998a028457002c24d8e4f0453279c99b9006807b002c24d8a231a5a01e40c1803d1c9e279c29e9006807b126c48b8d2d144620fc5118d2d108a401c1149017093613d4809867700f2002c34392d90d46414480a86510cbe3d8c3a79011007a1aa4261845b0ee908a60058687093634f472789e7107a401a107c73f203107ce7278133026a06a40ce8f630c863ea20eec009102a4062096c68d09ea11e4443812c839f13142648ea8839b083c2f8925727ca28ec40483d304fd072603695be838701cc27540e9883203a20e0c3f32711069e0608cfd00c1069675e89e7057e45548b48ec1163e22ba0d1c3870d7e03fa0c2c3f707ea2ce20bfc3a302fd030e33180c2825f239c16941138ffa04ba02ac11304da0152089c11300aa073c0e4853b0346011c0c241a3839e015429d81c90ead06162f781a4822701540e78c7a80ab01541d5811301325202089c055075602b4a4040db82262322056c009011a01541d583a9039e0724056881f038201f400480db1f3e441417084db03d600b464140db8582063a056c05507520eac0e6405580aa069c07380db075a004c04c81cf039202b42ab95b1038607740c289212632068c34185cd09f107760e481cf0aae0234049809908f218cc22e81a30a5208aa0e1c1c9039e155c0468093013208d4a2c93df082a18cc45b845d080213920c2ca5712ee295c08182bd1a91040e870909d047e40ea056c055034e039c06d83ad0026295c004808d0132073c57682c127be11e44bb80ad0252352400282bd21c208fc84e40ad81b6004c1d68a57034e039c0048aed27be026416081cf12ee015490e808d08f2024c0e181c9015a19b429b845d0eaa0614059810309620e6c15b82270a4102b6081832907760d1c0f9878880ab069c073805509ca02b4974418f8aae14940d18920815b073c0d380e70132036c00983ad14ae02340e185850392024c02a84e503c2126405681dd04520964292818e84b31a9446494350d4d08a64bb8d49044a04ea0eec4d508ba19b429285550c6e18cc4c083090f32105c1f09435085200a202ac1a701ce036c04c81c303924e6429683c5079a10c402a86a50ffe09bc0c740558a5a01540c7c609133d01560d380e70392070c9cc81cf011a16141e680db075a0f142188c2f2532004c52b8977001202640c78387101601546a4816d044a19a409d40558a5a182c9cc83d9185e077c004877b00aa155a0c7cc2f0a5a1ffc3cc86912b7904ee84c90d7047e40ca06dc1a701ce00040d380e701b600240e18383075e01f426580ff00760f9c1708425116a561c8d784e526f202cc08540db80fa070c0d380e7011a0ebc1c180830996087c06d818f0275036e004847308de036c28295870d6a1b1c27382de831f002410f822709964f7440a872703ea0fac21288b91102095a09dc30b0012128c1ef831f086a1ecc1f5825d084a26ec45988b51172102cac391f7235e22042088499031e412458a825904ae07743b0827b0d7608a4423813b1da9069e1ee838d0706004c1d681a705c60bb416c8373070e))) (q (ReplayFast.packedGroup 6 0x203c25d81d303c20362104c08d005e082442542a59f4652020edc39f03b50a4e0268134852303fc060810a8517042c07f876711c50a1e4b0882d026d053e011814f101e018486782a71ea908261e280c8815b026405641b7893204d209dc13b041106ce0d990c3036a39e20d9c1b3036e3a02137c80f029e5442136c09d05aa0182133d14f0db645d212cc74702da0e1a12bc313070d043e8a7916310ee45d206fc2c505a22ffa05ec423021e2a8a03ac0e7002601d406f80bd1df5092613d8b9e843f087c736420f841e434a120d11322322474749423587864102115c767050508a67408eb10e563aca104c209228d087e84b891d213508662768332841f39fc48e90dc8413191c8ad41fb9fba067475441db8592075e3b38d98839b15642ef8049266904ee09d8877057e3a7209dd14113ce3a8a081c13b10ee040a0dfcbe503d22d1a0deceb1057e45820d3d1750337279c75b417d93ce06bc8a64037806e28d20a5c14b03520654725414b82963d7a09ec4950a8a05f423c41218fd60f8208dd47d0d4503a62f7813d059a046c4d58e25101e03a423a81210e9611a43a44121827a03a4166811b1356389440781810b864bc43c68573040204840b08778827b046c0c085c30b8a168c2c0411b82360b347d18023101d046e3c1945a81d30b342e480e91f462052074c783027a0e1c352910528b60c5c074811b05cd04f61d3813c83234b341b687cc8307087c15282cf0619054e19d948082370e1c40a82eb2a41008e03e945b29020024000843901e2046c2a680228237106ca40800928b600040a9871100fa10e407883a90fe21e443c5828b02f203e415a8219023505e60f584db0076069c31c4153870e324440a84cf0de60b7488441518de6133c8844023868a054401180f307ad0546542815102f218ec272813482a30ea417e83890786032209ec3a928b504de16487ae8063094c0188a04817302e40f5412f832604bc2858b66825f0e340c985ed025e07e41ca945b033a06840ca936f018e062407f88f705ca254c43f882d171e095a097c7d90f7e0e340c9872728b607dc40583f920561c3c030412384a60eda08cc491004a04649f2411d80f2060a08cc02510022c4c08c86052582003408e81df01520b2c35a8133236601cc273411d82ae181432e81cd0a520b2a08cc80714562c445738601023a24f449f91ad235e402c8eb811916060e9c580411d804a1dfc63d858b0f521ebc3b3838316020fe408c894d235a277c202842a823320245878605004a4b0453b82c515ce17c425a88f7162a2bf435a91c30336330496a8ded01862352089c0b9021900c601889b6821b097416a8a2081df0f0c9ae40c58e2a409a053c80507fa3cea035c06b07b901d6176838680d7004c17180fe80bb3a7c43b8ea480b745248ae891d1d5900de3c2877f18e500ce66280c3191d007e01e900d00ae393c03a803300ae393c01e900d036a007a019c0571c9e00f402d805d1f523fb401980ef200900ce02b8e4f00ba3fb402f90090d2a016c7d4803d201a1e9c3d290152476405a00fc03d201a00cc80b900f003e015c727830511e249949098037201100ce02b8e4f00d640240198025097e403c00f80a70cc64d8c005872705d204bc46840a780ae00f4255406ba01e00de02b8e4f092e401c01b800b003e00f4806830511ea20ec091808a80af015c03584a5201d01ae02b88d7200e007c0058057007a403480484a9018a0bbc46791fb00d640543d08449202e4064143901080d7402401e80570952031400f800b00d6404c17788d311e6234447390070cc2029c8028055021a1c9c39492372032404431f863d0f961bb4a4b84bf06720c3c08088a8821b002c02b82d3060213144a486cf1db9029e00f8057007a40340db830480d7402401e805709520314803801f001640347b49011014e40543d387a10892401480b88c1124a49947f6806b05e1029e01e8057014e12a2062c03d201a19f433c8681202e404c7f68925200a1e9c80a80a7a6da406202bc03d201a015c80482bd00150166301922680af002c01e900d144634b41129007108a403a00fd00f007a40342ca857d0aba015c089849f094a0014804800b0abe158480b8fa90d0a016401285f5014e40143d3901520321d447718661018a007c3f291a280b30264073811d29023b74009826680af00f4806857d0aba046409b80571f521584804849f1c9e043402c90050f4e40547718cb102c2289a02bc03d00ae393c0de84a5127504de08c803d201a15f480b81fb0abe1e947d49009200a06fc24b893a823300f4806859518f60092089d00f007a40342ca857d0aba044c01284530bea046434281371f52029c802945b0f4e405480c8ee30ffe4d9a09bc113007a40342ca8025097e15f422990071c9e00dc17a88cb1076016c107808a814f48d41b680a70aa1046601e900d0b2a00942be8d2d202e07ec3c2877f0f4a1e847d4832b0646401480c901506ca198456a8241041225ec3e58a468227403c727803d201a16542be80332012125c803800b006e044c80b81fb0f4a3ea4802901901de3fb4091805d0116039c41c80090266239c27a84f306021c9c40d4113807a403c727855d00ae076402cc033201200f48068059200e125c03ac1af0015016602b8fa900b600cc8048687032600f480680ed006e) (q (ReplayFast.packedGroup 6 0xb44af885d0bb602043cd83b70afa008c27b818b0b663f8a016c027005a039a018c00f021600241c681f9004e039c4a691ad005b3254091401d8e4e00240fa81eb07ee00840fc838d018e027ca57400f897e1c9c00481f503d617b41fb8021004e039c00e894d12a6255c8d688a110b220b4418802d002600940fb81f9071a1e0464a840f072a1f741db803103ca02d405f80b7026a0cc40418061055e1bfc37e82f905ee003c50c81a10721003e004838d072a07e41cc802100261c9c0fa875f0eca003c45681bb02d6208a018c395006100b600e895710622534393800903ea07ac2f683f7004200e44c48149005a07e41c6809f018d00e625f8290805b002400e89571062254c41681eb097e1c9c0fa85ed004200b4012809d018207e41c68989072a1e04018c1ad0f5d00b61fc83ad23c2080c1e685a315e5007625f81eb0012008439381f523ae41249bc875f003a02740fe83f900470eb491f401d8e4e00240fa81eb23ae17b41fb8021004e039c0098025018e07e41c683950f02008c05a801d0292056c0f2802d10be20b46f18136803b009c07381eb0e4e00240fa91d70042004c01280c70046032c824838d162a1ad40ba89910ebe419c1448031026603140bd937700c2089c00e802d0c8a01cc590843c803b07e4004802107f6004c01380e7003a561c17f80d300d2062c1a0800f0b42109c8564031804e039c06581f900120e343c0812900120e340fc802107f6004c01380e70176355407b93772b0e0bfc030806903160d04113800f084e134c85e85a10a71008e393800903ea07ac01380e7004241241c681f9162a1ad40ba83fb00261d7c098813500720a7414d8d0b00fe01b403087bd1f7e089cac3818b0b42003c77781e31edd003e01380e706fe14940048491071a1e04207858b059211ac6f189ad10ea059c00780610aaa4a7437c835b0fb9002605c8fa300d6009c10880b901ce00bc03084cd004607ac03e8031010e00ec04c802507560024a5683b6813305341454009804e00240734087899a009c108827704e20c54140403180d607e403e81eb00d6009c10880b901ce00bc03084cd004600eca568031076d002604c800880fb009c10880b901ce00bc030802306e609740f5833f0bda061410d82cf003e01f4043885b129a2c5413d825302ca08b408c4087804607ac01380b901ce00bc030837304ba0b3c03e806b065a13348d689df00620d1a03ec373004e084419f835503fa1b1c4aa8889038101ae043943500f9008e0358ad3004601ae03580a51f46516a035c1f9014a009c07380b905560094064841301ea478c01780610166042c06385770bd20edc03581da8193009c108815f018d02e6043807c813306041d04087804e039c36980010842009c07380c9010e008c6aa40878172021c04c84e904e20a041d180fc817302e404381f88193021c0fc80b9004e108410881788173009c0c380e681331c9c0fa40878da6021c21080270fb2008407383b7216e1dfc4b0882d07461ebc2c5857d0132241c078408788421f6401080c9010e516c01380e7001206041d483a0810f1084013802101ce02e42108086819310843ec80270422039c407878f05ae0182043c027042209ba010c02128b50206013807584a6039a010c021010e009c108880f01ce000403a817f04ae020487890cf0d4a02b40d24021810e009c108880f01ce00046aa817f10e2033c87890cf075e02b41a58021088606da010c17f004e084440780b300fa042c1ae87170bd235c401084c71e05021e0138211101e039c00080870f36443c06480cf804e039c6aa8182819b250c008886e8193021c01380e70422203c3cd910f0002095a040ccd501e6020205cc42f001102ce013823a814f41cc1218e7a814b009c122409b808e0a4a049c3b123c502364b78c9d09d501ae2d085250321009e1ee802703d6079c04680cf017201ac03082b12912031c01d91d70ece254c4aa889b11120e5a035c1eb019e0f7405c81e7011a01ac080825d012603941fc820d075a00ec1e685ed02c207c2049c0cf07ba009ca1a84cd03d607e40f3808d0e4e040406380931372212c1d5803b07920f2c05294ad122a28ac41f810a812707d41c685ed0c45009e0f583dd0c52004c0358027061613bc1c3809b0756104c05387fb0125029e09283dc813713bc31481eb004e0c2c08b83dd09de1fec0138629002601ac18583870127057411e408d820223f2013c08d0202024c3df80270c52031c0498387002607ac158811301fd024e06380e50075023621083dc80af0e9414387de80ab21ac06f8aac8013036400480572902000421c8055101e1e3c04d80b300e9015606c800900ae029c02a9481011a060406483cf01364cb40668092813701540c0809a812703640048057290210e40008075101e024c04681291a7247bc07480af01c103a60c080d900aa0df40048057014e520404680c907a2003430484fb0af203a40a740a780aa520400084390c120f5417e830309ca12f4079932d019a13ec03a91cd12de053a03ac81104ae054202bc0d900aa0604209820901ce01ac152801301b201540c0935b15ca057402b400980121c740e980a700e9074e004948080eb039c1c382c500e903662d180d929424cec1d483ab06d6054c21d835c81b3060429294a1297e270c3ca81d90756) (ReplayFast.packedGroup 6 0x7c01380e7267a00b2010c1951f2d007e015801f004e0024108880b005e00848008028805f00040c9802701ce00bca2d402d882a084400483068057007c01380e7001e002410887230a9a1bcc12c401f80c200241c380ff05aa007c059802b00120e1c0f582fb021900ae0008193001e009c07382c921e6094c2d9401f804e084401d8009070e03fc0f582910219000601380010026046403a80248027516c000c009004e084400090ab0002004c07f8001003e105401380e7005e07ac009800f00120e1c108802b081a0cfc0aa88f712aa20bc17283930e6643f486286f9020a16e405681331b0e0aec111402b800207ac009800f00123bf41c3401f83d6000400f802704220184009800f00120e1c16d802b063e0dcc113822b20f6440457682368057009c1088061002600241c380e7001e00ac056802d1dfa0cfa00fc00100c207ac0098009070e0eac16d801f0057009c1088061002600241c382db01ce003c86280b10d7e00b456790fd020a140200fc00f01220dca000c02701ce0004004802701ce04ac007800904ae4412007c009004e084400f880b01ce003c34486a500563fc4672930a8057003c3448035004e039c01782390012378c352401f801e1a240049327046600d46818009001e1a2434f86630ca24c9c3528233004e0844015801f2212436c267803f097e0bcc0f990f08057003c3448031006a00241199237264e00e41c382db00a600ac1fc902b1fe1014e01380e7076200bc030403980120e1c21680f5219e44e43979124806b516c018c00f0d12002401380e700621a9401a802f246e4c9c0008009004e039c095821104ae442429584ce806b014c018800f0d1200d41d58e1907d100d6004802701ce04ac007823300a600c40c9868912de386434f83171f96198c0ee8e8d21ce436c1278063219e0dac8874031804e039c007834f0a21003e0078031007200d400486a5003a019c253843319da155a018c035004e039c19d8031006a003c004802701ce084420983fb1f4610c435294a90b4a202c24f84a50c1a2b6c14d81291642490c2a84031801200e402f80310047008c014403180be00d401c83fb0012009c0738211060e0f3c11a829701aa00c202fc0350072004c1fd800f0012009c07384172a26478c35285a50762127c04a808f01a2017c305852d15b616042bf921126ce419a02fc18b2b0d00e60a98035806a003c0298f310012009c07382110d4a01a424f84a5011e129c02f818b2422019400f945b00d600e2032c035001e014c02f818b004e039c00486a5011e484425380691e62084412b806500d7202c20b860b280e19840c7406580120e1c032872f0b21019685c823f20d1017e007803500a6019402f800904ae0e1c142841504d9017e004806504ae003c35284a7004e129403480531e620844405841700be00240138211099e01ac854823f20a901ae0128009004e084426781a11f8208fc7db4065801e002435284a7094a127c03480531e62009c108801f0072202c03284cf004a43d40d08fc880cb516c20b80090d4a017e69094070cc236aa01cd0db210a4424878806521cd00d600780531e6200d4a2d8009070e009c073802f13b6018416d815d003d00d601380e7001200d409582111016003c352802b093e025425284a7295200e465b85568073009c073860b0f262b442bf80f3248500d601c803480a7002401381d501cd00e60048783005100d6004802701ce04ac108803b00d2095c0d19108805b00241c3802701ce014c08640238012009c108880a803b002401382112146478a007c009070e009c0738023005a00d400e813512fe035439780691ce608fc007403580120e1c16d8031006a39cc11f8e5d0cca49c475f872d1d5100d60188009070e009c10884cf006a00e431c86bd007500e6131800907f601ec2208299042e49c201ac009004e084412f402d804600241c38251049a091c01680350e561cbc00580090cca49c485040358062002401380e7217242347fd812b19da3dcc0d4802500260eb47a0402d8046091c1268009070e009c073801d026a25fc06a872f00d23fea011c0090d4a0e1c01380e70422008c1ae801f03fe00b425f813512fe03540348039048600d483e86570e5241fc9b681c724e20c6484186630e9e1e840538f5916f2126c46088cb20ea20ec02f867d011624340c986b9013900e603480391d0901a600480270422518a01cc0271cca007c0ff800906ba1a941c382110cae1ca4743936d038e49c418c8e8b0cc61d3c33f80a716f2230448686b70d720a0a016c0310012008c1ae801f0d4a0e1c4bf8069048641f4394802d20fe00e483940698062002435283871d0a1ca40168e871cf600e661285271a2900c60048027042231fc993402d8986042a011c0090d4a009c07382110cca0074938869f18fe008c09a8d71005a1dac4058993025500b6004838719da05cc2d780248047009c10880090cca1a7c07386a5003a31fc9388023004a00b47a08659099e025c88483ad0255008e00483870366008c6768229035a38e2016c0090cca1a7c013821101ce007463f8387002604ac31c80b30d7a4422011c1b3036a06a46768f76803b04d406a8d70801f39741238ffa801301ac0048021003a0fe4007872703ea07ac2f683f703f20e3408587810062412458a875f0d6a)))) (q (q (ReplayFast.packedGroup 6 0x9a055c5310129029e7c888771f150246164918b22ce024475d891d22a606a405340a980ce021a048d16722f621dc8a982c923160244053c5451f39024604881951fcd0246164918b22f621dc476915280b7016c02ec05d13ce0afc8a140839cfa3a8c13a8e5480ff0ed452f83b280c714a404a404f808234fa01ac3c907b6047c14c88868033014401a8135026602ac00c85450a6a151c1564019801e019409a8133015601fc02880350f6e0384443809b003e11e427a80910c6618f43488083054609a432086f1004609940b6931f040a00da000ca3d0001005e00c84eb026601cc03384ff026202bc020801702e200b4070804f004a018c0e581c508f2051caac8d1b0c660f14380404f89d604cc03981310082064c050401981ee03cc00c804f00ca1a94053809b01c2028409a40a7805a035c087404f803200e4006804f0926035c05440918a260092027c04f003200e4016800d0bb204740b6809f007200342ec811d01ee15ac079802d002e019401286410122098406b814a8123026c5ff802d01ae099a027c01901ee4144027406f9fb221dc7ea404f81e62ddc09a401981e603dc01c802d001a1acc00a8017009e00640a084930a8a0d7a00cc02d01ee013c00a801901e6005c3598039001a01bc048835f013f14a4249406f8a5205644b5404f82520a6c0328fbe802b0054439401981ee1acc0798039001a006400b814509264b84352802d02da0a7c5ff80910a8608d48338065004a2f2c2c5848123c60e0c5a585eb03ae304a016c00d0d6a02c401c8067016e027c063928f014e00b405a80a908e20a7c03780d1097a005c0a180d5097a1ad405484f11b7e04c4028804f051a0a54090880c81ab02dc04f80a7016a031c94780b1005a11c414f800d0072019c35a80a901a212f435685d509d604a400c82a081a307142ef856d028a4bd2053c0c7251e027c05b80b10ea60344238855b0aea095463f8a2b004601fc01f80a681a3031c05b80b10ea6027c947835e818f02c403280c6819f06ac71f40c7816e02c40078640813f02c400780c7013e1d0405b80cf027e0a7a067c09f016e190494740c7816200e405b8055013e15d400680cf0c824b7c06340cf813e032e02980ac816f02c404e80b1001e02da060d17922a221dc8b240bf819e065476740b7818202dc05f80550e8202c401c800d0196031c14f40cb801a02c401c80bf00a61d0402a873d0326030435a80a9019603444a5820b0926205c29985290a6a02ec022852f02dd034605880bf00a61d0439e80b70182032c094853f01aa034406781951da23b4c43b8ece81a303440ca8f95098a3e2a06ac06d20a103467ed84c51fa5033e76b8edb10ee3b62065c1310082064c0e180a0818f1ad4054813301ee124c03c85290362205a060c0bf00a6064c05640b7817e014c05880b7018902fe0588067017e236c0608669016e0194376803f0159013e028804e818302fc05880c1018e014406580cf09d6019401280b9009f00ec049804e819f02c404e80c1017e02c405a80f901ee032c03388db018e01443768667007202e401d804f09f217542ac9051053d032e05f80b100ce236c06080c700a21bb433580b5053e3f6c06480f7013e00940cf8195223e15ec7ca40c980160a7c0988771008228fc07540c7817e02c406080b5053e1bcc01f80c7012e36f409840c781f2019401280b9042a43aa060c0bf01621a9414f8065014502fe05f802d18fe00fc06280b0817f02c401c86b5001a0304379803f017e031603280ac818302c403280c5018202b203cc07902d1031605880390d6a003405f40c1816200e435a800d018202fe05480c5017e04ca062c0f702d10306060806b04150306058800f001200fc01d86a50162019c4a5847900f230f42b884ff0d5a1bb433595a8817f003c10540b9893a14fa05bc09b251d02d63a086a481673c9448b81328163017c03440ad82c63162053c77f03d90296126823f04ea04e4734409f80c200ba000c13d000100ce019800080b30164000409d84d6000204cc0e30001025e93d8000812b28ec000409382ae0002048c4070001023e312800081171bdc0004087a34a0002041d3410001000e00180008103323c000407fa74e000203ecca9000101ee4be800080eb2b04000406ba4420002034d2570001019e30d800080cb16b400040638b4e0002030c6050001017e2f7800080ab200c00040539012000201fc807000100ee40080008073187400040358be60002018c5f1000100be49a8000805b11940288c7e80570ed45674029835e461a013c001001a31ec013921b005204a49728cc4805300042f89219025246ca013c0010c0a009c8d9862f13b1009e000860500e604544ec4023a2a63aec4f3917a803f026c14f401d8b560002009d2c90001003e2cf80008013037c02a8aa680030004009800f0012008a000c01d03d6003c00080270422031c1cf803b076e17b42ca81d6803b00743c989bf003e07ac000802704220e7c1648fb90075007e00780c6803b00040c9945b082e00040c9801f0126003e0098001001e00241c38027042200ac01483071f46007421381eb025e3fa200ec01d003d00a67d18029176200b40008009070e0184537838c805b009c108802b00120c1c014800f070e109c95f80608057007c0048189070d00a6000819328b6) (q (ReplayFast.packedGroup 6 0x35442a18545206e003402f80a90a62117401a85df015e007c4378001004a001409984eb11da006c1da827d04b63dfa002c087003a0062000c01d010e00b400680a900ca017c01080070a8614c42a29037013621bc22e80350bbe02bc00f80050002006609484f10032005a002c0530009007e83380e0800b00941da827d00d10006032801d010e00b4003813311da026c050807108ba18dc0078021206e00d4000863509d623e4002863310de006c00f87eb00fe21e200fc80d0e4a03bc04c401b8c6a18cc01d80930e490006298801d001a017c0008362800f0074043802d001e001c03e80530036005c97284f52a9d006e00e8087000e014c352803b005a0194012800f021e0a7c06992f500363e8c3cd8091006e21ac39783e51f8d006e0038021003a021c02986a5053e010403280a1003603841fd807101a6003c09492f5012600ec016807d004a092c05381ab00aa0ec4213801f04424aac00b401f853e001414c83d5070206e42a580c102da0c72003c021003a021c0168065004a003c00f800702524b7c050804700e6009cadf86a4804f02840398129004a017c43380b900ea0284039808100e2006c043802d004a03841d2853f00aa130c1da90d7004e02441b389750205009e0df877d00ce00ca003c01d010e00b40078133000e02cc27a8019004d001e00e8087005a001c0328025001e017c14f86a500ea036c02e81bf0a7e00cc261804e80671dfc5f6401f80420074043802d00ca00940078011002a0104024804b0332001c00f80b3007206a40d58195009a0ed418580331c92394c82380a48067001c43b84c30106114472a401f803a021c0168011002a003c00f8019025a009e3a3801680430074043802d00ca00940078135026235440368045002a010c0378021007a01dc0198027017101de016807d00a6035a01ec03d00ee3b92010c087005a0084012406f803a021c0168135026201b40328d51002a026c022800f016600cc01e806f00ee3b7c43b8ee080ef131c13c8b9e80df40d443b903c8067026c09a8087005a010c098806d002a00940198077004319040104033806600940378275173e130c32080be81030ecc159805480df3c4443b8f12806701bc0198077898e0922037cef710ee3be2035c3b504fa0902034c025013621bc030cf810352065474a92df1fa1015688a88772235013e352877d0842019405980870e82018402783b500aa1df4210806721a204fc7e18565037e2c2a033c0d3027e0b5c170806704620284273801500d1019e57f81e91675015621083b50d4a02cc09a813300720b8403380550d1201dc1b482390d46561c66e81b700d30c8459c40678842017c11f82471ca60cd402581770cb20c9c05d404f80ca02cc210804f1576019c211803880cf019c31086890235013e0598065009a01a434488e9009e49a2034c0b300ca0134033c13f06f9018621083b3056601341a780d327d20e8c85f8fcd2222421c16b83530aca08ba02ace69057e4252013c02725ca0154016874680b304a404b40559e4a4b943a5404d809a21dc4f38e90809b3a3c15f9110807300e443b89e71cf900e673d82bf21a100ce871887721b100c60d48f94805f033c7494029876a2aec86040078062015415f82c322de00bc0428df3005204ec2988007009900be02a805f006600c415f82c322de00a409d802f00ca004c2a28f971be6001c033803924fe3c5a02ac031005204ec003915b1bc206bc0de85450a623e4c0d4804d812a0272019c029027600bc00380b1009a3784019404d805e02c4014813b0062001c15f8df3006500c601780290276001c7518cb91d520af40de8031006700cc0434039809a21bc13f84dc8067019c09a809b0a6213744374031805204ec01780311d86030c0454031805204ec0178ea31d520af40de8545013a21bc004804d001e017c1098e330326390c0a5812700ea07440f1818d15320db444f402f80523adc8ba82bf22c500a601781a7005100be0148031005e00cc75482251d6200e47614033805200c401780ed13ce45bc01c9182806332e44f38df2805f00a4034858b088e50ec0308007023a00bc7548e3700261a9493c811100a601540b881331d0a2a9c55780bd039e130410e8e330ebe0732017c0690052279c2ad8447287601840fd802f004900a6003803300d601640188061096a01bc0408029089e49e4716406f815650ea035ce0d1b9a198c1dc405980b200cc8a3817d229e156c0378033228e02740be4059a06e01ac4a580cd166900a6014917480673a7475b86630066117402f80111286003c03440339972001c25a80950a62016448b8032808f008429a8545001e007402f8007001a011c0878493016a01cc42092e500c2004c27f8747002e12f40288dbe816b07ec0cd806e808f007400680210a8a003c02f8007008e07ec09d894b023a02cc0308219058e01bc4f38ebf1c6e39cc74282a902222a72037cfd5033a3a72023c0210a8a003c00e80431e4a02d40378fd5033e011c88b40b5801e3c9400e8fdd033e011c890406f8042003c7928043003a21dc7ec819f223a011e2d281070392021a010c14b008e3d7c0d08f99003a003c0108f9b1e4a24847c988771f19011e023801d001e052c0ca80211fca3c94490806e808f06b40ca8fe0804300847ee400180e6011c000402780e6) (ReplayFast.packedGroup 4 0x18a002c01d001a0004032805f000a0b2c0ef809e800302a4032800f003a021c01680010166252c00284f50e8e005c047920300a200aa002c133026201cc06e4001803a001c3528065004a0014000829f010e00b400592df1fb6067c88f81951f2a354409480c9066a092a005c011002a0104021804501f6564459c400780020074043802d00ca00940298007026a04c46a8804500da005407d8b3903d22e6a003c005000e002c02c829e8017007404380a9000e49e427c4007810e014c0028001003a01940128007003201aca5a83b504fa00a402088e9001608fc8444019801e007402f8075000e036c04380af0baa0014000802d00ca0094ac2801900220054020804b055a4b64344897e8033021c93c80af005a038400c8cef2b7e0234094897e803302bc07083ff010e177402f807500a6003433282890d461a2410395bf025203dc05d820f043e298cac3815b048e107c1b2802e800f17742ea805f00ea021c029800500020074016800d00ca009400790eb053e1d1c02080a125be3f6c038819f032e552c6a48289051e001c10b82012b0a1e6c1b0911e800f017c1258ab30ab1001600e8087005a003403280250152017c2a185310a8a40dc04d886f08ba354401a85df015e007c0028053076a09f40304005803a021c01680650136))) (q (ReplayFast.packedGroup 3 0x4400b800f00022aa43008065003a028c02b83a5081e2a8400a81950016151c75c8e950ece0e9c54f401780ca007400080a3001e1a9406d80531d890056554860100ae103c55082731ba1004600e80888017019400e80010146003c72080db1c8900260008ab0800f0004003800f15521dfc5584007800201940078007148a272408c40078efe019458981e7169d0016000808700ca032c00e854500ca000405186a5000a00940048ea70d4a00c2002c0050a621514000801d001a1a94032800f012a343405681a9023100162988001003a00343528065014632cc04a4001800202a400292c50002007400682cb03be) (q (ReplayFast.packedGroup 2 0x3400480111966008c084869100f1004635280530025002e00080c480130014032801d0002028c007829f01b6016a001c00700020194007858b1552000c08c8b1314fa0e8c9de90b68007019400080ad0022001c0008009155e000c2a3803f000a019400e80010146005c76281ef04aa0ae2004c0070012) (ReplayFast.packedGroup 1 0xb10002017c03d800a8003000c032800f0016046400e8085000e001400080a300be)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40413 : (runProg 6 (evenMask 217) (s40413,get4 s40413 0) p40413).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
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
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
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
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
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
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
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
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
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
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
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
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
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
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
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
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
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
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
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
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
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
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6375 := (m.poolC false [17, 43] [60] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6447 := (m.poolC false [18, 63] [60] 0 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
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
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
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
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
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
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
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
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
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
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h15 h16 h20 h52 h60 h64 h78 h79 h80 h84 h88 h103 h104 h106 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s40413 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3300,Z7499,(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z4247 u15 15) u79 79),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1533 93),(R (R Z5283 u15 15) u79 79),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2394 45),(R Z6630 u52 52),(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨Z139,Z3512,(R Z7575 u88 88),Z139⟩,⟨Z1118,Z4742,Z1118,Z1118⟩,⟨Z1822,Z5807,Z1822,Z1822⟩,⟨(R u49 Z2591 49),(R Z6822 u88 88),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z353,Z3759,(R (R Z7675 u52 52) u88 88),Z353⟩,⟨(R u93 Z1287 93),(R (R Z4924 u15 15) u79 79),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R (R u103 Z2028 103) u104 104),Z6184,(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨(R Z2810 u39 39),(R Z6979 u88 88),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z548,Z4025,(R Z7810 u104 104),Z548⟩,⟨Z1412,(R Z5160 u78 78),Z1412,Z1412⟩,⟨Z2237,(R Z6452 u88 88),Z2237,Z2237⟩,⟨(R u60 Z3006 60),(R Z7242 u52 52),(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3323,Z7515,(R u65 Z27 65)⟩,⟨(R Z933 u84 84),Z4362,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1606,Z5449,Z1606,Z1606⟩,⟨(R (R Z2483 u80 80) u104 104),Z6681,(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩⟩,⟨⟨(R Z191 u84 84),Z3572,(R Z7608 u104 104),(R Z191 u84 84)⟩,⟨(R Z1147 u88 88),(R (R Z4772 u15 15) u79 79),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1858,Z5986,Z1858,Z1858⟩,⟨(R Z2677 u84 84),(R Z6850 u52 52),(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨(R u16 Z370 16),Z3818,(R Z7707 u104 104),(R u16 Z370 16)⟩,⟨Z1329,Z4982,Z1329,Z1329⟩,⟨(R Z2055 u39 39),(R Z6270 u52 52),(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R u103 Z2832 103),(R (R Z7026 u52 52) u64 64),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u16 Z572 16),Z4107,(R Z7848 u64 64),(R u16 Z572 16)⟩,⟨(R u20 Z1430 20),(R (R Z5216 u15 15) u79 79),(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨(R u106 Z2270 106),(R (R Z6490 u64 64) u88 88),(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R u60 Z3055 60),Z7284,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3375,Z7537,(R u65 Z62 65)⟩,⟨(R u20 Z991 20),Z4466,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5537,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2513 113),(R Z6758 u52 52),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z267,Z3632,(R (R Z7635 u88 88) u104 104),Z267⟩,⟨Z1193,Z4829,Z1193,Z1193⟩,⟨Z1935,(R Z6026 u64 64),Z1935,Z1935⟩,⟨Z2750,Z6876,Z2750,Z2750⟩⟩,⟨⟨(R u65 Z441 65),Z3860,Z7736,(R u65 Z441 65)⟩,⟨Z1356,(R (R (R Z5062 u15 15) u78 78) u79 79),Z1356,Z1356⟩,⟨(R u106 Z2175 106),Z6375,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨Z2877,(R Z7094 u64 64),Z2877,Z2877⟩⟩,⟨⟨Z595,(R Z4186 u78 78),Z595,Z595⟩,⟨(R u29 Z1483 29),(R (R Z5236 u15 15) u79 79),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2312 45),(R Z6540 u104 104),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z3179 u64 64),Z7327,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3455,(R Z7555 u52 52),(R u1 Z99 1)⟩,⟨(R u29 Z1051 29),Z4566,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R Z1786 u39 39),Z5646,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2550 113),Z6804,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z298 u78 78),Z3677,(R (R Z7654 u52 52) u88 88),(R Z298 u78 78)⟩,⟨(R u20 Z1212 20),Z4889,(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨Z1970,(R Z6080 u52 52),Z1970,Z1970⟩,⟨Z2775,Z6950,Z2775,Z2775⟩⟩,⟨⟨(R u106 Z501 106),Z3883,Z7777,(R u106 Z501 106)⟩,⟨Z1390,(R Z5111 u78 78),Z1390,Z1390⟩,⟨Z2198,Z6410,Z2198,Z2198⟩,⟨(R u60 Z2947 60),(R Z7187 u64 64),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4215 u15 15) u79 79),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1499 93),(R (R Z5258 u15 15) u79 79),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2329,Z6584,Z2329,Z2329⟩,⟨(R Z3235 u64 64),Z7378,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3310,(R Z7503 u88 88),(R u1 Z12 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z4252 u15 15) u79 79),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1555 29),(R (R Z5301 u15 15) u79 79),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z6652 u64 64),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨(R u20 Z161 20),Z3531,(R Z7580 u104 104),(R u20 Z161 20)⟩,⟨Z1127,(R Z4753 u78 78),Z1127,Z1127⟩,⟨Z1829,Z5859,Z1829,Z1829⟩,⟨(R u113 Z2605 113),(R Z6826 u88 88),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u16 Z358 16),Z3763,(R (R Z7681 u64 64) u88 88),(R u16 Z358 16)⟩,⟨Z1304,(R (R Z4928 u15 15) u79 79),Z1304,Z1304⟩,⟨Z2043,Z6196,Z2043,Z2043⟩,⟨Z2817,(R Z6986 u52 52),Z2817,Z2817⟩⟩,⟨⟨(R Z560 u79 79),Z4044,(R Z7820 u52 52),(R Z560 u79 79)⟩,⟨Z1416,(R Z5179 u78 78),Z1416,Z1416⟩,⟨Z2241,(R Z6460 u88 88),Z2241,Z2241⟩,⟨Z3037,(R Z7249 u104 104),Z3037,Z3037⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3328,Z7519,(R u65 Z31 65)⟩,⟨(R u20 Z943 20),Z4376,(R u20 Z943 20),(R u20 Z943 20)⟩,⟨Z1645,Z5475,Z1645,Z1645⟩,⟨(R (R Z2487 u80 80) u104 104),Z6694,(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩⟩,⟨⟨(R u1 Z195 1),Z3591,Z7613,(R u1 Z195 1)⟩,⟨Z1155,(R (R Z4778 u15 15) u79 79),Z1155,Z1155⟩,⟨(R Z1865 u104 104),Z5994,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u49 Z2682 49),(R Z6858 u104 104),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z380,Z3824,(R Z7717 u64 64),Z380⟩,⟨Z1335,Z4997,Z1335,Z1335⟩,⟨(R u109 (R u106 Z2116 106) 109),Z6350,(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨Z2843,Z7082,Z2843,Z2843⟩⟩,⟨⟨(R u16 Z576 16),(R (R (R Z4123 u15 15) u78 78) u79 79),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1442,(R (R Z5221 u15 15) u79 79),Z1442,Z1442⟩,⟨Z2277,Z6500,Z2277,Z2277⟩,⟨(R (R u60 (R Z3073 u52 52) 60) u64 64),(R Z7308 u88 88),(R (R u60 (R Z3073 u52 52) 60) u64 64),(R (R u60 (R Z3073 u52 52) 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3386,(R Z7541 u104 104),(R u65 Z66 65)⟩,⟨(R u20 Z997 20),Z4492,(R u20 Z997 20),(R u20 Z997 20)⟩,⟨(R Z1733 u42 42),Z5555,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u113 Z2517 113),Z6769,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z273,Z3639,(R Z7639 u88 88),Z273⟩,⟨(R Z1198 u88 88),Z4855,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1943,Z6046,Z1943,Z1943⟩,⟨Z2755,(R Z6889 u88 88),Z2755,Z2755⟩⟩,⟨⟨Z459,Z3866,(R Z7746 u104 104),Z459⟩,⟨Z1360,(R (R (R Z5068 u15 15) u78 78) u79 79),Z1360,Z1360⟩,⟨(R u106 Z2179 106),Z6384,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R (R Z2890 u88 88) u104 104),(R (R Z7110 u88 88) u104 104),(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨Z605,(R (R Z4199 u15 15) u79 79),Z605,Z605⟩,⟨(R u93 Z1487 93),(R (R Z5242 u15 15) u79 79),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2316 109),(R Z6548 u52 52),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3183,(R Z7338 u88 88),Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3493,(R Z7560 u64 64),(R u1 Z103 1)⟩,⟨(R u93 Z1082 93),Z4606,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1791 u39 39),Z5693,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2554 113),Z6808,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R (R Z322 u15 15) u39 39),Z3696,(R (R Z7660 u88 88) u104 104),(R (R Z322 u15 15) u39 39)⟩,⟨Z1217,(R Z4906 u78 78),Z1217,Z1217⟩,⟨Z1975,(R Z6098 u64 64),Z1975,Z1975⟩,⟨Z2779,(R Z6958 u64 64),Z2779,Z2779⟩⟩,⟨⟨Z516,(R Z3978 u78 78),(R (R Z7786 u52 52) u64 64),Z516⟩,⟨Z1394,(R Z5128 u78 78),Z1394,Z1394⟩,⟨Z2212,(R Z6420 u104 104),Z2212,Z2212⟩,⟨(R u60 Z2961 60),(R Z7207 u104 104),(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨(R u16 Z789 16),(R (R Z4230 u15 15) u79 79),(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u29 Z1503 29),(R (R Z5264 u15 15) u79 79),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2337 45),(R Z6600 u64 64),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3245,(R (R Z7387 u52 52) u64 64),Z3245,Z3245⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3314,(R Z7507 u88 88),(R u65 Z19 65)⟩,⟨(R u20 Z896 20),Z4322,(R u20 Z896 20),(R u20 Z896 20)⟩,⟨(R u29 Z1568 29),(R (R Z5306 u15 15) u79 79),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u16 Z2442 16),(R Z6660 u52 52),(R u16 Z2442 16),(R u16 Z2442 16)⟩⟩,⟨⟨Z176,Z3540,Z7586,Z176⟩,⟨Z1139,(R Z4759 u78 78),Z1139,Z1139⟩,⟨(R Z1839 u52 52),Z5958,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u113 Z2615 113),Z6830,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u16 Z362 16),Z3771,Z7688,(R u16 Z362 16)⟩,⟨Z1315,(R (R Z4935 u15 15) u79 79),Z1315,Z1315⟩,⟨Z2047,Z6214,Z2047,Z2047⟩,⟨(R u103 Z2821 103),Z6996,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R Z564 u79 79),(R (R Z4056 u15 15) u79 79),(R Z7833 u52 52),(R Z564 u79 79)⟩,⟨(R u20 Z1421 20),(R Z5188 u78 78),(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨Z2249,(R (R Z6470 u52 52) u88 88),Z2249,Z2249⟩,⟨Z3043,(R Z7259 u52 52),Z3043,Z3043⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3337,Z7524,(R u1 Z36 1)⟩,⟨Z979,Z4414,Z979,Z979⟩,⟨(R (R Z1656 u80 80) u88 88),Z5494,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u49 Z2505 49),(R Z6723 u104 104),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3613,(R Z7619 u52 52),(R u65 Z232 65)⟩,⟨Z1165,(R (R Z4783 u15 15) u79 79),Z1165,Z1165⟩,⟨(R Z1870 u104 104),Z6002,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u113 Z2720 113),Z6864,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),Z3828,(R Z7721 u52 52),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨Z1344,Z5025,Z1344,Z1344⟩,⟨(R u106 Z2164 106),Z6358,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R (R Z2861 u52 52) u64 64),Z7086,(R (R Z2861 u52 52) u64 64),(R (R Z2861 u52 52) u64 64)⟩⟩,⟨⟨Z580,(R Z4138 u78 78),Z580,Z580⟩,⟨(R (R Z1463 u84 84) u124 124),(R (R Z5225 u15 15) u79 79),(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨Z2286,(R Z6512 u52 52),Z2286,Z2286⟩,⟨(R (R u60 (R Z3078 u52 52) 60) u64 64),(R Z7312 u104 104),(R (R u60 (R Z3078 u52 52) 60) u64 64),(R (R u60 (R Z3078 u52 52) 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3422,(R (R Z7545 u64 64) u104 104),(R u65 Z70 65)⟩,⟨(R u20 Z1006 20),Z4512,(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨(R Z1737 u42 42),Z5580,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨Z2522,Z6795,Z2522,Z2522⟩⟩,⟨⟨Z285,Z3645,(R Z7643 u88 88),Z285⟩,⟨Z1203,Z4863,Z1203,Z1203⟩,⟨Z1948,(R Z6056 u88 88),Z1948,Z1948⟩,⟨Z2764,Z6908,Z2764,Z2764⟩⟩,⟨⟨(R Z481 u42 42),Z3875,(R Z7756 u52 52),(R Z481 u42 42)⟩,⟨Z1375,(R Z5093 u78 78),Z1375,Z1375⟩,⟨(R u106 Z2183 106),Z6392,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u113 Z2921 113),Z7124,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z612 u80 80),(R (R Z4204 u15 15) u79 79),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1491 93),(R (R Z5247 u15 15) u79 79),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2320 109),Z6562,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3206,(R Z7347 u52 52),Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3500,(R Z7567 u88 88),(R u65 Z117 65)⟩,⟨Z1098,Z4714,Z1098,Z1098⟩,⟨Z1799,Z5701,Z1799,Z1799⟩,⟨(R u113 Z2558 113),(R Z6812 u52 52),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z329,Z3725,(R (R (R Z7666 u64 64) u88 88) u104 104),Z329⟩,⟨Z1254,(R Z4911 u78 78),Z1254,Z1254⟩,⟨(R u103 Z2019 103),Z6126,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2783,(R Z6965 u52 52),Z2783,Z2783⟩⟩,⟨⟨(R Z533 u15 15),(R (R Z3984 u15 15) u79 79),(R Z7801 u104 104),(R Z533 u15 15)⟩,⟨Z1402,(R Z5143 u78 78),Z1402,Z1402⟩,⟨Z2222,Z6430,Z2222,Z2222⟩,⟨(R u106 Z2982 106),(R Z7221 u52 52),(R u106 Z2982 106),(R u106 Z2982 106)⟩⟩,⟨⟨(R u16 Z793 16),(R (R Z4234 u15 15) u79 79),(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u29 Z1507 29),(R (R Z5271 u15 15) u79 79),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2357 109),(R Z6610 u104 104),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3260,Z7491,Z3260,Z3260⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3318,(R (R Z7511 u64 64) u88 88),(R u65 Z23 65)⟩,⟨Z929,Z4346,Z929,Z929⟩,⟨(R u93 Z1590 93),Z5422,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R Z2456 u64 64),(R (R Z6670 u52 52) u64 64),(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨Z185,Z3564,(R Z7591 u52 52),Z185⟩,⟨(R Z1143 u88 88),(R Z4767 u78 78),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1848,Z5976,Z1848,Z1848⟩,⟨Z2660,(R Z6838 u64 64),Z2660,Z2660⟩⟩,⟨⟨Z366,Z3811,(R Z7697 u104 104),Z366⟩,⟨Z1322,Z4964,Z1322,Z1322⟩,⟨(R Z2051 u39 39),Z6238,(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨Z2828,(R Z7012 u104 104),Z2828,Z2828⟩⟩,⟨⟨Z568,Z4074,(R (R Z7841 u52 52) u64 64),Z568⟩,⟨(R u60 Z1426 60),(R (R Z5210 u15 15) u79 79),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u60 Z2261 60),(R Z6480 u88 88),(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨(R Z3047 u124 124),Z7273,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3353,Z7532,(R u1 Z40 1)⟩,⟨(R Z985 u84 84),Z4446,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5504,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2509 113),(R Z6752 u88 88),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z261,Z3617,(R Z7626 u64 64),Z261⟩,⟨Z1172,Z4808,Z1172,Z1172⟩,⟨(R u109 Z1906 109),Z6012,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2738,(R Z6871 u52 52),Z2738,Z2738⟩⟩,⟨⟨(R u1 Z408 1),Z3847,(R Z7726 u64 64),(R u1 Z408 1)⟩,⟨Z1349,(R (R (R Z5058 u15 15) u78 78) u79 79),Z1349,Z1349⟩,⟨(R u106 Z2171 106),Z6364,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R (R Z2866 u52 52) u64 64),Z7090,(R (R Z2866 u52 52) u64 64),(R (R Z2866 u52 52) u64 64)⟩⟩,⟨⟨Z585,(R Z4174 u78 78),Z585,Z585⟩,⟨(R u29 Z1470 29),(R (R Z5231 u15 15) u79 79),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2299 45),(R Z6530 u64 64),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7316,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3434,Z7550,(R u1 Z89 1)⟩,⟨(R (R u20 Z1015 20) u52 52),Z4538,(R (R u20 Z1015 20) u52 52),(R (R u20 Z1015 20) u52 52)⟩,⟨(R u106 Z1755 106),Z5608,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u49 Z2530 49),Z6799,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z294 u78 78),Z3656,(R Z7647 u88 88),(R Z294 u78 78)⟩,⟨(R u20 Z1207 20),Z4871,(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨Z1960,(R Z6070 u104 104),Z1960,Z1960⟩,⟨Z2771,Z6923,Z2771,Z2771⟩⟩,⟨⟨(R u106 Z489 106),Z3879,(R (R Z7770 u52 52) u104 104),(R u106 Z489 106)⟩,⟨Z1383,(R Z5103 u78 78),Z1383,Z1383⟩,⟨(R u106 Z2187 106),(R Z6402 u88 88),(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u113 Z2934 113),Z7154,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z616 u80 80),(R (R Z4211 u15 15) u79 79),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u93 Z1495 93),(R (R Z5253 u15 15) u79 79),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2324 109),Z6574,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3211,Z7365,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3506,(R Z7571 u88 88),(R u65 Z127 65)⟩,⟨Z1111,Z4736,Z1111,Z1111⟩,⟨Z1815,Z5746,Z1815,Z1815⟩,⟨(R u49 Z2587 49),(R Z6818 u88 88),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u103 Z336 103),Z3737,(R Z7671 u88 88),(R u103 Z336 103)⟩,⟨(R u29 Z1267 29),(R Z4917 u78 78),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R (R u103 Z2024 103) u104 104),(R Z6168 u64 64),(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨Z2787,(R Z6973 u88 88),Z2787,Z2787⟩⟩,⟨⟨Z541,Z3998,(R (R Z7805 u52 52) u104 104),Z541⟩,⟨Z1408,(R Z5151 u78 78),Z1408,Z1408⟩,⟨Z2229,Z6440,Z2229,Z2229⟩,⟨(R u106 Z2992 106),(R (R Z7232 u52 52) u88 88),(R u106 Z2992 106),(R u106 Z2992 106)⟩⟩,⟨⟨(R u16 Z797 16),(R (R Z4238 u15 15) u79 79),(R u16 Z797 16),(R u16 Z797 16)⟩,⟨(R u93 Z1527 93),(R (R Z5276 u15 15) u79 79),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2363 109),(R Z6620 u104 104),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3293,(R Z7495 u52 52),Z3293,Z3293⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3304,(R Z7500 u64 64),(R u1 Z4 1)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R Z4248 u15 15) u79 79),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1535 93),(R (R Z5284 u15 15) u79 79),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2409 109),(R Z6632 u52 52),(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z141,Z3515,(R Z7576 u88 88),Z141⟩,⟨Z1119,Z4745,Z1119,Z1119⟩,⟨Z1823,Z5809,Z1823,Z1823⟩,⟨(R u113 Z2602 113),(R (R Z6823 u52 52) u88 88),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u16 Z355 16),Z3760,(R (R Z7676 u52 52) u88 88),(R u16 Z355 16)⟩,⟨(R u93 Z1292 93),(R (R Z4925 u15 15) u79 79),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u103 Z2029 103),(R Z6186 u88 88),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R Z2812 u39 39),(R (R Z6981 u64 64) u88 88),(R Z2812 u39 39),(R Z2812 u39 39)⟩⟩,⟨⟨Z554,Z4034,(R (R Z7811 u64 64) u104 104),Z554⟩,⟨Z1413,(R Z5163 u78 78),Z1413,Z1413⟩,⟨Z2238,(R Z6454 u88 88),Z2238,Z2238⟩,⟨(R u60 Z3007 60),Z7243,(R u60 Z3007 60),(R u60 Z3007 60)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3325,(R Z7516 u52 52),(R u65 Z28 65)⟩,⟨Z934,Z4366,Z934,Z934⟩,⟨(R u16 Z1623 16),Z5459,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R Z2484 u80 80),Z6682,(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨(R Z192 u84 84),Z3574,(R Z7610 u104 104),(R Z192 u84 84)⟩,⟨Z1148,(R (R Z4773 u15 15) u79 79),Z1148,Z1148⟩,⟨Z1859,Z5988,Z1859,Z1859⟩,⟨(R (R Z2678 u84 84) u124 124),Z6851,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨(R u16 Z371 16),Z3820,(R Z7708 u104 104),(R u16 Z371 16)⟩,⟨Z1330,Z4985,Z1330,Z1330⟩,⟨Z2056,(R Z6272 u52 52),Z2056,Z2056⟩,⟨(R u103 Z2833 103),Z7029,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z573,Z4114,Z573,Z573⟩,⟨(R u60 (R u20 Z1431 20) 60),(R (R Z5217 u15 15) u79 79),(R u60 (R u20 Z1431 20) 60),(R u60 (R u20 Z1431 20) 60)⟩,⟨(R u106 Z2272 106),(R (R Z6492 u64 64) u88 88),(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R u60 Z3056 60),Z7285,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3382,(R Z7538 u64 64),(R u65 Z63 65)⟩,⟨(R u20 Z992 20),Z4470,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5542,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2514 113),Z6759,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z268,Z3633,(R Z7636 u88 88),Z268⟩,⟨(R Z1195 u88 88),Z4836,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1936,(R Z6028 u64 64),Z1936,Z1936⟩,⟨Z2752,(R Z6877 u64 64),Z2752,Z2752⟩⟩,⟨⟨(R u65 Z446 65),Z3861,Z7739,(R u65 Z446 65)⟩,⟨Z1357,(R (R (R Z5063 u15 15) u78 78) u79 79),Z1357,Z1357⟩,⟨(R u106 Z2176 106),(R Z6378 u52 52),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R Z2887 u104 104),Z7100,(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨Z599,(R (R Z4194 u15 15) u79 79),Z599,Z599⟩,⟨(R u93 Z1484 93),(R (R Z5237 u15 15) u79 79),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2313 109),Z6542,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z3180 u64 64),(R Z7333 u88 88),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3456,(R (R Z7556 u52 52) u64 64),(R u1 Z100 1)⟩,⟨(R u93 Z1070 93),Z4572,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1787 u39 39),Z5658,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2551 113),(R Z6805 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z299 u78 78),Z3689,(R Z7655 u88 88),(R Z299 u78 78)⟩,⟨(R u20 Z1213 20),Z4890,(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨(R Z1971 u104 104),Z6082,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2776,(R Z6951 u104 104),Z2776,Z2776⟩⟩,⟨⟨(R u106 Z505 106),Z3884,(R Z7782 u52 52),(R u106 Z505 106)⟩,⟨Z1391,(R Z5113 u78 78),Z1391,Z1391⟩,⟨Z2199,Z6412,Z2199,Z2199⟩,⟨(R u60 Z2950 60),(R Z7203 u88 88),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨(R u16 Z682 16),(R (R Z4216 u15 15) u79 79),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨Z1500,(R (R Z5259 u15 15) u79 79),Z1500,Z1500⟩,⟨(R u45 Z2331 45),Z6588,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3242,Z7381,Z3242,Z3242⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z3311 u124 124),(R (R Z7504 u88 88) u104 104),(R u1 Z13 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4314,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1557 29),(R (R Z5302 u15 15) u79 79),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2420 109),(R Z6654 u52 52),(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨Z163,Z3533,(R Z7582 u52 52),Z163⟩,⟨Z1128,(R Z4754 u78 78),Z1128,Z1128⟩,⟨Z1831,Z5864,Z1831,Z1831⟩,⟨(R u113 Z2612 113),(R Z6827 u88 88),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z359,Z3764,(R Z7683 u88 88),Z359⟩,⟨Z1307,(R (R Z4931 u15 15) u79 79),Z1307,Z1307⟩,⟨Z2044,(R Z6202 u104 104),Z2044,Z2044⟩,⟨Z2818,Z6987,Z2818,Z2818⟩⟩,⟨⟨(R Z561 u79 79),(R Z4050 u78 78),(R Z7821 u52 52),(R Z561 u79 79)⟩,⟨(R u60 Z1417 60),(R Z5183 u78 78),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2242,(R (R Z6462 u88 88) u104 104),Z2242,Z2242⟩,⟨Z3038,(R Z7251 u52 52),Z3038,Z3038⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3331,Z7520,(R u65 Z32 65)⟩,⟨(R u20 Z944 20),Z4378,(R u20 Z944 20),(R u20 Z944 20)⟩,⟨(R (R Z1653 u80 80) u88 88),Z5476,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u49 Z2490 49),(R Z6710 u64 64),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3593,Z7614,(R u65 Z221 65)⟩,⟨Z1158,(R (R Z4779 u15 15) u79 79),Z1158,Z1158⟩,⟨(R Z1866 u104 104),Z5996,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u113 Z2708 113),(R Z6859 u104 104),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z3825,(R Z7718 u52 52),(R (R Z400 u80 80) u88 88)⟩,⟨Z1336,Z5006,Z1336,Z1336⟩,⟨(R u109 Z2121 109),Z6352,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2844,(R Z7083 u88 88),Z2844,Z2844⟩⟩,⟨⟨(R u16 Z577 16),(R (R (R Z4124 u15 15) u78 78) u79 79),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1445,(R (R Z5222 u15 15) u79 79),Z1445,Z1445⟩,⟨(R u106 Z2279 106),(R Z6502 u104 104),(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨(R (R u60 (R Z3074 u52 52) 60) u64 64),Z7309,(R (R u60 (R Z3074 u52 52) 60) u64 64),(R (R u60 (R Z3074 u52 52) 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3390,(R Z7542 u104 104),(R u65 Z67 65)⟩,⟨(R u20 Z1000 20),Z4493,(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨(R Z1734 u42 42),Z5572,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u113 Z2518 113),Z6774,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z276,Z3641,(R Z7640 u88 88),Z276⟩,⟨(R Z1199 u88 88),Z4857,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1945,Z6050,Z1945,Z1945⟩,⟨Z2757,(R Z6893 u104 104),Z2757,Z2757⟩⟩,⟨⟨Z465,Z3868,(R Z7748 u52 52),Z465⟩,⟨Z1363,(R (R (R Z5069 u15 15) u78 78) u79 79),Z1363,Z1363⟩,⟨(R u106 Z2180 106),Z6386,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R (R Z2891 u88 88) u104 104),(R Z7111 u88 88),(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨Z606,(R (R Z4200 u15 15) u79 79),Z606,Z606⟩,⟨(R u93 Z1488 93),(R (R Z5243 u15 15) u79 79),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2317 109),Z6550,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3195,(R (R Z7342 u64 64) u88 88),Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3495,Z7564,(R u1 Z104 1)⟩,⟨(R u93 Z1083 93),Z4608,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u103 Z1796 103),Z5694,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2555 113),Z6809,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z323 u39 39),Z3716,(R (R (R Z7661 u52 52) u88 88) u104 104),(R Z323 u39 39)⟩,⟨(R u20 Z1219 20),(R Z4907 u78 78),(R u20 Z1219 20),(R u20 Z1219 20)⟩,⟨(R Z1976 u104 104),Z6114,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2780,(R Z6959 u88 88),Z2780,Z2780⟩⟩,⟨⟨Z520,(R (R Z3981 u15 15) u79 79),Z7789,Z520⟩,⟨Z1395,(R Z5129 u78 78),Z1395,Z1395⟩,⟨Z2217,Z6424,Z2217,Z2217⟩,⟨(R Z2971 u42 42),(R Z7209 u52 52),(R Z2971 u42 42),(R Z2971 u42 42)⟩⟩,⟨⟨(R u16 Z790 16),(R (R Z4231 u15 15) u79 79),(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u29 Z1504 29),(R (R Z5266 u15 15) u79 79),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2338 45),(R Z6604 u104 104),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3246,Z7390,Z3246,Z3246⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3315 u124 124),(R Z7508 u88 88),(R u65 Z20 65)⟩,⟨Z908,Z4326,Z908,Z908⟩,⟨(R u93 Z1580 93),(R (R Z5308 u15 15) u79 79),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u16 Z2444 16),(R Z6664 u52 52),(R u16 Z2444 16),(R u16 Z2444 16)⟩⟩,⟨⟨Z178,Z3550,(R Z7587 u64 64),Z178⟩,⟨Z1140,(R Z4763 u78 78),Z1140,Z1140⟩,⟨(R Z1843 u52 52),Z5962,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u113 Z2616 113),(R Z6831 u104 104),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z363,Z3773,(R Z7689 u104 104),Z363⟩,⟨Z1316,(R (R Z4936 u15 15) u79 79),Z1316,Z1316⟩,⟨Z2048,Z6218,Z2048,Z2048⟩,⟨Z2822,Z7004,Z2822,Z2822⟩⟩,⟨⟨Z565,Z4062,(R Z7835 u52 52),Z565⟩,⟨(R u60 (R u20 Z1422 20) 60),(R Z5189 u78 78),(R u60 (R u20 Z1422 20) 60),(R u60 (R u20 Z1422 20) 60)⟩,⟨(R u60 Z2250 60),(R (R Z6472 u52 52) u88 88),(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨Z3044,Z7260,Z3044,Z3044⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3339,(R Z7525 u52 52),(R u1 Z37 1)⟩,⟨Z980,Z4422,Z980,Z980⟩,⟨(R (R Z1657 u80 80) u88 88),Z5499,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2506 113),Z6726,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z244,Z3614,(R Z7621 u52 52),Z244⟩,⟨Z1167,Z4803,Z1167,Z1167⟩,⟨(R u45 Z1880 45),(R Z6006 u52 52),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨Z2731,Z6865,Z2731,Z2731⟩⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),Z3829,(R (R Z7722 u52 52) u64 64),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨Z1345,Z5027,Z1345,Z1345⟩,⟨(R u106 Z2165 106),Z6359,(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨(R (R Z2862 u52 52) u64 64),(R Z7087 u104 104),(R (R Z2862 u52 52) u64 64),(R (R Z2862 u52 52) u64 64)⟩⟩,⟨⟨(R u16 Z582 16),(R Z4146 u78 78),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R (R Z1464 u84 84) u124 124),(R (R Z5226 u15 15) u79 79),(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨(R Z2293 u124 124),Z6514,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7313,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3424,(R Z7546 u52 52),(R u65 Z71 65)⟩,⟨(R (R u20 Z1011 20) u52 52),Z4518,(R (R u20 Z1011 20) u52 52),(R (R u20 Z1011 20) u52 52)⟩,⟨(R u106 Z1749 106),Z5589,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u49 Z2527 49),Z6796,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z286,Z3647,(R (R Z7644 u88 88) u104 104),Z286⟩,⟨Z1204,Z4864,Z1204,Z1204⟩,⟨Z1950,Z6058,Z1950,Z1950⟩,⟨Z2768,(R Z6909 u104 104),Z2768,Z2768⟩⟩,⟨⟨(R Z483 u42 42),Z3876,(R Z7757 u52 52),(R Z483 u42 42)⟩,⟨Z1380,(R Z5096 u78 78),Z1380,Z1380⟩,⟨(R u106 Z2184 106),Z6396,(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R u113 Z2927 113),Z7125,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z613 u80 80),(R (R Z4206 u15 15) u79 79),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u93 Z1492 93),(R (R Z5248 u15 15) u79 79),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2321 109),(R Z6566 u64 64),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3207,(R Z7356 u52 52),Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3501,(R Z7568 u88 88),(R u65 Z118 65)⟩,⟨Z1107,Z4730,Z1107,Z1107⟩,⟨Z1800,Z5704,Z1800,Z1800⟩,⟨Z2574,Z6813,Z2574,Z2574⟩⟩,⟨⟨(R u103 Z330 103),Z3729,(R (R Z7667 u52 52) u88 88),(R u103 Z330 103)⟩,⟨(R u29 Z1255 29),(R Z4912 u78 78),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u103 Z2021 103),(R Z6146 u52 52),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2784,Z6969,Z2784,Z2784⟩⟩,⟨⟨(R Z534 u15 15),Z3990,(R (R Z7802 u64 64) u104 104),(R Z534 u15 15)⟩,⟨Z1404,(R Z5146 u78 78),Z1404,Z1404⟩,⟨Z2223,Z6432,Z2223,Z2223⟩,⟨(R u106 Z2989 106),Z7222,(R u106 Z2989 106),(R u106 Z2989 106)⟩⟩,⟨⟨(R u16 Z794 16),(R (R Z4235 u15 15) u79 79),(R u16 Z794 16),(R u16 Z794 16)⟩,⟨(R u29 Z1508 29),(R (R Z5272 u15 15) u79 79),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2358 109),(R Z6612 u104 104),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3261,Z7492,Z3261,Z3261⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3319,Z7512,(R u65 Z24 65)⟩,⟨(R Z930 u84 84),Z4350,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u93 Z1592 93),Z5426,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2467,(R (R Z6672 u52 52) u64 64),Z2467,Z2467⟩⟩,⟨⟨(R Z188 u84 84),Z3566,(R Z7597 u104 104),(R Z188 u84 84)⟩,⟨(R Z1144 u88 88),(R (R Z4769 u15 15) u79 79),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1852,Z5978,Z1852,Z1852⟩,⟨Z2666,(R Z6842 u52 52),Z2666,Z2666⟩⟩,⟨⟨(R u16 Z367 16),Z3813,(R Z7699 u52 52),(R u16 Z367 16)⟩,⟨Z1323,Z4973,Z1323,Z1323⟩,⟨(R Z2052 u39 39),Z6240,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u103 Z2829 103),(R (R Z7015 u64 64) u104 104),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z569,Z4078,(R (R Z7842 u52 52) u64 64),Z569⟩,⟨(R u20 Z1427 20),(R (R Z5211 u15 15) u79 79),(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨(R u60 Z2262 60),(R Z6482 u88 88),(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨(R Z3048 u124 124),(R Z7278 u52 52),(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3359,(R Z7533 u52 52),(R u1 Z42 1)⟩,⟨(R Z986 u84 84),Z4450,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5516,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2510 113),Z6754,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z262,Z3618,(R Z7629 u64 64),Z262⟩,⟨Z1186,Z4809,Z1186,Z1186⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6014,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2743,(R Z6872 u52 52),Z2743,Z2743⟩⟩,⟨⟨(R u1 Z420 1),Z3854,(R Z7729 u64 64),(R u1 Z420 1)⟩,⟨Z1353,(R (R (R Z5059 u15 15) u78 78) u79 79),Z1353,Z1353⟩,⟨(R u106 Z2172 106),Z6366,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨Z2867,Z7091,Z2867,Z2867⟩⟩,⟨⟨Z589,(R Z4175 u78 78),Z589,Z589⟩,⟨(R u29 Z1473 29),(R (R Z5233 u15 15) u79 79),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2303 45),(R Z6532 u64 64),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7317,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3451,(R Z7552 u52 52),(R u1 Z90 1)⟩,⟨Z1042,Z4546,Z1042,Z1042⟩,⟨(R u106 Z1756 106),Z5620,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u49 Z2531 49),(R Z6800 u52 52),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z295 u78 78),Z3660,(R (R Z7651 u64 64) u88 88),(R Z295 u78 78)⟩,⟨(R u20 Z1208 20),Z4872,(R u20 Z1208 20),(R u20 Z1208 20)⟩,⟨Z1967,(R Z6072 u104 104),Z1967,Z1967⟩,⟨Z2772,(R Z6924 u104 104),Z2772,Z2772⟩⟩,⟨⟨(R u106 Z495 106),Z3880,(R Z7771 u104 104),(R u106 Z495 106)⟩,⟨Z1384,(R Z5105 u78 78),Z1384,Z1384⟩,⟨(R u106 Z2188 106),(R Z6404 u88 88),(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨(R u113 Z2939 113),Z7165,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R Z617 u80 80),(R (R Z4212 u15 15) u79 79),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u93 Z1496 93),(R (R Z5254 u15 15) u79 79),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2325 109),Z6576,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3232 u64 64),(R (R Z7371 u52 52) u104 104),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3508,(R (R Z7572 u52 52) u88 88),(R u65 Z128 65)⟩,⟨Z1114,Z4737,Z1114,Z1114⟩,⟨Z1818,Z5757,Z1818,Z1818⟩,⟨(R u49 Z2588 49),(R Z6819 u88 88),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u103 Z342 103),Z3739,(R (R Z7672 u64 64) u88 88),(R u103 Z342 103)⟩,⟨Z1278,(R Z4919 u78 78),Z1278,Z1278⟩,⟨(R (R u103 Z2025 103) u104 104),Z6170,(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨Z2796,(R (R Z6974 u88 88) u104 104),Z2796,Z2796⟩⟩,⟨⟨Z542,Z4006,(R (R Z7806 u52 52) u104 104),Z542⟩,⟨Z1409,(R Z5155 u78 78),Z1409,Z1409⟩,⟨Z2232,Z6444,Z2232,Z2232⟩,⟨(R Z2994 u124 124),(R Z7233 u88 88),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u16 (R Z799 u15 15) 16),(R (R Z4239 u15 15) u79 79),(R u16 (R Z799 u15 15) 16),(R u16 (R Z799 u15 15) 16)⟩,⟨(R u93 Z1528 93),(R (R Z5279 u15 15) u79 79),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2382,(R Z6624 u104 104),Z2382,Z2382⟩,⟨Z3294,Z7496,Z3294,Z3294⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3305,(R Z7501 u88 88),(R u1 Z5 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z4250 u15 15) u79 79),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1553,(R (R Z5298 u15 15) u79 79),Z1553,Z1553⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6636,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨Z159,Z3527,(R (R Z7577 u64 64) u88 88),Z159⟩,⟨Z1120,Z4747,Z1120,Z1120⟩,⟨Z1825,Z5810,Z1825,Z1825⟩,⟨(R u113 Z2603 113),(R Z6824 u88 88),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z356,Z3761,(R (R (R Z7677 u52 52) u64 64) u88 88),Z356⟩,⟨(R u93 Z1293 93),(R (R Z4926 u15 15) u79 79),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2041,(R Z6188 u88 88),Z2041,Z2041⟩,⟨Z2815,Z6982,Z2815,Z2815⟩⟩,⟨⟨Z558,Z4036,(R (R Z7816 u64 64) u104 104),Z558⟩,⟨Z1414,(R Z5164 u78 78),Z1414,Z1414⟩,⟨Z2239,(R Z6456 u88 88),Z2239,Z2239⟩,⟨(R u60 Z3009 60),Z7245,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3326,Z7517,(R u65 Z29 65)⟩,⟨Z936,Z4370,Z936,Z936⟩,⟨(R Z1628 u64 64),Z5464,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R (R Z2485 u80 80) u104 104),Z6683,(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩⟩,⟨⟨(R Z193 u84 84),Z3575,(R (R Z7611 u64 64) u104 104),(R Z193 u84 84)⟩,⟨Z1149,(R (R Z4774 u15 15) u79 79),Z1149,Z1149⟩,⟨Z1860,Z5990,Z1860,Z1860⟩,⟨(R (R Z2679 u84 84) u124 124),Z6854,(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩⟩,⟨⟨Z372,Z3821,(R (R Z7711 u64 64) u104 104),Z372⟩,⟨Z1331,Z4986,Z1331,Z1331⟩,⟨(R u109 (R u106 Z2110 106) 109),Z6286,(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨Z2835,Z7039,Z2835,Z2835⟩⟩,⟨⟨Z574,Z4118,Z574,Z574⟩,⟨(R u60 (R u20 Z1433 20) 60),(R (R Z5218 u15 15) u79 79),(R u60 (R u20 Z1433 20) 60),(R u60 (R u20 Z1433 20) 60)⟩,⟨Z2273,Z6494,Z2273,Z2273⟩,⟨(R u60 Z3062 60),(R Z7291 u64 64),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3384,(R Z7539 u104 104),(R u65 Z64 65)⟩,⟨(R u20 Z994 20),Z4474,(R u20 Z994 20),(R u20 Z994 20)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5546,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2515 113),Z6762,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z269,Z3635,(R (R Z7637 u52 52) u88 88),Z269⟩,⟨(R Z1196 u88 88),Z4850,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1937,Z6030,Z1937,Z1937⟩,⟨Z2753,(R Z6883 u64 64),Z2753,Z2753⟩⟩,⟨⟨(R u65 Z447 65),Z3863,(R (R Z7742 u52 52) u104 104),(R u65 Z447 65)⟩,⟨Z1358,(R (R (R Z5064 u15 15) u78 78) u79 79),Z1358,Z1358⟩,⟨(R u106 Z2177 106),(R Z6380 u52 52),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R Z2888 u88 88),(R Z7106 u64 64),(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨Z600,(R (R Z4196 u15 15) u79 79),Z600,Z600⟩,⟨(R u93 Z1485 93),(R (R Z5238 u15 15) u79 79),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2314 109),Z6544,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3181 u64 64),(R Z7336 u88 88),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3458,Z7558,(R u1 Z101 1)⟩,⟨(R u93 Z1076 93),Z4576,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1788 u39 39),Z5667,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2552 113),(R Z6806 u88 88),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z300,Z3690,(R Z7658 u88 88),Z300⟩,⟨(R u20 Z1214 20),Z4899,(R u20 Z1214 20),(R u20 Z1214 20)⟩,⟨(R Z1972 u104 104),Z6086,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2777,(R Z6953 u52 52),Z2777,Z2777⟩⟩,⟨⟨(R Z506 u78 78),Z3885,(R Z7784 u52 52),(R Z506 u78 78)⟩,⟨Z1392,(R Z5126 u78 78),Z1392,Z1392⟩,⟨Z2209,Z6416,Z2209,Z2209⟩,⟨(R u60 Z2957 60),Z7205,(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩,⟨⟨Z696,(R (R Z4219 u15 15) u79 79),Z696,Z696⟩,⟨(R u29 Z1501 29),(R (R Z5262 u15 15) u79 79),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2332 45),Z6592,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3243,(R Z7383 u52 52),Z3243,Z3243⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z3312 u124 124),(R Z7505 u88 88),(R u1 Z15 1)⟩,⟨Z883,Z4316,Z883,Z883⟩,⟨(R u29 Z1564 29),(R (R Z5303 u15 15) u79 79),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R Z6656 u52 52),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩⟩,⟨⟨Z172,Z3536,Z7583,Z172⟩,⟨Z1131,(R Z4756 u78 78),Z1131,Z1131⟩,⟨Z1833,Z5868,Z1833,Z1833⟩,⟨(R u113 Z2613 113),(R (R Z6828 u64 64) u88 88),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z360,Z3765,(R (R Z7684 u64 64) u88 88),Z360⟩,⟨Z1309,(R (R Z4932 u15 15) u79 79),Z1309,Z1309⟩,⟨Z2045,(R Z6210 u52 52),Z2045,Z2045⟩,⟨(R u103 Z2819 103),Z6988,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z562,(R (R Z4054 u15 15) u79 79),Z7825,Z562⟩,⟨(R u20 Z1418 20),(R Z5185 u78 78),(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨Z2247,(R (R Z6464 u88 88) u104 104),Z2247,Z2247⟩,⟨Z3041,Z7252,Z3041,Z3041⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3333,Z7522,(R u65 Z34 65)⟩,⟨(R u20 Z945 20),Z4402,(R u20 Z945 20),(R u20 Z945 20)⟩,⟨(R Z1654 u88 88),Z5477,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2495 49),(R Z6712 u64 64),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3594,(R Z7617 u64 64),(R u65 Z226 65)⟩,⟨Z1160,(R (R Z4780 u15 15) u79 79),Z1160,Z1160⟩,⟨(R Z1867 u104 104),(R Z5998 u104 104),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u113 Z2713 113),(R Z6861 u104 104),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z3826,(R Z7719 u52 52),(R (R Z401 u80 80) u104 104)⟩,⟨Z1337,Z5007,Z1337,Z1337⟩,⟨(R u109 Z2122 109),(R Z6354 u88 88),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2850,Z7084,Z2850,Z2850⟩⟩,⟨⟨(R u16 Z578 16),(R Z4130 u78 78),(R u16 Z578 16),(R u16 Z578 16)⟩,⟨Z1451,(R (R Z5223 u15 15) u79 79),Z1451,Z1451⟩,⟨(R u106 Z2281 106),(R Z6504 u104 104),(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨(R (R u60 Z3075 60) u64 64),Z7310,(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3413,(R Z7543 u104 104),(R u65 Z68 65)⟩,⟨(R u20 Z1001 20),Z4494,(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨Z1735,Z5577,Z1735,Z1735⟩,⟨(R u113 Z2519 113),(R Z6778 u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z277,Z3642,(R Z7641 u88 88),Z277⟩,⟨Z1200,Z4858,Z1200,Z1200⟩,⟨Z1946,Z6052,Z1946,Z1946⟩,⟨Z2762,Z6903,Z2762,Z2762⟩⟩,⟨⟨Z471,Z3873,Z7749,Z471⟩,⟨Z1368,(R (R (R Z5071 u15 15) u78 78) u79 79),Z1368,Z1368⟩,⟨(R u106 Z2181 106),Z6388,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R (R Z2892 u88 88) u104 104),(R (R Z7117 u64 64) u88 88),(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨Z607,(R (R Z4202 u15 15) u79 79),Z607,Z607⟩,⟨(R u93 Z1489 93),(R (R Z5245 u15 15) u79 79),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2318 109),Z6552,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3198,Z7343,Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3496,(R Z7565 u64 64),(R u65 Z115 65)⟩,⟨Z1091,Z4692,Z1091,Z1091⟩,⟨(R u103 Z1797 103),Z5698,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u113 Z2556 113),(R Z6810 u104 104),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R (R Z324 u15 15) u39 39),Z3719,(R (R Z7662 u88 88) u104 104),(R (R Z324 u15 15) u39 39)⟩,⟨(R u20 Z1220 20),(R Z4908 u78 78),(R u20 Z1220 20),(R u20 Z1220 20)⟩,⟨(R u103 Z2015 103),Z6116,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2781,(R Z6963 u104 104),Z2781,Z2781⟩⟩,⟨⟨Z522,(R (R Z3982 u15 15) u79 79),(R (R Z7797 u52 52) u104 104),Z522⟩,⟨Z1396,(R Z5133 u78 78),Z1396,Z1396⟩,⟨Z2219,(R Z6426 u52 52),Z2219,Z2219⟩,⟨(R u106 Z2978 106),Z7210,(R u106 Z2978 106),(R u106 Z2978 106)⟩⟩,⟨⟨(R u16 Z791 16),(R (R Z4232 u15 15) u79 79),(R u16 Z791 16),(R u16 Z791 16)⟩,⟨(R u29 Z1505 29),(R (R Z5267 u15 15) u79 79),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2339 45),(R (R Z6606 u52 52) u104 104),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3258,(R Z7489 u88 88),Z3258,Z3258⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3316 u124 124),(R Z7509 u88 88),(R u65 Z21 65)⟩,⟨Z926,Z4334,Z926,Z926⟩,⟨(R u93 Z1581 93),(R (R Z5309 u15 15) u79 79),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u16 Z2450 16),(R Z6666 u52 52),(R u16 Z2450 16),(R u16 Z2450 16)⟩⟩,⟨⟨Z180,Z3559,Z7588,Z180⟩,⟨Z1141,(R Z4764 u78 78),Z1141,Z1141⟩,⟨Z1846,Z5966,Z1846,Z1846⟩,⟨(R u113 Z2617 113),(R Z6833 u52 52),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u16 Z364 16),Z3774,(R Z7691 u52 52),(R u16 Z364 16)⟩,⟨Z1317,Z4957,Z1317,Z1317⟩,⟨Z2049,Z6222,Z2049,Z2049⟩,⟨(R u103 Z2823 103),(R (R Z7010 u52 52) u104 104),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R u16 Z566 16),Z4066,(R (R Z7839 u52 52) u64 64),(R u16 Z566 16)⟩,⟨(R u60 Z1423 60),(R (R Z5208 u15 15) u79 79),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u60 Z2252 60),(R Z6474 u88 88),(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨Z3045,(R (R Z7266 u52 52) u104 104),Z3045,Z3045⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3351,Z7526,(R u1 Z38 1)⟩,⟨(R Z983 u84 84),Z4426,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R (R Z1658 u80 80) u88 88),Z5501,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2507 113),(R Z6742 u52 52),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z247,Z3615,(R (R Z7622 u52 52) u64 64),Z247⟩,⟨Z1169,Z4804,Z1169,Z1169⟩,⟨(R u109 (R u103 Z1899 103) 109),(R Z6008 u52 52),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2734,(R Z6868 u64 64),Z2734,Z2734⟩⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),Z3830,Z7724,(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨Z1347,Z5043,Z1347,Z1347⟩,⟨(R u106 Z2166 106),Z6360,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R Z2864 u64 64),Z7088,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u16 Z583 16),(R Z4156 u78 78),(R u16 Z583 16),(R u16 Z583 16)⟩,⟨(R (R Z1465 u84 84) u124 124),(R (R Z5229 u15 15) u79 79),(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R u45 Z2297 45),Z6516,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7314 u52 52),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨Z87,Z3425,Z7547,Z87⟩,⟨(R (R u20 Z1013 20) u52 52),Z4530,(R (R u20 Z1013 20) u52 52),(R (R u20 Z1013 20) u52 52)⟩,⟨Z1751,Z5593,Z1751,Z1751⟩,⟨(R u49 Z2528 49),Z6797,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z289,Z3649,(R Z7645 u88 88),Z289⟩,⟨Z1205,Z4867,Z1205,Z1205⟩,⟨Z1956,Z6062,Z1956,Z1956⟩,⟨Z2769,(R Z6920 u88 88),Z2769,Z2769⟩⟩,⟨⟨(R Z485 u42 42),Z3877,(R (R Z7758 u52 52) u64 64),(R Z485 u42 42)⟩,⟨Z1381,(R Z5097 u78 78),Z1381,Z1381⟩,⟨(R u106 Z2185 106),(R Z6398 u64 64),(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R u113 Z2928 113),(R Z7127 u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z614 u80 80),(R (R Z4207 u15 15) u79 79),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u93 Z1493 93),(R (R Z5249 u15 15) u79 79),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2322 109),(R Z6568 u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3208,Z7357,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3503,(R Z7569 u88 88),(R u65 Z125 65)⟩,⟨Z1108,(R Z4733 u78 78),Z1108,Z1108⟩,⟨(R u103 Z1808 103),Z5712,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2575,Z6815,Z2575,Z2575⟩⟩,⟨⟨Z332,Z3732,(R Z7668 u88 88),Z332⟩,⟨(R u29 Z1261 29),(R Z4915 u78 78),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u103 Z2022 103),(R Z6148 u52 52),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2785,(R Z6971 u88 88),Z2785,Z2785⟩⟩,⟨⟨Z536,Z3991,(R (R Z7803 u52 52) u104 104),Z536⟩,⟨Z1406,(R Z5147 u78 78),Z1406,Z1406⟩,⟨Z2224,Z6434,Z2224,Z2224⟩,⟨Z2990,(R (R Z7230 u88 88) u104 104),Z2990,Z2990⟩⟩,⟨⟨(R u16 Z795 16),(R (R Z4236 u15 15) u79 79),(R u16 Z795 16),(R u16 Z795 16)⟩,⟨(R u29 Z1509 29),(R (R Z5273 u15 15) u79 79),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 (R u106 Z2360 106) 109),(R Z6614 u104 104),(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩,⟨Z3263,(R Z7493 u104 104),Z3263,Z3263⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3320,Z7513,(R u65 Z25 65)⟩,⟨(R Z931 u84 84),Z4354,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u93 Z1594 93),Z5438,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2473,Z6674,Z2473,Z2473⟩⟩,⟨⟨Z189,Z3568,(R Z7599 u52 52),Z189⟩,⟨(R Z1145 u88 88),(R (R Z4770 u15 15) u79 79),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1853,(R Z5982 u88 88),Z1853,Z1853⟩,⟨(R Z2675 u124 124),Z6843,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R u16 Z368 16),Z3816,Z7700,(R u16 Z368 16)⟩,⟨Z1327,Z4980,Z1327,Z1327⟩,⟨(R Z2053 u39 39),Z6254,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R u103 Z2830 103),(R Z7016 u52 52),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u16 Z570 16),Z4102,Z7844,(R u16 Z570 16)⟩,⟨(R u60 (R u20 Z1428 20) 60),(R (R Z5212 u15 15) u79 79),(R u60 (R u20 Z1428 20) 60),(R u60 (R u20 Z1428 20) 60)⟩,⟨(R Z2264 u42 42),(R Z6484 u88 88),(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R Z3049 u124 124),(R Z7281 u52 52),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3372,Z7534,(R u1 Z44 1)⟩,⟨Z988,Z4454,Z988,Z988⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5521,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2511 113),Z6755,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z263,Z3619,(R Z7632 u64 64),Z263⟩,⟨Z1187,Z4811,Z1187,Z1187⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6016,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2748,(R (R Z6873 u52 52) u64 64),Z2748,Z2748⟩⟩,⟨⟨(R u65 Z434 65),Z3858,(R Z7732 u64 64),(R u65 Z434 65)⟩,⟨Z1354,(R (R (R Z5060 u15 15) u78 78) u79 79),Z1354,Z1354⟩,⟨(R u106 Z2173 106),(R Z6370 u104 104),(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨Z2868,Z7092,Z2868,Z2868⟩⟩,⟨⟨Z593,(R Z4182 u78 78),Z593,Z593⟩,⟨(R u29 Z1474 29),(R (R Z5234 u15 15) u79 79),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2304 45),Z6536,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7318,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3452,(R Z7553 u52 52),(R u1 Z91 1)⟩,⟨(R u29 Z1044 29),Z4550,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1761,Z5638,Z1761,Z1761⟩,⟨(R u49 Z2532 49),Z6801,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z296,Z3672,(R (R Z7652 u88 88) u104 104),Z296⟩,⟨Z1210,Z4874,Z1210,Z1210⟩,⟨Z1968,Z6074,Z1968,Z1968⟩,⟨Z2773,(R Z6947 u88 88),Z2773,Z2773⟩⟩,⟨⟨Z499,Z3881,(R Z7774 u104 104),Z499⟩,⟨Z1385,(R Z5106 u78 78),Z1385,Z1385⟩,⟨Z2189,Z6406,Z2189,Z2189⟩,⟨Z2942,(R Z7169 u64 64),Z2942,Z2942⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4213 u15 15) u79 79),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1497 93),(R (R Z5256 u15 15) u79 79),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2326 109),(R Z6578 u52 52),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3233 u64 64),(R Z7372 u104 104),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3509,(R Z7573 u88 88),(R u65 Z129 65)⟩,⟨Z1116,Z4740,Z1116,Z1116⟩,⟨Z1819,Z5774,Z1819,Z1819⟩,⟨(R u49 Z2589 49),(R Z6820 u88 88),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u103 Z345 103),Z3756,(R (R Z7673 u52 52) u88 88),(R u103 Z345 103)⟩,⟨(R u93 Z1281 93),(R (R Z4922 u15 15) u79 79),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R (R u103 Z2026 103) u104 104),Z6178,(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨Z2802,(R (R Z6976 u52 52) u88 88),Z2802,Z2802⟩⟩,⟨⟨Z546,Z4009,(R (R (R Z7807 u52 52) u64 64) u104 104),Z546⟩,⟨Z1410,(R Z5156 u78 78),Z1410,Z1410⟩,⟨Z2235,(R Z6447 u64 64),Z2235,Z2235⟩,⟨Z2999,(R Z7234 u88 88),Z2999,Z2999⟩⟩,⟨⟨(R u16 (R Z802 u15 15) 16),(R (R Z4240 u15 15) u79 79),(R u16 (R Z802 u15 15) 16),(R u16 (R Z802 u15 15) 16)⟩,⟨(R u93 Z1530 93),(R (R Z5280 u15 15) u79 79),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2383 45),(R (R Z6626 u64 64) u104 104),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3298,Z7497,Z3298,Z3298⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3306,(R Z7502 u88 88),(R u1 Z8 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z4251 u15 15) u79 79),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1554 29),(R (R Z5299 u15 15) u79 79),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2411 109),Z6646,(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨(R u20 Z160 20),Z3528,Z7578,(R u20 Z160 20)⟩,⟨Z1121,(R (R (R Z4751 u15 15) u78 78) u79 79),Z1121,Z1121⟩,⟨Z1827,Z5856,Z1827,Z1827⟩,⟨(R u113 Z2604 113),(R Z6825 u88 88),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z357,Z3762,(R Z7680 u88 88),Z357⟩,⟨(R u93 Z1299 93),(R (R Z4927 u15 15) u79 79),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2042,Z6194,Z2042,Z2042⟩,⟨(R u103 Z2816 103),(R Z6984 u104 104),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R Z559 u79 79),Z4042,(R Z7818 u52 52),(R Z559 u79 79)⟩,⟨(R u20 Z1415 20),(R Z5178 u78 78),(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨Z2240,(R Z6458 u88 88),Z2240,Z2240⟩,⟨Z3018,Z7248,Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3327,Z7518,(R u65 Z30 65)⟩,⟨(R u20 Z941 20),Z4374,(R u20 Z941 20),(R u20 Z941 20)⟩,⟨Z1639,Z5468,Z1639,Z1639⟩,⟨(R (R Z2486 u80 80) u104 104),Z6684,(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩⟩,⟨⟨Z194,Z3589,(R Z7612 u52 52),Z194⟩,⟨Z1154,(R (R Z4775 u15 15) u79 79),Z1154,Z1154⟩,⟨Z1864,Z5992,Z1864,Z1864⟩,⟨(R (R Z2680 u84 84) u124 124),(R (R Z6857 u52 52) u104 104),(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩⟩,⟨⟨(R u16 Z373 16),Z3823,(R Z7712 u52 52),(R u16 Z373 16)⟩,⟨Z1333,Z4991,Z1333,Z1333⟩,⟨(R u109 (R u106 Z2115 106) 109),(R Z6292 u64 64),(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨Z2840,Z7054,Z2840,Z2840⟩⟩,⟨⟨Z575,(R (R (R Z4122 u15 15) u78 78) u79 79),Z575,Z575⟩,⟨Z1440,(R (R Z5220 u15 15) u79 79),Z1440,Z1440⟩,⟨Z2275,Z6496,Z2275,Z2275⟩,⟨(R u60 Z3068 60),Z7307,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3385,(R (R Z7540 u52 52) u104 104),(R u65 Z65 65)⟩,⟨(R u20 Z995 20),Z4490,(R u20 Z995 20),(R u20 Z995 20)⟩,⟨Z1712,Z5554,Z1712,Z1712⟩,⟨(R u113 Z2516 113),(R Z6763 u64 64),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z270,Z3637,(R Z7638 u88 88),Z270⟩,⟨(R Z1197 u88 88),Z4854,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1940,Z6038,Z1940,Z1940⟩,⟨Z2754,Z6887,Z2754,Z2754⟩⟩,⟨⟨Z455,Z3864,(R Z7743 u104 104),Z455⟩,⟨Z1359,(R (R (R Z5067 u15 15) u78 78) u79 79),Z1359,Z1359⟩,⟨(R u106 Z2178 106),Z6382,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R (R Z2889 u88 88) u104 104),(R Z7107 u88 88),(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨Z601,(R (R Z4198 u15 15) u79 79),Z601,Z601⟩,⟨(R u93 Z1486 93),(R (R Z5241 u15 15) u79 79),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2315 109),(R Z6546 u52 52),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3182 u64 64),(R (R Z7337 u52 52) u88 88),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3472,Z7559,(R u1 Z102 1)⟩,⟨(R u93 Z1077 93),Z4601,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1789,Z5675,Z1789,Z1789⟩,⟨(R u113 Z2553 113),Z6807,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z321 u15 15),Z3691,(R (R Z7659 u64 64) u88 88),(R Z321 u15 15)⟩,⟨Z1216,(R (R (R Z4904 u15 15) u78 78) u79 79),Z1216,Z1216⟩,⟨(R Z1974 u104 104),Z6094,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2778,Z6956,Z2778,Z2778⟩⟩,⟨⟨Z512,Z3886,(R Z7785 u52 52),Z512⟩,⟨Z1393,(R Z5127 u78 78),Z1393,Z1393⟩,⟨Z2210,(R Z6418 u104 104),Z2210,Z2210⟩,⟨(R u60 Z2959 60),Z7206,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R u16 Z788 16),(R (R Z4220 u15 15) u79 79),(R u16 Z788 16),(R u16 Z788 16)⟩,⟨(R u29 Z1502 29),(R (R Z5263 u15 15) u79 79),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2333 45),Z6596,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3244,(R Z7386 u52 52),Z3244,Z3244⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z3313 u124 124),(R (R Z7506 u52 52) u88 88),(R u1 Z18 1)⟩,⟨(R u20 Z894 20),Z4318,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R u29 Z1566 29),(R (R Z5305 u15 15) u79 79),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2435,(R Z6658 u52 52),Z2435,Z2435⟩⟩,⟨⟨Z174,Z3539,Z7585,Z174⟩,⟨Z1138,(R Z4757 u78 78),Z1138,Z1138⟩,⟨Z1836,Z5954,Z1836,Z1836⟩,⟨(R u113 Z2614 113),Z6829,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u16 Z361 16),Z3767,(R (R Z7687 u64 64) u88 88),(R u16 Z361 16)⟩,⟨Z1310,(R (R Z4933 u15 15) u79 79),Z1310,Z1310⟩,⟨Z2046,(R Z6212 u52 52),Z2046,Z2046⟩,⟨Z2820,(R Z6995 u52 52),Z2820,Z2820⟩⟩,⟨⟨(R Z563 u79 79),(R (R Z4055 u15 15) u79 79),(R Z7832 u64 64),(R Z563 u79 79)⟩,⟨(R u60 Z1420 60),(R Z5186 u78 78),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u60 Z2248 60),(R Z6468 u88 88),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨Z3042,(R Z7257 u104 104),Z3042,Z3042⟩⟩⟩,⟨⟨⟨Z35,Z3335,(R Z7523 u104 104),Z35⟩,⟨Z962,Z4406,Z962,Z962⟩,⟨(R Z1655 u80 80),Z5480,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2498 49),(R Z6719 u88 88),(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3596,(R Z7618 u52 52),(R u65 Z227 65)⟩,⟨Z1161,(R (R Z4782 u15 15) u79 79),Z1161,Z1161⟩,⟨(R Z1869 u104 104),(R Z6000 u104 104),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u113 Z2714 113),(R Z6863 u52 52),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z3827,(R Z7720 u52 52),(R (R Z402 u88 88) u104 104)⟩,⟨Z1342,Z5015,Z1342,Z1342⟩,⟨(R u109 Z2128 109),(R Z6356 u88 88),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2856,Z7085,Z2856,Z2856⟩⟩,⟨⟨Z579,(R Z4134 u78 78),Z579,Z579⟩,⟨(R (R Z1461 u84 84) u124 124),(R (R Z5224 u15 15) u79 79),(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R u106 Z2283 106),(R Z6510 u52 52),(R u106 Z2283 106),(R u106 Z2283 106)⟩,⟨(R (R u60 (R Z3077 u52 52) 60) u64 64),Z7311,(R (R u60 (R Z3077 u52 52) 60) u64 64),(R (R u60 (R Z3077 u52 52) 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3417,(R Z7544 u104 104),(R u65 Z69 65)⟩,⟨(R u20 Z1003 20),Z4506,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨(R Z1736 u42 42),Z5579,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2521 113),(R Z6794 u88 88),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z283,Z3644,(R (R Z7642 u64 64) u88 88),Z283⟩,⟨(R u20 Z1202 20),Z4862,(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨Z1947,(R Z6054 u88 88),Z1947,Z1947⟩,⟨Z2763,Z6907,Z2763,Z2763⟩⟩,⟨⟨Z476,Z3874,(R Z7754 u52 52),Z476⟩,⟨Z1370,(R (R (R Z5072 u15 15) u78 78) u79 79),Z1370,Z1370⟩,⟨(R u106 Z2182 106),Z6390,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u49 Z2895 49),(R Z7122 u52 52),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z611,(R (R Z4203 u15 15) u79 79),Z611,Z611⟩,⟨(R u93 Z1490 93),(R (R Z5246 u15 15) u79 79),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2319 109),Z6554,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3205,(R Z7345 u104 104),Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3498,(R Z7566 u64 64),(R u65 Z116 65)⟩,⟨Z1095,Z4702,Z1095,Z1095⟩,⟨(R u103 Z1798 103),Z5700,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2557 113),Z6811,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R (R Z325 u15 15) u39 39),Z3722,(R (R Z7665 u88 88) u104 104),(R (R Z325 u15 15) u39 39)⟩,⟨Z1225,(R Z4910 u78 78),Z1225,Z1225⟩,⟨(R u103 Z2016 103),(R Z6122 u88 88),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2782,Z6964,Z2782,Z2782⟩⟩,⟨⟨Z528,(R (R Z3983 u15 15) u79 79),(R Z7798 u104 104),Z528⟩,⟨Z1401,(R Z5136 u78 78),Z1401,Z1401⟩,⟨Z2220,(R Z6428 u52 52),Z2220,Z2220⟩,⟨Z2979,Z7220,Z2979,Z2979⟩⟩,⟨⟨(R u16 Z792 16),(R (R Z4233 u15 15) u79 79),(R u16 Z792 16),(R u16 Z792 16)⟩,⟨(R u29 Z1506 29),(R (R Z5268 u15 15) u79 79),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 (R u106 Z2356 106) 109),(R (R Z6608 u52 52) u104 104),(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩,⟨Z3259,Z7490,Z3259,Z3259⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3317,(R Z7510 u88 88),(R u65 Z22 65)⟩,⟨Z927,Z4336,Z927,Z927⟩,⟨(R u93 Z1583 93),(R (R Z5312 u15 15) u79 79),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u16 Z2453 16),(R Z6668 u52 52),(R u16 Z2453 16),(R u16 Z2453 16)⟩⟩,⟨⟨Z182,Z3563,(R Z7589 u104 104),Z182⟩,⟨(R Z1142 u88 88),(R Z4766 u78 78),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1847,Z5974,Z1847,Z1847⟩,⟨Z2626,Z6834,Z2626,Z2626⟩⟩,⟨⟨Z365,Z3810,Z7692,Z365⟩,⟨Z1321,Z4960,Z1321,Z1321⟩,⟨Z2050,(R Z6232 u64 64),Z2050,Z2050⟩,⟨(R u103 Z2827 103),(R Z7011 u104 104),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z567,Z4070,(R Z7840 u52 52),Z567⟩,⟨(R u20 Z1424 20),(R (R Z5209 u15 15) u79 79),(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R u60 Z2259 60),(R Z6476 u88 88),(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R Z3046 u124 124),(R Z7267 u104 104),(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3352,(R Z7531 u104 104),(R u1 Z39 1)⟩,⟨(R Z984 u84 84),Z4434,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5502,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2508 113),Z6743,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z256,Z3616,Z7625,Z256⟩,⟨Z1170,Z4807,Z1170,Z1170⟩,⟨(R u109 Z1905 109),Z6010,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2736,(R Z6869 u52 52),Z2736,Z2736⟩⟩,⟨⟨Z406,Z3831,Z7725,Z406⟩,⟨Z1348,Z5050,Z1348,Z1348⟩,⟨(R u106 Z2170 106),Z6362,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R (R Z2865 u52 52) u64 64),(R Z7089 u52 52),(R (R Z2865 u52 52) u64 64),(R (R Z2865 u52 52) u64 64)⟩⟩,⟨⟨(R u16 Z584 16),(R Z4170 u78 78),(R u16 Z584 16),(R u16 Z584 16)⟩,⟨(R u29 Z1469 29),(R (R Z5230 u15 15) u79 79),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2298 45),Z6518,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7315,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨Z88,Z3427,Z7548,Z88⟩,⟨(R (R u20 Z1014 20) u52 52),Z4536,(R (R u20 Z1014 20) u52 52),(R (R u20 Z1014 20) u52 52)⟩,⟨(R u106 Z1753 106),Z5603,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u49 Z2529 49),(R Z6798 u104 104),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z292,Z3651,(R (R Z7646 u52 52) u88 88),Z292⟩,⟨(R u20 Z1206 20),Z4870,(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨Z1957,Z6064,Z1957,Z1957⟩,⟨Z2770,Z6922,Z2770,Z2770⟩⟩,⟨⟨Z488,Z3878,Z7761,Z488⟩,⟨Z1382,(R Z5100 u78 78),Z1382,Z1382⟩,⟨(R u106 Z2186 106),(R Z6400 u64 64),(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u113 Z2933 113),(R (R Z7146 u52 52) u104 104),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z615,(R (R Z4210 u15 15) u79 79),Z615,Z615⟩,⟨(R u93 Z1494 93),(R (R Z5252 u15 15) u79 79),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2323 109),(R Z6572 u104 104),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3209,(R Z7364 u52 52),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3505,(R (R Z7570 u88 88) u104 104),(R u65 Z126 65)⟩,⟨Z1109,(R (R Z4734 u15 15) u79 79),Z1109,Z1109⟩,⟨(R u103 Z1809 103),Z5743,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u49 Z2586 49),(R Z6817 u64 64),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u103 Z333 103),Z3735,(R Z7669 u88 88),(R u103 Z333 103)⟩,⟨(R u29 Z1266 29),(R Z4916 u78 78),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u103 Z2023 103),Z6150,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2786,(R Z6972 u88 88),Z2786,Z2786⟩⟩,⟨⟨(R Z537 u15 15),Z3994,(R (R Z7804 u52 52) u104 104),(R Z537 u15 15)⟩,⟨Z1407,(R Z5148 u78 78),Z1407,Z1407⟩,⟨Z2225,Z6436,Z2225,Z2225⟩,⟨(R u106 Z2991 106),(R Z7231 u88 88),(R u106 Z2991 106),(R u106 Z2991 106)⟩⟩,⟨⟨(R u16 Z796 16),(R (R Z4237 u15 15) u79 79),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u29 Z1510 29),(R (R Z5275 u15 15) u79 79),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 (R u106 Z2361 106) 109),(R Z6616 u104 104),(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩,⟨Z3292,Z7494,Z3292,Z3292⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3321,(R Z7514 u104 104),(R u65 Z26 65)⟩,⟨(R Z932 u84 84),Z4356,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R Z1604 u79 79),Z5445,(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨(R Z2482 u104 104),Z6680,(R Z2482 u104 104),(R Z2482 u104 104)⟩⟩,⟨⟨(R Z190 u84 84),Z3570,(R (R Z7606 u52 52) u104 104),(R Z190 u84 84)⟩,⟨Z1146,(R (R Z4771 u15 15) u79 79),Z1146,Z1146⟩,⟨Z1854,(R Z5984 u88 88),Z1854,Z1854⟩,⟨(R (R Z2676 u84 84) u124 124),Z6846,(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩⟩,⟨⟨Z369,Z3817,(R (R Z7706 u52 52) u104 104),Z369⟩,⟨Z1328,Z4981,Z1328,Z1328⟩,⟨(R Z2054 u39 39),Z6256,(R Z2054 u39 39),(R Z2054 u39 39)⟩,⟨Z2831,(R Z7022 u52 52),Z2831,Z2831⟩⟩,⟨⟨(R u16 Z571 16),Z4106,Z7846,(R u16 Z571 16)⟩,⟨(R u60 Z1429 60),(R (R Z5213 u15 15) u79 79),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u106 Z2269 106),(R Z6488 u88 88),(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R Z3050 u124 124),(R (R Z7282 u52 52) u64 64),(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3373,Z7536,(R u1 Z45 1)⟩,⟨(R u20 Z990 20),Z4462,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5527,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2512 113),(R Z6756 u104 104),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z265,Z3620,(R Z7633 u88 88),Z265⟩,⟨Z1192,Z4815,Z1192,Z1192⟩,⟨Z1924,Z6022,Z1924,Z1924⟩,⟨Z2749,Z6874,Z2749,Z2749⟩⟩,⟨⟨(R u65 Z440 65),Z3859,(R Z7735 u52 52),(R u65 Z440 65)⟩,⟨Z1355,(R (R (R Z5061 u15 15) u78 78) u79 79),Z1355,Z1355⟩,⟨(R u106 Z2174 106),(R Z6372 u104 104),(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨Z2871,Z7093,Z2871,Z2871⟩⟩,⟨⟨Z594,(R Z4184 u78 78),Z594,Z594⟩,⟨(R u29 Z1477 29),(R (R Z5235 u15 15) u79 79),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2305 45),(R Z6538 u104 104),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3158,(R Z7319 u64 64),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3454,(R Z7554 u52 52),(R u1 Z92 1)⟩,⟨(R u29 Z1050 29),Z4556,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1765,Z5645,Z1765,Z1765⟩,⟨(R u113 Z2549 113),Z6803,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z297 u78 78),Z3675,(R Z7653 u88 88),(R Z297 u78 78)⟩,⟨Z1211,Z4875,Z1211,Z1211⟩,⟨Z1969,(R Z6078 u52 52),Z1969,Z1969⟩,⟨Z2774,Z6949,Z2774,Z2774⟩⟩,⟨⟨(R u106 Z500 106),Z3882,(R Z7776 u52 52),(R u106 Z500 106)⟩,⟨Z1388,(R Z5110 u78 78),Z1388,Z1388⟩,⟨Z2197,Z6408,Z2197,Z2197⟩,⟨Z2946,Z7183,Z2946,Z2946⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4214 u15 15) u79 79),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1498 93),(R (R Z5257 u15 15) u79 79),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2328 109),(R Z6580 u52 52),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z3234 u64 64),(R Z7377 u52 52),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3510,(R Z7574 u88 88),(R u65 Z130 65)⟩,⟨Z1117,Z4741,Z1117,Z1117⟩,⟨Z1820,Z5779,Z1820,Z1820⟩,⟨(R u49 Z2590 49),(R (R Z6821 u88 88) u104 104),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R Z347 u79 79),Z3758,(R (R Z7674 u52 52) u88 88),(R Z347 u79 79)⟩,⟨(R u93 Z1286 93),(R (R Z4923 u15 15) u79 79),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R (R u103 Z2027 103) u104 104),Z6182,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨Z2805,(R Z6977 u88 88),Z2805,Z2805⟩⟩,⟨⟨Z547,Z4016,(R Z7808 u104 104),Z547⟩,⟨Z1411,(R Z5159 u78 78),Z1411,Z1411⟩,⟨Z2236,(R Z6448 u64 64),Z2236,Z2236⟩,⟨(R u60 Z3005 60),(R Z7240 u104 104),(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4246 u15 15) u79 79),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1531 93),(R (R Z5281 u15 15) u79 79),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2385 45),(R (R Z6628 u64 64) u104 104),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3299,Z7498,Z3299,Z3299⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40413 ok40413)
