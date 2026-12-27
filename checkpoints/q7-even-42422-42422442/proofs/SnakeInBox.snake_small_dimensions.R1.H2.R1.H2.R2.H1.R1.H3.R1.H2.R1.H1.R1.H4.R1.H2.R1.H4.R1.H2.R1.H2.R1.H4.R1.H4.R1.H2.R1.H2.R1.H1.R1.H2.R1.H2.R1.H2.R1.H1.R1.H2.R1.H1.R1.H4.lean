import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s36679 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277077) (lf 828759099599945766) (lf 57349)) (node (lf 101715094462613) (lf 864790088797028387) (lf 101715094462613) (lf 101715094462613)) (node (lf 516123) (lf 7895990175650529263644) (lf 516123) (lf 516123)) (node (lf 712729) (lf 747682760227078164) (lf 712729) (lf 712729))) (node (node (lf 7305658333200028598407) (lf 3342661) (lf 1153055657374416952) (lf 7305658333200028598407)) (node (lf 56628003266567) (lf 123151745400899) (lf 56628003266567) (lf 56628003266567)) (node (lf 1597507) (lf 7084369466302363254814) (lf 1597507) (lf 1597507)) (node (lf 827459) (lf 7305649318299359805448) (lf 827459) (lf 827459))) (node (node (lf 43433863553039) (lf 734173610343907344) (lf 43433863553039) (lf 43433863553039)) (node (lf 97318524510351) (lf 7379517363785671557136) (lf 97318524510351) (lf 97318524510351)) (node (lf 128107132035271) (lf 123151745400872) (lf 128107132035271) (lf 128107132035271)) (node (lf 15638249700) (lf 8707745986390446866446) (lf 15638249700) (lf 15638249700))) (node (node (lf 46732801155093) (lf 918841536836894748) (lf 46732801155093) (lf 46732801155093)) (node (lf 30239992635415) (lf 783709903683698712) (lf 30239992635415) (lf 30239992635415)) (node (lf 5436465225) (lf 7527136373262611120182) (lf 5436465225) (lf 5436465225)) (node (lf 16577781943) (lf 2097328) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 1204363) (lf 3440927) (lf 8781695105466144456742) (lf 1204363)) (node (lf 1286173) (lf 900827140072210486) (lf 1286173) (lf 1286173)) (node (lf 4362575901) (lf 8264961085922410414108) (lf 4362575901) (lf 4362575901)) (node (lf 1810643) (lf 16375513115) (lf 1810643) (lf 1810643))) (node (node (lf 110510650499207) (lf 3539279) (lf 8707908152260916215888) (lf 110510650499207)) (node (lf 57727112241189) (lf 7379382255796850196496) (lf 57727112241189) (lf 57727112241189)) (node (lf 125907840344261) (lf 7896107270340352737310) (lf 125907840344261) (lf 125907840344261)) (node (lf 1990819) (lf 140749300629512) (lf 1990819) (lf 1990819))) (node (node (lf 6420178585566483398790) (lf 79170072240144) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 11879702673) (lf 918813494055895056) (lf 11879702673) (lf 11879702673)) (node (lf 15772262603) (lf 7379562416274619760686) (lf 15772262603) (lf 15772262603)) (node (lf 15906676941) (lf 17181081620) (lf 15906676941) (lf 15906676941))) (node (node (lf 810733704834072708) (lf 810734798842003486) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 135802102669463) (lf 7379562404179991855128) (lf 135802102669463) (lf 135802102669463)) (node (lf 123709085524113) (lf 963870381587464246) (lf 123709085524113) (lf 123709085524113)) (node (lf 208914994659388) (lf 135253084520516) (lf 208914994659388) (lf 208914994659388)))) (node (node (node (lf 4630814725) (lf 3162411) (lf 1098987172541661254) (lf 4630814725)) (node (lf 86441664369572064459407374) (lf 105558753960000) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 4228309023) (lf 85767544750108) (lf 4228309023) (lf 4228309023)) (node (lf 6241820701) (lf 891820488761327684) (lf 6241820701) (lf 6241820701))) (node (node (lf 11476770955) (lf 3375457) (lf 11476770955) (lf 11476770955)) (node (lf 1400971) (lf 6420178585559972954128) (lf 1400971) (lf 1400971)) (node (lf 98531217821735768159698950) (lf 95663149137960) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15906676933) (lf 9076842994153359736840) (lf 15906676933) (lf 15906676933))) (node (node (lf 97316511015053) (lf 783709902542848024) (lf 97316511015053) (lf 97316511015053)) (node (lf 64325255864357) (lf 7379400274593406222360) (lf 64325255864357) (lf 64325255864357)) (node (lf 112713566560397) (lf 963865983540903982) (lf 112713566560397) (lf 112713566560397)) (node (lf 202317522337872) (lf 8560226081394077073430) (lf 202317522337872) (lf 202317522337872))) (node (node (lf 87421443301511) (lf 1008895937332641822) (lf 87421443301511) (lf 87421443301511)) (node (lf 3825655861) (lf 1008889885857792024) (lf 3825655861) (lf 3825655861)) (node (lf 46734814781461) (lf 1008911876090396736) (lf 46734814781461) (lf 46734814781461)) (node (lf 3195139) (lf 134155988795496) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1543626759) (lf 3359035) (lf 8707746009480191049784) (lf 1543626759)) (node (lf 1351717) (lf 1008916280780783688) (lf 1351717) (lf 1351717)) (node (lf 175926223028284) (lf 6641611579735509680158) (lf 175926223028284) (lf 175926223028284)) (node (lf 1843423) (lf 90169080578056) (lf 1843423) (lf 1843423))) (node (node (lf 112710479093899) (lf 3424633) (lf 112710479093899) (lf 112710479093899)) (node (lf 15906349221) (lf 79170072018960) (lf 15906349221) (lf 15906349221)) (node (lf 7047028807) (lf 918839882200645672) (lf 7047028807) (lf 7047028807)) (node (lf 15638257863) (lf 82472901722126) (lf 15638257863) (lf 15638257863))) (node (node (lf 5570207763) (lf 734173611149213724) (lf 5570207763) (lf 5570207763)) (node (lf 134702591025317) (lf 783709901133512728) (lf 134702591025317) (lf 134702591025317)) (node (lf 8707854109071898083468) (lf 7527172400960118521908) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 958549) (lf 108862791794726) (lf 958549) (lf 958549))) (node (node (lf 7896026202252887867526) (lf 864786796906020910) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 3825541145) (lf 810733698323644444) (lf 3825541145) (lf 3825541145)) (node (lf 135804116164759) (lf 117653516222542) (lf 135804116164759) (lf 135804116164759)) (node (lf 3293449) (lf 8560036937906308562980) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 155659) (lf 3211543) (lf 1098975077242667046) (lf 155659)) (node (lf 84122707067016) (lf 900818886352863267) (lf 84122707067016) (lf 84122707067016)) (node (lf 1564861) (lf 7379508363183486566428) (lf 1564861) (lf 1564861)) (node (lf 5704851481) (lf 11007123492) (lf 5704851481) (lf 5704851481))) (node (node (lf 40133315338247) (lf 3260743) (lf 9002902928456405270596) (lf 40133315338247)) (node (lf 88859811120682653817520134) (lf 117660831105108) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 680003) (lf 819741999237611550) (lf 680003) (lf 680003)) (node (lf 1925349) (lf 792724803009429512) (lf 1925349) (lf 1925349))) (node (node (lf 25840603750407) (lf 783715955024183312) (lf 25840603750407) (lf 25840603750407)) (node (lf 105015240155279) (lf 7896026197850478526480) (lf 105015240155279) (lf 105015240155279)) (node (lf 114912455598217) (lf 6715425586424339398702) (lf 114912455598217) (lf 114912455598217)) (node (lf 7449976939) (lf 1153051256509267982) (lf 7449976939) (lf 7449976939))) (node (node (lf 83418980840614172431630340) (lf 85767544659996) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 93696104730989123407855638) (lf 7084360455804573614104) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 5436465169) (lf 7527172402059630149686) (lf 5436465169) (lf 5436465169)) (node (lf 974965) (lf 127555697705016) (lf 974965) (lf 974965)))) (node (node (node (lf 1597587) (lf 3178789) (lf 1153055656166457382) (lf 1597587)) (node (lf 103914386137229) (lf 100061195821110) (lf 103914386137229) (lf 103914386137229)) (node (lf 499741) (lf 864776895999770652) (lf 499741) (lf 499741)) (node (lf 1827019) (lf 2097307) (lf 1827019) (lf 1827019))) (node (node (lf 110511187370117) (lf 3424597) (lf 1153055658985029712) (lf 110511187370117)) (node (lf 31338833158153) (lf 8264825971336519286800) (lf 31338833158153) (lf 31338833158153)) (node (lf 1026932878649893058) (lf 7896125284738862252062) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 7047258181) (lf 7674728314962298044424) (lf 7047258181) (lf 7047258181))) (node (node (lf 783713206245908614) (lf 963849490866135056) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 1466419) (lf 79170474983440) (lf 1466419) (lf 1466419)) (node (lf 1679437) (lf 7896071250339426730030) (lf 1679437) (lf 1679437)) (node (lf 7449927727) (lf 11812388886) (lf 7449927727) (lf 7449927727))) (node (node (lf 47830836387863) (lf 864777994370547742) (lf 47830836387863) (lf 47830836387863)) (node (lf 105015642742935) (lf 7896071238244798824472) (lf 105015642742935) (lf 105015642742935)) (node (lf 123159329702032) (lf 900825483825446976) (lf 123159329702032) (lf 123159329702032)) (node (lf 17249001663) (lf 130855172161606) (lf 17249001663) (lf 17249001663)))) (node (node (node (lf 13221568645) (lf 3408175) (lf 1107999869354557520) (lf 13221568645)) (node (lf 999886538786652302) (lf 1008911880586788928) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12953575583) (lf 1008892084881096732) (lf 12953575583) (lf 12953575583)) (node (lf 15101305037) (lf 1044943975603830854) (lf 15101305037) (lf 15101305037))) (node (node (lf 7453250302387237781643) (lf 3514795) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 15771984011) (lf 7379409277394614468624) (lf 15771984011) (lf 15771984011)) (node (lf 963880284776317062) (lf 900818886352863272) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 15369543845) (lf 107761535320076) (lf 15369543845) (lf 15369543845))) (node (node (lf 97316510998665) (lf 819738699561877528) (lf 97316510998665) (lf 97316510998665)) (node (lf 93091568025198314593337380) (lf 8264843990133075312664) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 114912724033677) (lf 8265105211006091182126) (lf 114912724033677) (lf 114912724033677)) (node (lf 16577896691) (lf 101166076067876) (lf 16577896691) (lf 16577896691))) (node (node (lf 118207768879239) (lf 98959536488483) (lf 118207768879239) (lf 118207768879239)) (node (lf 31339772715033) (lf 711654505716105244) (lf 31339772715033) (lf 31339772715033)) (node (lf 64327135043605) (lf 8265060189303468556360) (lf 64327135043605) (lf 64327135043605)) (node (lf 3293443) (lf 134156257230956) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4764917767) (lf 3375425) (lf 8707800052675719594040) (lf 4764917767)) (node (lf 10773348927598900822020) (lf 112163272949836) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 141300197744825) (lf 783713201815928862) (lf 141300197744825) (lf 141300197744825)) (node (lf 1826975) (lf 107761266884616) (lf 1826975) (lf 1826975))) (node (node (lf 112709673787525) (lf 3375485) (lf 112709673787525) (lf 112709673787525)) (node (lf 1062946280492531852) (lf 7379481334988652527632) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 57729796874309) (lf 1008911876090232872) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040911015) (lf 107761669537806) (lf 16040911015) (lf 16040911015))) (node (node (lf 12013707411) (lf 783715955829489692) (lf 12013707411) (lf 12013707411)) (node (lf 134702322458773) (lf 900803493189976088) (lf 134702322458773) (lf 134702322458773)) (node (lf 61028197556295) (lf 8265042163909842763828) (lf 61028197556295) (lf 61028197556295)) (node (lf 7852433461) (lf 134151559610406) (lf 7852433461) (lf 7852433461))) (node (node (lf 13745439023113) (lf 918829986596020270) (lf 13745439023113) (lf 13745439023113)) (node (lf 106115288703129) (lf 918820090991149084) (lf 106115288703129) (lf 106115288703129)) (node (lf 1108007568553951430) (lf 10402988040) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3244301) (lf 1044931881579905060) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1138821) (lf 3375389) (lf 8560118003799113007142) (lf 1138821)) (node (lf 101165338624136) (lf 963869287243235380) (lf 101165338624136) (lf 101165338624136)) (node (lf 1564851) (lf 7896017197248293535772) (lf 1564851) (lf 1564851)) (node (lf 598041) (lf 13153894427) (lf 598041) (lf 598041))) (node (node (lf 40133852274697) (lf 3375437) (lf 8781695121958818873412) (lf 40133852274697)) (node (lf 127005338427527) (lf 1008923970718318659) (lf 127005338427527) (lf 127005338427527)) (node (lf 1728707) (lf 7527136360068471586846) (lf 1728707) (lf 1728707)) (node (lf 1925351) (lf 9002758780282980319240) (lf 1925351) (lf 1925351))) (node (node (lf 81605370723237347941498886) (lf 864780748316999696) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 131403384938639) (lf 864770298527350800) (lf 131403384938639) (lf 131403384938639)) (node (lf 936859236700815496) (lf 810743595673223214) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 16040943787) (lf 101165002326036) (lf 16040943787) (lf 16040943787))) (node (node (lf 86321931657349) (lf 963856087936163868) (lf 86321931657349) (lf 86321931657349)) (node (lf 101717107957927) (lf 7896017195049270280216) (lf 101717107957927) (lf 101717107957927)) (node (lf 5436448785) (lf 8265042165009354391606) (lf 5436448785) (lf 5436448785)) (node (lf 958569) (lf 135252279214136) (lf 958569) (lf 958569)))) (node (node (node (lf 1409359877) (lf 3326245) (lf 140749837828152) (lf 1409359877)) (node (lf 990895282651873428) (lf 900825489529700416) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1548469) (lf 900805692616146972) (lf 1548469) (lf 1548469)) (node (lf 1663131) (lf 891802896575283236) (lf 1663131) (lf 1663131))) (node (node (lf 900799099506311300) (lf 3277145) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 10920940896786378440740) (lf 7084252365015470014480) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 1026932878448541828) (lf 1008893184392675358) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7852564549) (lf 7674737322161552801800) (lf 7852564549) (lf 7852564549))) (node (node (lf 44531361898509) (lf 1008895936393117712) (lf 44531361898509) (lf 44531361898509)) (node (lf 12148170899) (lf 1008885487811330064) (lf 12148170899) (lf 12148170899)) (node (lf 59928551661581) (lf 900815588623450158) (lf 59928551661581) (lf 59928551661581)) (node (lf 131407344877742) (lf 127553416003606) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 30238650327047) (lf 89620801503262) (lf 30238650327047) (lf 30238650327047)) (node (lf 9076653869361651925142) (lf 7896107267041817853976) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 5704933395) (lf 918839882334961728) (lf 5704933395) (lf 5704933395)) (node (lf 140753999085758) (lf 127557308317776) (lf 140753999085758) (lf 140753999085758)))) (node (node (node (lf 11074183301) (lf 3277107) (lf 1099005864239333480) (lf 11074183301)) (node (lf 303139) (lf 918844288233209928) (lf 303139) (lf 303139)) (node (lf 1564855) (lf 819741997224230942) (lf 1564855) (lf 1564855)) (node (lf 1826911) (lf 76974940848136) (lf 1826911) (lf 1826911))) (node (node (lf 42333143965709) (lf 3309923) (lf 42333143965709) (lf 42333143965709)) (node (lf 11476967565) (lf 7895918111459421437968) (lf 11476967565) (lf 11476967565)) (node (lf 1646665) (lf 963869282075574312) (lf 1646665) (lf 1646665)) (node (lf 7047274535) (lf 130851279847436) (lf 7047274535) (lf 7047274535))) (node (node (lf 792713258540826760) (lf 83568118751256) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 101716973740181) (lf 6715326495137909162008) (lf 101716973740181) (lf 101716973740181)) (node (lf 130306960629957) (lf 7896026217641687826484) (lf 130306960629957) (lf 130306960629957)) (node (lf 16577880243) (lf 129753378816036) (lf 16577880243) (lf 16577880243))) (node (node (lf 118209782145171) (lf 105564055535656) (lf 118209782145171) (lf 118209782145171)) (node (lf 35737953542169) (lf 7084261378811794538524) (lf 35737953542169) (lf 35737953542169)) (node (lf 7986667591) (lf 1008916274136907848) (lf 7986667591) (lf 7986667591)) (node (lf 3416479) (lf 135255903092846) (lf 3416479) (lf 3416479)))) (node (node (node (lf 11208302727) (lf 3506497) (lf 1153035866164822072) (lf 11208302727)) (node (lf 1368103) (lf 1008918473160097859) (lf 1368103) (lf 1368103)) (node (lf 141300197728433) (lf 6715425577628246376478) (lf 141300197728433) (lf 141300197728433)) (node (lf 141302345490641) (lf 129751499767816) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 10537246853) (lf 3473789) (lf 10537246853) (lf 10537246853)) (node (lf 1433647) (lf 7084360451406527102992) (lf 1433647) (lf 1433647)) (node (lf 57729259970569) (lf 963880277192015912) (lf 57729259970569) (lf 57729259970569)) (node (lf 1908841) (lf 129751902421006) (lf 1908841) (lf 1908841))) (node (node (lf 14161436819) (lf 819744752848519196) (lf 14161436819) (lf 14161436819)) (node (lf 9002839869819446395028) (lf 963853888912687128) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 100949364581849158054887438) (lf 8265060178308352278580) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 134706416615604) (lf 13154779204) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 1677910025) (lf 95668451049518) (lf 1677910025) (lf 1677910025)) (node (lf 101717040857240) (lf 1008892084880736284) (lf 101717040857240) (lf 101717040857240)) (node (lf 1108007568553853078) (lf 1044920334828765192) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3408145) (lf 8560118002699601379364) (lf 3408145) (lf 3408145))))) (node (node (node (node (lf 1138823) (lf 3490077) (lf 8560181054193896308774) (lf 1138823)) (node (lf 1286299) (lf 1008913530995081268) (lf 1286299) (lf 1286299)) (node (lf 1466523) (lf 7527091322972686172188) (lf 1466523) (lf 1466523)) (node (lf 778315) (lf 13959913552) (lf 778315) (lf 778315))) (node (node (lf 79791760605869319544422404) (lf 3539277) (lf 9002947965552190685254) (lf 79791760605869319544422404)) (node (lf 1035927981061849222) (lf 6420151563962208682000) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 97926090784102505085681668) (lf 8265006123018195828766) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1990891) (lf 891809492369981448) (lf 1990891) (lf 1990891))) (node (node (lf 96216999387271) (lf 900827137522073616) (lf 96216999387271) (lf 96216999387271)) (node (lf 8781505959783715651726) (lf 900799095546380304) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1044949476249731208) (lf 7379517380278345973806) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 893029) (lf 127553281785876) (lf 893029) (lf 893029))) (node (node (lf 6641530511650192507012) (lf 89620801191966) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 105015777091735) (lf 7527091320773662916632) (lf 105015777091735) (lf 105015777091735)) (node (lf 101553310987325458780586000) (lf 8265060179407863906358) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1693418338862825528) (lf 127556503011396) (lf 1693418338862825528) (lf 1693418338862825528)))) (node (node (node (lf 2483134469) (lf 3309863) (lf 1071964475265761348) (lf 2483134469)) (node (lf 10551816850382935736334) (lf 918839882200670272) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 4362592311) (lf 918820091125661724) (lf 4362592311) (lf 4362592311)) (node (lf 794717) (lf 1044926383417786406) (lf 794717) (lf 794717))) (node (node (lf 1138699) (lf 3473755) (lf 1138699) (lf 1138699)) (node (lf 3154468875) (lf 702640712344371216) (lf 3154468875) (lf 3154468875)) (node (lf 47834057990151) (lf 864786790262095912) (lf 47834057990151) (lf 47834057990151)) (node (lf 16443580645) (lf 8560226073697495678984) (lf 16443580645) (lf 16443580645))) (node (node (lf 1225023080250851340) (lf 702645109250031640) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 8929043885775664726162) (lf 6420169582758764707864) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 114912724082885) (lf 918829987132964910) (lf 114912724082885) (lf 114912724082885)) (node (lf 7315726417) (lf 17181098006) (lf 7315726417) (lf 7315726417))) (node (node (lf 84023517546404981246148614) (lf 86867056287774) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1515577) (lf 7896125281440327368728) (lf 1515577) (lf 1515577)) (node (lf 16309182611) (lf 105558754050112) (lf 16309182611) (lf 16309182611)) (node (lf 17248821441) (lf 135253889826896) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 1006706695) (lf 3506485) (lf 140753864360052) (lf 1006706695)) (node (lf 1351843) (lf 109964249694280) (lf 1351843) (lf 1351843)) (node (lf 1581121) (lf 86866653413406) (lf 1581121) (lf 1581121)) (node (lf 6376054863) (lf 8559955857719852957704) (lf 6376054863) (lf 6376054863))) (node (node (lf 86321394720907) (lf 3457393) (lf 86321394720907) (lf 86321394720907)) (node (lf 15906250917) (lf 819734300642836496) (lf 15906250917) (lf 15906250917)) (node (lf 40136939708425) (lf 918834384642424872) (lf 40136939708425) (lf 40136939708425)) (node (lf 7986798631) (lf 7231952416195958210572) (lf 7986798631) (lf 7986798631))) (node (node (lf 936845489248256136) (lf 963853888912908312) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 134702322573461) (lf 711652309242986520) (lf 134702322573461) (lf 134702322573461)) (node (lf 8117504253868195217548) (lf 864790089736650804) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 958579) (lf 17181212708) (lf 958579) (lf 958579))) (node (node (lf 118209782145159) (lf 123151745310760) (lf 118209782145159) (lf 118209782145159)) (node (lf 3825639449) (lf 711654508668895260) (lf 3825639449) (lf 3825639449)) (node (lf 65426780905495) (lf 1008918473160114252) (lf 65426780905495) (lf 65426780905495)) (node (lf 3547567) (lf 17181884534) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13355835527) (lf 3195205) (lf 9076843020541638803512) (lf 13355835527)) (node (lf 30239321546759) (lf 5637783619) (lf 30239321546759) (lf 30239321546759)) (node (lf 1153027620231151800) (lf 810734799580200990) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 140752589668572) (lf 17180983304) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 7526974222789667537028) (lf 13086916643) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11142328842320922066958) (lf 810727103401459728) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 7047028745) (lf 963882476215304232) (lf 7047028745) (lf 7047028745)) (node (lf 860201) (lf 17181032462) (lf 860201) (lf 860201))) (node (node (lf 29139004465171) (lf 878307490923020316) (lf 29139004465171) (lf 29139004465171)) (node (lf 31339772796967) (lf 7084333434206809341976) (lf 31339772796967) (lf 31339772796967)) (node (lf 53331750412365) (lf 963869282075836468) (lf 53331750412365) (lf 53331750412365)) (node (lf 7986667575) (lf 15839133804) (lf 7986667575) (lf 7986667575))) (node (node (lf 3825410069) (lf 963865983540813870) (lf 3825410069) (lf 3825410069)) (node (lf 499755) (lf 7379481341585722294300) (lf 499755) (lf 499755)) (node (lf 5839167513) (lf 96767426281486) (lf 5839167513) (lf 5839167513)) (node (lf 3522833) (lf 8707908128071660404772) (lf 3522833) (lf 3522833)))))) (node (node (node (node (node (lf 155653) (lf 3293461) (lf 882802295128490022) (lf 155653)) (node (lf 101715094462601) (lf 864790095440904244) (lf 101715094462601) (lf 101715094462601)) (node (lf 417835) (lf 8264925057125391384604) (lf 417835) (lf 417835)) (node (lf 794709) (lf 96767426330644) (lf 794709) (lf 794709))) (node (node (lf 1122313) (lf 3162439) (lf 7674737355146901635140) (lf 1122313)) (node (lf 88858040197222780681601030) (lf 123158389325902) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 565315) (lf 7379517371482252951582) (lf 565315) (lf 565315)) (node (lf 827427) (lf 8560027915313891016712) (lf 827427) (lf 827427))) (node (node (lf 25840603750411) (lf 711647910458277904) (lf 25840603750411) (lf 25840603750411)) (node (lf 105015240155303) (lf 7527091316375616405520) (lf 105015240155303) (lf 105015240155303)) (node (lf 114912455614601) (lf 117653516222504) (lf 114912455614601) (lf 114912455614601)) (node (lf 128108541542600) (lf 8781587005880947834894) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 29139004465157) (lf 85767142006812) (lf 29139004465157) (lf 29139004465157)) (node (lf 65424633159703) (lf 7895990173451506008088) (lf 65424633159703) (lf 65424633159703)) (node (lf 44535523123217) (lf 864791189248278582) (lf 44535523123217) (lf 44535523123217)) (node (lf 16577650871) (lf 107764488110136) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 1335435) (lf 3473695) (lf 9003056034351061729318) (lf 1335435)) (node (lf 10478164998020038606868) (lf 918834390481076278) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 532541) (lf 7379562406379015110684) (lf 532541) (lf 532541)) (node (lf 1810635) (lf 16375832692) (lf 1810635) (lf 1810635))) (node (node (lf 110511187370119) (lf 3178833) (lf 9003056057440805912656) (lf 110511187370119)) (node (lf 31338833174537) (lf 7526956208386795044880) (lf 31338833174537) (lf 31338833174537)) (node (lf 112713432342661) (lf 8265042151815214858270) (lf 112713432342661) (lf 112713432342661)) (node (lf 8929278100447367282850) (lf 8560117987306438590472) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 711647915559436422) (lf 107212048023568) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 106114751783057) (lf 918813494458548240) (lf 106114751783057) (lf 106114751783057)) (node (lf 13758980235) (lf 7527136368864564609070) (lf 13758980235) (lf 13758980235)) (node (lf 130307833233612) (lf 9002839851673342902292) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 810733705035423876) (lf 819744752982736926) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 100617327796375) (lf 7527136356769936703512) (lf 100617327796375) (lf 100617327796375)) (node (lf 123159329734856) (lf 1008906378532257846) (lf 123159329734856) (lf 123159329734856)) (node (lf 208914457788476) (lf 17181474884) (lf 208914457788476) (lf 208914457788476)))) (node (node (node (lf 9463472261) (lf 3244331) (lf 140750777352262) (lf 9463472261)) (node (lf 105014031999119) (lf 107215269298240) (lf 105014031999119) (lf 105014031999119)) (node (lf 4228243487) (lf 963856087936253980) (lf 4228243487) (lf 4228243487)) (node (lf 761933) (lf 936856485035114564) (lf 761933) (lf 761933))) (node (node (lf 13624254603) (lf 3408225) (lf 13624254603) (lf 13624254603)) (node (lf 1925291) (lf 6641539514444890226704) (lf 1925291) (lf 1925291)) (node (lf 127008023060679) (lf 963865983540641832) (lf 127008023060679) (lf 127008023060679)) (node (lf 15906676901) (lf 1153049057083326472) (lf 15906676901) (lf 15906676901))) (node (node (lf 97316511015049) (lf 810737553325326360) (lf 97316511015049) (lf 97316511015049)) (node (lf 64325255864341) (lf 7526974227183351070744) (lf 64325255864341) (lf 64325255864341)) (node (lf 130305886871693) (lf 1008901980485697582) (lf 130305886871693) (lf 130305886871693)) (node (lf 202317388120144) (lf 1153035863883120662) (lf 202317388120144) (lf 202317388120144))) (node (node (lf 100615985504407) (lf 1008893184392585246) (lf 100615985504407) (lf 100615985504407)) (node (lf 35737953558569) (lf 963853888913047576) (lf 35737953558569) (lf 35737953558569)) (node (lf 7852433477) (lf 8265105220901695832128) (lf 7852433477) (lf 7852433477)) (node (lf 3219847) (lf 135255500439656) (lf 3219847) (lf 3219847)))) (node (node (node (lf 2617368583) (lf 3391803) (lf 7674737348549831868472) (lf 2617368583)) (node (lf 10773348927599102173218) (lf 112155421147203) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 175926223028280) (lf 7084333437505344225310) (lf 175926223028280) (lf 175926223028280)) (node (lf 15101321375) (lf 91268592222216) (lf 15101321375) (lf 15101321375))) (node (node (lf 13758472331) (lf 3449251) (lf 13758472331) (lf 13758472331)) (node (lf 15906152589) (lf 79170474672144) (lf 15906152589) (lf 15906152589)) (node (lf 4899528713) (lf 105558351282216) (lf 4899528713) (lf 4899528713)) (node (lf 15638257831) (lf 91268994875406) (lf 15638257831) (lf 15638257831))) (node (node (lf 5570224147) (lf 711654507528044572) (lf 5570224147) (lf 5570224147)) (node (lf 134702591025301) (lf 810731499300388888) (lf 134702591025301) (lf 134702591025301)) (node (lf 61028331806791) (lf 900818886755680308) (lf 61028331806791) (lf 61028331806791)) (node (lf 958517) (lf 114360350015526) (lf 958517) (lf 958517))) (node (node (lf 7896026205551489900678) (lf 864786790463569966) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 106115288719541) (lf 819740897712603164) (lf 106115288719541) (lf 106115288719541)) (node (lf 135804653068487) (lf 123151745450062) (lf 135804653068487) (lf 135804653068487)) (node (lf 3326217) (lf 8707610890496253411364) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 548883) (lf 3277079) (lf 140749300875302) (lf 548883)) (node (lf 101165338640532) (lf 918833285130903604) (lf 101165338640532) (lf 101165338640532)) (node (lf 1548467) (lf 7527082315773431414812) (lf 1548467) (lf 1548467)) (node (lf 696345) (lf 11141341222) (lf 696345) (lf 696345))) (node (node (lf 13745036271621) (lf 3293511) (lf 8560226106682844512324) (lf 13745036271621)) (node (lf 88859811120685952352403462) (lf 123156241842260) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1614019) (lf 7896026205547059920926) (lf 1614019) (lf 1614019)) (node (lf 1990885) (lf 6789149491433807593480) (lf 1990885) (lf 1990885))) (node (node (lf 43432789794823) (lf 878297594512916496) (lf 43432789794823) (lf 43432789794823)) (node (lf 131404458762415) (lf 8264961079325340647440) (lf 131404458762415) (lf 131404458762415)) (node (lf 128106595131529) (lf 7084360467899201519662) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040960235) (lf 1153055654555844622) (lf 16040960235) (lf 16040960235))) (node (node (lf 86321931657363) (lf 107212853379100) (lf 86321931657363) (lf 86321931657363)) (node (lf 93696104703966975552176150) (lf 7379508360984463310872) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 5436448841) (lf 900819986267308086) (lf 5436448841) (lf 5436448841)) (node (lf 974953) (lf 129754720993336) (lf 974953) (lf 974953)))) (node (node (node (lf 7158066364012550996100) (lf 3195173) (lf 936849889374634040) (lf 7158066364012550996100)) (node (lf 121506572181645) (lf 963870381587324982) (lf 121506572181645) (lf 121506572181645)) (node (lf 12953559221) (lf 7896071240443822080028) (lf 12953559221) (lf 12953559221)) (node (lf 1826971) (lf 747687708499165220) (lf 1826971) (lf 1826971))) (node (node (lf 110511187435657) (lf 3359063) (lf 9076897090125446414440) (lf 110511187435657)) (node (lf 57728185999397) (lf 5829873768000938803216) (lf 57728185999397) (lf 57728185999397)) (node (lf 918844288368394372) (lf 8265060166213724373022) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 7047258149) (lf 8560172030501967134728) (lf 7047258149) (lf 7047258149))) (node (node (lf 783713206178758790) (lf 963849490866397200) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 3691421747) (lf 963849490866487312) (lf 3691421747) (lf 3691421747)) (node (lf 59928820162629) (lf 8265006131814288850990) (lf 59928820162629) (lf 59928820162629)) (node (lf 7449731119) (lf 101165136543766) (lf 7449731119) (lf 7449731119))) (node (node (lf 47832447000599) (lf 878307491057238046) (lf 47832447000599) (lf 47832447000599)) (node (lf 135801968320663) (lf 8265006119719660945432) (lf 135801968320663) (lf 135801968320663)) (node (lf 1728595) (lf 900825484228100160) (lf 1728595) (lf 1728595)) (node (lf 17248936159) (lf 134153707094086) (lf 17248936159) (lf 17248936159)))) (node (node (node (lf 10000375941) (lf 3457327) (lf 140751448440912) (lf 10000375941)) (node (lf 999903581552459926) (lf 1008911876090257472) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1581247) (lf 8265105201110486532124) (lf 1581247) (lf 1581247)) (node (lf 15101304989) (lf 1044949473161969744) (lf 15101304989) (lf 15101304989))) (node (node (lf 1155085) (lf 3539297) (lf 1155085) (lf 1155085)) (node (lf 11879669925) (lf 7526983229984559317008) (lf 11879669925) (lf 11879669925)) (node (lf 1035937878814244998) (lf 918833285130780712) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 9003074085041038983332) (lf 114358605185036) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 114908697043081) (lf 864780748853870616) (lf 114908697043081) (lf 114908697043081)) (node (lf 93091568025198314593337364) (lf 711652306692849688) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 130306960662733) (lf 7084369478396991160372) (lf 130306960662733) (lf 130306960662733)) (node (lf 16443662547) (lf 107763145932836) (lf 16443662547) (lf 16443662547))) (node (node (lf 118209782161559) (lf 98966985670696) (lf 118209782161559) (lf 118209782161559)) (node (lf 3825655849) (lf 6420178592157042720796) (lf 3825655849) (lf 3825655849)) (node (lf 102762974726246480931749908) (lf 109956800561224) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 3318163) (lf 135255768875116) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4765048839) (lf 3408193) (lf 8781587028970692018232) (lf 4765048839)) (node (lf 12148056197) (lf 963882476215304227) (lf 12148056197) (lf 12148056197)) (node (lf 141300197744817) (lf 783713202218582046) (lf 141300197744817) (lf 141300197744817)) (node (lf 1843297) (lf 108860778528776) (lf 1843297) (lf 1843297))) (node (node (lf 10537279629) (lf 3391869) (lf 10537279629) (lf 10537279629)) (node (lf 1062952877965000844) (lf 783705505637187600) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 44535120437257) (lf 918844280247222312) (lf 44535120437257) (lf 44535120437257)) (node (lf 16577781959) (lf 108861181181966) (lf 16577781959) (lf 16577781959))) (node (node (lf 14161191059) (lf 783712101566103580) (lf 14161191059) (lf 14161191059)) (node (lf 6936804533563976614036) (lf 918817891967893528) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 61028197523471) (lf 918833285265195060) (lf 61028197523471) (lf 61028197523471)) (node (lf 16443654372) (lf 135251071254566) (lf 16443654372) (lf 16443654372))) (node (node (lf 31337759301653) (lf 95668451000366) (lf 31337759301653) (lf 31337759301653)) (node (lf 864792845495992472) (lf 85767141785628) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 999917328870719638) (lf 738675560167014408) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3293453) (lf 1071953479344177188) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 1204357) (lf 3391773) (lf 8707691956389057855526) (lf 1204357)) (node (lf 237595) (lf 1008905279020367907) (lf 237595) (lf 237595)) (node (lf 1564843) (lf 8264952078723155656732) (lf 1564843) (lf 1564843)) (node (lf 12691792315561036808216) (lf 13154607172) (lf 12691792315561036808216) (lf 12691792315561036808216))) (node (node (lf 40134926016521) (lf 3391821) (lf 9003056050843736145988) (lf 40134926016521)) (node (lf 819750800901554310) (lf 1008923977362178134) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1613893) (lf 864777995108745246) (lf 1613893) (lf 1613893)) (node (lf 1990887) (lf 1153012773199069192) (lf 1990887) (lf 1990887))) (node (node (lf 87420906365067) (lf 864770297789153296) (lf 87420906365067) (lf 87420906365067)) (node (lf 7010555477762724118670) (lf 864770298930003984) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 8560226109437932765320) (lf 810743596075876398) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1071986469458493610) (lf 107762072190996) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 99516339658901) (lf 1008895937198424092) (lf 99516339658901) (lf 99516339658901)) (node (lf 101717107957911) (lf 8264952076524132401176) (lf 101717107957911) (lf 101717107957911)) (node (lf 6510223433) (lf 918834384776822838) (lf 6510223433) (lf 6510223433)) (node (lf 7852597305) (lf 17181376568) (lf 7852597305) (lf 7852597305)))) (node (node (node (lf 2483101701) (lf 3162407) (lf 891820490170613828) (lf 2483101701)) (node (lf 990895282651873420) (lf 900825483422752832) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12685058205) (lf 900805693018800156) (lf 12685058205) (lf 12685058205)) (node (lf 999920077649821850) (lf 828753601303609382) (lf 999920077649821850) (lf 999920077649821850))) (node (node (lf 900803497552822404) (lf 3359067) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 10920940896786378440712) (lf 7379400270195359711248) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 1630279) (lf 963857187447930910) (lf 1630279) (lf 1630279)) (node (lf 7852564517) (lf 8560181037701221892104) (lf 7852564517) (lf 7852564517))) (node (node (lf 44531361898505) (lf 1008885487811190800) (lf 44531361898505) (lf 44531361898505)) (node (lf 16308936883) (lf 8265105194513416765456) (lf 16308936883) (lf 16308936883)) (node (lf 100344827939109294114947140) (lf 7896107279136445759534) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7449976937) (lf 130851950936086) (lf 7449976937) (lf 7449976937))) (node (node (lf 47830836371463) (lf 86866653634590) (lf 47830836371463) (lf 47830836371463)) (node (lf 9076626847213796245654) (lf 8265042148516679974936) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 102158438002440724053245970) (lf 918839882737614912) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 140753998954686) (lf 129756331606096) (lf 140753998954686) (lf 140753998954686)))) (node (node (node (lf 13221666949) (lf 3375413) (lf 140753059053672) (lf 13221666949)) (node (lf 319523) (lf 109956397858883) (lf 319523) (lf 319523)) (node (lf 12819226783) (lf 864777994169024542) (lf 12819226783) (lf 12819226783)) (node (lf 6510338135) (lf 78074452492296) (lf 6510338135) (lf 6510338135))) (node (node (lf 42333143932933) (lf 3285391) (lf 42333143932933) (lf 42333143932933)) (node (lf 15906201765) (lf 8264852992934283558928) (lf 15906201765) (lf 15906201765)) (node (lf 44535120453701) (lf 1008905279020367912) (lf 44535120453701) (lf 44535120453701)) (node (lf 7449927751) (lf 135249326424076) (lf 7449927751) (lf 7449927751))) (node (node (lf 936828446616682632) (lf 89620398899224) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 134702591025331) (lf 7084261376612771282968) (lf 134702591025331) (lf 134702591025331)) (node (lf 121509793800333) (lf 8264961099116549947444) (lf 121509793800333) (lf 121509793800333)) (node (lf 16309182643) (lf 130852890460196) (lf 16309182643) (lf 16309182643))) (node (node (lf 100615985488007) (lf 112161125400616) (lf 100615985488007) (lf 100615985488007)) (node (lf 4362543157) (lf 7379409283991684235292) (lf 4362543157) (lf 4362543157)) (node (lf 5839052823) (lf 8265105225299742343240) (lf 5839052823) (lf 5839052823)) (node (lf 3449251) (lf 17181818990) (lf 3449251) (lf 3449251)))) (node (node (node (lf 13355786375) (lf 3522881) (lf 8707908139066776682552) (lf 13355786375)) (node (lf 30239724216359) (lf 1008918479804039244) (lf 30239724216359) (lf 30239724216359)) (node (lf 141300197695665) (lf 7084360459103108497438) (lf 141300197695665) (lf 141300197695665)) (node (lf 141302345474257) (lf 130851011411976) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 112710479093893) (lf 3506557) (lf 112710479093893) (lf 112710479093893)) (node (lf 61026049777679) (lf 7379508356586416799760) (lf 61026049777679) (lf 61026049777679)) (node (lf 7047094345) (lf 1008916274136809512) (lf 7047094345) (lf 7047094345)) (node (lf 860263) (lf 130851414065166) (lf 860263) (lf 860263))) (node (node (lf 7748434236364146507923) (lf 864776894657355804) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9002857884217955877012) (lf 1008889885857480728) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 100949364644900102929465358) (lf 98961684283444) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 134706416615604) (lf 13288996934) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 3825410071) (lf 95663149309998) (lf 3825410071) (lf 3825410071)) (node (lf 105565532897432) (lf 6641611578635998052380) (lf 105565532897432) (lf 105565532897432)) (node (lf 9076798001593970114710) (lf 10403020812) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3440913) (lf 8707691955289546227748) (lf 3440913) (lf 3440913))))) (node (node (node (node (lf 1204359) (lf 3522845) (lf 8560226090190170095654) (lf 1204359)) (node (lf 1302683) (lf 864791194952532022) (lf 1302683) (lf 1302683)) (node (lf 855787295240175770) (lf 819740899323330588) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 778267) (lf 15570526312) (lf 778267) (lf 778267))) (node (node (lf 79791760605869320014209030) (lf 3359055) (lf 8707908146763358076998) (lf 79791760605869320014209030)) (node (lf 8486322024707295297670) (lf 6641512492847125954576) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 97926681079912863791333380) (lf 7527172388865490616350) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1925315) (lf 1044931879700856840) (lf 1925315) (lf 1925315))) (node (node (lf 96217938927759) (lf 918823943845543952) (lf 96217938927759) (lf 96217938927759)) (node (lf 8781505959783715618958) (lf 900799095949033488) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1663051) (lf 819750795330633774) (lf 1663051) (lf 1663051)) (node (lf 7315693645) (lf 129752305074196) (lf 7315693645) (lf 7315693645))) (node (node (lf 702645114753925252) (lf 783715955963707422) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 135802505339063) (lf 819738700300075032) (lf 135802505339063) (lf 135802505339063)) (node (lf 123709085556937) (lf 100061195911222) (lf 123709085556937) (lf 123709085556937)) (node (lf 7852630109) (lf 129755526299716) (lf 7852630109) (lf 7852630109)))) (node (node (node (lf 4630618117) (lf 3326247) (lf 1098986073030033476) (lf 4630618117)) (node (lf 10551960965571011592206) (lf 105564055650368) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 4362592303) (lf 918820091528314908) (lf 4362592303) (lf 4362592303)) (node (lf 6510321693) (lf 108863463579718) (lf 6510321693) (lf 6510321693))) (node (node (lf 1006739467) (lf 3490139) (lf 1006739467) (lf 1006739467)) (node (lf 7181033515) (lf 7895909104260166680592) (lf 7181033515) (lf 7181033515)) (node (lf 98530627489893313900199942) (lf 900815587817930792) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15638241477) (lf 8707908112678497615880) (lf 15638241477) (lf 15638241477))) (node (node (lf 1225023080250851336) (lf 878287699444989976) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 1482805) (lf 6641530511643681980440) (lf 1482805) (lf 1482805)) (node (lf 130306155323595) (lf 7896125293534955274286) (lf 130306155323595) (lf 130306155323595)) (node (lf 1657385143260479568) (lf 8560027923010472411158) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 87421443301523) (lf 107212987596830) (lf 87421443301523) (lf 87421443301523)) (node (lf 35737953558581) (lf 8265060162915189489688) (lf 35737953558581) (lf 35737953558581)) (node (lf 1089988771729391762) (lf 963875879145553984) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 17248813248) (lf 17181573200) (lf 17248813248) (lf 17248813248)))) (node (node (node (lf 1543577607) (lf 3359031) (lf 140753998577782) (lf 1543577607)) (node (lf 1368227) (lf 963880277192015939) (lf 1368227) (lf 1368227)) (node (lf 1441187619047702584) (lf 86867056066590) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 6376054815) (lf 82472499068936) (lf 6376054815) (lf 6376054815))) (node (node (lf 9731940491) (lf 3482023) (lf 9731940491) (lf 9731940491)) (node (lf 12685025421) (lf 864770297587630096) (lf 12685025421) (lf 12685025421)) (node (lf 5436416071) (lf 963870381587218472) (lf 5436416071) (lf 5436416071)) (node (lf 6912794663) (lf 7674674273965792755724) (lf 6912794663) (lf 6912794663))) (node (node (lf 936845489248239752) (lf 963877532842246168) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 103916265447589) (lf 711652309645639704) (lf 103916265447589) (lf 103916265447589)) (node (lf 8707800064226900869260) (lf 864790090139303988) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7852679253) (lf 11812519974) (lf 7852679253) (lf 7852679253))) (node (node (lf 6715326495144419672198) (lf 123158389325864) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 35737953443865) (lf 7895918118056491204636) (lf 35737953443865) (lf 35737953443865)) (node (lf 103367511432038389123694614) (lf 963882476215369804) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3383707) (lf 792724804888477732) (lf 3383707) (lf 3383707)))) (node (node (node (lf 11208417415) (lf 3227973) (lf 1153049060304551992) (lf 11208417415)) (node (lf 56628540153895) (lf 13086916686) (lf 56628540153895) (lf 56628540153895)) (node (lf 1153027620231151792) (lf 810734799982854174) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1153045214564942032) (lf 6125057697579801018376) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 1171471) (lf 684626312694005776) (lf 1171471) (lf 1171471)) (node (lf 11142328850567594852366) (lf 7896017190651223769104) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 114912455614661) (lf 1008918473160097832) (lf 114912455614661) (lf 114912455614661)) (node (lf 7047028777) (lf 882802293517877262) (lf 7047028777) (lf 7047028777))) (node (node (lf 15944596496389) (lf 900805692213452828) (lf 15944596496389) (lf 15944596496389)) (node (lf 31339772698647) (lf 7379481339386699038744) (lf 31339772698647) (lf 31339772698647)) (node (lf 5436465229) (lf 1008905279020630068) (lf 5436465229) (lf 5436465229)) (node (lf 16577880279) (lf 15973351534) (lf 16577880279) (lf 16577880279))) (node (node (lf 3825410057) (lf 1008901984982138926) (lf 3825410057) (lf 3825410057)) (node (lf 499739) (lf 7527055294175667142684) (lf 499739) (lf 499739)) (node (lf 794711) (lf 140747891392526) (lf 794711) (lf 794711)) (node (lf 3522835) (lf 9003056033251550101540) (lf 3522835) (lf 3522835)))))) (node (node (node (node (node (lf 548869) (lf 3326229) (lf 1044931881714122790) (lf 548869)) (node (lf 101715094446217) (lf 864790088998453300) (lf 101715094446217) (lf 101715094446217)) (node (lf 417819) (lf 6715425576528734748700) (lf 417819) (lf 417819)) (node (lf 6510256153) (lf 1044920335634071572) (lf 6510256153) (lf 6510256153))) (node (node (lf 13745036271623) (lf 3211591) (lf 8560181070686570725444) (lf 13745036271623)) (node (lf 88859811120685952419553314) (lf 117658683621460) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 581699) (lf 7527091324072197799966) (lf 581699) (lf 581699)) (node (lf 106994141370981130044981282) (lf 9002749773083725561864) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 43432789794827) (lf 878288798419763216) (lf 43432789794827) (lf 43432789794827)) (node (lf 97318524477583) (lf 819734302253563920) (lf 97318524477583) (lf 97318524477583)) (node (lf 128106595147913) (lf 123151745450024) (lf 128106595147913) (lf 128106595147913)) (node (lf 15638249672) (lf 1153035863346249742) (lf 15638249672) (lf 15638249672))) (node (node (lf 46732801187861) (lf 107212853329948) (lf 46732801187861) (lf 46732801187861)) (node (lf 93694038668630720082395158) (lf 8264925054926368129048) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 6510223439) (lf 7896071254737473241142) (lf 6510223439) (lf 6510223439)) (node (lf 1112522164304265398) (lf 108863999754296) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 1597579) (lf 3490079) (lf 9076843010646034153510) (lf 1597579)) (node (lf 10478164998020038606860) (lf 918834384642531382) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 4094074909) (lf 7527136358968959959068) (lf 4094074909) (lf 4094074909)) (node (lf 1810587) (lf 16509747227) (lf 1810587) (lf 1810587))) (node (node (lf 84122371432581) (lf 3244369) (lf 9076843033735778336848) (lf 84122371432581)) (node (lf 57728185999399) (lf 684626313834856464) (lf 57728185999399) (lf 57728185999399)) (node (lf 125907571875973) (lf 918821190637289502) (lf 125907571875973) (lf 125907571875973)) (node (lf 1876069) (lf 1153022668803866632) (lf 1876069) (lf 1876069))) (node (node (lf 783705509597364358) (lf 79170474893328) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 12953460881) (lf 7896125277042280857616) (lf 12953460881) (lf 12953460881)) (node (lf 15772246155) (lf 864786791201767470) (lf 15772246155) (lf 15772246155)) (node (lf 1957999) (lf 8560181044298291658772) (lf 1957999) (lf 1957999))) (node (node (lf 1237015) (lf 819741998096760862) (lf 1237015) (lf 1237015)) (node (lf 135801968418983) (lf 864774696573861912) (lf 135801968418983) (lf 135801968418983)) (node (lf 114912656949392) (lf 8265105215404137693238) (lf 114912656949392) (lf 114912656949392)) (node (lf 1711431637323710524) (lf 114362497499206) (lf 1711431637323710524) (lf 1711431637323710524)))) (node (node (node (lf 10000343173) (lf 3309867) (lf 1044949474571255888) (lf 10000343173)) (node (lf 122606218043535) (lf 963875879145463872) (lf 122606218043535) (lf 122606218043535)) (node (lf 12953575607) (lf 1008892084881047580) (lf 12953575607) (lf 12953575607)) (node (lf 6241755165) (lf 1044942876092203076) (lf 6241755165) (lf 6241755165))) (node (node (lf 11476787339) (lf 3473761) (lf 11476787339) (lf 11476787339)) (node (lf 11745452171) (lf 6715326490739862650896) (lf 11745452171) (lf 11745452171)) (node (lf 118210990497927) (lf 1008901980485435432) (lf 118210990497927) (lf 118210990497927)) (node (lf 16443547845) (lf 78074720927756) (lf 16443547845) (lf 16443547845))) (node (node (lf 114908697059465) (lf 810731500307120152) (lf 114908697059465) (lf 114908697059465)) (node (lf 64324987297813) (lf 702645109988229144) (lf 64324987297813) (lf 64324987297813)) (node (lf 121510062301381) (lf 963865983540953134) (lf 121510062301381) (lf 121510062301381)) (node (lf 7852679251) (lf 91270471270436) (lf 7852679251) (lf 7852679251))) (node (node (lf 118208171548823) (lf 1008913529518686238) (lf 118208171548823) (lf 118208171548823)) (node (lf 35737953558553) (lf 1008889885857841176) (lf 35737953558553) (lf 35737953558553)) (node (lf 5704818709) (lf 918844280381472840) (lf 5704818709) (lf 5704818709)) (node (lf 3227907) (lf 17181769832) (lf 3227907) (lf 3227907)))) (node (node (node (lf 4764852231) (lf 3522875) (lf 9002902921859335503928) (lf 4764852231)) (node (lf 10773348921001831055364) (lf 112163272900684) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 175926223011896) (lf 7379481342685233922078) (lf 175926223011896) (lf 175926223011896)) (node (lf 1827031) (lf 11812274184) (lf 1827031) (lf 1827031))) (node (node (lf 86321394720901) (lf 3187075) (lf 86321394720901) (lf 86321394720901)) (node (lf 846773498378748044) (lf 963849490866176016) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 57729259986953) (lf 105558753935400) (lf 57729259986953) (lf 57729259986953)) (node (lf 16577847527) (lf 11812323342) (lf 16577847527) (lf 16577847527))) (node (node (lf 82814444134824463330082835) (lf 89620666974236) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 103915996881045) (lf 819738698689347608) (lf 103915996881045) (lf 103915996881045)) (node (lf 44535523106831) (lf 900818887158333492) (lf 44535523106831) (lf 44535523106831)) (node (lf 7852433461) (lf 127554489745446) (lf 7852433461) (lf 7852433461))) (node (node (lf 7896026205551422750854) (lf 900815587817930787) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 101717107974297) (lf 864776894657396764) (lf 101717107974297) (lf 101717107974297)) (node (lf 122609976533143) (lf 1008923970718318670) (lf 122609976533143) (lf 122609976533143)) (node (lf 3178765) (lf 9002758795676143108132) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293463) (lf 7231952430489609371686) (lf 77978150488493595035746308)) (node (lf 828746454143238280) (lf 98966985932852) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1548459) (lf 810733700068573212) (lf 1548459) (lf 1548459)) (node (lf 794697) (lf 1441947) (lf 794697) (lf 794697))) (node (node (lf 22541129293829) (lf 3342663) (lf 9002947964452679057476) (lf 22541129293829)) (node (lf 100617059360903) (lf 123151745450051) (lf 100617059360903) (lf 100617059360903)) (node (lf 1630403) (lf 8264961087021922041886) (lf 1630403) (lf 1630403)) (node (lf 1876163) (lf 7305658325498614562824) (lf 1876163) (lf 1876163))) (node (node (lf 43433863667727) (lf 810737552788455440) (lf 43433863667727) (lf 43433863667727)) (node (lf 131403519221903) (lf 7379562399781945344016) (lf 131403519221903) (lf 131403519221903)) (node (lf 128107132035209) (lf 7379508373079091216430) (lf 128107132035209) (lf 128107132035209)) (node (lf 15906726091) (lf 82473304375316) (lf 15906726091) (lf 15906726091))) (node (node (lf 99516071190675) (lf 963856087935901724) (lf 99516071190675) (lf 99516071190675)) (node (lf 93696104730989123407757334) (lf 7527082313574408159256) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 6510223437) (lf 900819986669961270) (lf 6510223437) (lf 6510223437)) (node (lf 7986815033) (lf 130854232637496) (lf 7986815033) (lf 7986815033)))) (node (node (node (lf 1089541) (lf 3227941) (lf 1044936280431722552) (lf 1089541)) (node (lf 846763051944411276) (lf 1008913531129298998) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1581245) (lf 8265006121918684200988) (lf 1581245) (lf 1581245)) (node (lf 1728715) (lf 828752501791981604) (lf 1728715) (lf 1728715))) (node (node (lf 684626317392527492) (lf 3424599) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 57727112224777) (lf 6641530507245635469328) (lf 57727112224777) (lf 57727112224777)) (node (lf 8412634141899923931268) (lf 86867056377886) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7315693637) (lf 8707745983091911983112) (lf 7315693637) (lf 7315693637))) (node (node (lf 1187857) (lf 963877532305375248) (lf 1187857) (lf 1187857)) (node (lf 92487031301390908245950482) (lf 1008885487811280912) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 44535388872717) (lf 7527172397661583638574) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040943791) (lf 108861718052886) (lf 16040943791) (lf 16040943791))) (node (node (lf 30238650327059) (lf 918823944785068062) (lf 30238650327059) (lf 30238650327059)) (node (lf 7010591510958326464662) (lf 900803493592891416) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 5839167571) (lf 7896107289032050409536) (lf 5839167571) (lf 5839167571)) (node (lf 17248936127) (lf 135253218738246) (lf 17248936127) (lf 17248936127)))) (node (node (node (lf 11074117765) (lf 3506479) (lf 1062977067220303976) (lf 11074117765)) (node (lf 999903581552459918) (lf 1008913531800387648) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12819292335) (lf 783713199668396062) (lf 12819292335) (lf 12819292335)) (node (lf 14832738461) (lf 140751448268880) (lf 14832738461) (lf 14832738461))) (node (node (lf 15944059559947) (lf 3162467) (lf 15944059559947) (lf 15944059559947)) (node (lf 11879669901) (lf 711647911196475408) (lf 11879669901) (lf 11879669901)) (node (lf 8486466154191170060422) (lf 98961281417256) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7449944167) (lf 127552744914956) (lf 7449944167) (lf 7449944167))) (node (node (lf 114910844559501) (lf 864774695835664408) (lf 114910844559501) (lf 114910844559501)) (node (lf 93091568025198314593222676) (lf 6420178589958019465240) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 121510062301325) (lf 7379517383576880857140) (lf 121510062301325) (lf 121510062301325)) (node (lf 16443662515) (lf 114360215797796) (lf 16443662515) (lf 16443662515))) (node (node (lf 100615985488019) (lf 98960543219752) (lf 100615985488019) (lf 100615985488019)) (node (lf 3825655833) (lf 6641539521041959993372) (lf 3825655833) (lf 3825655833)) (node (lf 1761367) (lf 963880277192065096) (lf 1761367) (lf 1761367)) (node (lf 3326211) (lf 17181802604) (lf 3326211) (lf 3326211)))) (node (node (node (lf 9597689991) (lf 3440961) (lf 9002947957855609290808) (lf 9597689991)) (node (lf 15369412773) (lf 963882476215304259) (lf 15369412773) (lf 15369412773)) (node (lf 106115557171377) (lf 7895990176750040891422) (lf 106115557171377) (lf 106115557171377)) (node (lf 6510338129) (lf 114358336749576) (lf 6510338129) (lf 6510338129))) (node (node (lf 112710479126669) (lf 3416479) (lf 112710479126669) (lf 112710479126669)) (node (lf 1062952877562298508) (lf 7895990169053459496976) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 7047028805) (lf 109956397858856) (lf 7047028805) (lf 7047028805)) (node (lf 16577781927) (lf 114358739402766) (lf 16577781927) (lf 16577781927))) (node (node (lf 12013723795) (lf 878297595318222876) (lf 12013723795) (lf 12013723795)) (node (lf 9002857885867424759972) (lf 83568118530072) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 100949364644900102929465414) (lf 918833285667848244) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 134706416615604) (lf 17181229094) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 1677910037) (lf 95662746656814) (lf 1677910037) (lf 1677910037)) (node (lf 105565532897460) (lf 85767544438812) (lf 105565532897460) (lf 105565532897460)) (node (lf 1108007568553951382) (lf 747682759421771784) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3244303) (lf 1098975077108449316) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 1335429) (lf 3440925) (lf 9002839861568947552294) (lf 1335429)) (node (lf 253979) (lf 1008905283517022260) (lf 253979) (lf 253979)) (node (lf 1564827) (lf 7084369465202851627036) (lf 1564827) (lf 1564827)) (node (lf 778333) (lf 13288824902) (lf 778333) (lf 778333))) (node (node (lf 79791760533807327459983364) (lf 3457357) (lf 8560226107782356140102) (lf 79791760533807327459983364)) (node (lf 1035927981531652258) (lf 5756068777307456864272) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 46734412161093) (lf 864777995511398430) (lf 46734412161093) (lf 46734412161093)) (node (lf 1892547) (lf 828759097586679816) (lf 1892547) (lf 1892547))) (node (node (lf 96216999387275) (lf 878307490117713936) (lf 96216999387275) (lf 96216999387275)) (node (lf 8781505959783715651750) (lf 7896071233846752313360) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1044945627757707400) (lf 7896017207143898185774) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1941613) (lf 108861583835156) (lf 1941613) (lf 1941613))) (node (node (lf 99516071190661) (lf 1008892084880957468) (lf 99516071190661) (lf 99516071190661)) (node (lf 135802102669491) (lf 7084369463003828371480) (lf 135802102669491) (lf 135802102669491)) (node (lf 5436416017) (lf 918834385179476022) (lf 5436416017) (lf 5436416017)) (node (lf 958521) (lf 108864805060676) (lf 958521) (lf 958521)))) (node (node (node (lf 4630585349) (lf 3211559) (lf 1044942877501489220) (lf 4630585349)) (node (lf 8117414155484147122316) (lf 900827140743299136) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1548445) (lf 7896107269240841109532) (lf 1548445) (lf 1548445)) (node (lf 1810525) (lf 882796796832153638) (lf 1810525) (lf 1810525))) (node (node (lf 900803498022609030) (lf 3391835) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 10920940896786378424328) (lf 7526974222785304559632) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 47834058006599) (lf 1008893184392724510) (lf 47834058006599) (lf 47834058006599)) (node (lf 6778560549) (lf 8707754990291166740488) (lf 6778560549) (lf 6778560549))) (node (node (lf 44531361882121) (lf 1008913528579162128) (lf 44531361882121) (lf 44531361882121)) (node (lf 12282388627) (lf 5829873772398985314328) (lf 12282388627) (lf 12282388627)) (node (lf 100344237589254090412032012) (lf 8265042160611307880494) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7449976913) (lf 134150485868566) (lf 7449976913) (lf 7449976913))) (node (node (lf 47832447049751) (lf 107212987547678) (lf 47832447049751) (lf 47832447049751)) (node (lf 9076653869361651826838) (lf 918817892102406168) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16309215443) (lf 7896125303430559924288) (lf 16309215443) (lf 16309215443)) (node (lf 140753462083774) (lf 130855843250256) (lf 140753462083774) (lf 140753462083774)))) (node (node (node (lf 13221798021) (lf 3391797) (lf 1099008063262589036) (lf 13221798021)) (node (lf 352291) (lf 109964249645128) (lf 352291) (lf 352291)) (node (lf 1564847) (lf 900806791724859422) (lf 1564847) (lf 1564847)) (node (lf 6510338127) (lf 81372987424776) (lf 6510338127) (lf 6510338127))) (node (node (lf 9887797105876965343236) (lf 3375473) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 12685025445) (lf 783705503087001616) (lf 12685025445) (lf 12685025445)) (node (lf 4899528773) (lf 864791188308672552) (lf 4899528773) (lf 4899528773)) (node (lf 7449927719) (lf 17181016076) (lf 7449927719) (lf 7449927719))) (node (node (lf 7674638247921714299016) (lf 83568521404440) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 99517816152213) (lf 7379409281792660979736) (lf 99517816152213) (lf 99517816152213)) (node (lf 130305886822541) (lf 7379562419573154644020) (lf 130305886822541) (lf 130305886822541)) (node (lf 1108019665060905138) (lf 134151425392676) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 118208171532423) (lf 5637693480) (lf 118208171532423) (lf 118208171532423)) (node (lf 31339638497305) (lf 7526983236581629083676) (lf 31339638497305) (lf 31339638497305)) (node (lf 7986667543) (lf 112155823816780) (lf 7986667543) (lf 7986667543)) (node (lf 3482023) (lf 135256305746036) (lf 3482023) (lf 3482023)))) (node (node (node (lf 10134610055) (lf 3547567) (lf 8781695115361749106744) (lf 10134610055)) (node (lf 25841275035655) (lf 5637783587) (lf 25841275035655) (lf 25841275035655)) (node (lf 869299194305118384) (lf 7379508364282998194206) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1153045214564942032) (lf 134149546344456) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 13758472325) (lf 3539325) (lf 13758472325) (lf 13758472325)) (node (lf 11142112669538808283150) (lf 7527082309176361648144) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 5436416009) (lf 112155421147176) (lf 5436416009) (lf 5436416009)) (node (lf 7047274537) (lf 134149948997646) (lf 7047274537) (lf 7047274537))) (node (node (lf 1220629) (lf 864780749122306076) (lf 1220629) (lf 1220629)) (node (lf 9002857885867424645268) (lf 6641611576436974796824) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 100949364644900102929432590) (lf 963869282075787316) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16443539636) (lf 13960085584) (lf 16443539636) (lf 16443539636))) (node (node (lf 31337759285257) (lf 107214061338670) (lf 31337759285257) (lf 31337759285257)) (node (lf 105565532881048) (lf 6715398554930970476572) (lf 105565532881048) (lf 105565532881048)) (node (lf 6510272597) (lf 96767426265100) (lf 6510272597) (lf 6510272597)) (node (lf 3457297) (lf 7305793448880598712356) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 1335431) (lf 3359007) (lf 1153035864956862502) (lf 1335431)) (node (lf 1269907) (lf 900819985864507427) (lf 1269907) (lf 1269907)) (node (lf 1548349) (lf 819740899725983772) (lf 1548349) (lf 1548349)) (node (lf 12765570287955020955674) (lf 15838961772) (lf 12765570287955020955674) (lf 12765570287955020955674))) (node (node (lf 79791760605869320014209028) (lf 3408207) (lf 8781695123058330501190) (lf 79791760605869320014209028)) (node (lf 31338833174565) (lf 6715299469142098378768) (lf 31338833174565) (lf 31338833174565)) (node (lf 97926681115941660810297348) (lf 900806792127774750) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1925283) (lf 1071953477465128968) (lf 1925283) (lf 1925283))) (node (node (lf 96217938911371) (lf 918813493921603600) (lf 96217938911371) (lf 96217938911371)) (node (lf 8781505959233624260750) (lf 7896107262643771342864) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 5302231115) (lf 7896026214343152943150) (lf 5302231115) (lf 5302231115)) (node (lf 893005) (lf 134150351650836) (lf 893005) (lf 893005))) (node (node (lf 810733705035423890) (lf 878297595452440606) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 101717107859607) (lf 7896026202248525037592) (lf 101717107859607) (lf 101717107859607)) (node (lf 114912724066449) (lf 963870381587415094) (lf 114912724066449) (lf 114912724066449)) (node (lf 208914994790492) (lf 130855037943876) (lf 208914994790492) (lf 208914994790492)))) (node (node (node (lf 2483200005) (lf 3424553) (lf 140750643134532) (lf 2483200005)) (node (lf 10551960982613777399830) (lf 105558351306816) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4362592287) (lf 7896125283639350624284) (lf 4362592287) (lf 4362592287)) (node (lf 6241820749) (lf 17181311131) (lf 6241820749) (lf 6241820749))) (node (node (lf 2885787659) (lf 3539291) (lf 2885787659) (lf 2885787659)) (node (lf 10994736874783047434250) (lf 8264843985735028801552) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 98531217785703672605851654) (lf 918829986595848232) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15638241445) (lf 8781695088973470040072) (lf 15638241445) (lf 15638241445))) (node (node (lf 1225023080250834952) (lf 734173610880778264) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 64324987412501) (lf 6715317487938654404632) (lf 64324987412501) (lf 64324987412501)) (node (lf 114912724082829) (lf 8265060175009817395246) (lf 114912724082829) (lf 114912724082829)) (node (lf 202317522370664) (lf 8560036930209727168534) (lf 202317522370664) (lf 202317522370664))) (node (node (lf 100615582834835) (lf 963857187447791646) (lf 100615582834835) (lf 100615582834835)) (node (lf 31339772813353) (lf 83568521494552) (lf 31339772813353) (lf 31339772813353)) (node (lf 5704933397) (lf 1008911876090347584) (lf 5704933397) (lf 5704933397)) (node (lf 3162371) (lf 129757942218856) (lf 3162371) (lf 3162371)))) (node (node (node (lf 2617319431) (lf 3408183) (lf 7305793459875714990136) (lf 2617319431)) (node (lf 1400995) (lf 963880284506996808) (lf 1400995) (lf 1400995)) (node (lf 1441187619047702584) (lf 963857187447570462) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 6375989279) (lf 7231799291609604079624) (lf 6375989279) (lf 6375989279))) (node (node (lf 112709673787531) (lf 3539313) (lf 112709673787531) (lf 112709673787531)) (node (lf 15906349233) (lf 900799095143464976) (lf 15906349233) (lf 15906349233)) (node (lf 57729796874311) (lf 1008906378532012072) (lf 57729796874311) (lf 57729796874311)) (node (lf 16040927463) (lf 8707691942095406694412) (lf 16040927463) (lf 16040927463))) (node (node (lf 1204243) (lf 1008889885857701912) (lf 1204243) (lf 1204243)) (node (lf 103916265447573) (lf 7895918115857467949080) (lf 103916265447573) (lf 103916265447573)) (node (lf 8707854109071898132620) (lf 7896071253637961613364) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7852679221) (lf 101166210285606) (lf 7852679221) (lf 7852679221))) (node (node (lf 7895918115861830975622) (lf 810743601377476654) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 4362543145) (lf 8264852999531353325596) (lf 4362543145) (lf 4362543145)) (node (lf 135804116164807) (lf 1008918473160163404) (lf 135804116164807) (lf 135804116164807)) (node (lf 3178761) (lf 6789149506826970382372) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13355901063) (lf 3260741) (lf 8781713129760258621496) (lf 13355901063)) (node (lf 30239724199943) (lf 117660831105102) (lf 30239724199943) (lf 30239724199943)) (node (lf 1153027620231119024) (lf 7896017198347805163550) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 140752589668560) (lf 792723703497785352) (lf 140752589668560) (lf 140752589668560))) (node (node (lf 25840603766799) (lf 702640711203520528) (lf 25840603766799) (lf 25840603766799)) (node (lf 11142328850567594819598) (lf 8264952072126085890064) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 128106595147973) (lf 5637783592) (lf 128106595147973) (lf 128106595147973)) (node (lf 7047028777) (lf 1044931880103510030) (lf 7047028777) (lf 7047028777))) (node (node (lf 29139004497941) (lf 900827138327379996) (lf 29139004497941) (lf 29139004497941)) (node (lf 65424767508519) (lf 7527055291976643887128) (lf 65424767508519) (lf 65424767508519)) (node (lf 44535523155985) (lf 8265105214304626065460) (lf 44535523155985) (lf 44535523155985)) (node (lf 16577880247) (lf 16376004724) (lf 16577880247) (lf 16577880247))) (node (node (lf 10330428896601853558792) (lf 1008913530592428078) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 516147) (lf 783712102304301084) (lf 516147) (lf 516147)) (node (lf 6510272537) (lf 10403086356) (lf 6510272537) (lf 6510272537)) (node (lf 3178773) (lf 9076843009546522525732) (lf 3178773) (lf 3178773)))))) (node (node (node (node (node (lf 90119) (lf 3162391) (lf 1062946280223637542) (lf 90119)) (node (lf 828746454143238280) (lf 878307492533633076) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 11584834534455200006170) (lf 7084360458003596869660) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 696393) (lf 10403102742) (lf 696393) (lf 696393))) (node (node (lf 22541129293831) (lf 3227975) (lf 8707755023276515573828) (lf 22541129293831)) (node (lf 88859811084653856798556166) (lf 117653516222531) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 614467) (lf 819741998834958366) (lf 614467) (lf 614467)) (node (lf 1892581) (lf 1153011673687425032) (lf 1892581) (lf 1892581))) (node (node (lf 43433863536651) (lf 89619861667856) (lf 43433863536651) (lf 43433863536651)) (node (lf 131403519221927) (lf 819734302656217104) (lf 131403519221927) (lf 131403519221927)) (node (lf 128107132035269) (lf 1008923970718318632) (lf 128107132035269) (lf 128107132035269)) (node (lf 15638233288) (lf 8781695092272004923406) (lf 15638233288) (lf 15638233288))) (node (node (lf 83418980732527781374738436) (lf 89620667334684) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 93696104730989123407855654) (lf 6715425574329711493144) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 53331750412305) (lf 8265006136212335362102) (lf 53331750412305) (lf 53331750412305)) (node (lf 7986913385) (lf 114361557975096) (lf 7986913385) (lf 7986913385)))) (node (node (node (lf 1335443) (lf 3522847) (lf 1153049059096592422) (lf 1335443)) (node (lf 85837127663780156267462668) (lf 100066497560630) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 499765) (lf 864776895597117468) (lf 499765) (lf 499765)) (node (lf 1827027) (lf 16510050422) (lf 1827027) (lf 1827027))) (node (node (lf 110510650499205) (lf 3342675) (lf 1153051260938453072) (lf 110510650499205)) (node (lf 57727112241161) (lf 7895891089861657165840) (lf 57727112241161) (lf 57727112241161)) (node (lf 125907840311429) (lf 918821191039942686) (lf 125907840311429) (lf 125907840311429)) (node (lf 7852597349) (lf 7305793433487435923464) (lf 7852597349) (lf 7852597349))) (node (node (lf 783713206245908618) (lf 107212048072720) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 105564995960976) (lf 8265060158517142978576) (lf 105564995960976) (lf 105564995960976)) (node (lf 1053954476615417994) (lf 864786791604420654) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 7449927759) (lf 91269531746326) (lf 7449927759) (lf 7449927759))) (node (node (lf 30238650343447) (lf 864780749256523806) (lf 30238650343447) (lf 30238650343447)) (node (lf 135801968418967) (lf 864774696976515096) (lf 135801968418967) (lf 135801968418967)) (node (lf 123159329734800) (lf 7527172407557188288576) (lf 123159329734800) (lf 123159329734800)) (node (lf 17249001711) (lf 127556637229126) (lf 17249001711) (lf 17249001711)))) (node (node (node (lf 11074084997) (lf 3359023) (lf 1098992670099800144) (lf 11074084997)) (node (lf 855771350710796430) (lf 1008911876090232867) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12953575599) (lf 963856087936303132) (lf 12953575599) (lf 12953575599)) (node (lf 761885) (lf 936857584546742342) (lf 761885) (lf 761885))) (node (node (lf 13624270987) (lf 3490145) (lf 13624270987) (lf 13624270987)) (node (lf 15772016811) (lf 7084261372214724771856) (lf 15772016811) (lf 15772016811)) (node (lf 1035945575462789314) (lf 864790088797028392) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 16443547813) (lf 11812306956) (lf 16443547813) (lf 16443547813))) (node (node (lf 114910844559503) (lf 819744752580083736) (lf 114910844559503) (lf 114910844559503)) (node (lf 93089501971846011145191444) (lf 7895909108658213191704) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 130306155323589) (lf 1008901980485746734) (lf 130306155323589) (lf 130306155323589)) (node (lf 7718199347) (lf 11812503588) (lf 7718199347) (lf 7718199347))) (node (node (lf 100615582834823) (lf 95668450738216) (lf 100615582834823) (lf 100615582834823)) (node (lf 4362543159) (lf 8265105198911463276568) (lf 4362543159) (lf 4362543159)) (node (lf 7852433429) (lf 918844280784126024) (lf 7852433429) (lf 7852433429)) (node (lf 3260675) (lf 130857722298476) (lf 3260675) (lf 3260675)))) (node (node (node (lf 2617434119) (lf 3350935) (lf 8560226100085774745656) (lf 2617434119)) (node (lf 88255274414891845003001860) (lf 112155823800387) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 106115691389105) (lf 7527055295275178770462) (lf 106115691389105) (lf 106115691389105)) (node (lf 14967038111) (lf 101164197019656) (lf 14967038111) (lf 14967038111))) (node (node (lf 9731940485) (lf 3219847) (lf 9731940485) (lf 9731940485)) (node (lf 1062952877965000868) (lf 1008885487810969616) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 5436416069) (lf 963875879145439272) (lf 5436416069) (lf 5436416069)) (node (lf 16040911047) (lf 101164599672846) (lf 16040911047) (lf 16040911047))) (node (node (lf 10134659219) (lf 107212853018652) (lf 10134659219) (lf 10134659219)) (node (lf 134702859460757) (lf 864774695634141208) (lf 134702859460757) (lf 134702859460757)) (node (lf 61028331806735) (lf 7896107282434980642868) (lf 61028331806735) (lf 61028331806735)) (node (lf 7852564533) (lf 130853024677926) (lf 7852564533) (lf 7852564533))) (node (node (lf 1253401) (lf 918829992434565166) (lf 1253401) (lf 1253401)) (node (lf 106115288719513) (lf 900805692213231644) (lf 106115288719513) (lf 106115288719513)) (node (lf 135804116066455) (lf 1008923970718318676) (lf 135804116066455) (lf 135804116066455)) (node (lf 3195149) (lf 1153012775078117412) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 1106053) (lf 3424537) (lf 7674674288259443916838) (lf 1106053)) (node (lf 101165338640520) (lf 98961684193332) (lf 101165338640520) (lf 101165338640520)) (node (lf 1548443) (lf 810733700471226396) (lf 1548443) (lf 1548443)) (node (lf 794649) (lf 12349300792) (lf 794649) (lf 794649))) (node (node (lf 22541666230281) (lf 3244363) (lf 8707908145663846449220) (lf 22541666230281)) (node (lf 127005875364007) (lf 123158389325908) (lf 127005875364007) (lf 127005875364007)) (node (lf 1663171) (lf 7379562407478526738462) (lf 1663171) (lf 1663171)) (node (lf 1876131) (lf 8560036922513145774088) (lf 1876131) (lf 1876131))) (node (node (lf 81605370651179753903570950) (lf 819744752043212816) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 96218744414351) (lf 7527136352371890192400) (lf 96218744414351) (lf 96218744414351)) (node (lf 1044949476249747652) (lf 7527082325669036064814) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 16040943819) (lf 11812372500) (lf 16040943819) (lf 16040943819))) (node (node (lf 99516339626131) (lf 963859940924637212) (lf 99516339626131) (lf 99516339626131)) (node (lf 93696104730988573316399126) (lf 810731501045317656) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 53331750395921) (lf 7896107283534492270646) (lf 53331750395921) (lf 53331750395921)) (node (lf 974905) (lf 134152767569976) (lf 974905) (lf 974905)))) (node (node (node (lf 872488965) (lf 3309861) (lf 1098979475960266808) (lf 872488965)) (node (lf 990878240020267148) (lf 900825483422728227) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12953559197) (lf 7527172387765978988572) (lf 12953559197) (lf 12953559197)) (node (lf 1728667) (lf 882795697320525860) (lf 1728667) (lf 1728667))) (node (node (lf 7379382255801213173892) (lf 3211609) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 57728185999369) (lf 6715317483540607893520) (lf 57728185999369) (lf 57728185999369)) (node (lf 1026930679425286276) (lf 963857187447881758) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7315693605) (lf 9076680864566774104072) (lf 7315693605) (lf 7315693605))) (node (node (lf 9346855575561) (lf 1008885487810928656) (lf 9346855575561) (lf 9346855575561)) (node (lf 12282405043) (lf 963849490866536464) (lf 12282405043) (lf 12282405043)) (node (lf 59928820162573) (lf 900815588220796974) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040911023) (lf 114359276273686) (lf 16040911023) (lf 16040911023))) (node (node (lf 47830836371475) (lf 918821190502998046) (lf 47830836371475) (lf 47830836371475)) (node (lf 9076653869361651925158) (lf 900803493995544600) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 7718215763) (lf 8265042170506912530496) (lf 7718215763) (lf 7718215763)) (node (lf 140753999085790) (lf 17181491270) (lf 140753999085790) (lf 140753999085790)))) (node (node (node (lf 13221601413) (lf 3522863) (lf 1071984266475061352) (lf 13221601413)) (node (lf 8191210140077751713934) (lf 918844280247222339) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12819292319) (lf 810734797835272222) (lf 12819292319) (lf 12819292319)) (node (lf 123160135041180) (lf 1099005862830047336) (lf 123160135041180) (lf 123160135041180))) (node (node (lf 15944059559941) (lf 3195235) (lf 15944059559941) (lf 15944059559941)) (node (lf 15906250923) (lf 711647911599128592) (lf 15906250923) (lf 15906250923)) (node (lf 1035945575395639430) (lf 98961684070440) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7047274567) (lf 129751768203276) (lf 7047274567) (lf 7047274567))) (node (node (lf 114910844559497) (lf 918817891968114712) (lf 114910844559497) (lf 114910844559497)) (node (lf 101716973740197) (lf 6641539518842936737816) (lf 101716973740197) (lf 101716973740197)) (node (lf 130306155323533) (lf 819754093865517108) (lf 130306155323533) (lf 130306155323533)) (node (lf 16577880275) (lf 127554355527716) (lf 16577880275) (lf 16577880275))) (node (node (lf 118208171532435) (lf 105557411561507) (lf 118208171532435) (lf 118208171532435)) (node (lf 35737953542185) (lf 6715326497336932417564) (lf 35737953542185) (lf 35737953542185)) (node (lf 7986667603) (lf 1008916274136858696) (lf 7986667603) (lf 7986667603)) (node (lf 3350935) (lf 134156391448686) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10134560903) (lf 3473729) (lf 9076734934150581715000) (lf 10134560903)) (node (lf 1026919682161262724) (lf 1008918477656555596) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 141300197728441) (lf 8264925058224903012382) (lf 141300197728441) (lf 141300197728441)) (node (lf 1585320401457348688) (lf 127552476479496) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 13758505101) (lf 3441021) (lf 13758505101) (lf 13758505101)) (node (lf 1062952877964951692) (lf 8264925050528321617936) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 4899512329) (lf 109956800512040) (lf 4899512329) (lf 4899512329)) (node (lf 15503777959) (lf 127552879132686) (lf 15503777959) (lf 15503777959))) (node (node (lf 14161207443) (lf 810737553593761820) (lf 14161207443) (lf 14161207443)) (node (lf 9002857885867424759956) (lf 83568521183256) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 100948774286038799349235726) (lf 7896125296833490157620) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16443654324) (lf 12349472824) (lf 16443654324) (lf 16443654324))) (node (node (lf 31337759301641) (lf 107214061289518) (lf 31337759301641) (lf 31337759301641)) (node (lf 864792845495992472) (lf 963856087935942684) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1108003719927611542) (lf 828747552714588168) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3375377) (lf 140749300858916) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 1597573) (lf 3473693) (lf 7305793449980110340134) (lf 1597573)) (node (lf 221203) (lf 1008905279020490804) (lf 221203) (lf 221203)) (node (lf 1466539) (lf 7379517370382741323804) (lf 1466539) (lf 1466539)) (node (lf 761931) (lf 13959299099) (lf 761931) (lf 761931))) (node (node (lf 79791760605864921497911300) (lf 3490125) (lf 8707800060372300988486) (lf 79791760605864921497911300)) (node (lf 1035923583015338118) (lf 684626310882066448) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 55531042086981) (lf 7896071241543333707806) (lf 55531042086981) (lf 55531042086981)) (node (lf 1892515) (lf 882802293115224072) (lf 1892515) (lf 1892515))) (node (node (lf 87420906365063) (lf 900799095143424016) (lf 87420906365063) (lf 87420906365063)) (node (lf 8781442908838841073806) (lf 8265006115321614434320) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1044949476249747592) (lf 8264952088618760306734) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 893035) (lf 114359142055956) (lf 893035) (lf 893035))) (node (node (lf 99516339626117) (lf 1008913529384468508) (lf 99516339626117) (lf 99516339626117)) (node (lf 105015777091751) (lf 7379517368183718068248) (lf 105015777091751) (lf 105015777091751)) (node (lf 6510223377) (lf 7896125297933001785398) (lf 6510223377) (lf 6510223377)) (node (lf 860217) (lf 114362363281476) (lf 860217) (lf 860217)))) (node (node (node (lf 1409392645) (lf 3227943) (lf 1062957276011003972) (lf 1409392645)) (node (lf 1302559) (lf 918839888039215168) (lf 1302559) (lf 1302559)) (node (lf 1564735) (lf 8265042150715703230492) (lf 1564735) (lf 1564735)) (node (lf 6510321741) (lf 891803996086911014) (lf 6510321741) (lf 6510321741))) (node (node (lf 900803498022609028) (lf 3440987) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 1400875) (lf 702640711941718032) (lf 1400875) (lf 1400875)) (node (lf 56630687948871) (lf 8265105202209998159902) (lf 56630687948871) (lf 56630687948871)) (node (lf 15906709733) (lf 8781541966586139164680) (lf 15906709733) (lf 15906709733))) (node (node (lf 1224988445433233416) (lf 734172511369134104) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 16308953267) (lf 702645107438092312) (lf 16308953267) (lf 16308953267)) (node (lf 100344827939109294114947084) (lf 918829986730311726) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7449944145) (lf 135249997512726) (lf 7449944145) (lf 7449944145))) (node (node (lf 84023517438318590189256710) (lf 89620801552414) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 9076653868811560468630) (lf 918817892505059352) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14430134419) (lf 8265060184905422045248) (lf 14430134419) (lf 14430134419)) (node (lf 135255903944894) (lf 134154378182736) (lf 135255903944894) (lf 135255903944894)))) (node (node (node (lf 1105927) (lf 3424565) (lf 140753327489132) (lf 1105927)) (node (lf 417827) (lf 109956800512067) (lf 417827) (lf 417827)) (node (lf 1564831) (lf 918821190502776862) (lf 1564831) (lf 1564831)) (node (lf 6510338079) (lf 7305577260705321746440) (lf 6510338079) (lf 6510338079))) (node (node (lf 9887797112474035109892) (lf 3408241) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 11879620749) (lf 810727101253877776) (lf 11879620749) (lf 11879620749)) (node (lf 57729259987013) (lf 900819985864507432) (lf 57729259987013) (lf 57729259987013)) (node (lf 7986798663) (lf 1044931879969292300) (lf 7986798663) (lf 7986798663))) (node (node (lf 936845489248256140) (lf 107212584943640) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 134702322573477) (lf 7526983234382605828120) (lf 134702322573477) (lf 134702322573477)) (node (lf 8707854109071898132676) (lf 7527136372163099492404) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2007157) (lf 135250937036836) (lf 2007157) (lf 2007157))) (node (node (lf 118209782210711) (lf 13086916648) (lf 118209782210711) (lf 118209782210711)) (node (lf 3825639465) (lf 711654508266242076) (lf 3825639465) (lf 3825639465)) (node (lf 47834326425623) (lf 963882476215320652) (lf 47834326425623) (lf 47834326425623)) (node (lf 3514795) (lf 17181868148) (lf 3514795) (lf 3514795)))) (node (node (node (lf 11208351879) (lf 3178821) (lf 9003056044246666379320) (lf 11208351879)) (node (lf 56628003282983) (lf 10939433038) (lf 56628003282983) (lf 56628003282983)) (node (lf 9445602264933595545776) (lf 7527082316872943042590) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 123709958095056) (lf 135249057988616) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 13758603405) (lf 3383707) (lf 13758603405) (lf 13758603405)) (node (lf 11142328850567594852390) (lf 810727102998806544) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 57729796874249) (lf 112155823800360) (lf 57729796874249) (lf 57729796874249)) (node (lf 860233) (lf 135249460641806) (lf 860233) (lf 860233))) (node (node (lf 15944596496403) (lf 864776894858919964) (lf 15944596496403) (lf 15944596496403)) (node (lf 1499191) (lf 6715398552731947221016) (lf 1499191) (lf 1499191)) (node (lf 1712209) (lf 1008905279020580916) (lf 1712209) (lf 1712209)) (node (lf 2023543) (lf 15570698344) (lf 2023543) (lf 2023543))) (node (node (lf 1677893641) (lf 963865983540641827) (lf 1677893641) (lf 1677893641)) (node (lf 516157) (lf 7084333436405832597532) (lf 516157) (lf 516157)) (node (lf 712789) (lf 10403037198) (lf 712789) (lf 712789)) (node (lf 3490065) (lf 8560181053094384680996) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 1597575) (lf 3408159) (lf 8707908129171172032550) (lf 1597575)) (node (lf 1269899) (lf 900819985864613942) (lf 1269899) (lf 1269899)) (node (lf 4362575925) (lf 7896026204447548293148) (lf 4362575925) (lf 4362575925)) (node (lf 1827037) (lf 15973179502) (lf 1827037) (lf 1827037))) (node (node (lf 84122371432583) (lf 3457359) (lf 9003056051943247773766) (lf 84122371432583)) (node (lf 22542605918217) (lf 7084234350616960499728) (lf 22542605918217) (lf 22542605918217)) (node (lf 97926681115943859833552900) (lf 900806792530427934) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1990851) (lf 1098975075229401096) (lf 1990851) (lf 1990851))) (node (node (lf 96217938911367) (lf 89619861979152) (lf 96217938911367) (lf 96217938911367)) (node (lf 12953460911) (lf 8265042144118633463824) (lf 12953460911) (lf 12953460911)) (node (lf 99740291179273090748661770) (lf 8264961095818015064110) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15906726093) (lf 135249863294996) (lf 15906726093) (lf 15906726093))) (node (node (lf 810731505810817156) (lf 810737553727979550) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 135802102669479) (lf 8264961083723387158552) (lf 135802102669479) (lf 135802102669479)) (node (lf 123709085556881) (lf 1008906378532208694) (lf 123709085556881) (lf 123709085556881)) (node (lf 208914994790460) (lf 134153572876356) (lf 208914994790460) (lf 208914994790460)))) (node (node (node (lf 4630683653) (lf 3457321) (lf 1044943977013116998) (lf 4630683653)) (node (lf 10551960982613777399822) (lf 107215269249088) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 4228309039) (lf 8265060165114212745244) (lf 4228309039) (lf 4228309039)) (node (lf 761941) (lf 1044936279022436408) (lf 761941) (lf 761941))) (node (node (lf 9597722763) (lf 3318163) (lf 9597722763) (lf 9597722763)) (node (lf 1433771) (lf 711647908646338576) (lf 1433771) (lf 1433771)) (node (lf 98531217821732469624815622) (lf 95662746484776) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16443613413) (lf 9003056017858387312648) (lf 16443613413) (lf 16443613413))) (node (node (lf 79724190736521) (lf 711652308504789016) (lf 79724190736521) (lf 79724190736521)) (node (lf 31339638464533) (lf 7084252369413516525592) (lf 31339638464533) (lf 31339638464533)) (node (lf 130305886871749) (lf 95663149400110) (lf 130305886871749) (lf 130305886871749)) (node (lf 202317522370640) (lf 140749300744214) (lf 202317522370640) (lf 202317522370640))) (node (node (lf 118207768879251) (lf 963877533244899358) (lf 118207768879251) (lf 118207768879251)) (node (lf 31339772813337) (lf 963853888912998424) (lf 31339772813337) (lf 31339772813337)) (node (lf 64327135158341) (lf 963875879145603136) (lf 64327135158341) (lf 64327135158341)) (node (lf 3187075) (lf 130857453863016) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4764803079) (lf 3424567) (lf 7674728341350577111096) (lf 4764803079)) (node (lf 1466531) (lf 1008916274136809539) (lf 1466531) (lf 1466531)) (node (lf 1441187619047702584) (lf 1008893184392364062) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15101321431) (lf 8559964864919107715080) (lf 15101321431) (lf 15101321431))) (node (node (lf 10537246859) (lf 3252619) (lf 10537246859) (lf 10537246859)) (node (lf 15906250893) (lf 918813493921382416) (lf 15906250893) (lf 15906250893)) (node (lf 44535120453641) (lf 900825483422728232) (lf 44535120453641) (lf 44535120453641)) (node (lf 16577798375) (lf 81373390077966) (lf 16577798375) (lf 16577798375))) (node (node (lf 1543675923) (lf 1008913529116033048) (lf 1543675923) (lf 1543675923)) (node (lf 101716973625493) (lf 8264852997332330070040) (lf 101716973625493) (lf 101716973625493)) (node (lf 8707854107422429315212) (lf 8265006135112823734324) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 958565) (lf 107763280150566) (lf 958565) (lf 958565))) (node (node (lf 7896026205551489900690) (lf 819750800632234030) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 4362543129) (lf 783712100156768284) (lf 4362543129) (lf 4362543129)) (node (lf 118211661586583) (lf 8265105227498765598796) (lf 118211661586583) (lf 118211661586583)) (node (lf 3211529) (lf 7305658340891777351716) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13356032135) (lf 3293509) (lf 9076897063737167347768) (lf 13356032135)) (node (lf 56628540203047) (lf 123156241842254) (lf 56628540203047) (lf 56628540203047)) (node (lf 1153027620096901296) (lf 8264952079822667284510) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 140752589652176) (lf 6789140484234552836104) (lf 140752589652176) (lf 140752589652176))) (node (node (lf 43432789811215) (lf 878287698908119056) (lf 43432789811215) (lf 43432789811215)) (node (lf 97318524510375) (lf 7084369458605781860368) (lf 97318524510375) (lf 97318524510375)) (node (lf 110514274869385) (lf 117653516173352) (lf 110514274869385) (lf 110514274869385)) (node (lf 128108541542600) (lf 140749300678670) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 46731190542357) (lf 918820090991370268) (lf 46731190542357) (lf 46731190542357)) (node (lf 65424767508503) (lf 783709903281045528) (lf 65424767508503) (lf 65424767508503)) (node (lf 53331750412361) (lf 7379562420672666271798) (lf 53331750412361) (lf 53331750412361)) (node (lf 16577781975) (lf 16510222454) (lf 16577781975) (lf 16577781975))) (node (node (lf 84122774184073) (lf 819754099167117364) (lf 84122774184073) (lf 84122774184073)) (node (lf 516139) (lf 783712102706954268) (lf 516139) (lf 516139)) (node (lf 712777) (lf 738675560972320788) (lf 712777) (lf 712777)) (node (lf 3195157) (lf 1153049058962374692) (lf 3195157) (lf 3195157)))))))
set_option maxRecDepth 524288 in
private def p36679 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xafc17542b1a1ba167c2cd86710c9215dc3dc840505e2246440c88410426108415f913122520f743ed8b011b16287450f8d4d0df2191c218846310d621b443787d10fa61f5440988eb107a236411288ab0f461d0406587590ebe1c5438487270d0a0bb446782610f860ad41588835010e0a2a3edc3dd084210e422f886b0fa223ac3ed878911552bce37c87408fb710e41ee84212262117c43787d50fea21ac3e888eb10d21f6c42d82bf226e44e40d28af32222092c194838704e2445c18e87a70e5e3e44382834f1f860a847ab5117834a03ec874913b07e6399c0f88bad222e2d5289dc20906a2083a874c06d016200440914af387ba44dc15f84210832383c7138af307e61e9c89d86ed0e0a43a470d513b843e086c705831d01f6048c036813b04120a7c1af8e08a2730afc1c4838d065209c488891391c0d44de1f686f91f1244dc7c851398436087c71387a7063a01d40914af395e61be48888e1b1c4e44de36f8704a26b1f6c42d8388a26710e4887513187a644be210846310d61f44475912d8c8e1d8c3d0512b887215a2894c59b0842335c21c83c70c8e117443587d111d61e843b08ceea24f1f543fa8138a24b21ac88dc8ed10251fde882845c8faf1f5c3fb48419032246485f8c1708460f1c21c845d10de1f5446c886d0fa623842bb8be70df2446c3b08c328f7f1efc42082bca2371e643a087770e4a1eda58ec3ef1edd28d608f824c90ab23b442a4a31891e1244319481992322c346d4881901f603fc86a8c8e903335fc58e8c8f0436093408e824b00ea42fc61182130852191c51888f30fae20641118dab02fe2e840e285f71b5928c615f8a3514621e8c3d087150ec635542189111066200ac886c0f504d60bb258ec2150cba110411f881d0fb623a485f8c230852191c3d087611b552ace1a79110923315dc48c8ab3163a44348898d54a21b2c346d48c8f01fe197488690bf18452c765868da9191e03fc10f862f1bee048c58e807900ea36b470a85d31c0d44363238429042a1d8c3d088e911d623cc3ed87d10fae20743f888190476088c0d2817502fa2e84104808302752ace87c8ba10436092c0eb86011b5924662bb910d12322acc88d511fa1ea10f4564511ba23e0f4c211911322362bca879d0d10e852ace10c862f08462c748798e0f15660f945aa8aa1176217dc89250f38f1e1e5c3ca8e271c3643cc71151258cb6432c07f8dca923315dc88691250c5e108c3008919163a328488c8dcc963b1e0c2f487b70bda1234893491992322c743c185e90f6e17b4893c6e700fa132a892c3df223d448e22f9121a20a1e8a88fd0bf0846444c559cab308c621ac3e888eb22361d8c3d086150c8e30c45e9911d81fe432a88dcc751ac6446607f91178cba432a559cab315922bcc3239115887a1d8c887c45f220a1e82886c21b049643e40eb90bf221a2a843008b1ca21b44348875113865e444615f84310835443e10d824b21f2075c5d885f7175d4436211821b049a03ec12581d707be118c435886f0fa21f5440987f5027607dc3008c352217084c3238222a2130f4c3b1845d220f1e7c882d0cf10d5440e1ef83d31715440621990ff832608c287ec43121ef0c9c17550ef846608bc219819ea1d710ec21c8d18908f09cc7ad456986560e22202d0eb080a34bc6d484230876118443787d50fea15a4423821b049a43e407d8bad0276023c6764847a1de34ba2b4cd2f1b52108c21d846110de1f5446c886b0fa223ac43487db10b6211c6c583c70ad243be09390e5193915a66c58d2f0436092c12681a501f615a43db87250e820bec2018389217e1e1c61888ab8c8e1e822b4c1a51b161ddc1c6827319d9101687590ef0e4a1cac3db8d210eee108c87b821b049609340d28075024a031c06286330b561784699865921fa346421c83c708c221a43ed885b115622cc1c485db0652101419585690836343430e84330c8e2fe287ed0f90c022dea87bd0e118c943be8778d21084643dc2308463087a10e41ef8c651a322dec87cc21b0386092a87bc86b10de1f443ea88eb11b21d0485f90e917f143ce3c090f6a1df43bc1938f7aa1df1e9c87990bf184610a432390ef21f21d0446b87d111d643ee3c487a0a1f31be466f50f78d721bfa879c43b21e643d62118460a1e721bc3ea88d9215a1e2c87750f18d8a12ba877c3271efd43b6414883391ca20ca875cb19161a2ba4211843b08c221ac43787d10faa23ac46c90ad217e2acc874c6470f221e8286ec59f0b36437458c845708aa1eb4564812715d2439e08690e8a1bb437422b84550f5a049c8738c65193a0404874c72b1de5439e22c90e11a5e439607e90e3864e3b92870c0ff0cba437e21190caa1bb1ee422b84550f5a36a46478d2101fe1cac7798127824e006409448738fb221ca427c7d9109d23363df88cd0d09212e46d884aa1b70bec46a90d991ee211a86bc1670055435610d824ca1a71cfc3d190d191ae433e47688eaa19b01b409150cb842a10f4230823f219321a4863c8f7103920964648824a18b032c17550c3885611d2860c43105cd42fe10c80f7217b10d411950bb8fae206285cc139216f204c47687f0a16b1614859c6550cdd119634c86910436092c0e281c30f0908c610c823088c711941fb8462a163084c31d8421044542be10a8657087a08f2856c72b0e81) (ReplayFast.packedGroup 6 0x490e36b85d9097d1f8604c83b5917e1f821d9c3b308220ed2920c44b0fb520de41b87ed91be1fb291fc013001e076a91ec00f03b948ee12982a3050e47a404c44c7891a131a405c8d310150dd603c84ca86e30dd42058370a473197c33b489f80fe227a91bc507246b1aec37f523388a21eca0f1c1fb03ee3c420efc1e30036077a918c3cf245948be91792311e9e0aa47c45231855a0abc7a4522f9cde399c1558e60a45b0f841ee8b888eeb1dd478881f31e191dd60fc81ed1e551dbe3ba868b0edd48ae01080e121dd48a62cd86490ac1489e3a4876c849b103c2048663049948963629223a40e4872910c39b243f0e5420d429b889e114c14d521d8cc219da90dc44d075948660b381dc9e071624781506ba0ce41ac3999068a42f224c476889c9e0704043958f02a42b16242cb85911bb1428e90a90a30f2a419a132c2510072099290ac7970f2241b2909c0bf0249484605f8120a41f1c2420d87510671474620391d111d14836376829aa4171ee433e5191888e4642904c125058202fc176520789161924258515f885a112c23d467f8e3a429a125d15f049519f633f861f0cf92196203887510c9217e471885ea40b122c36284b08467086411952038cc619da900c0bf01f147fe05f8122a08f411c822419986a206628fec25d058200aa8eec05f23b947ee2238474a3f3007435151f78db612f624284bca0ff1e443cb907ea3eb08141fa51f3890a01ac25f51f1865e106a8f7c37307e947b6029819aa3d7096c37486a2a3d320cc3ee51e780da46d28f2c7630ec22be28f1c097105720ac8f0c8e70fbd477e3d586329147471c45151dd890a12f404b8883910623943ee51db803600840915049857e0c4a454c8e31151411e82387872091476633587baa3af1b7438051d58df23e228e9c3cd07be35fa8e8c8f710c1473e128913d04d1473621d845e91c3108422f47d38fa623828e5c2732009472631c879c8937120c24d51c791ca220a8e2cf471eee0a847ad51c38c4a18c42ac51c184a2099256dca9707be2b6a8dfc4270f3d46f636e86fea377389c3c58e1aa373120c35484e9093520b63f4882ca36f1cc415f841a8e971d2c31951b5857e031409051b382ce066a8d8c1c50cce093a8d7c66908ae1ed287cc44f21f146b633287830f6546ae10a8441034e08f28d4c2150886043411f51a7887643d28d2c66f08c2231c4648870a347086c125518d8cc246328c8c2bf063e0c628c7c6430e3a434a8c6c7b908ff112c3da41a38426171c111419d833a004c0d1447d84b2011c363836104dd02de23f840908f902d605b800f01691f0e02984aa8f8300343e187c09ec31c3c2934f278bc218ca267c07d099d3bae18f8818901f238c40744cf891a179c37584ce8f1b11543db41298d7612a2044c6bd0e05021602d805d00be016402b80851dd63cb47b98f61060a096c8cf8fa701121bb47d6878d1f0a0e741494089a33e3e9c12d919705363e141d5878d1f59021e3558264810b04b402d805d00b2015c24680851c0e3b847938f29060a1bbc09484cf22aa199c227824a810b04d402e805900ae02147ba8eed1ec60c14377919f22aa465c7d883ab1f0e1e347dc4085810e0214044812d00ba016402b918d231e1bbc8cb9191234a467c8d18eeea3231bbc8cb83052322468e3cb8ee6a32f096c8d1518d891a3d6c377918ca323096c37783051dde14048c89196a34b4554377848d0252075c26751a3873a0a628c8d1910531200e22887b08f971f2c40151a18a021c128cfc25b0dc60a5a8cec0c5061e04828cdc6b90e01466619b841aa32f123428086e109994296029819ea0df4294833878b20dd42963cb878f2149465601081dca327059c0f0519183962da28c7c05722fe3d942469191099e1bac8c7519180ae45fc7b285e7231f1e2c7b5518da2fe133c7bb85e70f163dfa8c5c5470b4d45f627e917ca3131b042a884b0a30f151c2d247ff91ce1ffa8c2c6c900aa12b243fc8bf10fd460e473882aa3031d243c2517f8a0245f6370917a906305a420d47cf8f9e20c2402c7cf1009032610f80c885ff0c0c17f841a9163234c4585143818e048a40ed1431039132624684c8a2f71234265516f891a45ba8bcc3570d8e1d343b947d9904e19bc3ec88caa2c7458c40e51778ade45d63ea8822a2e74534474517185361ba437687b6a2df1bbc265516d8dda0a628b5c25b053545a60b681daa2cf059c0ed51658b3619da85ec64b2179226e44d916391ee23028b0c41b0ea21e128afc16d08354576375915b891a133a8acd1450cdd455e24686ef099d450610c9140a2ab096c377829aa2a710bc23d51518c92166c2ac514f90f61fa646f87e8a27f086489f514d91ee226a400c8d31001452e3a4876aa29319242ac514791ce21e244fc6ef05311f563ea889ea28b433c461514391ee23a28a0c64d227f10bc119513d90fe22fc4175139885a1012457c87911ce22ba85fc64d217d44de10d821f024544b63b184270f4144a642b88e311dd445e15f8314a1bb1b7c37f4d8b8f221e547c447079f121e3c7e147058e0a1a1c3834a1f9f1e1e5c7e04a1d85ca106c13083290691246685d88f291d7032c38a840491b3023c73248cf8faa2362420d0cf1025206621684749027109489647db87d2430a3e8c41706391d7e07982328e13097412f841a880b)) (q (ReplayFast.packedGroup 6 0xe4c0f0528580ce4a1298ec6e722b54c6e22b93198cd2435298bc6490aad4c561bb81e0943f00ec50f531380921aec2565311885e08c2987c33102e54c2635d91bca60701c405852fd95ee0f4c588468390f61a0c24d52f7a4a212fa955c66904914a6e3148676a4b301c447252438cc6092291dc0730991236e03988daa463148c06451718a5a126a895c86908bd43be36784bc9b17222c3574a358d6e1bfa50fc52d237123de36084ac91db036401548e78cc6435241bc64b045d04460888837050d239618388e38dd20a5a46fc8010019133637784cc91b71b84266480783da201a0d1c63b0345234e02e923a91a3086487748c98da64962463c06b253522fe12d9170917b362c50f48bb89164c2245cc043260522d603692fc9167121492148a780d64aaa128c459246106660b48198810f094404342238426088a11cc215047108fe10a823e8ebf19343af426384a2098a134c25104d1099e1288266844b084c11242278426089a24cc4830931127e241849e914b0eec8954241842a090211ec215047908ee10a823a8517094c145428384a60a0a25fc485097d0a1e1298286850b094c142489788a628d225dc4850975130624284c090eb13b497b416590ea0592413c875104d206e43a881a8ff321d43fc48439192210a44ac8c9118d219e46488968f9b219c3e647e390ce1f8a3e4c8bf0f91203645f880c8fd722fc3f5489391b6225241fc8db107d1fd646d87f490af238c42b483d91c620f23fdc8ed0ff5101e4768406911f23b4449484591ee211242dc8f710b50cb6469832c8a3f237c28f47c791be1f1a431c8df11491f9e47387e68f7b23943de468591a21a1230ec8bd0c39214645c861c908b22cc30e4843917618723fdc8b50c3916ce45385b28a3f223c28f440790c6101a196c85106590af642282bc8f8f210c15e41658ff60592006c7c700191f163e2800c8f7b1ef400647c98f9200323e6c7cd00194c3636d806b0aca12f2985c6e7098d4abe03292aea4c3192c90146af80d649821bac48d06e90a6e12d829a84cb1abc13251f780d647da8d8c21b23613d862478f60a35319748d447c389161f0a775c4471dd5462624591888253122c094519780f6465a8cec077233942f610c90bc82e708740b9429784b60a5a14ac25b0529149e2478526845b0864116422f843208ba11ac219046909be12c826e8527096c14944ab891612aa258c48b0961133624684cc8673097c19c45bb892216ea124c21b0491093e10d824e848f086c12348ab885222aa256c48b095912a624584a8a2db01ec8b652c78dd64b1a92fc07b24bd4a2e03b928aa35b11448d6515580fe45528c2c48b23094c262a484aca60f00ac34a8296a60b06ec0155303829202b2980c1130055493e1ac841a85df059c92742e985d2103417752ff89fe45ea97ec14301594bee039915aa48b13b492252f98dd645ea97bc03f24894bd603992f38dce45ea1aec6c106b94bc68888326a227113488952ef8676067a976c07124e520ee433883aa50b0a9494252eb8a461572974c39108354b9e05692e5802204928b6c25b075645b2971c7c111094b8612d839f0dda0a5214cc25b05320a5c1c882fea4571934915527384b649ca922c4830d52491296fd12508b522de24288b6a5bb00840d0515780fe455a96dc16b0c651276241849c8513094c144528584a61b4494252d9873a0fca92cc253255e0bcc92c52d78dca49ba96ac12f012d483603d825b07564832969c6bf2295227e12d889ea5a300c40fb8098916f174c25f48ad8c3a22b447188b6913f0e7444f52cf80f2456a939c6ed24e54b363858722a59721e404c52c182be07b40dc5283840a4b022f1c5e325054b2637086fea58f123403e85e709994b1637084cb891a01cc26552c3804204aa960c04501654afe26886fea57b198433d52bb89a21c12430c8f710c2101a95cc6910e014ade9298152a56b10c41b952b388e60c9a93ac6df24e94ac62b59297255d4a6e2e9929aa55f1b4c2b584bca55b1a64398529b890a0a8c36d929b25570dec93052a9808a02ba953c48d0dc2141426552a584b6227a951c1ff01654a8621682e4a53f49b42f4529d8d72475a257c48b095d4a6e44584bea5330bcc25e929782221fb444352958e024a4e3448730a4eb49d43c252918dbe466a947c6e3251b142c91a4807807e17140af849d037221dc4728806a50b0dec144435d8916013c942435186ba0d4420d439b872a0e6c929528b860a467a944c6950d2e00aa943c3930835492e17881249117492c44552858aaa12b22a9c5530a8218ca941c5dd0c654a0633287b4a4ff08041f8527d8396083a93dc6e10e0149e637084fd246949de05f8141024949d63458700813b1adc380409b88aa106a000c09b00020272939c39f053149c62418035093949be3858730a32708048c9526d8dbe1c02923d2470e4549ae35b9262a3c3446c40f4879a3c221e2934c0350be1499e12986d907060a22932c6b924c71b8c380526184a61b6c144525f8dc6465a92ec25b0531496e22b86690f654966445924b050d495e183919ea4ab115c33491a2a4a70b6c166841aa4a3451c442524f86c6067a926c7850dca4632925c8bf107149263148556a48f1a643b545f189061ac42e1849c8bdf17bc31385f0a2df01fc8b752458b8a1272878c48b21e1) (q (ReplayFast.packedGroup 6 0x51dc3d154b78f0652da6a6c3d3078e3532a6ac1c9041d534e22a87b4a9a3433ca0554cf8c964402a66d40d1b55532e076822ea8bf03fca2f54c988961ee4a5d54c78dda0a52a62c6392259530e194841aa983161458c54bf8c9652f63dc94b4a97710ac1f48478a97301dc14954b783960ec2a5ac6610cf152ce2c28c30a96323c437c88cf0e8552be0c9822ca7fb110c395865d0a3a04349fe54ad85f64fe42b9543782ea50daa55c6430f4505ae0b594a98e9e16eaa53c39d00f6459aa52c75127b1528e392918ca57b1ee495e4825904a0bea426c07b05252096412884ca25344a41a454a186560f041a4549f8ec646faa4ed0d905f5526e0769140a93311741fe834a8a6f147429b54978cc21eda90dc28d243552563e48684a9271c743d154918df2523299bc445266d523e47a940aa91b0ddc13983cb2022516c83a548b8416010ca44c06f0161521e21a80eb045a062c0c893f30c46027c01591fd289a050c06454858b3e520e3248676a8fb039ca3e5481857e0c8422a8318a8ff0f3c22e547d81b600aaa3dc8e9218e0902a3cc6c1095d51de42188f2914b1de445254758ed25112a39c455222151c638e851d28df1e8ca36c8670a6551ae077815aa8d3147429954638c96518aa33c71d0a6551960d28208a8c742f4118804b01be062c0155461865651162139444a8bf110432d81b50ef209041c4945d90be2082a2dc6e9052951663258230a8af15ec856544f886a513aa2ac6430f41514e14f9004a8a30a3408c8312a89f192c9f9544d81d608b417582e50322511aa25c65d021a0902a24c2e5288f1b0c13754458696215c47787a0a8871be43a154418b221c74a1fd0f30f3950f621486470e2a1e8aa1dc19306dd50e64678740a80b10b418f9404a86f1d5c1b7543581d608b2a19c65f0cf150c628e8572a85f4a6c2ae542d8df21e62a15c07700554fae34593eaa853169433e54278b22463aa12c7610ec63592a11c42d281d3bfe0938efea84318fc896541f86c61dbaa0ec66321f14ffe22993fea8371bac2635419885a0c94a074859884e1da40c2834b10b2215c85d88ef044e1e9406594178e2a0baa9fed3fd0ae550560be8222a827433c896541186e6105c173540f88961ee423d540d8c7e1d843d046198c3214daa05c76111554ab692686e5255950262258478a80f0c8ca02c44708f5500e3259310a80306ac1c453ff8236239a9fed17504814fee3718294a7f3213c45053f78dd6132a433c86711e54fd647888930a6d4fce0758232a7e30b949f7c2c30e454fb635f876d27d71a6439150c3888a0f8c86147d58faa15ba89fc64b227d4fa63258232a7cf01f426453e5888a0f9c23c53e38fea208a9f0c05d09c61b6c04c8883097d4f7e0ff9218a7bb236c28281cb0165236e28288da8457012c0d08219045618ca86bc07521ad4f6e36d8286a7b305a419c52c380ea4b0c0f253d780661f7c8c18086810b02640428000a79716242c893caa7ab19843d953d380f24bca965c03503f617c696585f0a48b00c4968887924894f463ea885091c701dc47153cf8d264ab29e6c03109de4d929e5c49b279349448fb53b38d924eca415c82b04cd4e9e02893a6a5df1ad497753c78cce43529e2c00f04dd4f0e35e91d6a7830a5c889925ca77f013c25553bd8d92015425853bb888a1f6a9dcc0c31ec14ede01a8098a5ab00bc02c92d4a76b01441b4937886c30d8413753b380aa12ba9d8c5390c654ebe182927691771aec28388baa75b01549af53ab80a643c245dc04f11754ea629b889310a14e9e35e93a586be09ba9d0c34127414e8e35a849aa72b1b849ca51e98daa00bc09791e8a7431acc13351718d6a45c29cfc6bd0e014e762908712a7370cbc1d8539980ea48229cbc3b306f6335a8f4c2f3012e47a414353958a020dd217fc07b26bd0a6616a82990d0e09bc1a782cb05fe106c1cb8292a7271bbc14b53918596106a9c7c2d505960d3c20d830908ce0c9a9c6c02f025e4e1a9c5c6d300be00bc2b18135270a12f29c3c059270d4e2635e9262a70f4abc9c2c88301294e0e3de93818fca03529bfc04701614df601f833f04cd4dee033837b05114de6363826ea6ef187c2f65375886210129b9c0ef0ab54dc60df8172a6df06f48fe536d80de080c059536b808e01c49af53698c4e19da9b3c0410d6a4d9419f88810f9e099a9b2c5c509394d8e03780aca6c31ad48e0913d09394d7e37186bd24ba0a5c889826ea6bb1b24137535b885a11d49acc41305d548d63719234a6af1b8c9aac50d0e054d4e024850901614b8e0af80bb006e4b8a9a8c06f040602b2971c48525c622da3e6c7cd111a13029a7d1830782099a9a6c07101594d2e039850501614d2603992a6a68f14a42d253458092142c0585343832610cc9a0c64d04614cfe1868124a67b0c3493b52ef80824bbc133514f8a5a287c8a780d4a6771b441538286a6731f7c8c191c08ac3017415392d08ab7156c3118560a62b20cc92586af00424c5224cc03f0931492e36d806b1066492c143530182ce4c0490c48e38622238a2dcc5b90ea205ca45bc069116d4cde1f38474a66b0cbc1b553338dda0a5a998c2c70d454cbe3488722a65b112423d532b8dba49ba994c6b723ad46e629591b8a64f1be45b65325a3ee228c2cc44998b8a1262991c45108354c862068232a63f) (ReplayFast.packedGroup 6 0x53f602e94fea9f7138ca7e54ef807253ea922c4ed24894ac603292b0a3d3018c8f4522b802248aa720c4492a0910667208418897b017c25e54b788a252daa1dc57929dd5056219943aa7171094a0a4085805e02122b0c4f90ac14d9626f938aa67f051c99f5171807245c29b0c04126c14c7e01f9364842f05b498f4165842e05922d9c4890b650cb612b832c857b095415e47bf84aa1efa3e3c2550f8d147e243851ea5c710a497153af80ee4ebaa9cc1472a494e8e02093a2a7b701ac9ed526989de49a2a53c201294d4f7e03793dea7e710d49f955378892239a884c423221141fe3c5907e8ebf08643af48978436225a8f7c6c523dd4c4e2859312899b01fc266553588925392a99c6370b1a19baa1bc4290c8e446c8678223286e22aaa98c63f02fe10a411152338cc248ca94cc6452531518e21a9462aa5f03aca57552d8f7646baa95c3df08c5545e1e18462aa2308fc9f1813a91bf02ec01b88deaa0f196c0d4823caa0b0c9423d542b8a3a18f430e537d8386113c1d6533b862a0c6405f942aa5df108ca0652e38c8e0892964c763069143962258457191e1154690812721ca2c32962c59102714afe3268232a533034411245518a7e1544319438d806a1aa4367838d01321f7c3ee9147238e12742fb9506871b1b3c01a86a90c16180497b849c87170e341fe838a85370a6c8d152738b8e0d140c4524780ba4cea8fcd18325dd47be02984b0a3bb142c962513d80de059c0ff81e0a1db22dc445937a9c971afc9234e4780ea04aa721ce1309aa385271fc6b51c7d39067208e4709ae390a71fc0411c7d232603588c89c93010435a91c095371b8c54d4e45803e47e271fc49b227a470254dc6b7257d1f8654d81f50fc220ba556c56321d92a6e35a937c952b2a5454d817f15592a560c28181152938ee2b291dc9c571aa424d4e198f0617ca6fad1590f4537c67068e3b1c3937be03b8df49bdb38646f88ded054a37ba6f5ce2b1bd637b414e8dee9c7700b4315841505b238c471cc6b7265238de93687b69c6b04ac0a94e338f060eda718ce311bd138be374830724dd38b670782af1c35386670c8e2e9c5738b415482a31c5538b6719829f1c5938c670482ad1c3538be71f82a71c65386615782a31c71106620c8e4a9c0b072c1054df5843e086c18281209be707fc056402d9bea00b49358e0a805b00b4707829d1be5380e70182ab054a38aa701ce2d054238ca6fac02d1c1e386c1558df39c063822016cdf3005a49cc93591ba805b37cc0168df50e0a02a4944809c9be700b405180711be637d67068e0505b238226f9c6b72652437420a862b0f6d00b60168e0c88335444724402d85b200b410e821b1c0e01bc0ee81db07420e747048e050e0a18ac31785050bd100b66fa802d0092011c02180451c1a106434486910e3e37cc7048e130d6a38bc70c852d1c6209a4417887f2746287c26887031c3538c66fe833b068a4fb47114e2f829e38d405a4df98d6e4b2220ccdf51c1a0114024862b0c4a38c420c84730cf237e405a4419816a010c0228047009210646fccdfd1c2637e428185c503da3864552859717891066318840f083245447174e358a0637e6315862f034a17ac6fc8e149c6337d40218e0d009218c4312814f064a15646fa8045008e103c20c8e2f8e461afc8f74df59c0638346fa80ad251238c4190870125120a5c7174e31843a087ca8b4df59c6202d42688e0d116a37d40388e031c5e4ca416f8e1900e601c494c8df3026237da718c0711c0602843828e2f9c12381670582a11c35380e16c8e0c9c031b943984dff8a161c126facdf5029e38326fccdfd2a56384a6fad501034a18ac31780b5015a1344286850300ae01b403885eb2a0a38046ff82d905c637d47228e052a5639226fac2530da237e46fa8e3b25c6380a6ffc62f0c5606942f58dff1c5e54ac72482a11c6138be71782a11c8937fe70282a11bfd3806317862b034a17ac71b8e351c0254ae2e985c503da2f0aa94c87925a10d863638360897b136425e55278296010c05851e38d6a01048f191c0aa4b0c34093527b8d7a49ea000c2af03de0002a91c29f012d543e10e821f2a1d159e03d839d0525044617986d50ace0442a7bc07929ed5486007812aaa3f191c21487a2aa3b432422f52999bee37cc70a8e1f1c1602ec2b186d300ca4a629c9c07f2725546e32387a291bf237c0c455198dce49ba463c4e3118d4f860f885d327c1545e346868f0055540636080490a125402a8ac50d0e09390626e84e91c81544e3718a34aa23134c722550f84b2011c015550d8dbe1eda876c6d323b920b641680d4850f43b4143550b802e1a8aa84c6c10a8e12a2a83c05f097d0da61b481a0a3d71c2c8f55505843a08640cd48b3a70a22caa81c26b05c954062a384aca9fb017c15494fca9ff0a8ca7ec1fb01314a2610e821f251153ee132882f076a0212a7cc49b10f2025a983c25b260d53de10f821b025553d621e845ea9e71c3c31954f184ba096c18941d5839e075401545578916123c2ab54ef8c6e14daa76c44f0cce075c8d154eb8d261a1c3b854e98a321444370915aa9cf113c0e18246a9cb199c0e291a2a9c7113c0e98246a9c318b431485eca9bf422c75c84d9212953760c98370a9b701e42f9431b8cca1eca18bc31b08260c5aa57c433295d53662d68844a9af)))) (q (q (ReplayFast.packedGroup 6 0x8d411f80f71955023688e95c7011a5572524c443047d0e3e86787a2811b292464c808d071e234e88987bb1c510e3e19794b71b86196c69580fd088608fc40f832f0862584ca1b8c2c811b292464c8d87088202343928ce91b7a197407f8589047e208c4678af2811b58a422a8a4909a202343dd87b0811b079c046427b843a0cc4888408d993236f407f8d870882197411f882110be16243bb845505e233a4a88808d0f76534c31586652222370c19481b5071e0e2413d88d2ac53361c5248c991a56407680e8dbcac3b191c214961d0445407607e84410e5646a4411884b05fa09cc6744a498cd243e46de8589203a54b4a48872f1492293410d845722220ccc39686a304da10c43d38f43857e361c3c291b1038a0c441868f4305ce1c842d355d7823e575ab13c26b032a0dc280ed01d29231eec92d501d9b7a34ac395952d1c021b943448d871a5633a438094909e8740747a1837b20e1589607f8dbcaab703f4221955aabd74df40e195eb052d588e228821b26fa070c20d92ab058201dc09256219dce52e47ae561f84e63d72b0ec9191155586e09395931dcd5866b0a94aeac2f1d5c3d05615a1aa02fcac55613886211441978193282a0dac136876b0d261df41d783b12c2301ec14b560f8cd243e2b06c64f0c65582e3b5836eac1310c4ac6841aac0f063c0cb802aaaa332ac6ec865d2aa156de6468d9f0cba3234adb823eac0b19748d5560381a2224cab1560187be0f1c5cf55ff87ba0f1c66e55fda24a1182afdd0c908c157e621e83df2a3a541aafbc86b08c5554665595511bb157d6864823eabe70f741ef8b72a23b4474af655f1887610f463755bb82ea442cadd55ef8e160b9aaf6c7bb2aad57ae03b92aa917f22fc03b9318abd31a1c94955e781964b8aaf2c2b70835578e20d82c30e6157862c4813aabbf2f1c0da8b5eabbb105c206836cabaf047401555cb831a00aaabbcb9f1b4a06a4646511daaba571c88e475586661d5288ed5cb2aee1eec15f84550846534c8d787b10c561944889911d2b6a575c38a871f0e425724376831d08c203ec434886f218e233c11f8cb118be1624a2155d7a35e534c328911d08aa18ac3d882bf2aa6575cae486df1f9a3f4c3998fc4abb7190c3238c3eabb3064c61055d78d0e1a2c22a94d30f6218ac33291130f0957562118a2d14e6276cae9d4ab220a545a88ec423150644744e255d1866200aaae5c7bb2b95573e68080ff18bd5736a1c886eab9755dc15f84312b961c8413682e7060e128429484d11f263db47ac8fa3053a38faae5c72d0e5e115471491132b9228b4ae589daaaef1eecabb55cb87863e4aae4c43122221c2419986a2ab8f19fcaae4825a352110c412438185ea0e0411c55c5a18e08faaafc7812abd570e0c7802aab834bec007804922b6145a3ebc7d710e156fe18a95b1063156f60278518ab774bbc62453318e124cc420d55b98652105c1c38271063956de6cf80ff191956d621e84391919569e21d95a6ab6721ac86792eeaaa310f4aa855b180ee4972ad7d12508c556b67728ce91a56361ca5c8846ab573d947b587871ed156a615b82ecab4f10e468f55a5826a3b1aad1c41b069e0b92ad0c3330835567e34586870f095676aa08372ab37049cac98ef8ab33331468091a918bd4e668d1939921a9565e20d870905861a8aab9c4312ae5564eac98d4301fe31baacaccfb25322fc2ac9c0fd020232c2ac8d51d2355563e1608124ab1b0b04ac5d1a321aa01d4092539188620d3c9c8545f809e12c271ec02103c119fe71e867f0f76517cac587211a5633a419386f920a64ca4380926d0dc6200c80582731b0d517e7148a49149a0ee422a91132222361c6de83290666562c38f87210d461cbca6991af0cca3264a2f8dc2ab1736f42c495898b4e3eea2a7c54f0b4d55a603692aa8cff38f43dd95571c5210c422a82bf222236f41a7858905da33a406586f90cfe55a461692e3102e1fd446781390e8203fc39291af193119fe33f8db6ab0f3994ac28f5aa5f7146497d850eab0b01c414955838e3a3eca71ece3d0e2a108c1dc846310d621bc86788cf0f46190c323863f0e2a560c85f8c48ab0733ec90a944295670afc2188e0d15660b92825c5a7242a412aac0c1a5071138f63dd8e3caaff03fc32e823e9c7b108c1dc846310d6446c8678e3d2aad55f692d8e01235d55ee7d18e3f1eb155e613582e89c7b115415f8e3d086255dcab48e2925e20d3c17680cb25c6503462455778b4e55d690a8fba9c7b10c471e957385ce55c61a7841aaadf19a422b87b6aadb0d7c174556b8e5e1a8aab4c2bf0862086407b91112acb0d3c176555f8efa1a8aaaed55f0f76357c2118d770b125594378955d11e223d446788730e821184392843d235e31faab2d5652acf0f746695565a0f61be4669467f8b4e19faab1c57d0a6d4e76161939caac321cc22f555f9abe108c1dc846310d6433caaed40d1af5556e32d823eaab310f411f5557864e3e02aaac1a70471554e396939caaa303fc11f554f90e61182aa6c44f0835552e0da865b0479552638e859121e652ae38e94aaaa8f1be47e2554589421b2aaa1c3db08c5550620b82ecaa7f0d54176553d85d20bb415f8326aa77064c2198234a9ff10cc11853cb8b2a4f2aa43d52f290d0e3626b838ca4e700f493950ed8db643b2088c0630221) (q (ReplayFast.packedGroup 6 0xa5c3db862b08360b2c424934d245d37b67168de890931a541978431109248bc13582cb2512106a424c43103fe0dac165950f08350f263768077052d0ebe197812d198a0ebcb218c5f088609c42188def08360adc167919d05ea3bc4424871d286e33ec85f8bf0875f19a48d190d50756238cab7437f86ae09c4a6394b9052601ec1d7837f052a1b8cac2911d2b26394c1578eee86ff590c66e96211dc20dfc77b43af917e0d5eb438431025a0d5c771916908f20cbc1d683af0f4e1e043be83c9038e06f496289fb13fa58a437c821f1c3600ac38086b92c4d0f2619783af0f061e041d69557079237b46f552c5865e0eb421881c7037a4b14b14841b0d1a0b2c3b595dca58b087c7058e1f02420bcc6fb51699dc60cbc1d681a5075e0d5c2188cc52c86317c2218239103e1e0c683943717e2584c3008b729dc70d5c9628ee3025a45a468f8c8d173e03f404783e11dce399c9ccc06d2cfa02b28b4c12d07964e647ae8273170a023c0d38e671e5601bc8b49556ab771c048eb86df0f613b8e9628357025a586468f8c8d01fa58d40d28ee32b76082aaecc7051ddd56ee0ba95bb2bb25a26214910b291f206ca47567d80220482b1acc8d1a3e03f40968ee3191a347c22180fd047258d4151911cac6b208c3fa813b0b12367ab0cc3cb22394e66b3b8c6ea58b0d5c218812d2c86337462f92c516e6069c1e68f2b1dce01d48b4967ca58b0d5cb219599103e208c86787f5258a2fc4a058d04a58b42fca578cfb01964b129b1d23f26c54df69be82a905463d129bece63053a39827e7cfcf054a0a8c7374fcf9eca0abc7314357825a086c1ab832f075a4df40eb9557079310c419783af0f02106c165836d0792466c91743c996e618046834357ad0e10c409683c906ae3f3c68f86692c32308437c96351f12367c3958f8d2652475c1369398ac6b367c395858915e6235c867879511553f3ea9a96771a920f2c37c87791f2249d47c44357ad0e33141e494bb025a0d5cb0c963517e10d5ea9a8d0719ba33144ed94bb043610c409687790cd258648d18bf1038206ec21486472c520ccc680872b0b12434c38a939904da0d5c7e787b71faa475c3c98fc29f9f1e9c3c28fcf0dbe1e4c7df43c9825a5a2c5c28cc51a3e023c1e496891ccd5a2eb4596912cee2e7c04783e11ccd59de1399676ad235a1c218847916e633741e6963517e242fc67d8d050e3a1d847c58e4b1f1d58d6334821b086204b421486471a025634395858908363e3486987a70e2a3e449cc826d06ae475c7c787871f11565621482212b2a2464b1a568f86aa106ab46d26f24115a2e0969689ad12555c0378331015a078400886672b155a2612392e780da4b9ab43c12d064d3b8e0938ee2aaaf10c4037955701595a161558f44a69b10c49a6955784d6555a6f7cdef1bed407680e8d86a9e716eca79568380de0782b40c7f502751fe609d87410ff223726f6cded04da1c02b3fce0d222558a6218841b2c5206548fe567d9c1e3b9c20d807523694cce0389332acf70c6418986e92cf301c492e567787963d72b3ac6b500824f2a143c459050d596622a9658ace710c49a080f706be0b92b38c45322214556321852f0f453b0ea639155052601ec2f74e879d0e0a84761566f8b0604eab36c439078a117ab35c1a71e5159a617a84030709555e022836a850f555c4698286accf1eec7c04287850e0fccaab88d3050e5804b32c7bb1f25555e3dd812d2aad598e21187a0acc31e0c3db559b825a566ab2fc1c5041559763188712acb71cbc3c656598e5e1cb4ae456558b125952b2bc5911bbd5956abf80ff224d594e39a8138aca357f494c564f91c64aaab26c65b219557ae22883e5065e070c9be83b10dda57aaac0c3292b01592e22a872f062a5926376956eac8f11543348a310d46575c397831ca09704b4825561b81960bb2aeac6f91eed56ee6a382731b4556de22b88bf8cd222faaa8c5890271505607e90caa363104c176511d825a586a87fc42125310d4e39287772add0a1e096941507ca0ee43dd8e2908c621a443590c7219e3e041938287217e57541a9843108a61c2487f4353884652acaa84287825a505419d911d0f763e042188327057e0bc41dc846310d2216c863886b1c521c141f295bb08aa106c9c8832906a60ccc8d895b52b6e3c847e28f591fae1e1c01e86ab070e0e2413486d10542019c143564584e60acab21ccc501fa317ab0cc4570cd25862addd0cf2236108cadd5641887a55fa3a1c6f70e8558fe0e4963d898a17bab1dc6210c5a157ab1cc3dd08c558de12f95d0ac6b52ac67d50ff8862114ca5790ff01be03c430f889704f600aab19d2151ee958be298905eaabb1e8c48c92e2a82b5054469955ca6eb433c88d864725c61e8c065871526e955763dd955ca36319a422a87bb29a6496c397830d23621e12b11c2c308350e0610a90c721b20e0443047d78fae04eab0bc1c1260956ce21195b308c1571e03680b0aabb57fc7c95415825a58bcb119593025a588c19794b72be210c4211846110d221ac86390cf286e571c0c994152aba585aae3d5c7180543de38a90f6ac6357f4885562f825a1eec19395ff206158b64358460ac57115c07d9318ac5310c420d836b04d647f2b11c431065e588a893d1271045571e5ee955b1895522610894890415557631a86150c86) (ReplayFast.packedGroup 6 0xef41e18d5e88ef111c18f8476ad4323cc85d938aad3f004c00d80acad3b0bac173804d26f146d68da8f88ad3718a42ac569982663992b4bc6c10a2955ae396956aad2b47fc03c806d0a255a4e007819aad230c6418a807723fd5a2e98d84532d1611eaa96c30d2a595a2e18691ae9f9f4df49cf8fcead0f48fc057567d8d721dacb3ac6930e0159ce4678822acd71af435c8370835706ac0d38cb6a7c74f8c11c564f8d321a443c2564384ba096c18a56358cca1edab19c06d23fd449e07f8589224e5862b14c1d3039a00aab10d61300f60c4ab0cc4412afd584e18c83132c131ba492e5601826a3eea730ce6f1cc60a8473055f388ae5852af0c00f02495776334958aab87182c6f34e939d2602baa00c779280156b62db8632a45709c41d6475f8866086432693430ebe48acae194fe94df29bc539802aab270864518864d14e5563e867940caa9b23a4a06549586d61b1c1b7427f865e553213ec27f04fa5252ab4c07503b507f604781fcaabb44142305557a20a22aaa86c52b2745514e22490d4a6eb05fcb444e8f8cce075c12748258e562092745c4490fb539ee7458e7b05563a3a9b7cfcf1cce3d741538f88a69b0f7c4af52118dba54328f3c5b70bd542de85b813c9fd319048f34fdba422003c9004e7d9cfa3fa4a298e9a9cfb39f415382ad1fb54c662209510a43758044698ce8a427190421091e782fe088a8dac2a11eb945a616b836aa26f01b40388312a0e3169c7ba501d838e486a7a1d5f319d20f845d54e7d9cfa0a847444ea5889211e2469c3cb07c22e7a45fc0fd0f8f09cc1e59620850f09ccb10408d811a1154143467f88524a62143c287011a112c69584571932114480e43578852442a148c7c70f8902360468291025a19fa046c29106ae0a1c04688d31b0d02361488287011a3264674833b088222fa046d13706ae086c8b4911306ae086c143829119d22934218833b025a361c92d872f2cb202346de868b04da16247a183cb0df23a94838907b0a1a02d28b4d1af226f0a443dd48bf917e208c3fa808d1b7a2ace07f95e0811b04b4049808f1b5e02345d548bfaafe36f2148c8bf06ae0afc18f82912ce60eae09685a72c650a4689b88bf07560d5c18f812d22d21ba4148919123fe2aca8b4c357063e04b445f83e307560afc92e95bf003e45a47069658a26f0d5c1d5831f04360afcb259113278256c403d92aa91b3135c75843ab917e0f8c1f483ab06ae0c7c1ab82bf0626445c218812d0e5a1cbc46c801f00ea44dc8da826d238a027417351b59c1a572289bc12d18be33745b991371a02069c85f85890b4e3cba8b4c00f003210c413682e705ca1c8407c513798be33745f88d01088210a4abf9375103d236615f8431024644dc8ff802505ca09b4b2c43ab917e0d5c15f831f0626047408f821b222e10c4b25827b22221c24ab9834f013a47144ed83ab1dc600aa45fceeb06ad211e19783ac87570afc21889db17e25964aca826d0e420b9a1abc28706ae0eac423916911b20eac42392e1117e0e74b27956ea2d309c41f483e32b0a0a4ca5c807b117e555cac38ee52c8603f40478b5e91b334ac6748c9901fa10c409695ad1c1a3b9419783e508362eac8f388d8908f0d5c4238f809d2701bcab44847908e1eea743c4290c8e5572423c3ab06ae3a4c74383e307d245a4ac7921300da3b94b2180fd108e32328b4c06f00ea4d32743c43107c60fa4096936f22d23a1c17282e9236a4c64ac7cd1f170a59ac6375319a33a3b9499491c52c853a1e09692111d0e4c64aabccc51a3e2e14637808f034e396a8b4c3e907c64dbc096826b015a45a4909d21316e63374b358c5ea6df04b491f81db015a0084090934da2d24c6690996431dc93a4e74992c58cd24472909c84711b22e7a88ed1a300ea4352771c431032e03c41164ee1815a3a1c022822c9d270d5c218812d223a3a4c1238ee32b1e0b92749d11d1dc2086c1ab83ab07c63a4c21883e9025a4b1420d93190026484a98cd1fd02ce3d6c7328f0f1e8e0a7c0fb8b72a58b10c409680ad1d0e004c172921383c2199cac6511d9dc2086c1ab83ab07c63a4c218826b06be106c8fe911d02e6189c8d1511da23a4c628cecf5b1dca0bcc7bd5169998a23645c2511d848a04b4770821b2c113b861ab83ab07c610c41f4812d082e0cc41a782e51dc23b8e90982469dc304b40f086672c293a4e4fe8a2d108e276a743c043015938de3b5836c9c5b475c71b4def882e0b921d5c28706ae0eac21884751a5629340968ce91ede38346f7832f083638b41d886ed052e01dca718ee501fa3262716cf6f1bde0cbc03d82970dc63ddc15582af1e8e3994135936f2aad37be13882952b0e1b8c1578f76875710c423a8d2b086211d4526812d19d2211c7b78e0d1eb6361c151832f075a39940379557037a58a21abc35707565a1c97083e308e6516c3d843af9d0e3a4a1d5c3ab06ae04b419384731c520eba424c6b70d7256721d7c4731eda4e447ac82a1053e3f1473c87050a1a142c2828fbb1f4659d47d743ab86ae0a1c218812d19d211cc71493912b360dfe98c925b06fe19a403a91a286ff46bc372968c86af5a1c1ab837f075e0cbc12d8431025a11e41d583b10dda1e9c14b801f00e221241b69265245d2126197843104da0b2c16c955f2cba106a1d5c32f086201ec1d5919f11ca))) (q (ReplayFast.packedGroup 6 0x487e00d800f0341200e32d81b504811d0e2c587428ee31a7c34687708ebf112c216950487570bac0289446872b10a488d90cf25c6546c06596fa80c702343af806308aa566a031d2812aea018cb5196ea80c7018c1ca90bf07550e5694095752bbe018c10c8435250204b419382bf08361d7c7c98395243e42fc40192150b4e1c9478296250df25786ae68462abbf0f5c1ee8d5eaaeb4a043af8ce918be334c20f843d2aea33741dd96b108b555d68d69574ab9f071c14683b2a0b31dbc7229058aaef0f74818557599d2317c6838cd32b9e107cb26550b88360e44189528180c610bc225847b063e4a0290fd5250602487c40152818ebe566a0d5c1ab2aed39163b197048fc300d43f046f38de63914351527f80ea0772825d2932ad106ae0d595de8ebf018c92d91af0cd2115c39286e524fe5ad498d91a325021d7c87c94e503761e143a8904b08665b4c1f690308ebf018c93f96b508ae19a48d1925b0ebe3d0c1d09030a0970864384841b0e2255d23afd27f00c65ad433491af0e4a4a0422b911d0432486c81883ef08661c243af904aa4ff04b493f950aaaeb5c5c946c0f1032208b2940d5932dfe29321d3c3a72e2549fe92d91af0dca115c3348063043204b42178ea526364474b6a927f27225a3293fd25b085e3a9422b866923460e8410c971324a649fc116406380c63e02763cec71cca04bc7724787802257823a6c20323450e96008800f02450dfeb4f9682868f011c0564063825a0dfc1d28347064e5b5404683ed06ee115415f82f1077238a494087b11fb21c943978307061a1cb47b68ef90db25894031828b08c620d44379147119e4a347ac82d505ae106c76a874d02623f5c3c38740a51b0a7c1508e791f8a1d0439e928d0b2a54347d15281873e1e041ca839b1eda106c16e82d51eb20a7c1508e791f8a1c14946850d0ab655d21bfc37f05960c7c21697192d72112c0468e2908361d4419c801304de1a1c34487851c024a02b8cc37f05960e9418f842d089638a420d83952d73496cacd52938042006c090437f86fe0c7cacd4fcf8dba4a4a1bfc31f085a112c096837e874b0d1cb8c82d505ae0b2ca04812d064e115412c808d1c52106c7c996a32d720cd41d287b30f6218a43978307061a3f3c1d980c9008e071c015868d04dd0e963c083a51f9e3db402382a504de1af47e25719868e04b4b8c83271f263d6415482ab053a39e47e28f6d0e0a49ac183850d1f9a3f4c39a8fba9c8b39140128120aa175b54193474d84b21d341b086c72a155c662169408ae2f575c70057158cca534ab89c16d2e231d4419c570f903e5862a2ec44128b95c36149958500f6081ab85c213042a2f72b80c64d03225c02b84c4230776508488291cca68310d49a056d1834e5b42b83c7051f895bae1f68f92a16f034485b9298ac3f05f4b7543bd877a587ab82c7611af55c0e20f834aae0303cc11756ff8846509ab7ec4230f455b8e74d84e11d315b3e3b78fd6ad6b10bc99647a5884e1e92b59c0f1046944be86794aaa14f429c9f690a8868f0d1c674808d19a60f4c8978bf0ab330f44ad7938aab2b1094b67510bad6a442a982c3d308c54b260c28f1ca4570b9438586c30e45287613092c893b7038c17646f38046007409044038de61d0217ac403065248ac17a48978042006c09241b9901606e21a3d599063e10b41a38bf118be5accacc8bf10c8e0234669831f08965b8a1a3d599063e0afc225842d011a086c334870917e2334c4ed834719ba1d8c1e09595143a3bac44b91a301ea038c98283f0868f02346698bf1089610b4acc82bf0436106c1948669063e43e440c8b73077205f41a356a190ce558aaccd6a12b322fc2b50ccc52d42337421f808d19a63374195866917e2191c22591a3034a1d8c1e08813288a23a40be885b16e60e24a9a87791a0d5a863348bf10c8e023466990f92d4128762138a1d05d6215c38a88ef237d5bee38a82e8adf310a4b5656f7902a21aab7ac7530b6e0ce2b69d6f52da6357ab7ac3d30782361ab79c32b06915bc62269116addf16a47dd56ed804203e2a0bc2b7282d59462109650add7060462456e9884e52aab73d6af12325082b72c3d125be4e2aab0d6b72ac15b8e40c83e72d435a845b956e1808603e2b6fc33507610d1e2128647068e442ab6ec6472d415b6eb6a8f80adb31ccc3cc56b190d2431cb585625ac4a3262b6bc72506395b568d7830d263559862289660ada70f1c6a94e8f889e3a3a1c7d1a7219621ac30a838eada3110442d90c7070a08e413880fb06255b3e420886b2d9b0f4c22f56b788525adab65d1af24b65b262328e00ad8f0c4c1388384a26b44d44745599811a334c40988e9218e5662b62c6c305f9580eb0188f0ad870afc20282e72d8301341ffc6bd04dd0bf6023826e85f30bf41ff82f8ad7f1ae438086930ed95af635e82e8ad77210440f56a1ad42204ab5cc3d707c22e4ab5bd11b219e442c1a188aaad6b0d1445556b399ba205440f96b1ac323402b57c4250c82061411154758c8e0614a3a48eb8872117a40ac4290c8e446c86788ea868f205440d885711ea0d1c3d182610e2a0b9ab56c67f123252aaaa5c4412a9523ae97188eb0f455aaea63945b0f6d5aa60dd8338a6bb01549ae545d836a196c1c4945d04795a9e35c876cad4b0adc43056a3ad46354c1e78d86ad47) (q (ReplayFast.packedGroup 6 0x884014801714b21204246848b0b421444055819b0a1e275cbdc97a712ae1a542468f171f4a07e40f68f871e5e027492f8fb31ec61ab403586db0c024bdc98f448191f229642ab848114d123e6bd389d689035be44934403af72191c4fa89d72f72230c462911b219e5eb446792e31156547cbba86b110ee1c5c53d88f909021d6446687270805275ebd297b92f7a51c43dd864713ae27d633786032f6d275e21488c3118a433c467940d14f65d844fa89d72f7f1cac57957bdaf7e5e9424586710ce6384c5185471af722964be094712f795f06bda96e7151d51c654184290c8e00a400f8017004a1674a388a6eaf7f122c7cb57bd8d1a1a7c2458a8f0ed61d8484645578b36155abddc429295511ee215847aaf735ebc52c57b78caa29ea8aac48b091a45522abc6490aad5ed649a808d14315ece2978f9aaf631d8453457af891a15dc24591558a1e1a543468700951317ec5444a658852446c867915525c529562c2858d14c92946528857914a9246648c951eaf5b446c86783570b9222aabcac58514a9296652c876114b21a3434f848b115623cc85d83570ed65e52bd5c75702ea5872bd4c6611461155e247848b0aae156438a80cb1d0d5e9e2e185c52c395e962458fa2ab7b010cade52e9872e4ba25f6c18102fa2fb2bd1cccf17c205fc5b157a180e24a0abcfc05b006607bc1548098af3b02ec09792b0ad07080cb4148b380b622cabb0c31f2ec15e6e02490f0aeeb1ab4bba57998bfe181c6594f2daf323cb42ea8facaf33174c2e88f36af2f5e5478985c31e395e562e385c51f3d5e4ebc98fb109c23e92bc9c4f309b63e9abc8cf7705563dba822d045055640aa9e4c4d327925432984c50b26115e3e37c86f719e55e36020849caf17230c85a5789856219e2bc3c4290fee547a6f9c06f1be55e161789246af07140c0a79162af0301942b290eeaeeb00ecbba513d86ee173489e4cc999de1da4664577fad3e067a9d2c05127495df60a780b4aef720ec1455271910612ea8e9c6a909e249c25cbd1d3172e0f1c5d057799b1647ca1b4c05506d15dde0178135012d5dd6298849aa76f13c49db5773a766166c9de5771833652ec0d0576f8b1a1c746fa576d885e08b2bb5c35527b13d1673082ad054e3d12bb4c59701fa5d92bb3c43d0cae4692bb2c6570c72577abb1c6571be95d862168814ae2f1134b8b575f81fe161cb05575d90d6446c86781a311555d6e1e388eaaeb3198c22491a2aeaf00d4356849c893f1ad424f50ed853a43b2af1c4312222578a951c06f008a4a8a9d0d18327415d56290855caa4701b405748ad8066548a2edc8ad0bb547ce36d91f29ebb3d247ae829f1ccd5d4e0208268aea357f485851cf9d2e135474c449fa39e127a940d281164d5a4e00d9692aacb10c420b9564a3c30d5c8f0823cae9f114c334931b234606ecaeb47b188aa1ec2ba6c6e1098d5b3620f96cc904b0434412574b80ee467a9e2c29505261a1c9e2555390e6118a1c6c05f071953ee01994fa9007110440142c7858e554aaedc6392bb539062168e40ac8700f499c53d7854e4f5a42cc63f10b14c5603a9314a677590c99d54d78846535aa46c2f12919513621a944ca60301d498048078906201a6fac6391be95d2621092df04494dc60c69370ae8f1d844c55159887a541a862d43725c6105c86248e1887a2382524c0fd14913b16762866e8aab15548ac4713a2da17a2164c2c90e255d16ace84aaae8710848d25741882210241b6573f83260842b9ec5311d955cc612c9730a3f710ac8fd573b818a106ab9cce651eee0a9c7ad427f843609fab9bd60704615cd602784aeae671084112573184ba0b9a9b8c5b726e15cbe306897cae5b18345fc572b98a2118ab94c1cb108d567602a959cae4f108ca7a429b8dda483414d40e981d200aa1d6c45107595c962218cb8a6e30cc49b85723a5c2517c1f951b5a36a3d22b90c011001e0482963d56f08ae4b1c8d155978862565ab8fc1bf04155c762da877b0bd958beb179068ab97012cae5571ba5de34e2a2fc4510f6d50462189410a6ff1b0425451598d82517a640c41108120dca628cc8107ba0f1c6284e538cae4562728ce531ca24dfc76555718c1e55c29bfc12f1cd9044605d82a10221394609881331ca1458e039937e9d8b458c11e4e539dda3b1409a8e52ad333b94b4c8f74ae3310f4afa5717aabe1edaab8c5fb2647180c5e1435b86b655c27f8c32f26453a8eacf914a9d0708241af820e9cff2d941e38b669cf73a0c7518e7f05420ab473d4ea39d060abc1528e7a9cff39fc1538fdc9d073a0c751829d055239ea751d011053e3a8a741cff11fc20a8c74155a58d8a1daaacec431009e014cace5001882e10341b94e959eea56947324e899d2a400480282af1d113a56b8b8e9b054a3a52b8bc2a7054640b2b89c5fb0c0636fab82c331031a05cab7fc1c50bd5574638495d108355bee0398158a20b441423156eb8c06183458d56b98d261a1c3b54e3784b2097c71b56b58c1e5ac63018b5a841b01d4036820cad47108caae9662a57f03b495f4e378d421a3c71b568da5de108c3fb56258c062dbab05c657087a577e3379163047d566ea8e823e9903314c1e58c80aaeb180c653551b87b60f1456c474986de1d24a4ad4952c1554161e38a9c8faf1f5c2314aff879a2bfa71ec0191c79) (ReplayFast.packedGroup 6 0x3aca4d93c68d3f112c34f848b064a1a6c34680eb29361bfc4cb976d0e4655b234fd73d1275122e34f89b509151a7e34f90bf11fd122e34f973d0242122c00f8025120a5eb449181232322242c4ce84432ec91a7e34f896d217e26d6216869b0d1a007c012931b024a1c8c18f8ecf1dd525b64b6869e930b023c09d496d8916009400f812323225cf409097ad091a42fc2d38eed1f6a27bc7d2469fae7a1a7c49dc1210c1e24ea34fc69f0053122c34a8029088e0c7c15f8a7d2b7d00a6014801f002e0094983469f93ea122cbe3896d09165f1c34d86950d1a1a7c37989b50916261477949b5933a03f44da49858e562612be3c447063e445abe2cf6b1fa20bcc77b57b981d60b92813c3af053e0ab48135771aee23d62544c60315114d361f494dc93eb122cab78669269923fe4fa88feaf5f15947795795885e4cdab9ec48b23193a9e26e84f71d4d15660778558a1eb42fc391499da1ea242c07f899ca1eb0434080890493df15ac4da89ef01fa248a767c44904361a3400b82bf05ce55cc1374a7d87ce3baa53dc3e9016d296608d8a5894df14b42958ece94bb10f487a4a518d361a34391869f0ed63f3453d8fd693af42fc2d349bf8f763eea4b3c9f512cd262e216831f281d25f67cb973d1f65256e1fb94aa925b0c7c4eb46ff885e11d2245c92712b6122c37f8a3112f91bfe4c08121124e19942fd8a5c8917256c245859d0d361a54398898b061a4c6c4c081210dfe19943d58ef90bf624b453e80ff137d262e4ad86ff0f563e0237fca311315122e37f86950d1a1234245857714de260409089272f29256e4c08121124e256cbd78a5092b7260434a86ff0b461a34bdc89810b4e04842468029003e1244be2814512b64c6c33285e90bd61e0c0ed46ff8d2a1a348aa86ff1f623eec3c587a71f715f162d397c38156168abe0c43d08421182bdec11b26355ede21194aaa2b3456486494f4927727d449d57b583523cbabd6c5850b2e248abd4c63b08425d9aa4ac63928bb108cbb3512fa25e21aa4b6c9f512d950d62728ea8a827032ca1d53f58b7e211270cc665091a124470c535b8caa15e62bc866e9c33072c70c534da1f251724abc60f0c06255a78dd413118525e64fa8978946308643268a309c3b1d8c8404a8f87c611e2539c44b0835256e30785fb12b529362bd851d27e9265e0148017086a265a50cc7631ef9265e075848f833e08b2090c1210d361a344fa8997091e108c2138a4d14325ed4a4d80eb064a1c8c70e8f1b12bf55b49ad448f93ea265c34d868d12be123ca4d87231c3a29ca29bc57b0a6d29ce346869f0ed63f243b08a8e945b19349f9448f949a27d44cb869f091e28642198a7311ea21ccbad8463145a0ee49a6832f03265252539d40d151d123e526895f13ea265c1e9846310d6433c075848f09161d8c89694ab0f3e18d453987150abd29863b18fc892bf5ed419d89f5132e1a6c346869f0eda1d8c85f87231c3a3f22201c4590f750486201801f0242298400b80ac880704844af8997002e007c53080b309a2100a4afc1750242257c5478181143210cca1a4a618d2a1a34246848b124e5ea4530559388aa445aa65c7312add517634a869f0f0a4df622b94e49e0319a43194a938c9a532a4fec4d91cdd27163b0910e926b0cac1e0877928b904860ba869b0d1a007c2458025124e298454989c52f6e2a3c9be842f0462187c32695932f5a24d43918e1d2f7a109c50c83e91dd604844fe80fd0b8a3c02bdec48d0916552437885a70a1d5ee6246848b2f515eb634a868d091a122cbd6537d949a2a4c4e297b7151e08849be46d98db20a2a9bec42325de23d443994f507720f4c9be57b7924e100c4cb510f8846443ab7fc4270fee5082549ca8f091a124454986672dfd5ec60558210af5b02acbd4c7010a292a4e2fb8a92af4b108cb36497d93ea25f2bb8ce79053e3db2b9fcfa30b8a3c829bec98114325cfc4cb4f5da6fa3d72b9fc33b1302249c53097b501565cfabb4c62b0cf15d862259770a2730c7c89c57478b42143aa38c32b28e951b632f85eaa78f1c8c17452f78cca17aa824c449278d3c5e1f491fa93af111c82449279e2e13844eb848b124e3e6278bc9d7091a122c7ca49d789aa275a762c64b0cf1390e30f82309c4704fc174449f8082127a70ec71d14e52a0e32b84411d8926164fa898494f71c74bd84a6f8e02143a4c5c9f51302265c301898a94b3114c86a498193ea1a6c3468a5914de1924325872313021c747d9857b130929be4fa8a7b2f5129665378a5913ea29ec541897c94df27d453d859b14de2a0c4c04a6f93ea29ec2cd869b0d1a1c8c38e8a6e9507192cbd44a6f94de3f3253dc2190d1a1a7cba3876b1c452966246848b1c862964537848d124e5e4a537c48f092219c4534c6730c65296652c848d09aa3eba52cd7bd091a122c26d8f9493eb100c246848b124e27d47ca84e11f3127d620184d50806275e493848d09da3e9a493c4d10d2a1a3437f48d989e2236248cc3d329e923e648c83568b93095412b84068aaf110cbb444818c8e51b4a8f44038806120454789d72f72155cb448a8f0d1a1a7c2e4876b1f6d155e2018481151e5b9cbda89d714b210a4323822104261a6c3468029003e005c012859d14de193c54187230a3a52ac38e88e911e6387485d8a3106ae19442e088448903))))) (q (q (q (ReplayFast.packedGroup 6 0x1db4bfe956f061a3df21b5c3b907ba0f4c1b589ca875b211c1d6894708620f421d6c027003a077422c898f127a0ee41d683be927b191c210893d11ea1e84bf297eb087a4564b728a10927b1084439881b29ea0d5c49e817d133d263e4c9835702ea261c3ab88ab11ea21cc4c78462932756bc4c7c3b906d710c41b543d1a0120f44b0e498784be096495a49718c4a5da24b7c75710d65cbc1b8436b84be09641b697ab06d52586a0e89b6926f1924901484792e2263c4238e3312dd211e423893707be258421e89fe92e3211c300893692df25c41e3843913fd211ec03884712e20f1c21c89c5130d211e4c9898f0396600c4b0843d108e25bc1e98763221e601e31f8986908f096c1f28847081238dac02c639222b108c1e99114b007264ca76898e9327600c4b0941d0bf6264ac01d80307ca25bc3b189650772196c21e842304b6097ca8e94f5034a21b422887d3076e1ddca1658038cb6108c1d681a5087a54741ee8964b00318e4b315557aaae117a4a3c21b128d4b7e21092de9c67113c12d825f03ae38cabf9c6570c76117cba4886910e2032c8638895047e19bc07d857702a94ea686794c4934710f421c89a293ff5a344c349538c725a8a4a3c4570e11250e3bb879887a30f444a1895287a34ea4bf98a0c877f0efc4ff8a1b07a2251abffc65714915ff63b189feafcb1d8c4cf50098ec65f927f6cfed20120a7c74f57fb8d2e1a3c12d82590e024712bfcc25d04be10b4bfbce0d08355fd63b1890c9287250c0c28936afe705f44c357ed8d2e1a3c12d8015003a096405887031cc150bea5589ac9e8b1924a174e619e8a39847b2829f1e9d4d5634b868f04b609647ac8f6d05420a7c7e293551cf10cfe7ac8f93067e5fb2885d11b219e5adc8858f48afe31a7434790bf086a1c8cb9857efaf7a1cc48d7555181fe5542bf6c3412c394ea60bf818112dd252e10a865d129519d62cd8674929714749d443bfafda0efc1dd894aafdb250c1e28a02afd3166c33e49ebafd2266c07f89eaafd71d8c4a157e981fa04044d857e7825e39e2b8cd71908c50eb612d825f07595f963b08a0cac6f1dfcb1b4319889a0afc18c8219086a106c19a8337091a037c078802aafc715eca1857e18dc24b3aa60c59329815f7e2c2858d17695f7618c8bed06255f6e2bd8480afb316146fa57d7a54a5f1abeac08d163d54a635195290dba143a07cc019001e03e22b4c1b507821de42208568aa3b547411e57a38032003cbd157d3865e0f941b757d18c8a0344ba457cf8c7e1feabe6cf910f163e22be5c45311cd5f2625a8574af5b114c08d8246a19343248d457a38cc648f408b8248ae9f10bc32593e92e9e08c2bc6c77f0ef61a8aba7d7592b9254da890c42322421182246c2bf09195cf615f869b064212361898405091a0b92b9bc6610f72112c3d9572f82ea446c1ab5717892a14cab2cd0c7215d58de33287aeac53107c32396e4ac2f0f7cb03c42322b157f686391a8abaf10841ef92dfa5be3fa2ae8c64b2969157e9d9855e85c30e74ac242d385a60b8420d55cb8152028c01554f9806a13ac02e94f8ab9302fc0258016ab2f4354ab6c409046555ae35a85c52f19557e03c84c8aa531c2c37386a2aa1f3ee477b81331ced539ebb283f71be9521e47488f3218e42ec11f88df86ae237c971547f8dd20c1c9748294a8fb3fc43c251df8e1a030c29350d78a76477a00bc01721ad518e00b9716a6bf005cba7534f802e5cda99dc0172b2d4cc600b9636a60f005cae85301802e572a97fc0172c0d4ac600b9628a47b005cb0b51fd802e55aa8f5c0172bad455600b9658a167005cae44ecf802e4cc271dc0172abd386600b933a97db005c8f54b63802e518a544c0172a1d075600b81d494ab005ca3e4a51802e521a521c017260128fe00b91fc8d47005c351402b802e00aa518c4eb2a192886368805d055200cc510828914620f3404c4a318d564d3c3ef4a2180ba1aac1548033106a20e48c183b504ce0f6404c48b3806a13644594a07a7ae22b24facfbd0e6a3ec24f7c1452b8d26ee03992fe936b04cc71d49ab80a24d7a4ced5292799265e4cb8e6b09aa39a24cbc4ef09c63e524c0c049095525e6019805b013125b60b381ff008a47e24b3d3f70bd5255e371967890f345c443c9776915b0174456493b854200cc04349278b0e42ca491c43d084218ecafe8224922b0f448ac490b8b2e4692482c44b2c6923fe20b840d06d523b605d92b081d3005c06e80e88fc3005c07288ec8d1b1a345b383d316c51a361ec83df198d12465f697a2891b005c36191ea8243004c91e401f9ba617dc6e840179302048400f80170c0626ea00bc98102422a244c081210cae1a3400b848d0922386433285eb034a42bc863886911821f8447f91550aee18e433748ff924e2604090801714420094b9747e18cca26040908a310c7229543374771883e51fa012c4212eb5007e4fa868c802f005c00f861f27e61f8200bc01700491d9608d94e6804b23fc4bc401f8fc2005c48a868d003e009452189f5135623fc30f9101147e048c503877101fe1d9477a48ff9302005c51887bb14a11a364ab868c8fc3005c4bc469f8236114c34dc2bf06420c6234ac66714b11a364c0812089170aa43f040298cca17a200bc69f0896122c192869b0d2a1a3400b80290fb61c0413791c512ce) (ReplayFast.packedGroup 6 0x3cb43718aa7246e054a90cc4fd27652ab678f8aad001e01d4036807900ee3cdc73b8fad1ed607a401892191eae3dfc1ff8cc709c6461c44191f2955b389c5568f5722fa3eb49d68f6b00aa3c7c6ff8e77006207dc2718f7f05b20b5c1ff8fcb1da60b5416591870fbe1f743f391c723e63cb49258fb9026a4d942978fd101aa0c3405c812b04864c1a925c5070e09461e02e8e2729fa02547c8812d271d2ab678f8aad1ed637e69458f7e955b2ab47d684fd27a64e547e88fb90e6a37e47e54aad9efe4d1473b829f007a1aec16d8fb9028e22ec2838ed3155a3f2c132882910664f6c1788125002212ba556c507028e461a16dcf7f268a39dc14f82db09be04b40a088ad155a3b4c3ef8fd123060c3499582651f9548667bf93451cee0a7c019807500f23cdc9f08fac989f45f47d642db9efe281c7e193451cee0a7c02e84f5269e13f47d682db0b9a47cc446883b0fc64f6cbbb82f124ee3b4a16dcf7f140e3f0c9a28e77053e00cc9a784fd1f5a4f8479b84f525a23c7c0b3805d1c4e492c3ee977701323b4c0f38c4f05b648640f0844f0e11492e7bf8a071f864d1473b829f00664d3c27e8fad27c23cdc27a8833238e492c98a93db23ee02fc0f382f10ac63b4c7e894ef26563f2a968cf7f140e3f0c9a28e77053e017435d92d10fba471c8fb856323ae3f429a7ca071f863dfc9a28e77053e13d435d8add026a5cd4769534580da050c9a24a079efe281c76982df0e723f2a503d34f1cee13dc09a8a06a69f3dfc0a187371fa20c347bf87971f224acc7ec52cb9f722a147e851f5a4f23eb289ec549277d25b636d806b12da20d44428289227a47ca71bc47325963bdc92c8fd11f4213447d692af110a451c8c188751c6e3c7c19d91f4a597050c18283269ec3050c3cb87911fb23e447ea847308fa0c9c7ab830519a34d847248f6b0bee20a48e391f2999b1e5c7c84ccb90f2122c76995c91e3d331e03a80791e59313e0fb81f11e3e572479b49cd8c86147430e40c3818614f47b049c98492091c30f956c8be300d427785f0923313bc965479f8026003c0f0441d885a501a0f5d7bd089a0c84a7882bf06260a3418c967f198e07ac5e48c4f2dce316a0f5c44d064253c415f8313051a4ad448c8e0d083610b420e83190d3659fc3cf8ccd17c207ac3dd8cd3235a17ec66841eb8c8e19744e689c9087a332c47488f311ea431c85d8873047e08f4111845f021606940af81eb0762521c3d387612d9d332ea55951f269e332a3cfc43d0ec60f4cc0294f52aae21ac5f890cf29561e7c5f4934f8e2a167c174935d0ab5331e226832129e20afc189828d256a383420d842d063259fc6638be52dce339248cc44d064253c415f8313051a4ad452a821d083610b420e80e701b603bc06583192cfe24649a792b125554d3e5e492c918ad246648c871d19962fa4b738cf692334d3c7438be917c252ac47a887312314d3e6708be525931c7474352c798ae3164321871d149a1e8a822d0451e994ad6226840b066a0cdc52a973ca3bf1084434886b218e446c85781ed04454026a97944c922b107c48a4fd3843659c246cc4e911b137ce0228df288ef10b423b4e8d89ba5e0271bc6b52ea5150e2a191de9c671af417e4a8b8e3e4e72542c50325e929fe10d964684fb094c13e4381887e0e02539c44d2a150bd61fe82f4944f1044adc4a23a6fe5d1250dc433269d28561e69400942319a49634a0d8cca5e343d946178f7646b22b9c43b0c2a185c2b994ad11420fe4aa74a03887a5c924f8d5fd1181277e12e825f14e5277632196fc936310d4bdc482d905a08dc12d8f6d05e21a7434b801d00461cc40958fd305e63be2416c2f10d3a1a5c3988fd30e5646bc4d847ad84ba38a412f841b04b210bc21597f912d22774236833e86fb10dc22a845113c2277c1e3968d13e1009e3d68fd30f5a009c2358f7a804f1eb412d8f6708120074013845708a21ea47e8882d14060df41c18f8d1e66076c10082310c961eea501c4371436108c230886b219e52ac85f8a22905b1eb422884550f76096c7b3836b13c2286c13989d08f5b1eb47c0869d0d2e0c2c3984039807220b48e049ff9ce60a7c4e849cb8d3a1a5cbf749b79c521c224d6c3bb06565c0a4d1c421087a195cbd48461026257d24cfc9c1235229fa4c9c4212ea1263e33087b4930f1614bd4496f9d1a0a847594961840617b23b9c69d0d1e43d21a2c4290c725d441a296a285230a4450143d187d238da148c36b052228543018a0c8523009c00a81a106d6211c14896e715150a46804868f0d421dcc96483d308426014aab89b70872289c2fd8e33150909e6139827905210dae1b5884707a20dac3478015004e1a8412f825903361dac95a493d8842555a1b5c36b127a211c4b083e512de0ee4210868f0d421dac323845f10d6446c1118175130d25be21b94e5134525861dc900908422584aab8437087a53944db49618842555cb738437087a53944cf493d927a1a3c350876d0d2e1c0445e493d84b60dac71b84092e5253944d1884704b20eb6323842108c225bcb51436b875a0dac42343bf93ce26b407e891a86d70dac323842104ba09641df968d2aae5d24bc3876301961c54176843114190efe1b5843d077e268c231886b219e502c4b043bf887610e421b86970d1e1a8412f821b283a4c6c99d878513be)) (q (ReplayFast.packedGroup 6 0x13442868505005604b408a8fb91f5a02e477b80650aca4a5c25d402f80e2467c3719679089a389c9b58f571e6e0ec401784d10a1a14147dc8fad00d200cc6fc8ef6806700047d08565097622148a3950d006349ac7e5402f808a096c03886e32cf20cd4015919f2606045495a4001800239dc0198fc3005e4a3c7b5402f806200cc7e180011cee142c0178fad04e201ac36d92a31e6e3cb47bf934526123bdc4768fd12f8a5df42b5820509823e44446837b2ef500ce0178fad000239dc018856109a214247dc80331eae0b6c44387ed1efe0da477b80650aca13ec03781ff1be622e40968ed30176043c11b93df22ce17341bb82ff1ed60a84bbc44fb89f60bfc7b544fb805e000473b85611e5a3cdc16d888d107600cc7ab84d11f5a00c415092852ef21e447c883771faa08141b183f085ff000473b85610a123ee417f8f7e86d300cc7ab80011cee15842848fb91efe281c7b582ffa4b21b4a16dc0011cee15842848fb909a200bc7d686cf006222dc7468f371dee37cc0a18f7e806700c43c893b51fa900be0008e7723ba13fc2b08fc2800300047e182db1e6e00bc7d6807d22f900be01880011f8600cc7ab93a71f22389c02982db1e6e0bfc7b582a303f6096427183691dee572400b8ed3017200bc04287df0fce4ecc9de85070a523ee409a80d486d300cc7ab80011f86389c018805305b63cdc17f8f6b0db6138c9d38f91054623247e886dd1efe0b5c91b8ed31f7200bc3e642db806200047e180331eae4e9c7c881fb0106389c0d2820f05b63eb44638f6b135601dc90c8f7e85b700c40008fc300663d5c9d38f9109fa4eac088c7951fa900ce0008fc323ea00cc0008fc30106138c088829f05523dfc7b58f9125161b8c92f8ef7246e3cdc7dc950f03e2492c92b411180023f0c271805f096600cc16d8f6b02223cdc79681f101321f748e384bb1bf23bdc2b292d11f71044616d8f6b006200047e184e30066020c92f807b1f2207ec0888fd52756141c7dc8df91dee543c92b8f7e85b700c40008fc30d76014c16d8fb90a0e12ba16dc03300023f0c9f086db1e6e1f3477b807505b50d0635d84b082231acc01994fb06820aa44154001806214fc0888f6b09f63eb42b084d1010600c425083691f72202c7ab86ef274a01dc03d8f911dee543c79b8e8d11060002405c1111ed613ec7d686cf055a00cc3e68ef700ee1bba1b4c56109a200c42a485471da63f2c1b48f57055a53bc0f381f111123cda1b4c5450a92158425081111ed6020c01880530dde4e9400d807b041e23440cd41118ac2202c2508369006204449d28f5682234f5c088480b8a7e00c2088c05d054e15842688083006204447ab8033115a02640f3880b03e23cdc29f888982ce014c2a4854511a246ca405cfb9140e543a088c369022200c21b4c56109a23e445108f7f1eae0da4405879385ae3b4a1b4c0310fba20cc94287931e6e3f540b391ef217e0da2405c02f09a253f227dc07f09f51bbe7bf803100a6389c37782af055a3e4414c8f568ddf1bbc4728fd08ddf13ec7d686cf0106158426886f10062014c71385170f2e3e4414c8f570dde3b4c4058f3703e222dc44189789017096c018805302ce529c1ce829305e247acbce8ef68ddf00c42a4853fa3de2ab227dc56109f63ee429f86d38e6e3f42355d5c91da514fe556856109f63ee4377803100a6389c36291ef0e723f2c5f691890a7e1d2c332915a8ac300c49d58aac82231b249d2403d8e723ee2018c6d31f86202c7c881110da63f0c01e8e771e3e1aac15680311ed6590c2b040318da63f0c01e8e77055a3dfc0188fad10163e4478f81f709f2227c03f820911ca2da47e884fb0e6e3ee2366c6d10d9a3dac7e8807f11c9202e36987971f8500c63698fc3199a1b4c7e18f1f007a39dc01881119eae01541b08aac8063017c0fb84f900621aac1569643013100f67bf86d31f863c7c91a8f570d564d3c0888fad0f2e3e447ec89bb08e62214444888d2306202c41d803d1e6e080c96c83f31ed60ddc15086ae807b00f403485d325820ddc1f6833b04d126ee3698fc30d9e01247bf88b71e6e4db49a8850902863ee47468ef6822348d47ab86d31f863dfc02484ff24e23ee403980b1137604b40a1814922de1b9c77b8ed31ed604447e8534f80923dfc3698fc309a213842798fad1f7249c6039814f016148d636992351f85090e09282432e7548d66668c4f88fa2ab63c88fd4936b13ec1ba48bba2de3eb2369c6d31efd1f3626f89b48da72ab477b86bb1e3e313c73b91dd0092142c8de8fad1fa2121403286d30ad623b445d9357029e3b4c7b580b1006e02ec129806f1e6e3cb40af87cc91db3bdc8ee8fad0d76142c8de8fd11f72136c9388ed3026223b491a97c4a4e33f441ae87351f95313e5568f1f006207dc9388ef70d76313c45d8507237a49e47698fd11f5a138c9c64c4f9dee020c7dc950f09ea313c92bc059012a1f748e3930d270e3dac92b8fd0a4e33c7c0fb8031155a3bdc02c808324e23cdc03e807b1f5a3dac27192d11f72543c9c2930ca5a31aec45d8507237a3b4c9c68fd0a4e33c7c0fb8031155a020c0d28209010648647ab924b1ed6020414f86e109fa2da491b84f51f71492e77b805901061b8c03f92371f5a3cb47dc950f09c615949388094a433020c77b82d71da604bc90c80810bde) (q (ReplayFast.packedGroup 6 0xa7408385051f5a43b44b68f36820f017c7ab802f1ed63e4414e80951e3e4aec00b8e7725464e5c79b4095805e3dac02f8f57257600047d080951f220a749b34095805e3dac02f8f571efe4aec00b8e7700023e84ab58877238e1c1428685051f723eb498691f323ee3bdc2e68f2d0ac601b40a182031fa24d44b4f837f03ba0c340088399048a562a02fc0951e3e4e9c02f4095802e39dc04a95151f7102569cf86dd1fa2005c73b93491f5a4aec0178f6b00023e842b191f7110a451c099405f9f224ed4088401780023e84277802f1ed600047d0805f002e3c7c04a93c31ead025602e86b5053e267200bc05f002e3e440178f6b274e3d5c94e829f0002043c7d0405f802e3e440178f6b00023e847bf805f012a4e9c35c8f571faa0a7c083409580023e840178f6b002e3e4402f93a71eae0a7c04a810f9faa041e2e19360812b005c7c8805f2cea0d8cb53405f805e3dac0008fa100be3f2c3568f1f279a21dc8e3805d133a0a7c7ab82d71da600d40fb88810fc602540978ef7026a3ee49ca8fad23e6331c096810707fe0044ab78122820f0b5c769802f1ed601740008fa1006a07dc04a812f230e3bda02fc02f1ed6041c14f805e820f041c02fc05f1ead041e0178f6b1fa2005c7c8805d00023e8401a86b51efe267478f81071f720b7c76991e91dee4e540a38fad27c23cdc10091c11052471c0874107805e3dac02e80011f423dfc43c808985be3b4a018c2df1f95005e0178f6b00023e8401a8031002e20e41da94fc806300c47ab80011f42134426c8fad0dc2022200bc02f1ed600047d08035002e041c440410fa3e6173498a401780623d5c0008fa1006a005c7d681311e6e01f48bf8fb9021e1ab40b2c05f1f9504ce7bf849905ae14b4769410f8002043c7d0413180623d5c0178f6b054601740008fa106f64dec14186d505e23f449958fcb2eea3b4c16b8f7e802f00bc7b580011f4200d400b888d020f1f8ca7e40b980ea090c8254017805e3dac15186af06f20ddc9ed82f1114e3cdc0188f5723e647dc2e680171f964cacbe2956f2585005e02e80011f4200d412986ad2eae126c00b87df29f9017e16c8f7e802f196479b825900023e842418e25092e4c7c78f805f00a21f0405c8107002e3bda018c02f1ed60a8c0008fa100621f7c038d1831c91017e2d88165285500c60178f6b00023e84018803529f900ce417887f268e4e8a018c00109de3e82017c0011f4200bc78f80311cee017c7ab8f7f25163bdc02c80331f224aec245403380be3d5c01980311cee00bc78f925f06aa499479b887d1faa057c400927280bf3dfc02f80311cee4a2c16b8ef7025e3b4a02fc033006239dc0008fa1005e3c7c01f8f7f25163bdc02c805f0fbe451c1aa405fa5760252019c0311cee00bc78f81f503d23e4492f8f36806300047d0802f1e3e00fc713936b1eae00c47698df91dee02eca8a8fb90a5a04c47bf92591fa203543f4887b0e6a45c454d8fca806300047d08e2726d63d5c35a8071233e1b8cb3c844d06ee00bc78f804300be00c494588e3061e04fc70c934b260602b47d684d1037a3cdc034803280bf1434a9340319dee01c47dc803100be4a9c7d6405f9e6e01840008fa11c4e4dac7ab86b50dc659e41bb802f1e3e12cc26980339e5a201a018c04300023e84713936b1eae1ad4371967900e200bc78f93dd1f5a134c98f8877238e3dfc95792591fa100be371825b1c4e00bc2e680311cee01c4b3c804511b6467c2268f2d02ce07fc6f993df074600ac52190d5058a18a420d80c9045246ca018c0311f7200047d08e27010600d427580331e6e016c02f8f57274e26ac9da8f9100ee3f540f7950f0d6202543ef9147021f126c295852d1f960b8c769405f80663cdc0188fb901061b8c713805f1f223dfc94582ff052a0e5c1c88fd9256e4aca02fc0011f421ad4275803505524ce4bcf4033805e1734371807b0066456c7d640339c4e01ec4d58f5724be3e443719611021e00047d080311f7213ac041825b0966017c6658ef70a2204ca018c02f0dc600047d080311cee00cc2808fad1e5a017c92f96111f22043c48c919b1fa900ce0188e7700023e8401785cd099a3eb426c86e3146a3f2c12d8e271e5a497c03d96111f2226ac019810f03f63d5c77b94ef0d5500c601785cd0a1a236c9518f2c805f00bc01883691cee1434bd0436980023e8492f8f3706aa21f445892651faa13bc0f885c30c2619ac7bf8fd908e61eea1aac0011f4249949348fd4806300047d0802f274e3d5c7dc83552e96467c9c98ef700ae01c47d685651cee136425d8885228e28c401843559f723dfc17fc3071fa21cd401841339f7204cc07d80011f4213ac0418add02b2544c1838fcb0e6a3f42017c02f0e0900ce7c8810f11761b8c0008fa1006a13647bf830701123f443818f57255e1ae444293a11fa900be0178e771f22389c26880331f5a140403f93931356043c7ab8df900023e8473b8ef72a1e0b6e02c91e2806700bc73b8f910dc612cc019974b233e584414a8ef71e6e538c0f7820f0bde2e0c5ae810d177d00ce6fc80331ded043e71382a91eae3dfc02883ff06060d548884033805e39dc02f84d11f2200047d080330976221444691470fc649a4a7d8fd5276a3d5a019c56b1fa20c1c7bf402f84b601c4022919f05e200bc95181671be6) (ReplayFast.packedGroup 6 0x97a114c015064208a2148c63b084211844388895216a5d7453b4289912a42d2142c015010e0daa141c0150f76272a043c773010d09965378ec8807302ec01c408784ba0964075808684bf211c4ba42538e3a5e1a122c97d14de5eca121cfc505423db2114c43b087a266a0fad027075e3f9c1538ffe83df190c4e941dd843210d438441318c72249a088c0ff21bd02b61ee89c4804f10c47f84015804e04c400a80ad022225d44e896f92fda28dc26887bb0562059633094828223009c098801501330dac3dd4027802a02b434e86970d1e1a8410c8435217e1c8c0138a370e3a1c244a38455134e1bcc4f080fd1de1009e347869d217e1c8c04c80cb086a086405681110846251c3848437004e1184435886f219e1fd4a55942f13ce0efcb29838e822310d410c811082670c34be54131802a02b4098813306d628ec2c48fbb26aa2742099c0630b2e3eec9aa89d11f764d5412c8f591c52096c7b686970d1e1a8412f8847105a0df4384925326760b7476a82911f9a099419f834510520ee421c883308c60a1443786d10daa50e2098c015043210d4416837d0e1104be22a898e821f23bc47a885710e6526200ac42d13be1a84347869d063e1a5c10d86f3021e02b400a847313d637ea00ac21b13321a5c347825b0d42096470180150e025f943b68fc0821f0c7c22580ad021e1a84347869d046e1a5c37980fd1bee277a087c69d0d1e096c12e82590f5a11cc08789fb0c72165c32b866f1186231486787f5138e3d74041813d01960bb438a87232a3e42fc4b4410f8f721eb2056c0ad021e2444233846d08e626da087c0ad0772043c21c843b087a243c484890126364954334830d07421e32087c42308ba21ac43890cf112a043c423836b0c8e24c485a891e821f108ca5590bf123502b648380ad1222108c12c810f086a10c4423890d079e442cafb410f815a0c9c08781118d2e1a3c350825f08aa3b3a087c25b04b23824705829d1c1d02b634b868f04b61a8412c810f08e202b448389df0e021db4bfa8e031c9d02b62388907002b096c00a801d04b2277c1e880ad1bd5043e087842b2811043e483890d0d2e1a3c38086f907ae41ea083c3d3221d026612e8259010f10d417640858c72448202dcef92fce3b5201ad2a50e2500cea2d94c70f5d00c61359330805f0ea41d1841a802f1e24000c0171f8600047d084ed002e0004019802f0a32005c018800100661454017403180023e840198e77006a00c400b8fc3010a20d441c9147076a474c3cb860b1f22016c04c4085802e3f0c01880331cee1e447ea8f7f010e3bdc0a38079020e043c769808503ce07ec0f881f71f223cdc78f8363113e059c7b5924705e20494008819e821f3dfc0198e77002e3f0c9d792772f0a3daa083cf7f00023e840198e77006a005c7e187df228e38ac2948e4b1f965dd43998ed3267a3f42043c0171f8600c40008fa1006639dc01a87911faa01649228f1f020e38ac294810f0fbe460c3cb8f911c963f2cbba8ed3010e012c1b08f56821f00cc73b8031002e3f0c0008fa100b2491478f92d5276e3b4c0f381fb03e2012c7c882ef1e6d041e0198e770062005c7e180011f4201649228f1f0f223f5444087e30f9e4b549db8ed303f607c40258f911e6e0d8444f8f5712763daa044ce43234501c60658150806700cc7bf405f8e4600f62a590d68067005c7e180331f9600f4018802f002e3f0c0008fa10a063eb43cb87911f223f547ec847d1eae38dc668403385b23d5c0198fd1002e3f0c556870b00023e8401886bf0e4614a471f4033802e3f0c0008fa105b23d5c018802f0e6e3ee42818fad1ec23bdc9578071110900c600b86f91f8500be00b8fc300023e840178e77006a00cc8a38e2b00be3ee429691b91efe00c4769405f805e39dc01980171f8600047d08035228e38ac29487911faa392c7e597751efe16940a68ed2806700bc73b80171f8600047d08e27106a22147bf805f055e0a9c15686f51f223dac7ab916f1f5a12f40448fd100660256a2d82d505964ba2044ce27255e158c77b8fb9060a051c03b92e50531017e7bf88350fbe00bc73b80011f42005c7e186a9071a1e443cb8fad1faa3e447ec86cd08e6016c9db899d03ce07c478f8f3706c6227c1f78f6b06ee0a2202dc05d00b63dac44f8f368067005c7e182f1060e491c7b5402f9efe005c7e1802f1ed649643cb8f911fb211cc3dd86610f6e1e341cb9584805f00bc7ab80171f8600cc1528c4f1f2100ce0178f5702ca00bc7ab8047002e3f0c0008fa10e723dfc7dc9783029e27bc7d68add1dee00cc8a397750f2500ce0358835110a4f6c08090ee805f005c7e1802f1f5a00cc7e587390e664b2a019c0171f860a847bf80330e2a1e5c7c88fd908e6337c2318423220d00ce00b87911f8500be7bf80011f42010400b8fc3054200bc7dc814f0066021a017cf7f00023e8402080171f860a8435493cb15ba05240a18ed31dee287c9288e8c802f00047d0802f1ed6005c73b92bb00be3d5c7bf80951e3e01140838205116a3bdc0449283016a5df403981491f723eb4769930d24a245c2044c02f1ed6017c7ab8f7f002e39dc04a8f1f008a041c10288b51dee4aec0008fa10a1a14147dc8fad261a159444293c9228e3f2c8b88088820f025478f805f1eae4aec00b8e77005e3dac0008fa11f22)))) (q (q (ReplayFast.packedGroup 6 0x15ae33f8483090e15aa384d5cd08c119fe1a2858b0cfd1ace24184870a9519fe2bd8a528ac310f410a8489090e1974421887108c11206211857b0f810d1624085a1068a158433f89b90bee26f43b687728cff120433084572636495488e80fb02261ebc2408a590b420d1493086a30f2602ac17f94e900a65ec41dc867f0426108438489ed13f2196435947098842473443590cf28161c223e0c72b231d1ebe98d80fb0902198452c85a126fa49843518793868a1214243870925de182c4748941129e25448a6872b0af615c2384c483090e26245338a790e3a5f6a34ec7c123451206240859b0aee0d1424184870d3a24742b5c4230c8615aa34ec3450f5e086c240859b0f261f3c4bf913114161a748d380250e111a76323886b219e1a7445547cf8f5e1f3698d87c124a91e4e3c983448f83192c21a90bd072e08c23d7c4810b360d142b08903135e1e4e21186430906121c2c8856b8e3a51ba240c56b09021e4c930845729ca24e430589888f2715843b94709944a444c4f44481868a12042b585610eda086c22c845729ca1c244aa83df2dba283c218879310d621bc88d90cf107e4b8ca8f80cb0e2a27543d6d53d0df2023c3cfc26105691e4e8d3802513e6444c5144709a5de5b9c9ba88f5128a21cc8d380250e111db64dc92ef2dce4dd447a89a1127e21cc01289a50ddf0cbc1f294b68ad71584377876d068a1e4c54392ef26ea23d42b58873283a00945154793868a120410d89370f2643fc88d881b10d623d48d3802525de204c51489f32226283a3c9c5f714cd1dce0ee89628edb158433f92610ddf26f42fb89b88cff26442fb89888b970f1cb4644818ac2240c492860b0bee23ec9be892a868b12042e583450cfe24942fb860b125654d447d467f8b42482c24045cb89020d142b089030b42482a240c34512261204a27897689030d14489856113522904320848309121bbc4a680ab0ec2502c47788a90b9605d410485f70ed90d161a2920b0cfe25dc33086a3090228e233fc561068a482c93089a88903120c24385910a950d162cd85770ac2120c24383450cfe298c4d9871d06d612044c1467fa31a1c942cd85770ac21214243867f135e0daca9b897f01f6084c3238571113a446c266865914da54d44a7953114cd19fe2bb8483090e19fc32280d10a6a224c4788429292519fe8c687250f7215dc2b0867f2ba2258a33fc483090a121ca9b80fb0c861c742b892170a650d163308483090a121c51c8a3d1352190c38e84570a66224444c8893229a206c478867f12ee192c88e931b01f615c439589e3023a44b41a28a048edb07145224713890a121c32e9177047d1c264a0911312911bd632e80ff2e311bce1ef97268ddf4dd452046d58c9619da369c3df2d191b3e32186cd8e3a4482357c43d084608fc86383df22551a3e3b096a28c53192433a45618d9a158433086a28ad725642fb89548ac315ac2d086290cfa085433087b90cee290432586af08521582314c5a10c5219f22b5c68f0ad61b3c2bd858912391b3e531859112411a3e32e8a63124228f4a5f96f9130515ae10a8489090e1b3c51c8a630d1e15acbe7889c8d9f08542418489090e190c422889128cd1b3621e84230d9a194432e86a314c65574a5546cd8846085433086a30d671abc244848714ce190c38e94d68d5f1224243863f0d572114aa646a38c924592350c423042a1224243884510d223a4a7a87952cc51a76b7e87610e3a299a34bc7830bdd1a3e2428487294615b2314c65d0f7228f22b5c215091212142438a6714f22494321865d01fe1f5442845618f7225da2a5c71d090114fe21591f08a13198c33c431d8f4e0c72283c1010876161c32a8573234a249c1fc949d11811406168835a89f70b7412744d98c1e2e92128c2510d19133624384890ff513062148df4897b0f1c1e683c1171112667c18f8909ae3e1224bc423226509961b493210191091612282648917198c18291a287a30cec3b1876f1f1d0efe3cf936c876b0c540a1831c87635f546b443af886a08ca1d4c2bf06390e8e20887d087331154190911683030e640c08b41030a2eba0c0c17d030230ca1cccc09171605fc6b24015802a28321cbc0152b910e3e00a97a286ff0054ae5437d802a5e321bcc0152a510c6600a831886d70054ba74369802a1f82074c01501d10d8600a946286ab00549af4345802a286a19fc01526010c3e00a92fe860b005495842ff802a48f2177c01523f90b7600a91ea8563005471d4299802a29fa0eac01503a90a5600a8a54852300545284285802a2d8a12ec0151485096600a86a280570054015422980ce499a04cc61f2345005604c80152ff507be2ce815a83bb192c91c4099802a08a44e88f81013207bc21b81dc83df08a44e88259217e07ba12cc423002a096489084610e2a21acb988395086a2592114c01504ba0964114842d2fe20b9c065896504b71c547434229802a097412c92a0810f050c98d401d88664afa00ac015064a0072011d0c9234d00760438a3b002a1a7434b825b04b200744d3931b2f7a050c39889e10e563d4c4ff8f66803b08a411b808714761a7434b801d00461cc44f0812b21cd0a0e2c2976284bf1614395810d0ae6582a114c3210029021e1428283050a005404389c1087a108c2308869218e267c19089fa810f00541148291010e) (q (ReplayFast.packedGroup 6 0x20ae8968d14893f404490887010d6e1ae435d86bd202640548068fdd0e3a1d8c3b0849e90531d84a1f41078ec6041a3f5c3d32dfd030ea01913f0c960864330918d2e6e4af4061816b82d618ca328c64b27d208c4025844f091602fc47346159dc652bc05f82fe8a671974243c72b021a46a48ba97e2869b0d345688651162a121c55384570a66186c30a821b084620a43f58aba905320ac41447cf802616ea328c8290f720d34568836b157614cc328842d0f9d20a62998b330caa2caa299c34d15a214cc59988290f9a2aea415c34d0f9a2b42414c34d15a2086c1098647085220a458a8457090e2a9c3f5c82b15da0f7cb6e8afb222644445848329004a10e4434886b2f0e5d24430911b0e3a1c5c05e82bd06ae1fac01b80d49057469c435911b2a622cba414c34d15a214cc5998663085a1ee43e7d4050f9e2bb2340c3f5076514ce59586390d0219ac59790b50b0a230446190bf111e433c59285a70a3a1c7470b853327ea472240dc43b23491a0631c8abb069a2b4410d8b2b103642d42c28afb1186231446584c12236233c439871525c6032c5728829162a469ca8b868115d920a689c97bf15d9206e55d863916561f9e85a84cd9082230a1a6c4cd0fce2ccc40d834d297e2c5240dcabb10362c54595843d105210a4afd4829887a24a411f823d020a042c350886b14b9206e3dc881b280a2bb240dcabb0f7210b433087ce900f108c07d95c50f951f9e3018b2e8fc3018408186a1a236433c35047d58886161408697648f9f112c3d98ae505e211e49708f6d04e62c241f383e3154e5b7457d47cb90d223a422f879530011df60938ef88d430014214864706ae0894a55815f006e4e0a340d1131611133632e8b2a869b0d3457d94cf154e10f41ef84cc869b108c1e994f510d221ac8638855219e10d42138763225a46fc3218715164a03dc9a0817516560d348d4826115da0afc176461d8dee160485644878cd243e4584931b24aa10e41e38487099b5a345974489ac4e5594888434590b6436421c8344890f069408d87dd10d60f1c43490cf01f64bbc42d90d908723514681834584e659a2002c345108e0d1400284570ef9120e375868084d309b4a9e4005800a20b41a241a38caa5dba002c3450cae001431d82130912121c214861d1086133440d88f311860894455866f0196068c3508a4104d215dc1a285970b2624942418a568d4300141a2863b0cae1a82134c26906891df6a7282688d03456c267866d80f24aaa2edc6b321a9151621081b50cb65472280c4510efa1eda242c65d021a5c621fdc32b078251d21a2c005068a0fec22b8485152253944ae9375151912161a28a81090a0fee1a289c3150219740028647068a0fec3508a4a890b19642a280050c8e121c2448213108a23a421490fb000a191c1098489090a121c2ed43fb868a0fec546448381560c940ad43fb868a0fec305895c87f71d8400283452c3a5b9c0ba8a1707d2023449986072f62297a002c005068a2a3431f87610bee2a44305895d132a0fec50b882b268624cc53889d90df251021fdc345000a2a3431f85f71522182c4ae937d1386085424484870fcd093e3dd8062830f11243338807209103ce33381d5049d001631c80051306161432a800501e642d4392872b118225ac8a684550faa03ec0028489090e211420083fb0d36464447e890b12ed03ce2c2818681c30384079802a800b0014134c60f1051061e85a889b0fc1002e3b18496800b180c43b8193086619b4be98a29295e1f3c29481e70c72086400293bd269a0dc452083b9084623ac4388a79112a4d6a002c33b0906002c00286811e263e7c0c387cb105e1e243ca8fa300023e0c13487a90a023d2a336c60310ee52bc065819306761f3c29481e70906002c00286810eae21447088f13030e1f2c417866d30022904134844b1e960b5c3ed466d8c72120c244848711d223c442288930cda14d243bc76f0c7212242438a0f108e44b43b1937d11e638844dc86571085214602792048f9f211c9be87cf0cae20b630189b88f9f4df40f386390912121c3018a670f9e283c4dc882d2259211e2fd8603150d20ce1dd8496905b0854a3b482b83264dc4a5783690392027c10448298c062552405c4130191201e1cb91a28fdb03c40ea47e7a25a23a4422865d15011f8624284870caa15b23efc5b7039e063c98747dd88465d6a3eac485090e19542b747af8d662722389c0eb086a08b2359c117022600aa123c45305ba091a33fc2ff24a9160e08b94e28a8b069492a43458b0615141a2867f0c0e296a33fc5f70b070d1452b85450bfe2a1a2b5c59f2405158619290c28a8b15142b083451466181c52045458cbe15143dc8ec48a8b120c1a285450a5215ac3dc8fa3025212ac7e2804909f239e22b5c56b0a8a0d14359897a8ad719fc2a2c7b90cbe0d142418fa30cf219f42a284a90f86299c3628f210b8e3f5a2b0c5610ad61ebc3038a668ac319843d786490bfe19dc2cf90bf0e26160c490892b11fa4df432385611205160e3d786070b061c4c3d785ff0c0e1f52389c7130f5d1f5622b94e5150d160e4dc858314f11f4698d93d314211f3e9a189548f5f0d142b58a4f0cc21db632497890ced1c4e303876c8ac3108c2b045838b061c4a3c9d3d30bdd1c4e21e87128ee71bac1ba476d8c222552389c0ff0e25) (ReplayFast.packedGroup 6 0x162417c874102760a9c5b8408b81162d74099c43d0d9d022e0458b8311d65be45a3408b8c8610ec366400590f2030c0458005026642fc09c8361075a1cb415f834d08461184434886b218e433c24388ab0c8e1d5c2b9802704d218bc158875505dd0d863308a8b06c209a41d6c43d075909a6390834d08461164230886910d6431c88d84870c8e5ccc2b980cb086209a2243cbdb2afe310a09cc1df217e11641f983df1e5604e40d383ad890e2f6a163c455057e4d0407b843504320b1c176868b2b42014413742c7843210d407b934108365dac1764133869a42fc099843902720afc10d8027217e1164128846310d621bc436911b119e1f4c2848c43075a2fbc2c48725058e510a09ccc1f26ea3682099d0bf04360afc1a6842308c221bc43688cf0fa604cc09c80270ae6191c60883df22120b1c39283ac858f0afc10d802718221d8cab787772db20eb209cd0bf0272191c31f8c4682730f7c211846110de233c43590bf08b2448438a82c702721c941d6881508622c7209cc2bf2c96086c22a956f2b3e42cc58e413388460d34230886d0fa621bc46790bf04360afc22c8133004e09442b9864717de0eb460886f90e4a1d8c09c45738846118443590cf2236142443b413388460d34230886d0fa621bc46790bf07be04cc3238c4317de0eb437c858928861c943cd8139928655ba099c45907e60d340998138875b310c5f782998b122bca09cd1210e2a0b1c1ef842308c221bc3fa886b219e446c434885b217e086c22a8649057e55bc3bb959f0272142421890b32b4209ec1d686ed04d60a6209ccc43183e2fbc43b8589011e3f4c09d80fb144d00160618005027109e60b9802a82730d342118139087a09e4654413988461184434886b218e433ca558138870f10f444441399bae55fc654400590f2022c06188eb069a086c15f85730c8e5664002843907be118c435911b21fe35bc0138d96800b191cacc821304360afc21184612ca2448409c886910d629ac6b7871710b6446c0138fd322aa0f7cb9983571b2e0ca4ab780cd019e05dc430877719f200141c34573884630f413cd4ab07be441209cc64708461184b28912110d635bc38a911b086209b4b0d9732811719d406190bf01161fe4600408b869a42fc04591a710d621bc88d88cf242622d4395858915e6340a06bc7cf095d022e21d85290846310c4c681010e5616248d3857321a621a443796a30e2e1c6486c87f5119e0be417d813b02721d0415c808b0da2035c3f287590f59001600282788f93001446f427d800a09f23e2c0050f890036002800c8f7b00143de4685800a1a123d6c00511991c4600287c88ceb030c43c87ad0cea1c4421e843b18d91eb6323834d08b220b4b7c91a72b3210ec4378d6f22420f7c41f84310e2a5d2406587ad19f119d633a87118846118443590cf295650346ed4675887610e46008d1d0c3310d432841e182021cac39f40c390f207845d4871103c20d3443c8ba91706030c324891116ba19848c687b90e4a186433a8bb08c33165437b874111aa431c8d48bbe81872e0c1a68bb901862d1c323871d0b2218645ae953701f6528c39f461981a218620f0c8fd03c2243a3fcd3751a89078643c81e10e231ee48c697370e5e111c2168477063e0afc3888e0d24411c463c287512fed14fe223842d057e4a1c77545098c8e4e2ca988d7883c3078443c89110c9219843dc8675231a1c943dc834d0a12241c3be450998da328465781011225121e9ba8cb2848b09144be41e1869a121c43c850903c21fe43dc96f91bae5b746b7842d08ee0c7c40a83e3103e58646cb41e1888e086ca9b9759023e5be4b6e81e11add14261a68487105a21e48c687b92e6e142422587f901fa049c7008dfb0d121c44b27853f244e5be44208f0a8a130d34b9b87b9231a086c33184492a6e5d64b0a958b1c023b5400880c51c7a1a2428480d1240e14fc6ed819d2e7d2466b7c8d96905b5be469d47f9adf232a2243c879069a121c48c8bdb188603fc2c4844b231a1ee4b9b87250dca10b44168477057e1fe461a859b1c9a48848b0482d869a310c2c48bdb0cba30044168bee9233244443c49138b2a1fe2488d5372eb201d42248649231a1ee4b9b92bd085a457c23c933f074238f2243c34d187a24445ed842d231a1ee4b9b87251886197407f84872fc63004450831f057e11dc4138e0d244246ac60f4911aa6e03ec8c687b90e4a1cfca028c008e7f1c742c8918f0e7e0fe41fb90da921f23f461593751b7d1fe604886f70ff1243685c92e291fb21e406188fc921307c479c490781fa03fc6a0490381960eba47ed0bf11f9240628786eb25f523f61a68db50c861c7447e879d0ec236fa47ec59111e2233ca218ce691f74efc3e1883691db166c2ae461981fa04e43f787f1218e223c30c8a4891d75f2c33184530d39236e21986509193191c9c548c788723472283c72b0a0d22ee09888c311965adcaa941e184f6444c0f04879869a22dc43c48b98caa2efa45bc60f264522d69ba8de0915b5684a3e48a9a25a35d2453c4272edd227e43490c72afe379244dc3c52b21226632a8cae911310e464548878aae34a2441c9a3124521e65e3808d1afa109cb6e8c4b217e377caa486f91a0d21de8968c1090a3205446148478c1e2d72421c32f286d21063b18d6e905b03f4221808f2a21))) (q (ReplayFast.packedGroup 6 0x219651f841a908700ac1bf94d490830b9417486b727dd20b606f80c90c460eba415c01b001e067a414c2ef2d2114ee29d85a68fef0114bbf47f3aae2570c5e347d987be1f3ead7921287fb0ff4a3a479b866a494a3bec0f100551d3e3a786d182de16ea33ac8cb10e64c1230dc72b2fc502260dd818b011112262128224870f0124108434381f247fa01ed3ed2d390016002803d13160d0a002c343007a0e1c002834d0f725324093861b0eaa12221c3c343007a0e1c00244898ede3c2a1c3c4490cc64634b649736868700f40028343069a1224368867522621df421e838718fa0f941978431286e21acb1c8c5c8efb191c21196a308c21d8443490c7196655fc6f046758cea42fc3f946758cea2f6c0998c3c8ceb533c2118675087a32a4aa486f918b919d636786748da3122464b86d118561e6cb7c8db51b761df42208d8501fe162448680cb0c920afc218802707ca0cbc31894370fe2235c6738ab32886024c38a88ed1b591df6abf881f219e502c6df46d18da242fc6da46d1a99e3574213864b0c861c74a5588f1112636ec4819562891350741aa931b01f620a43e78489087236742c49131121a354406582bf086209ac17687152a3e52c466d4489a83a0d543e786d10c8e108c98d80fb0436115433084612d464484435886f0eae1c5488d90cf0fea4b8c06584890eda59bc04191210e2a5a8c3ab941d0cc21db435187d1132e56743be44898c8e122445446d184421b4421c87d88f9f108c1aa941d0fee5c0460f8439078e1f3c22e43538e820d4c3cc47f78fee23ac61e47f7a83a1fdc21c88eb183d1fde211941d11d6307ca5583c70fed20a63308dbb11d630ac4148db50eda181c6df48298852191c38e960329551fe66e686fb19fd1fce2118c4322322f6a3ecc6472ca25a8c3b08dda8efb1d548878107078e354233ac6750c7e190c6ed4343868600f4002877d069a1f64093861b21c51f6633087d90c8e507422b931b07024484b5187152c2a562c06290fd0ea91f6660091a70f9f21ac86792ef188d1f1e1e391cc8efb0d0c615877d0f373574b738dbe8efb0d34694879b192e1df46dd479b868630ac1a696f91b6a00f43308457263610c401e8649068630ac21486471a5248742bb8dbb2c2a562c39580c521ee434a3bed1a90e56162441188cf15e6339a1a1c03d000a533c3b78755064e3df201ec34308b200f23aac7630ec235e21a1c34d007a0d0c3aa8cb7087a108c44f84608eab0d0c01e95ed000a0d343668c4b011a44c46be46cd81c20d521a1c77d0eaa00f41a68639084600142cb86cd2ece0e1c5ed8caf124e230c465911b219e21cc1ab980108c605d43ab834318fa10c4be9477d8eaa00f41a690bf0c72108c2cb976719522264bb74755abda1eecb6d46d19232307a366c34d0b2e108c31c8953234a195462197510b8e378233ac1071add121e251855a870310ec46340e1886a4a32061c0e1228100f606183d1069a00f40468d7d0ec60c7c134c76f1ef900f6002834d085a0c7c134803d050e165c31c8381102a230c098866f0cae32ba1c0c63917b6394c43b4287863e3c5a01ec31f057e10b42238005069a086c99b94050fb6165c20d8f7506aa592c2d3801301ea56fc19c91390ea600f2134c31f069a42fc2cb907083631c4434241ada2364312061c0c3000a0f44243834d035a018c1a6808d1afa1d8c2138cb71a9203f422190bf1896204cb0e88e911de23cc0ba90c710ae42ec11c92e3034a032c0d883e7041506c62168d491b4a0e0419583c1056e0d2413082e508e60a1c68341ad83ce0d3421690bf04d206b43018cb2835b06b41f385970c72195c2ab866f1186433c421882a835b165c31c86570aae180c33789f71a3a230c2208a832236433cbb281b1035a204c3e4461b920e31b40808cae890f0d342248487011a35f433496152282312cb738de6890f112400286692636562cb0a8011018a10b424382e505d61f6ca2344878436112498d86692b160314b0a9141085a106c92a81bb01f6583cadb848707d211ccb88925a890f0d342cb84870c36020c33a85099eba14249b746758c06340a30dc13b0fe21fcc3fa90cf107a231445581311b3a33fc6a087950f225912243cc01183e1f1c5f743d1ae26370a1d6c2cb05aa106a0c8c6570fb25ffa061c005069a030c1d6844b03221b341e8848700c6186c33a46cd83221f6c3b784871efa19d430d8e4487a3064423984870cea186c0468d7d07ae0f4233accb7195232cc31c85728c3718e42ab8d3b1a8a15ce37c871d1051121e6838cc30aae31721d6c449000a0d340c8960f0cd256dc2d38f751f763d8c23984711f0e0eb4243829d054a3d347d885098d7a38b2243ccf92df22fba1d6d25503761124334911d2636583c10d81390c2a28fcb0a841b2eda4f64b8883a78d261a64a6543618326082a134cc010aae2f6a0c8c5972cad04e60c880f12ed9030e6e18d291b6a221cb7c8c971856115c10d8669086a43e486a91a31b7e361407d8615087e1cfc6ae8725084e5084195956f2ede23d41d3861b2bca2192045c0fd0ef90016002887901860d34211813901162d7421e846110d2431cabf8bbe8117086c0458bb9217e2d1c1348439173a444c8988b9084d3022c5dc90bf168e191cb518761178504e61a68b83177e04048d3886f119e1fd443490d90e56) (q (ReplayFast.packedGroup 6 0x26ec155829d203526ee83382a1201d26e638f8938936f39e4b008ed493670c7c15f842d289244e24b6c5ef0bda130c4b649af9f623e1c1528f6283c7078c72a81f91ccd1296252899a934b1a1c99749a38c5e1e924cfd3d32fad20c610e883093374fc41744999820232b24c6d169045925fe5b08191169525de9499721033d249e17586c305c922160378ee0905b466438f47a5adea106a2c7c02b0efa0322131c2c1105908d689487a4838b13e42768ea8823b0474442823523b207142c7898d1c52199413194d2846b047411a88858c062c4a11ac11d046a165c31c88c7124e230c46290cf119e180c693872b185222ac3c88740910704344a9458fa3b219ac08e858f2b111f2e4f890b48ceb19d44cc8c928ceb03fc0808c628617143c0248516823b47643e59715023a1f2c8ec81c51c5219d44418263a2aa14a415f84310d4a09b439082e712720bb40718f5909a238a419d85cd06160c1c9838f6d098a3ebc8f98885228e460c9d182631f46090c9849770927310c4886491f83b2074447e48838cd65304b7747cb91064df408e87cb123d220e08e91d9235a220a495c92529c217bc2f68979098a130c47e871f01ea128cb1d48bba47e46ca441c3f31f26546c4958ada8ceb047433587bb0cd6169c4918fba8a0f1bac36f851687fb12a43628a22823f1e9c1fe411d8cd60474283863b1106165c4a888cb10e61eec8d6972a823b141c49c863b124e230c88d9733019619d40e2866b057e086c218931b0136047c08e8031117524e633586750a0e10840e2931b1272165c07d88a92532034485c4675a9da141c21089770ce925ee0ea925492ef19ac0e285070c7621ac88d9733019610c43dd925b235e1dfc19389768ceb118421c843b0c06346a283c2351346141c4d2860317b1141e33a81c50cd6141c49cc453057e086c218931b013609ec08f811d05ba00c407a88bbaa5a0b92283c9a3046a180c2838bfe8ceb268c3358587127112f63018bd92ffe2ffa1feca8b06f9071611a86750c7207145788ab10fce2c420e2c675046a266c4cf81c507fa230c465911b10e65abc4bf43fd846a19d44d783fc838b08d433a83fd0caa266c4cf8667097a07144d788c11186232c8a6911b10e65abc4bd931b01f622ea4d7c6392169267e3018ab8933b50848a290b4933719d43018af8917716144cf43fd956e2ca457b96af223621ac97e83fd2d9919d645d8675118e266c31d84cd124d253e3018c28917719d43018d5a8ceb165c11a88bb133a26bc31d88830cea253a4d7c63b1106108463c89271186232c88d8873216200940ba8c7118f63fa45a78e0513530ee4231499d935226bc1e9846310d2431cb20899c935f60145eb49a9981a2f344d2c6392ebd22ee4cd89a51176266c31d89a5124e230c88d88cb10e623048a686550842199c98d80fb004a26a40e2899f1357180c6a749a9a9da353c7f48b86933f1e0cb30899f0bdd269633589a5133618ec30b96e70ec620cc6cd49a58c0635ca4cdc9a3133626924d3c7830765269611a8603181d268e11a89a18c0631024cfc725096615d233ac675124d26765e68bd7133753148a2813092a3249c4a8866e933303f46924997a3fe265607a88fc932317b42f481c925e5263e9d982e8931b165c33585a9137d26261fa8f92809b013490044bd833a24a4a7683ef097a3c424c1d4ed07de12f47c948f7809223da4bfcb1315f225d4567497d837e072443c8a3f13b525ee5898ab9004a2c1a272c4e512f6135c4fe497b9f4e13c473544e59f2a3e642728e6892f30874ad6496d8b6a1c7a4acc04900a608224a2c421103523f647e80e3005524a654a8ab9154a05f457c49238b0a16345904235928a08d23e5c60316262bac0118b288777108c3e542358cd625641dd90bf0b4e25b44948923046a003c26280a30683145c1a0851092474dc433286210bd6131449149779c0249bc4a3c2c305d524a69b881c912450eee4ac937d128e18e449483ba81370afc04d4975887a5b324b6c9472dd50eee1dd8ac692d71a1c2584969aa0a2a7a4b2c3df15fd258e3bd89550672588c1be495d8caa5f8a4acc94712392556343868b0d120ce48db49538cae577a2abccc10aae316a4a1c0fd01fe34fa387c70f127f031c29344bd928612f449f49518cae253e3018cac929b38043da4943897a250a4a4c1d903a200aa4a3d0bf0cd6165c49c49458cd6185a4a1c3df07a62e1a4a0c8e3076d24fe5ca83d91a9524ee3b187611ab524e63dd9588926f0f3466a493386721a4c92e49318c062c8a495c3c315390eee5678ac507762b0a494c6031626601457c4235886a064c9b88234924b18849bb49238efa52ba490cacf25de2b1a48fc603159d2476301860f1549246e20b953e876f0cbc1db471f8e421c7c12c48fd91fa00aa48cc3ff12274d7428a49118e421284b1d490f84d60dca486d4df11b250d48414907947e03223f6c0df0fd9240e85280450a2913ee22984fa91fb28fc91848ed84e25b5a46fc6230191233606f8879839221e211ac2350efb037c3be48c78c0636e245ac60f0c062ef2454c6031ba90ebe21a86210b6e0ebc11880f1033d227e209911d147d2266333845321aa468c0e782dc8b1f161c2c78db0892f180c64a43bb87761da424b4889a8b6531c48248879c725b0a43cc1bf005521de0df818b0415) (ReplayFast.packedGroup 6 0x18dc30185791182230c422911b219e4b8c1ab912d1156034c0b081890eb220142d9454d8df2523229dc1d523450b2692a81cf0cce115c0cb94ed086a1eec41441978cce1f7c0cb80e501b21acc0ea8248832f199c3ef81970f5e075435982c8891b03ec37441978866065c11643378c1e2ed2164d0d50826237cacb41bf8a4a0b2207acf891f0e1cdc7c64033823a00cca02811d0066153453e811d006615341439535088e0c7c15f842d0cca03d419b83a523b626cc071969110f21e9c0df85b50bd903d607a811d085a00cc143831f057e19ac01e85a7124647947db41ad8e4a1cea0ccd0cf035900ce0cc811d0a9a54d407a842d0cca112c3d987b500660c6c34482c32b7652ec9f2848d0a76090c009826f1eb11a5e1018e60891b2b5457087d5157d066608e844b0cca1534a9a812701ea10b424681990d2e244448e92110e021af435b86b911ca142405180a90a0a23f44be91e691cb11cc1f488e4923b047407a854d2a6a199424681990d2e24442258127085a247423a936f137a0b2c16b80a3015248c447e88791062082a48ec47307d21dbc4724911889619ac2d389231262244490887010d6e560a488c9af08e63dd20ccc66b0e0a53042d481990dfa3ec2472d1e51ef922ee2228a8e806719948d68032912f4e4c970839d0bdd1e961568fee8aaf0124258454d81ea2472246c60315c506b6a1e81ac87235c44432419995d22c643ea8ac88323155c39840f5823a0664a02854d033203d40c889bf2a2a551c1c8419181ea0474a9a92e7209103d63d284d1023a0664246842d032254d4093889700b6083c16b82df01ea25f244bc52907ce26fc02d8ec305ae152444b4191833222ec4df85770c72064245dc7a509a204740cc848d0a5210b433584492092165c7dd84790892199c10d842d2c2a468ca7694b901720fc4ab293912316225ebb8957a8f4b165c33585a90f4920a63d989630f691e960cc8fba8dd31954a1845f3947e0b9200ac44b0029155e16195ee8a9f11148cc454d8332457c08e453ba97638a4907448d833219ac2d389be8637380418d41bf857e1e9c19c85ed0c5e106a0ccc11d037e066429d83372a6a0c7c15f842d091a5f1c03b91ff124e047c482448d837e04740cc853b066e0c441439535088e0afc21686650f4e0e944d980e310f217b431787a507ce0eca19bc92d2322111c18f842d0a9a0f9c14694b7066e0cd44ca848c8a9b0c7c2239191125a1ba415f854d0e3e16d4b0992a5039212f22a6c31f232224b41438447057e10b489c82e701ea038c43c9613254a09bc00d84bd0c5e255225ec6650f4e17ca18cc31f125a0a3418c404d863e0afc216804c833304740df831f1c1a04740df831f0a9a14ec33296610f061cbc8618447085a3bac44390bf29da0ddc15f85cd0136466425e8a7325d20bbc38f84d1074a1284493969d03325a548ff8577226e131431c973912a2230c86795ab13f65de42488f148a9b14ec08e81bf063e3834216831f088e3bac2a682bf0a9e55cc1ad95a10e4220a4172454f87e23baa2a6c2bf0436226407a95a307e114ee08e81bf0b2e19ac2d3831f1ee912f6775831f057e10b4910853f14e64ba42f793d32f8d0a4e3b08c7a837f04741499535024e27544f68577085a19ac332844b0b4e42fc29d84750c72254446088c3218e446c0df84bd0a0627e225ec20902ea12f20dfc1c9037e080c47e80f51d8d14ee34b844b2a6a15dc23986390722254446088c3218e446c85f86650a1212f405180a902ea5c7c47e43918c06155a1a3c10118b10a4e08e842d05260d1c09388970f0e086c33384492c2a277c44f95a308e90d1e149811d085a14ec2228475209227b433585a70aee275433296610f064f3c4bf834727260e441ce86e90be6239439843479256076448f80f51d8e14341a391c48a77047482489ed0cd6169c85f82930aee275421686650896222423a83f112fe153c45d8a8b120a0df4390826d238a14ec174854d01ea25e4948819b282122ee3d393cf1255153e33285a7217e4d8c76397390a9e4844380826d0d7222eca0841918c1e0642472c62f2c450a4e4f689d5023a19ac239846b13ee239409392e70cce4474a7682930a1123962d3846b08e6412448886650f0659844ff88e5001e27624ffc7830cca14241d981d913fd24462d3846b08e6199444485090a0614349b1891105ae26f24bfc63912fd27fe2868347137927f659b96f916d51a5e9c98ec30a7b072c34b453b8b4e14ec29e82e88323180cb5a8191170127ee59b940b16dd24462f785eb1222047a4fcc0a3015217ac2db88fc93ef183cb1249f38d6e5af24f8c61f249127b62cb811d1eea11cc7c387970f2a1e3c7d88fb7252200024f5c41702e628fa4f4c6210c3e17aa4a3d26f128d25fe307897e93cf1994b3049e38a2e144435d91d693c31aec93649df889254d4a7683f108e9275633585a913a9276e1f496c093ab27542cb8f7493b34e4c761891f0bdd275608e866b08e61c142d485971f0e1e5c7d849d3858203224a3c9470e6112f61ab84bc93a344b45f949cb85d6249c39149c9a2de4fdc1d941dba47e03e40ed464f8cce086cab7864f1e4d271e2a482e893871e9c2f7404da272013417341dbadda076a4e0d00b20a60a847f749bf8b2e3eea4ded1b5137a0a94b4249bd9e9e0a747b249bb9e9a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x19441288b4d153243fc30c8b3884a304cc21194ab11ea21cc1289639152d094615f8423295623d443988f3217643fc2318251004e10c413f82191669194621194ab11ea21cc8d386510d3a25f45bb469d884652ac47990bb0e3a190c475912108722a7487f8b3c8ca325f45a845bf8c8610f4890457197562e8c321871d0b7e2cfcbdd96f911d223c454f914d1126233c3288b5308ae4ffc4738b7901f62e94395851d0af651a439d857109261bc425984d72e8e2e82328cba30c8610a4bdd88f32176088c478889311d21c741098ba50cba14742bd9469108a17045d345bfa89e2e8c38e8643153e10d42df865116a61a745bc80fd0e7e1c944f380052ab6207c867879d0ec22e9a34ec4350b22086438e82bf135e2e24b7488f1119e23122dfc6610b7e2d4c22b869d11cd16fe54f8b95088216fc8639619174916fe10a85910e3a190c44888e90f3a2e9432e851d2afe51a440f87fb0b7e2e9a503d7b7175512e63018db2896f12dc25c81b0915b22b420b95e2940b1634bb349ff886209fa042c43b010927ee33484572b1927e616080271c7927de216894107c64cd247fc2cb11fd25468898e2912a21eea4a0c43104fe0b04228832f0436588c136826b05620c14ab7894125551bfe19286fe93db0c1492a49d98dca22b24eac2c5135d26fe418819e851f0a3cbe34695889203ac9f983252eda187c37f911d2326468a317c11b2c425eb21d5c869218e26fa08ec0330c72183cbef862f07562e8c08e869528ba2d5a4dfd641176926de21c843d190926c62c28c38875700cc08e83ab0c5e18e43078b43023a1a545ab8657064610b4bef897f90a219ba4bec4390d9d18be019862f0cce296408e462f8c5e00ca498c4232edd18be4be80330c5e183c08e83ab166a2d6421683230e3a547c70688f111263baca1d893101963bac47283f09263026c15f845513ce29cc8cc8335023223f649882ee8c5f18bc01948c5a8862d9a317c11d0c1e25fc31b8657023a5f7c33788c5119e230c1d58323136e26c48af88fd08aa09ec44782bf0646239406580e7052a386408c87250e5e24b48cb92a5097a18bcab9871528764c9c39d49b18c6e195c33788c3085a26c24dbc6372fbe19bc461842d023a25444d8c815114e2cea4d7c44d23e126a621a80eb064210143918435057e03ac4934995822a0464015491d8842265448e94f5102207ccb2c4995a162108448e81f929e925f6335897d023925fe335897d8f760c847c0497b87ea3e4c4b1c68d07aa48b21d5c323057e0eac4aec0eb11c905f60d3844102f925461f188fc89831c742604931852a249a400c32513bd193e824844b0cca468c0e786b3085a0c942d989df04d60b944cd88010d0e251c3274883a00e38e48024805864a24aa1d5c42f01d626c41d5976c823b04740194161a73226da08ec161023a183c5be411d8c72058408e88050c1e2d5c5da90b51186412422486672346073c35990cf298a2e340cb832504d60e545a148058886183cbef888317691ba62c28ca482c31634019811d064a0474374893102c210bc40289458c0631aa374c1610b9a183c3744161823a0c940b045798e3a510a0b0c11d02c210bc2bc8805832e277a2bcc9312d690586498811d02c2412407d88b50caa15e439588c1229a25720b0c5cd0c1e2cd40b08804926324c448fc60f123d24c631b86570cde230486391a9116924ae1f886fe8dd31ba45bf49238c1e18343018bae923f180c5c0458f947e163a1a2c3c3068915162208544877f080c1df491d8c76477a2bcc6370af1237e2cb88de912f225c761436586ca5a3a1b0c3e906c1246e218891a84a31164128448b889e122a488c033000923f618f91fa91cb3bac15f8447063e383421695a291bf195ca7343798e160de2414c43d2a3912460f384908fbf10ec21e8c66866f009459a411d8fbe0cdc2c2811c8fbf163408e417d82fa4782246c5850b1a36c217bc8730de50476246811d05ee183c32b86390cde232c439972707ba2d8217bc48d023a0bdc12f833685ef183c17b848d023a10f432b86370cde2304863823d034a18dc33788cb10e65b345ba86370cde232c43987df0f0611444d4939a8fbf19bc46588730fba2dda17bc48d023a18dcb05810d0cae19bc46588732c722db208ec11d05ee183c5ab42f7823a0bdc3078b4c810b1c7404242f7891a199408e85cd0fbe5984414872506ee183c31b866f119621cc46288cf1182453486c843b16b21474a2b856d103658e437b83f92ef20bda3efc7df10531954402c60f16b11f7e31b860f0fbd200616082c30a4d1f7e33788cb10e61f745a847b3900200320ccc43107e60662246c48d0c1e2de2246c11d0c1e12323acc8c5119e1d0437c8c5289b3195432b8c92891b2e8c5d28b530c6e110c44142c986e61c54aa0411d823a0b2424686391a6e195433788c3219e5c6a246c11d0592183c5da86390caa108c40d411d8592047445a86370caa15e4460914d091a232c43988c3219e173426c86e92f765e945fa46e982c22ce226cc60f0c6e19542bc88c1229a123446588730fba251459e411d843619ac08e42c989b218e432a82c91a4619bc46288cf2f7e3382164c639059116ce07380db12f5123633396611d1e1c9424642c98caa19ac3dd91af0af21c94460914d2c561ba208ec2c902390586109851d0caa) (ReplayFast.packedGroup 6 0x121e22b8459043619ac3dd91af24b61b9421888ad063703bc218925b235e1b9422b877b0e3e0c6c4a38689058649540438a631272179c4f184af26e503a62ce81170d6603a424348b98ca622e253bc2c1246129ce32a881b8b0a206a538c5fb000929b62fd89108da71b4c6204a6b82ea4d02529c443289509e6052820504f106c619281b084e34c744f141b184e2357c0d890bf185a5b9c6e045c99f9e46f22dfc1bd2dbd09c62df83211a2e17245318d770e564c6c07d9255034a021c0d890bf1826191c21d8cd3234e4484434871521b20d149b982f91aa64d74138960f07ea3d723f0c43d234e21a443590c7047e1f8411e45c98b7e0c8452945bf836242fc51485bf0642118c435911b219e50845368a6b08761722536c8c9189129ae2df846310d6433ca108869064249540d28a6b2c1e4c6c07d8d051a8e0d146d14a6bab2a2d222e4d5a72c1e2e122dfc3212be206c419090bf083e118443590cf2842446c43490d9218e14a4096970b0b9216fca8f88ab25c60d5c38b87190eba00dc0bc833d10c202f406a87e50f7a1eb43df82810e520be40848cb48b7f300c2df8bdc820b041403086a08d5718fc35545718ae23a147fd82a71fc9299e009800f03c9298e0a3931a8ae315c415082ad1d2115c6811829f1d7d06c619281b0855715c453182ab053a407a531cff9054a3f8a2b8d0731fe60a8480941c594c607142b84a6389ce13cc27a8eaa92f701d48ca8e46836306c40f387bb12f5297e78681f11ca9296e75c84e11d610046008800f1c69295e008952094ab029c050802a94a735dc68b8d5f004631fa528ce452101293e0b391ec949752e4ac28152948b039cabc4a4382824c6a520d3bd048928f6000878b1e3128ce0f38a328c9f4dfc3274a3b88764b7a1b1c20f06c6082219fc325266d092617f86210c3e468c1248411022e1acc19f81729473334c1958cdc946f0f847c64a359ea646f47a74a338c021fca44dc439113528c62c097c88a034f3c2804a2b820a040c6a14a2987a6559a3d8c58b2e2d1ebe20b83332fb91d1628e895e8b7f46a462241b182c206c42df8cab0d63163c512462f87860d1451845cf86420afc80445bf9b6e173c6cc862f1ae254bc2188c3f0b7e0c8447283c319f518be2e78d991b6e10f43178d3d1452565461f462f9b6e5c246ee45cf9b6e10f42df82bf06424024aed869d2d461d8c6b845bf9b6e34f40118dd88b1f0c8415f862e838303ac35987af0382163a13bc321057e101417296c502a106c60b085bf0c861c746de851d0af633a40d88d2b057e0c84bde9009193230b4b85865d19d237c43dd86f92a3e23a447788f1108a1f4c467873b0e4a52041cc97150f6204646e186ed0b9e4f046af41b1948e1cac519816319324df4b078dc31b0e19641398a2a82c71cac2bd851d0e3a190c10a865d08865f8ca56889d11420fe415c82bb111e433c3fd8827109e14dca34945504820be401d86b10e8a058c13a82770361186e30d91732dd128ce07d810d263632622dfc1610e3a16fa518c869239928ae17c93f90c3518be3b284530c5d28963dd8a248b7f28acbde85bf18be32c421194ab0af652c2515c7bb144a16fc6378c5f0846190c21d83dd224528a621a952f135209fc075869927b208b2513c09f0055289633484572d95288e086861a944306941074a1d87a6473250dc18d032a00aa50bc7051eed173e1eb87630df2173c3cc47b3a24a23822a2c3c70a89095e3d9818884ab095412b886094230fc405b4a0f8e3a5ba432196a0941b109c2148b3a941702fc09546ab8b5a1aaa503c26b005527f61ee845c935f0f1c887497d8e1e55ba4afc65929b114ee333853a91cb5bdcb9348c5874a548a0c7c43329fe063c1b482328f934644b4883a513651c2e15887b68d1f0cbc1b9465180021e243c58fc08c9f4ef41764571a11613bc75c4479a2f60dd4b7d42518dce45bc18b424397360f1c5d2416182c22eec1218aa9011a2e4cb7488f1119e164438e944316e5090e1218251085a03ac1168161178a0c945dd871d0ec211e47258f7c88f3257c3b78fc8848705845dd871d04a22d24b7c8aa9064a3834bdd88ef10ae23a48a68e87019610a423c8b8504862d7c98d864f178203ec5e386590c35090e214871d1d0e032cb7c8aa9064a5eec47788571c1a090c23cc44b085a11d41dc82bf013623941728329143a2e4a1d5c76307ae40ba121cb850a662f020b0c2510f72090ca0c816116ae10b4224940516fa11e4bac953716d64634b9b88e307423db41398b9882c31ee4a5f823715464634a028b7d01fa3bfc77c8fdb2a720582121d4bf0e3a1ee47e68e29283210b48c6844b28461c2c23c82d9059e1c8ca3f8f590d6e090c4fe8a9684a315c41288bbb140e23d443991a7170a093c5548a5d2f7a2d7a128c57104a20eac3478b5727fe2df48d3865110d51a3e21e944f1686191c3478bb68e7f057c3e4469d864259fa1d5c57104a204cc1d58423295623d443991a72c722d821d5c42327fe52ac47a88732c722d2a128c42304a20eac5be869d234d194621186508757094439f8aa307562d5c10d88eb22262d0c8988b8c8757108c21e83aa8e7f094439f4199864e066239fc423173210e4230869d90d61946867940d176d0eae1d5846084ff086421a809a84a3108ca5588f311ea42ec43991a70266)) (q (ReplayFast.packedGroup 6 0x37524cecd39133a34da4a7c657090e097c4988d6a810b17d49f98635217e173ca9781c1129e2d1c0428944929f121c0428c768beb253c2fa98050c7217d420f8b4d0cd628945e58a7317ad2d3631c858f17ae2d2e78d90b48cab433cbdb45f58bea1954456cc0d0b0a525232ac5f50caa1cfe2fd87528cab046445694948beb2cd45e686550e7e17d232ac42302322f5432a976e968f1f7c0834a3186421994a408a310f4e039c06d88790bd92d0e06d82bf06422a6c9b8829510f2027c74190c094630544be1815693ab0f944ea47b18c7a1ec2327d3bf0c9d196632c8a3084cb00641324311862252e2463c11d118d287620f8a1c9537039c54d473f8b9a1cfa0c3c42f030d1d963b295ea867f10b419f4a95890e345a45bc33b15291d4e19d88b682e305c43a94a7781c629da443c455110d2cde21097f29207240c0cf498d886a2632132c02104c9043e20f810e966b163c0744b338a225f8428c4b2f8e021462592cb2518e929fe53f82108beb2f6c2fa8bd8950301dc5404b2597a65b9c64f41e5a43e083c0b381e4899b133433742078342081a40ed0c710d229722bfc57f1a4246a440e94c48aff18ec2bf8b24965718346044b258c1a3482590c58d2f5115fe221810d0afe254a58ec7cb1b712c5624387cb1ab12c260d0821d25b5070e0e196a895ff0f4c2318afba75221aa576c3d728591c4e6f08d450e2636fa3b4c7692d452b96293960c95bb1be45714adb8df22f22549c8e911e6431c85d8a9295a3446c1114aa58b2652ca549c23d0447431c10a823f04aa088a546ce0d0aa11c9eb1c8c568aeb1c9c2ba46558caa2f5a2c3c58701fe254a540d2a524ba1b8c28b49d5865e407450d8951843e27523d7c367249d1a461628a1a80670cec54a866b12a200ca19bc3c311c900ce19d8a9500660c8430782bf08aa046408e97df11720cdc4d486910e5a56fa19bca810f5e183c5498aa50cde230446590c710e62a3419b954b2c722d92540c11d15021ebe019833b152a25743078639064210c45498119023a5f7c45c866f1182230c86390cf0f5e5ac4aa58b3d2f762e623d7c815168d0cde19b8b50806700ccab8411988aa09ec21883210232383404d411988620afc19080ef01ba2a6c1758927023200aa291c3f31179037616281150a460374064411982321eba376d2a52cf21bb42f74abb8e5e1dfc4824aada3b649fa41ad1f91069154e2a982ec954f1c7429b4aa58c7618dc5a14a9da77a2a723d2d0530f4a3a8254ec05306e52a4e5498a9c954719a4a294a9d86762a54bde891086230c44b2495b095370c8415f84312a052a6603e84829307260c55b4a97861e08b254ac8b715271734ab848bb885622ea548cf391e5611cc7944a8fa17e2f42546cb532a962e5245bc01d0e7e24441929241116d127e13983cb0df2127a39fc01d0e7e2a3424386390f9622d2546c01d0e7e2682543d40d194d289e0528a268e7f1cfc0194a83911259da53fc397041d268607496b4918f183c5dc4163821a058a12bc0ef05d100762438a7f01d2244400e88c70886195c12f89a10c762474210899308c221a443590c7223608fc8579733020604240af80370c06095a4d0c25f1341231e2438a830c761f2c4634a838faa309a12bca7504ad29fe07484871222007424b860317b2211e3898cac803b211c32b8a7f003a54bc540c60f17722ea4a9988cb10e658e45b8484794fe54bc4234a7faa5e007408e4a718b0a324a243c4870c06344a0f7c0ab03dd247e2bb8156890f247c243873f14d926c60c9821907d210ac222832f2f2a0eb499a473f864a4902111c0610e7e088a243c0e9123e26c44a28603090e34fa4d8d52f14d9251e50d821092731be415a44878b0a180c69397a917fd09ae3de938081d3121c335826b14da115c334893926fa583c98d9255223a120c08981bb05fe02940748947064a10b414a815b0636168c28a84a580aa12924a3d37d128d03a649c8a6d24aa4c6c08982ff014a06ec3348457223a4df4241826b01d217ec3068d6681d319a422b931b0b3a03a42518e390a25251e2fd8d5c927309ac49c8a6d2ae220062168800927309ac24389238c1e2e22140c28105f1022633484570436038421a808921f24474af9889f072208b420d956f279e4f623a9c7530671206ebc88f4684d7115c135881b13620c943ed448389064c74ab7481b84d64df4538464d8e2a24e2135c64d04d655c218dc66908ae49d440d956e84d710c498d811308ae047418d85b3128e14ec192826b148a0b943908417023e55bc9e7876b06e601140ad859d1245251e3358947023929e637d874093f34dd46dc4983a6ea2ca240dd21125291936334845704364954ac5803313f1061e3269311030e08ca243ca6d090e206c4c1937d2c1e34546848d110ca629e40e08bf294f3161421c863b2e85260e243881b0c1e2dd240dc4590cd62894243881b0c1e29e45c6481b930619a42438a6d08b2086c3358a7f1526193492a87bb1036059c8d7925b0dca4f3ca79873094ff183c59d481b88b219ac3dd881a9307121c389843b171e575c6b9481b88b2260a389c655084218ec40d41c18e264fcc070818b0c46070253cc481171d26c63358a24890f29b422c866b144a121a456c58d1361121e243811d08ae116410d866b0f7646bc92d86e5086222b24a3c7bb0635) (q (ReplayFast.packedGroup 6 0xc8400e82210cd60bfc216833f280e0a1c2238637091212343328abb1346221cadf8a310e5a1e9c08a91bb15c9123632b84292ede17ec6b74489810a0bfc00e8637085a040c01e83210c761ba424488a885ff040c32b803d010a0c8431d82ff092e10c408c848d12fd125e33587bb05fe040c01e801d0c06125c2ce876f127636e42c290a8892f195c24684cd0982355a17fc1030cae00f40428321003a02ac210843d166e0f1c1ee849705fe0464bb78cd885ff00f400e80ab02060214190843d166e0f1c17f89aa892f00f400e80ab02060214190843d166e0f741dc8657100e07aa081c085092e0a1c2c78103010a0c8424b801d0b1e3bac1dc8637067e10b415f803d094a163419586030ada329a24bc0850b1e125c2bf80850b1e0c8401e810308621a742c696f7004916363018c888aff02142c78497226200f20d1c425118655844654085810a121c0d184430cae00f400e80ab0afe0c9422586370fb610a42c6810d2ede35aa2c6c6570c7608fc4a9881f0aee446caf3815a8aff02140d1803d0e7e121c31d8603162a110c210846110d2431c8d48d72834702142438b35003a02ac01e863b0c1a0c9422586370b1a1f6c63b8c790e3a1cac21490d28207180c63d4085807a068c00e857f010a0c9419f863702061ba46c98cf50ec609cc37c8f7d1eee49947ad46e98cae1094bb741038c761f2a042c1a30afe110c01e8603084a18ec0968b1d07a60214ba489930212040c086818302f229d43de8b212701133632b863b091a13322bfc01d034600f432b84250afe18dc374976f1a6d1ba631d87e68aff068c01e86031a4e261c69f42ff887a15fa0d1c01d0c1a18dc192842d089611d41dc833f007a109405582ff0b1a068c25287c12ae9068e00e860d05fe18dc01e842518d2068c6334637864a03bc0f744a5990e51c465642ff864a10b419f80ab263649549be811306360bfc54c851501ce128c252460d807a18ec2fd860d128a18dc6498a710e561d6485a4637807a17ec30689450c06211a306c03d26fa180c389458d8aee16340ad80ef0dd115fe1e98b36870b0fb4108427785fe391a00ec60d003a0c8401e863b070a10b414382771ac6122640a978a84ef0e141438321085a09dc32b803d0c76204c40a88f3118642ec33784890aee032c0ad80a513650eee3d385ec870b09dc190803d0c760e141dd8da91aaa42d421888508777195c01e863b03ce108421e860307762a4c86388ab215e1e543d98222870b09dc01e863b300a1f9c6d442778b1e0c8401e863b193a42d446190cf102620542188c74810b195c21e8084803b09dc01e860d025a00742bf83250cae00f431d86031a62110c40988e911e6431c85d8895047e122433780fb0196247a00ec3850c6e00746aa4637890e195c2fd875314121f822bfc4870c7617ec2bf4385b00a0e122bfc7530f96358a25ccad110d50e162bf8da884ef183413b8325085a0cfc22584750e0a0e14aea8c54870b0ee401e8b35263649549be8117232612e440988e911de216c41e85fb1b1e33c4195838484ef183413b8b3518ea00762fd801c84ef18343358a25191e09dc63245f58f4e264226cc2731112401225cc5fb1a6509de21d8afb2d9902161e9959a807b021421683250cd600f4148949b01d654bc116813902a2056c0c585a3201228fc03c891913362104b4b82e8835b0c948a98413201100f6042833f04ee12e42c6803d298a1c7447888cf28862f8a01ec4b90c6e09dc042832b078200f43b194c50bf6511447488ef02ea453442d883d070a17d432b8a2317d500f613b83c1065612e431b8529067606b4042833f085a0c944e884270ec617ec38e88e9180208d4a9a860d04c22f2c5fc8215088202ac5ef888910c23fb415b803c8973021419f832509b212e413b8085085a0c94195843f078218e42138763298a17eca2288e911de05d442d883d10ae5284130838517d217d407782152d4a0b921c2c43f0df209cc1598385010651922facbc92a6a2fba25cc1ad010a0c945fd80ef03de5cb213bc1ad010a0cfc192848704ee112c3ed8c0517c21c7437c85fb04e630444448665110509de042832508961f6c60580ef03de2caa0d6c085067e10b419282bf1dd6173c22383b9097209dc0d68c1b0ada3834a6141ad84ee12e4042842d067e3bac1dc85cf057e0c9419585fb0ada16342238beb1886531438e86f9157623c4adf88cf035915b631b84270ec6531438e823511e20984449941305c909de042833f0b9e0c9413b84d9983203bc30681ef182d09de25c84d9010a173c22082770c722d2c61c4277885a173c143832501de07bc13b8aa501f65d9226cc085085a0cfc77583b90b9e163c14383250c722f3c5e484270ec653142fd860d28c223bc5ed8bd302ea215c55d866501560824b798887232e098473e44b9810a10b419f8eeb280a111c2e7858f050e0afc1928bcd17c2303431c86570df2161425c8c0b0e3a1474706841b02e217ec6088abb0cca56fc44387250f4e1cec4b088d511ae4534447856d28d212cc2498515165512e62e7833f050e10b415f832501de44e40f7827705ca3024382899f2d8a4d7427240858bea07049f9952f0b9e42fc31a808509b2195c58a88a7097113666398c9109b2229a042c5f527e618d485f85cf2a5e02144a7841f140a10f44ce825f0ed2) (ReplayFast.packedGroup 6 0xa342d283ed10850a363c1963f0b490a0e0d1801d15fa1d8c04480050c2e2c2c58b90bf164e190c4194155803a4162005c01d152a34f468f86430015044600e8062811304440aa82870111093e00e86f919b9055608894cf034604c2088c155297e42fc0884235af6e43443a1411182aa0224475823505060bd432d843d049e04443678d6a849f2bdc5618af515f2108c28e828c846b08d4a5f8154846b055411a824f01120d2c2fb839b11d60d221cdc0890d9a2b3a1a5c089046e0d2c1a48b070ad2217486790bf2dd22c8a1a5c43d0fd5093e0aa85f7049e2c4a147c643222908d6147823502aa0224a0e83498ec60f4c3258219086a42fc04d8231065205d42fb9703288a214c32190c71baa5904653428f846a093c0aa428d8cb60854355424fa17a42fc2fb80cb1b66283c6dc423582aa1984044844d0c96173410c8435057e0a1485e90bf01c2026c11891990032006c14685bb0456149c9dc8689222e1e341d18e2d04de0e6c0368e7b0bee2b8a0aac01d02aa17dc6bd4155803a08d40448155085e111c10c82bf217e04e43668eeb280a0c7c4d983b908360ca40b882231c8a109c39687ab277218cc31a87a111de215c1a4826105ce43d44aa801b23b6584a11ac08914fa05563b190bf003a1eec0318b270e3a2cb42d3857b214d022604494bf02aa022412785cd299e342c11a8c61087a533c85f86cf1a1d093e04494bf0112173411a808902aa093c1478423299e046c17ac5f718f50a3e04481550507533c2fb8d5a849f0224a6781550bee2be2044c01d02aa022454a808d15dd0226127925526361854044424f803a05542fb824f1af632d45988da3268603f46ee88030b221c7441188cf28863412046c01d0119093e00e85f702aa093c4d88d7a849f00742fb8155049e023412fc01d1661093e00e8d5f003a108c57e811b18fd055619d808902a908d692a81bb08ae4c6c32586630432562c063863329520e9c2dd41a3803a093a0aac25f046a055433081a305061a8c1478c6b195a0784653428f8c7e1fac977840108761f7c474874518d10a0e2fb85ff193d097e11a81a3087a196c21391150fd6505432190bf1a7108d611a81a3158210ec3f58ace846b068c21e81550cc2192c21382350d4648742bb87eb15d62ca43e08b22846b10f43f585ff1635075e00e80ff01fa350a0d1c155297e068c2fb8d2683470554a5f81a3217e17dc6d981e11b71068e0aa94bf031317dc5894155803a05542fb8d4682ab007409881550bee32d20aac01d00c61eec22580fd0886196c85f815511d223bc86390d910ae200c12081a5031200742fb8da2831300743b1842707ce0bd4105817506960f5c2fb8d0482ab007489694210c863772098c01d0bee2cc208dc65b282903a600e8dbc81bb01ec49640cf81de44e2066c31f2f2900ce4a485ec803b00740d18032810b32445e896f9158d00f621883e512a227541979335203a281a00eca6d010a097c06e82350c72033422a80ef06420afc01e811b255600742bb85850b2605546b18a55039a588200ec23508aa046c955801d057e0c84189807b2c261a7c392811b06420214747839d03d6550c1ed886f10e240ac46788950b3a1d042fe90b50ff1007615f832102360c4c03d801d0bf62e440eb9612807b29b400e8235019e18e4066803d01d2181463d40e9923a22b201ecb4f16762e3c01e90b4819f0a0c066825f046a244432980cf217e183c07486cd12622e32074c93118ed033e48890bf019a10f432982350c72108cbb7890b15e9033612f823501d20334639866914b208d40748af11ab204c446190cf019e301c45580e91275033e11a80e9019a31cc12f8af1217e08d4074860f1aae2e24b7c86cd180d033611a80e9019a007449140cd846a03a431c865714022bc42cb866f1182230c48890c7229a446c8678d590b0e03fc2fe83f70476237cbb787a1036606bc38c87171aae42fc60392e306ae033c06687110f7a1ff40c4875b0d0a12dc2ba425f846a29b400e89a1046a121c1478a6d003a22dc307801d04be2e3a147c23501d229b400e88b71245045608a8ace8513175c2b742358c1e08d45368283a17e021211ac1a315fe03a459f96e7174d03a60748a6d003a021419197bd293610b407782bf02320bac38a82350c1e2d3c5c78657141a5f6211ac60f01d229b404280ef05120c8c706842d08960afc20d832905ca098417587152936007431c8283167a0f042138234850729b400e808501d20c8cbde80ef057e10b4175871505123834225841b06520b94130842505060f042128639046b1d8c11a428397360a0c5a8428988960a24397828e85ff0f9cae785bf132e0a2615f831f085a44e4706882c84470afc18f87c881d3183c335822301d20cec1448a6d0bf620043f94289844603a419d842d08960074b0781c3a4aa06ec334911d2636086c4fd878708360e441d381c28447068c31c8223090e5314479828916fd088e0d188b70c72088c5a787d5171d088ea6288f3112a42d445a41a3803a29b208ec5a70b521c7caa24115933231aa081c07902a1021600e860f023a021432b85fb118e00cc4538b90810b0074b5a97bd003a183c042811d117217ec45388c6810b22dc0748b4e807b230c88d90b11182431c85790cf087a108432b863b034622ac2e38222803b00f40818085057e)))) (q (q (ReplayFast.packedGroup 6 0x187c87c94532346044c0a3825d039a0c3c02884830b462104481494988920dac217858301ca08b4119861f21f2514c8d1811304ba0c3c02281b102b5039607280d913d90266116823323260262125c449085e08641258449085e187c41893109173252445c8949011a0f743294949819a25160468842926321dc40183cb0d9924be04481931c0a0012496cf67054e39ca491c455057e28b407584350ab256fa469c43108364c1c01880e711a523e638e88f884c71eec4538262923f175c48ec2731005246638e8604909310c442449118ede242e45a88ad20a1242613793c691a7102c6f74279840609e22adc0ef11a6156a46fc4232245234e9d98256915f0a7c7b381fb03e23e3492f8f3290eb13b443a88af0c2523362e98fa691973d6c7329739053e38b435e8f46918f2a542eb8847122a214200ec01d1455230e00e95f091830074b0f48b9803a28a245bc01d147106c600e81b082c300740b043b1803a0ec200fc01d003d22d600e978e835700740d548ad803a3912454c01d2e15229e00e96d2914b007490d4895803a234a443c01d1e85220e00e95b490ef0074aff4871803a4c9242ec01d16bd215e00e8b0a90a700745774851803a31ba423c01d1709166600e85989087007458b483d803a3762309c01d0c2520ce00e8d1e905b00746104829803a354a405c01d1b31201e00e8d90900700746c34801803a37423fec01d19691fe600e8bc48fe700746e047eb803a351a3f3c01d1bc91f8600e8dd28fbf007462547d5803a328a3e5c01d17b91f2600e8caa8f83007464647bf803a31fa3d9c01d19311eb600e8ad28f4300745d5479b803a291a3c9c01d1b6d1da600e8dae8ecf0074509475d803a2bf23adc01d17251d6600e8d7a8eab00746af4753803a2f1a3a2c01d173d1d0e00e8b488e7f00745d9473b803a2dca394c01d19a51c6600e8cc48e27007462f46e9803a3372366c01d19d11aae00e8c2c8d3f007461b469d803a30fa346c01d18251a1600e8c488cdf007455e466b803a341232cc01d17e1195e00e8cfa8ca70074573463b803a33ca31cc01d1889187600e8de28c3700746cf4615803a3402307c01d1659183600e8aa88c0b007469e4603803a300a2fec01d1a9117ee00e8d428baf007469545bf803a2f022cbc01d1961164e00e8d768b1b00746e74587803a37222c2c01d163d15fe00e8d688aeb007469a456f87ea1a342488f10891f003c00d848e8adb4b3c28b456b921239e22b4c0bf027e5b822acc2bf24561012163c71f058d15363259101003113364f991bc80671e0c01944c1901621e225cc77f2cb512de32f86a2894b18943cd8294892f1adc966448788124d62140c01d1cce3cac10781f102c1060e28e93d12fc505e632594fe821300740878c2d0d6200746958c99003a370c32d81b11abe36f4086872b1026186c4748db7229a03bc32c81ef1b5d02f6323842311c25d2449e978710d221ac3ae87670e2e1c7486c825522360d5c0bc8183067a218405e80d50fca1ef43df87ad02121ca41404105820a08f21c0cd3727fe329217ac6490ad50a3e03c931c821f007417a83d3051e043c62588130d6223d465b887311c1043e17a828f021e4ffca0e83812b2a121a087c3d30ec6125c40988f510e6238465983d3030a043a24bcbdb087a121e1e996ff188d0eee0558704851f0a3c0aac7bb003a06c40aa428f85ea0a3c40988e911ea216c43985f7143a17fc1dd941d27fe49540d288a51a350eee1e9881311ea21cc4708a1d11e2224c323866118d6327c19085a101561a8c656815b194e032c553428f85ea0a3c9ff876f090e167c2d083ba890f49540dd838f26361acc052848327fe5074243848d8636145a243c4830ec60f4c18d83ed20da419483b873909ba43ac88443bb890e10ec1dd428f892e12342cf85a1051d125e2fb8bd8891b198421e86770c6a041a147c5ff051e30ba243c5ff17f10eee50e910910de1c744678c390c3a30ba17ac01d05ea30446be8647077631f4a0e93ff1aa20e041e38755221d0eee21e95b31af10bd600e82f518260eec3588c7e8777079c21e865b019a5a341be42f58776121c17a4489a42248da243d3ff283a0c6c1f685f71a9e35cc6898ccf0e561532200c43d2b650bd617a843d0cb656cc0f3837d07ba333a1ddc5f7181d0e9e324855886fb10f4323842111c220a425c8868837f1e9c0df837c85271d8c149439b8396279c3c1879287231e447bb438d8f060fb21a5c34b20fe41dc3c790aa86971d5c3c4907f0f2a41e2142c78b0001098e00e876f14a1033600e8a291abe0f5c6744063803a36bc1e98d6880330a3409c8089000a54d421a8019057e111c0669405134626cc06f8879044619941dd4019851a04e485f8089000a54d4031864b24720a1400c85a481c31d843b18cce8103427c26a90928033022400281c900360064b1f84c50146210c093808080c70074070828d027242fc04480052a6a112c3c182630ede39147be834b08e64a04031892f15de2b4c596816315cd0d2e21a821910ee210c00c839084c700743b78e450695038600e828d0272022400295350ede39141a5963f01c2062c015812704c50d2e00e978f0e0a3f02070c0e1086a08c411688cd1249020697080808693414481d8e9f071a4102146c2830c96022400282850036006407090bf2472) (q (ReplayFast.packedGroup 6 0x2040dd880501a61bec3e3870f064a0c840f3944f010206ec40280d30df6041c0c18247184d060e395865d1446453446a8a7881a7041c10a8a0319c2338c6728be5139e32e4395865d0a3a288c9fe84950c82043444e88a1295a223c42782bb057214d43d882f90306034c38d80670b6216bc2d6800d04fa06e23e3c24717ed1c3e0dd808106420c9438788050f8e34846d388db8a6636a23e3c4230f8e1fb2402c59f01de3d14238815314ae51e23f6cd2d004637123e3d12f14b91c3e6478c65193a1984a4284811935091e2c5871d048d137e48684df09d6134c75944df9d56137c84246b9916a5c1a34ac8830bae110c3d9466782c61e4a317c7130d9a1c640118614846b1c7411a46239666054a219c7050865172e29289d28a77043c49d45258c464a6a280c925247111c6324969b290900be017884c810311c40a780812439130614b89bc891b36e42fb8dba810302ac0a78149028611c433e866126360a44052809f06420c9431086230c4a18d432484ab13a6289c246923b098207fc9b6816d010210c447f93070e920dbc21b87572d4602ac382814f06420c94249810720dd0206382808089831c14b828081821e1dbc49d80810927369c5178c8f1a42337c0b18da881031bdc040448d8c4217d443c89670c46249426087b688e302ac38280ab064a10ce3dd88b51f89032616080db019214944e54385813e02940a58145120e289a1b4c66108260afc161894d27a90d264a0900113fd0d163dc91ac82f310cc9f4817926360e5c92a430f82264c6a117d31b0226115c238853a837708bc00f866908ae4c6c92a911d022606ec51386b1061e0fa44a3430f83621f4492a81bb2636044c513867f26fa583cbde831b09ca0154027815b0b46151c12b4305a39e13bc271903284ef5b8c27184f9207d08be17a9419003e49540dd931b0226289c9ff82770fa2507438284e500a60ff41c241078b02162c6d8401f803e0bd400f9419020e0c3c6d4872b1b4e15eca278c230852463a083c01f289e08bc083801f061e10eca0c8305172e2d045d7876112790c1600f8423045e0c3c92a81a5263603ec9be843b060a18fc2fb8761135e363a182cd8d0c5e33ba117c107003e507417a8160820f007c98d81130cc6115c88e87d124aa4ffc10d834529da07342808305020e192c46d836905ea23ec2dd876f045e4984319804514c61c3c293956f0d1248341d090dd1d1233241a44107868a12340838c30891b0d14083801f061e120417a8c2e868b007c98d848d289e0d1460b448d8846007c1878493289e1232249c345263512363e3886b219e5034619434581f6041c210801f061e49540d291a710d221ac88d8fe91b1a0d146774107803e198c22791a311ce044c18280fb283a1084187843b0c8e12345d6872b16d2124c15b89ff020e2e2a249c43b05f6212c43789fc891b191c210843b2c52469cb51886b0eae446c7f4835702ea35941978431121d007e00f97bd0ae9007e246869f00a21da4211801f100e10fc9f990bf038218d42c3873f0e3a0f14891448d803e12343b4801f100e124c1e1863a89271da400f880708ae19a4214843f08ba21a48d190d50c76069407d8344803f53b400f448d85e2201cadb8325116a1c148e5863a891311ec5084471864a10b452289de86d74dfc4c7430f861e0dac7204381a31a4ab4b9b436b8f720c3e238836b061e0e02238c36b08e24ffc3008d4488e30dac18793ff29da0e042388d1b09120bd469c4489884610e41e286430e3a448a238d3ff06d6349a1c0d3ff17010dae2fb836b061e4ffc305860716f50dae18785a106d648e4324860b02c10dae18793ff0c162e0a187d41d27fe4df498d92551532044c0dd8a2707024ffc1b5830f1a610e062d0848c861f17dc1b5925503764c6c0898a2726fa0e3c9ff86631a8234cc2d086a3241653a469d8d451a52124c2bd830e86d74df4a0e93ff06d612241c086490b3e4af423885f71a523474247c4390b950e069ff8237070212d469d448986d64ffc92a937d153212242c08d410bee34fa244d3ff09120bd469d4489a7fe12242cf8fa4891317dc69c436b8c0e162c294925503764c6c0898a2727fe4df454c8457283a198c38e846b06d611c66a284b51a7d11ae22b89a524de55bc232959f0e450dae84b8eb509f213bc84d8489210d0c3e38e863d2f6e23c444994690bee350212ec13f14fd092e7c796bf1f11067e18f832510a60444429808d033e2a5430196e70fd5091e879951e83d33d748cf922e839f164485b419fa17e0864238847308d61c6448c819f003252bc0c988ff13620b7c16b970d2b42537415586b90ed5067e4298719108e023c0468a9507aa3e2c73382df091e3b820cbccbb0b421c620c3cdfd1bd207a470340dd863e383204cc0190c19014604c80512a6a061c0b0836b01ba0396305825e81bb1124028953529da065c40240998892014433391a3013210bc3f6822d025a073ca9a904906d61e1c046819e81331124028866723461fb4096818706d6226418f85a71d2a0114021976c80a3112402880050112039404c92551c7a577204cc0e5089210bc77582bf013203c412582470efa0b7406e41d38bee1fe204cc2330132187c88e40e5a4aa074c028800501120734061816106d628ca028c44906d610bca4d86950b0603944a4822d0466) (ReplayFast.packedGroup 6 0x3e6402c84f9032e0db202cce13055a0abc1538f4b1f0602547af400781020c841d395e900b2025c268800723ae3ec204bc3212bd2025c8de8fb0812f001c27884d71cda4bd47d24007864257a409681411d96129401d8f6305b638ac43d88810fd21f8c06a800701763bb40a18e6d054e025a16dc529259a09120a0c12d02920b5c0a08e6d1e9a3bb415682da829b1fb464d405986420e9caf4812d029e05340a3859f0b42298c02c84ed07fa1be467543fd874e167c2d08a63064257a40a7812d029a051c02c84ed0df2065e0cb8ced0a66315202cd1bd1cde3b3477784ef237a39bc02c836d0a623ef416c8e2f146a39848f143a7864204b47da814f029a051c2cf85a114c639cc7688ef3074e13c43828fbe874f01641b685311f8e0b647a991e3053e0ab47b395131f7d0db66968dc5021a326a198c4eb1c7e0c3e45782ad1f7d0936295852d1f8e0b7c768406f8b3e0e9a030c1430292053c0968fb51da23bcc037803b0a5a02ec79980d500c21f943f486830f7901be0968149028601bc7688ef3007614b405d80d50fca1fa48e3887b143e3efc9a4919f1ece3ea4269930c81031984a42830f277a0cc4008944f033a10c48f791ed02d20db41dc824d0642014c33b92072bd218d40ba8535064a0fcc4f3808086630c3c29a944f00220c8419283fd06620594330931307ea4d740248677240e0aec25589bd0d0e028414b436f8c424da2198c56d08620ff40a4830f0a4a050c4e981650ade0dc41b79185066229522b7c049244915b61fe830f00920044192816507e64ef4912837287fb0c94126830f0a6a078c19080110ada05941f993bd07fa0dcc0a98a57240915b61fa81e289170b2c01343fd81de039c16b920506e50ede1ef89368563114415883b70d010dce218868e861f16842cf9185029e14d4a27801106420c9425484ab07fa04a4343800f052e398415d424d861e051c2cf85a111ce0934209864e861f15bc2b6866304360044192830f07e60fd4245844f08620cbc029962306e61b1426196b92bc515be98d8011289e14d40a181e3149e49522b6c6c900aa481c901402787e6009c1fa45358022137e0b281608987114438544a591c649640a941658b3e0592246c40923610aee0ce856e84e3137c48688d91d4d091e6708be90fb233da113c2270842091c6268a3b18b5091ea7a82358caa21aa113cbef2c0e2f220f6c2d705b229020f2c60b1a4d072683090690a5a3b72018c0310759034e52f81f703da396a040c0810c1618046df4081810210ec21e860b18d50206211845d224621ac88d83570e3a182c61d4011848e004415d823501a61684a2780810642108c0e4921d03ca189431a86490196039c1668271041e08241dc835102ea10dc22e912310d61c7488d8227138a30ea138c271091a144435d9222891b49e403e94e884e3145c28c807d24461a1c8ad424780220aec11a80d30b42513c0408321064a072490e86350c92071c0f280cb091a08ac6da85f71b6508ae38e8a4d2f7507962d081530c46295c91186870d7615b20e3cbd102c72fdc5f28973184a058c6134011857608d4a2780d301020c84192822b00220fb40f282108023034c11a85a1243a0c94190808101a608d4a2782bb0456168429286210c3e0044228824704120e840e382710f6d091e192823501a611441908081289e0aec11585a1243e1294a74815300a64b74095422b8b42149432f92390c42004412383ec802308441078167045600440d044958af6463a15dc23501a6020419085a126fa0e3ca0e831b0906145a0e4c431046a034c2d0867d01020c8432f923926e2521431086250576072414a815314ae28fc24a82110986106c48d89a5231249bc28885e70f6d130e21887a90bd2130c2d882ed1c965d0224ac201092a17a42618535082216bc2d8d3bd04da2cba2d7c43105da392c1b9453588624e443db82ed2bd24b3224ac7a90bce4e4428b884924d90aee91c86250c424dc432f84310cfa082489d85eb0a020654262827d8f522192123c1cb0f06140211ac3250d620c84192862f046a175c12387ea846b0c94190862f046a1ecc3fe8247918602b211ac325064218bc221823501d202b430e4235864a0c840d8952f0c5e0204395810d00461aac3f98429281a23a486390d9046a0be41f2891c846b288452940ad8c7e02b20dcd3932e96145a069c32501a610ca0c1c4232c61034e387944f037602041908325100a034c11a818318a6318c64a8bd11922324c32084950e5629e446b888f0e3a51a20c1c0d3064202040dd8805289e060c5eb8bd509022f2a0c1c70f0dee0c9419081bb0e1e020440280d3030610840dc42358b02162c65241b983721cac11a8ca483731c140dc95e909520714272857726164bcc3a081c911ba083c43983b9239906e6bcc81b913ce424462883fd07da41d20c1cc4d18ce1bec12340d38306034c11a870e8307034c21e8321010206ec402818304fa56cc69c427d887a1cac083418381a60c8404081bb100a060c38741b989da13bc75e4183884610f40c181b9021a041a0dcc43d1a6e32f42c086fb0e11060e0c18d37197a19742c086fb2ab259cc3a04183887a008c083d5b31ba9034e190808103762014387944f03ce0c9408380d30df6060c6128db11b66348c39584290e82563c46b41838e1e0c9419081e7289e))) (q (ReplayFast.packedGroup 6 0x211a01dc449033e10b423a83e32f7a00c454a8449033e1f6c42380398c161faa018d7bd0892067c2168475077220cc0288603065651d43f5402faf6e1a72016c0ab0b42056a013c4312d4644843ab82c8804741ac011907d0e7241d2011d06b00461cdc83940238e6a41aa008c7210021007600e9019053e3fda00ec2ad054e3f7a008c4a12451001e00384f509e6136c75940098b2e1cac428400794b613e4271909480070044004821b000606c42188321064a290c98d845701f6044c08b8031152e001c30a87190cb2469c21d872b0c8e21a489090d90e2a56a417d40118012086c00181b106420c94366931b08ae044c08b8031000d0026001801106420c9409680090a5242fc317801d0f4203a43cd85d70f661aac412872b021a46a421486470572207c411911b109608941ab82f902f605dc13a826a803b230c31788a9003a21743e583db25be1ff200ec42314ba21a443590c704aa009c32e8023047e08f4301810b003a1a82013c5bf0c720f6c96f861c80130584004802707b6185438987190a66195a013c8c30846116c43590cf005a165c0138850805b5edc41e80230c09002600486cc804f12043e4400981d21e6c2eb86670f65001e0438a4314c61eec8d795e9094a475c0fa4003810200bc00180ef08e1000e0048705005e1344003832506420044a2785350102000c3928027007200ec1ef81ed044e279c1f98f831e92182c9b04027804e58e443590cf005a5edc9778c3a805b1f64bdb8d391baa008c653402783ca071c39589f8801300bc003832506420044a2785350102000c3928009029200b401c805926e6470c167802707be03d202cc03b07be09141138e4b13ce148a016c00900b2028401783250642004400180d5005a1be44fa402d859e0b6401689a5004e130202cc009005e0c9400885350102000c3928095012e0f8402c4097812a03540048149005e001c1928321002214d4040800309260f6c04b40d580120524330802f06420204001872515164dcc15887210986561204bc14d048a0b3c01680271f0e1cdc7c4405980b20fcc4f3923b2f2502560048149005e001c1928321002214d40408003054a00e404a803b07be091416789a5099610640138498812b00240a4802f064a004429a808126e6470c167802707be01667c38f8909d23e0a01ccce30e5632e2004c0030e4a0c941908081005e198400480070a320714152400980220c8419280090282292c0a9845107921eda017c007064a0c84008853500061c940a7859f0b421c140178611007100ee67a8ce1197a008c62b4039832e33aa017c661001200bcb91922e805f198400482cb05aa00e46f6802f07c20a0201cc3f50ace009c1af8186801339849b782d905960fd41f9802704da5974261400794c6198c10d83250642004404080030e4a4c6c22b808724aa55bc03a829b099e001c382827106da398428482cb06b60fd2003d2552ade133c043851080071984040853500220c84192812d000e000c02c8009012a00ec7df824d012e1af47a993a3061e21ec739803910c6050cbd78598812f387c7168413004e28da01dc57700220c84192812d2bd2475c70d8373259a3ef42958141094a3b3401d977510f61fa406a80bb1dde050c730848b26dd02567ce8f9900c357a48eb405989a201647ce85c91f31016626884eb09a600e4af48059237a39ba02cd1bd25ea3e9a01ccfbf1ce64d247d440098006001c040803900123e7201cc325064215dc1b68081025a57a48eb81471dde0a840a4925905b63d9404a80971f4d00260038577064a0c841b680030a6a04b47df80091ce605240a180610142029c0ae85cb0055002612683311ea60b6435e8fc724c61ab4a7c8f668007001c2bb80810a6a0c84192812d0de200e427486a900b2000c73982af06da144c9c98f6700ba53e48f1852903da3d4a001c4e9025a05240308ed1000600248a742af9c3e15dc1908e73125a0c3c1578f531f1a0b5c16582d525d2292a02cc4e906420c9402c82cd06db007c15242cd8aee1bc4274805906da0c84af4832506e64b341d3801f05990e9e537852b05ae39c41568f5086e703bc25282b086db0c84af48081064a0524043925905b60a9415882cd829a124a158c08100220c949b991c3059e0b6401389bc854b337c6768cbb0046315202cc3212bd21bc42bb808100b20a840a482db0a1e02560408535289e0c84192951901290a860408518828f050c28c40598aee0c84378808100220c940a084a500b2050c2898e6126de53dc245414180220c940a482cd05ae48bc718802680b315dc19093cf2bd21dac378944f00220c9425281530142029c02c89bd07ea0fcc218837308a246cc0cd82b1058620c202cc53500220c9416c82cb1512009c1f087391f1500e600385770102004419083251c263e74af493cf0ed63e7c02c8e690292050c92c8ec905b63ba47af803905420a947a5848b1f0500e635380810a6a513c192812d00723d2c16c8095a6e6091a02cc57700b21bc404083210106144ca8c87391f350166040944f06420c9404a81411cd2016466f8be7197610ec39c86472241050619095e90aee04b40a48143010e496416d8ee91ebe0db49b995191f2a025e2b28870812b13dc26e8e6925ea3e52003c0810642001c7ce8f972bd2053c0a3859f0b42298c8de8e691dd2) (q (ReplayFast.packedGroup 6 0x204c22091d081b70ffc9e29738819f017c19f93c502ba11a41dc800301be10b407380db01de276c168826f0d161a1c34495e9019e18ac20d83292e721ca4001865910b219aa067c7b70f0a268c06783392fed033e10e8ae480bf0574234833f0006037c21682bf0272062c02f80cf05d6039c13786872b7e1eac073826f0d12036c0b8821d030e026a0b8c003057e09bc34395bf1c1a255202fc003085a0b8ca2386c31c1a056c009800f01360ce449981710d32017cbe3418b857e000c17282e701b603bc4d28e0d2b7e026c3d5872d030f05c45724139857e0cfc001818681bf057421690bf0272037c00193f30522173c075833f2a5e188430f822d02a2062c0c98469040240241618a3f00f217ac48495e92b3e1eda0c9c0df08961bfa06fc13900320224a57800501be21e41b0415d822207b40d6801902ba064c1f494bb082226320f6c1110ebe04c20aec13114f60062098c15d03da04c43d6866f108622e4120834d084210f47c991590a8a183442b83e52b2a1d72120c1ed235a215c3378843084204c43d6843d11725654b46860f0cba226c1be41ed8f760576337824110ae05740f6875c82bb05740cf82412186215a0f6c33b2dba1d8c30683e70ca60f5c37c824a82bb04c43d6866f03da1d74409815d11d107b61208857065e0f8c21581310f5a19bca1b881f03d90906337825b04820bc41bb825f0c1617dc306834d07d22a0c329424d889611cc46542418cde0904126825b8eba0fec12f424d850e214a120c66f02621eb430696dd0eba10ac0cf8853102a183c40f96048263090409888b92cc904c6120824d07e64df4098834c849b090492a83a129210906337824101cb039430642418cd243e442b9535069a1124120875d07d23a2c0cf82f12b6e127c32942418ef2204c3b188ef0fa62bb4329415da18e07b2043c1e71dce3ba47778205010e3b7a08cc07914365042085c5a102b901fe08c8455153609ec4ca869b0e5a26a415f8003062610c4064824d021609040bb825b00f64aac89b872500fe2f545f48c25183210f41e1842308ba21bc46781590aee16843a086fb185d01fe08c8455153609ec4ca869b0e5a26a415f8003062610c4064824d021609040bb825b04ba01ec955807f226e1564065864304d62f945e8871d0af638344a591550b5609b41738497185216b461584bd0f4909ae3218aa710ce5eda12ecc39184e2fac60d84232ba5096e12081771536115413d8995057e000c189811908620324126807b2556042c12d825d04d636c212eca9b08aa09ec4ca8003023210c434d855901964b2212dca9b08aa09ec4ca8003023210c434d85590196191c1158119048205dc15f800308aa10c454d827b132a0324126810b0d361564065831300f64aac12e826b1b0219749718811218e46acaa581611b6a096c5a1426b8852000c21889b7102a58b212ec24102ee2a6c22a827b132a0afc0018313023210c4064824d00f64aac085869b0ab2032c3238429258e09746428c91136e0f0cba4425d823210c40018455153609ec4ca869b0ab2032c128c6470455090654d845504f6265415f80030626046421880c9049a01ec955810b0d361564065872d13520904128825d2bb609ac11587c884d7576c11586570f260cdc405425d81d2165c099883c84a30a1c0b08251259220f2128c2510f92576c11542518cba0944964880a84a346ac40f911b25c5090654d845504f6265415f80030626046421880c9049a01ec955810b0d361564065872d135218e434e8659105a1f2c321871d088237c429b809b1122224c19488f12f6e1aac14388950e86069c120424d9c1a234a122d6410c710906863885b2d8e03ec120865d0c7108fe92a8075263508be117875508421a32117c41f084a1aaa113c7132c8218520fac1d710a204042cb41eda352183a0f2c7bf00a21a320e3c441042a218415b96d08383431c434897483770f94497419784a2132a0c3d67b014a04fc4d9417ba4c65f1a04fc09f04f105de3dc841c82bb00b4055825d02b1054e0a983d907ae1cea0a9c72907c21d6a0a7c7bf0e260f5442e41498d7a49b20a3d4051dd60c8c226846f057e042c706809b23324ba419a88fd0629050e0ce876f11823c720a0c6f9022f1d8c1eb824a821b5b7442e410b889a514207ac3ef01e904263058d3081eb1dbc0ce892923ca3c8a06ac4352d65025e0bf8758810f171443a405983824df4084403b8006599c018c03b0062014432c86150e5610a402c8087092a195a043d7bd2bd200ec98d811323ae021c04b81bb003e184439d40978b3a029c2518518810f19fc04340598892016404ac0031031016601d956f0eee014432c803124aa06941dc83a10dd210fc02c83e9010f1cec040c60b0cd501663748729116e44d4409403ba6364954bde8669089201640d88081010e10b4117847515320254ab783a107e20c6c0dd80ab122600ea04ac44900b206c433492552636021c04097bd2bd2475c01d826f008e5ce2043d16d11c61eda040c05903624c6c08984490cd24954bde821b085a277c23a85671c7202040e683a107261edc16981911cfa53ac52a890a81035ef433483f1037618dc2354059889219a400180590df238e47bb4059af7a1584001822f0636575201dc0031c4639f2018c03b033e10b4bde8a9513be00c42fe833f0c02) (ReplayFast.packedGroup 6 0xdc0d9843d00c604b42a684230d9e1184434886b218e2154b208dc504fe10d410c806308aa198415f934101ee05a40e195a11236062c38f84b90009070e0ba83292206070c3b18d6283875c0c6b141b380c604b42a68b55036654aa0c1c0bb030631540c180bb2c7206ce43590cf25de327a0c1c1830209062e21e95072a96022c0c5803d16d1060ebe0886910d6431c867964125de372a082c0bb00c604140c1944f1591060e082843d08461184031944f10d6433c9778b1a820b02ec082886b223e02ec0c1807f1649060e01b842129ea01fc881807f077211640878d4d07ba0e6c0f54105806e02ec08290cf2a3e1c5488d92e30196084c0c181c3087a06ca0e1d0cf2a3e1c5403f80032f6e018c6b0859f0ab506ceb5b80bc8307433cbdb80631936167c0c14105922e2b2458c881d01e7197421e81052ab102ee031821b036600dc89880bb222650745c587d91ac902ee01b806308a64ffc331808b08720f1c012886910d6216c86780bb29ca468c00281a50ef20e241948fd3284a22aa05dc0372262022c21c83c7004a21ac867886910b6018c22993ff0cc6070c00284b9045609ec0f682dd01e629dc05d816083db00dc115822303da02ea115d11b021907b615f81ec8177022c21c80ba84470afc5c5816103db3f4c19989b883870afc3bc81ed1fa6070c1948a1502c21934a8f41ed8c022e2a0e1c45304f63f4cac084fa836723ac03141af90d21dc20c9c8eb064d018e22c8193000606bc03185750b1e173c3ea8037087a56542bf84312cfe21dc47240638876018c0d9808b078e070a031c43b08b2018c0e1d68d100106ce0d7858d07ca54bc2188765065e00dca1b87d5103e46a20d7c73f0846007c3ea81af0366100c8d641b38e7e022c211801f0faa226c32e858c835f57e43f04193834616120c5c3dd0116444c10c8037031623844358df10e2a18c43128431057e56cc88d92e30266032c6e3855f05d9062e0459113043200dc226827b007a0afc4ff8b5507b64b7c64f41879a6217dc699418380063dd47bc87350e723dec2668f768303007c586417b81a6058204bc0970e861d6c0c287f8812f230404b868c82bb2ba48708d2e817700dc04583c525be1b3c6e34037806e02ea08dc5d31f5500de34f865f006e308c3b6920b0b4a506434f4037817600dc21c843d011653b45e940bb986a17dc6194037ab6630ca006c6470cb610f410a84232c9a1b3c230818322425a8c434886b0e2e431c12a911b047a4b8c0d981af017600dc00686a10e221f1408d80ff057a147c20387fb0e8e0cf41964139a89e533c146408b811604e46bf408b81165064403408b827235fc403808b297e305a045c4291602022cb568d88811705ec09c8d7f100e1ee40ae8b011a32022c641417b827235fc4c5880682bb201c0a0c6630ed904e666b963910d6433c9778d8c822f308c9ba8daa821b08840c08356807300e4332839d00f6225c25c925c80b31dbc3284039a2ae497c02c851700720e7403d960922da213400080e70fc21de440340e788aa525a02cc39d04065a0c17081df2f7a5a7a01cd25f073a13441df800680170cec01c805901ce231c2fe86170015039e073800b8072175c4198059108e5b7430183d30ec6109c19d966d001621ac42a8a6b1359039ea768059108e17f42fc87ea80b300e42eb833b00b20a0c898860280b300e42eb83d30ec60cec02c88c301ce443a01cc0390012211a073c63f0fd5037e3df810d0f95036e0cf800901be036c32c817b0c05037e0cf872902f62a5206dc19f2dba211c0bd873a8013045c09c80e7019e037c004813102ba050406d86f91eee5afc50c417b82e2575206dc42d0d1a1efc41486470852036c54a88152e1e164a06dc829085a036a0a0c131033e11cc18f81410f7e22fc414411d8df206b208bc13901ce033c06f800907ce04740bd89e7000a062c0cf813103261bc408b8186835b1d8c12541878d1a061c3df4193826247541eb87bf01fa1be40938eee831704c40c9818b0df20f5c816418b831604c20c9d6bf0756062e34687bf152a061eaad881f219e22b4455417b82ba037c00480e70272111408e87ab0262049c0fa95e91c5a1be4777411d81ce037c004813102ba0f9c2228139019e10b418f82bf02e205ec39787a7023a0bfcb4e85a7242a411a08ec72f057e0c7c2168e0d0a9e0bbc38f86c30d7e047490a904482f711141114171863e10b4b6193290d6e05ea09cd60f02720c7c0678009089210b40e141398892039c0ae842d266e11d4334931b0e9a0c4412640e781be196407396e70cd5039e067872881b7164c89385890e562094065941721a5033e06f8009011a04c202fc72b053100260019241001200c6225809480130cfc00180df07720024055870500be00c423e890a80bf196445b872928ea19aa018c00901561c1419f805f2b0a000c8e2400980be00c419f800301be10b406780db019603bc09c80092d7e4fec0734009827239f4a2d88892bb6002430185fb04561812004c17100121cac2c9861b126a1f9a0b8cfeb1d3a0ab482741398cb21854128865681cf22b47f640db80060b940ad8151058204ac03c80db13361674382891081b70ba439089f30d8214542d140cf80be00c419f800301be10b4067815114ae09bc4938a5711520adc06d86590dd222dc39487130852))))) (q (q (q (ReplayFast.packedGroup 6 0x2c4428e857b2f4e152a16dc0ab020a12dc04f82d5956a0b4e0998ab085a316442bc42cd859a0a44143908c859b42240be9098848b10c4175422f8cbe0dbc4b38500835f059408240d9853240ca04fc1050a9a08143258231081620dc0a580d906de027a0c2c205040604140b986632346114c3c3924282e7198c8d18411248602940a286b306de05ca082c20324aa0ee416683e507ce0b440558019045e018c0c287550f7e10f4082845a830b0b341f382d1015606bc0c28005044f17dc3f941c1919a3cc20c2c3e507ce02ac00c86ab040a14f43c187f32692061451e41af859a0f941f382d1015600640318203038244c43e58245087a431c0d741c180c61ca436692550e26070411342d1859a0f9c21942cd80120b32095c00302550b361668063015610ca166c2d1025a0b3416982d107d90b4e096894485a30fa4168876f115a3df2168c4730221091612287ca859b1164031808d07d90b2626885988587134430942c189a2127215ec4d109350ae626884be856f134425d401f89de007a158c4ed003d024e049801e855f160400f42ad8c0e007a153c595003d0a96274801e854317fc00f429b89c6007a14cc4e1003d0a5626e801e8523136c00f428d89ae007a143c4d5003d0a0e269801e850313e400f427f89e6007a13cc6fd003d07f61ed81fc84ef01440d140338cca00ca13ad53b003109c69df836a84bf1af4424425d83ce258a087c459021d096e096854c84af000c12b42558bc21d3a128c6650971071e91d974d030504a600f8305025209da0bec4e7003d05a63df87670b2605a434640f39152220c22f886904aa05f407987452c5220b2079c32b01e505f642e96290f9503ce43481c70b7e03cc3a140e98f661d5407488030f421aac32e817c84971d5440187f328e21aaa120d0bf02c1002e0058a948337295c010819a847b000c193422d8c12007a115c11100c5088e03a94da83db192417497730ab907ae0f58347189907ae07e80ff197d0246048801e83c3481c91c41c58bbe17942a841c3803e1bdc7e241bb8422078c0b041b3803e1c14272417b841205ea0d8c5430a4e031c0a84199af26007a0c5c003052a26540ab41878dee007a05dc0bb1eed04ae14a85f28043008400d812a8307071428c801e8303007c38281c482bb162c00f414d8a5e58ba0a1cf791eee050639c8f748193011c039923b0cbe050421880b1016652149b880c900550506265868705f904c625a801e822f22b40a1410d811a4dd43ac410590d2431cb20859281cb03941f083dd07962e52072c3b71cfd033e4b28968800f145c003801e8133072476c852b1db5022e272801e80ef0234031c07700c603940dd813080ef097c03b884310ae10e445c968c80ef097c03b860b0c1901de06780638262097c3058098806f184400fc01f00c636ac03b8037022e022c1fd8d550282007c0318105161a04346d687690cc24df4a42807f0925045e00f80631b5604346d68077022e00da082c01f00c604346d68077006e36a4082808b1b56045e08b96e717421bbc6aa4105803e018c03b8037021a36b409690e50852053408294e5191e586440f90cf2999041603b8037003e018c21481051741053600f8063025a43940868dad00ee20448639619191e53940a0c1171741043600f80630bee36aa084c27b007904167f48daa81773dd439b8f7a803f041400f810900ee00dc0a080bb021904260849419020904260a68077006e05041ab817508560414084808b065e0f8c3a49736821301dc01b80bb02122ebc5508bad2c32534440f4109888201dc01b814108560414a9881a7079a5cdc3bb815d2356208442f838907160ca467782730212037404d415d8cba372a0a6c141017601dc01b8b552a62327a0a0c1050f7205042bb8105231a1c9440b88cf029a2bcc677414d80ee523c01b41418cfa041200fc1410f7219f400f85a4820b05342c280030209053605d873f00ee00dc09696dd076102ee0a694c901761dbca128fd6829b1ae405dc7b9001101de85f80770b0e018c3b480510faa053403b80630ed202ec19d895d076105362ba85330b1902ee03b857f017616140d88105916a285a05dc0770b0e1c74a4f88f1119e1644a21863a80ef01dc3dc80ba80ef018c6d380771a4204140f08da8820b018c03b8d21029a369a03bc06300ee513c586407780c6369c4758c8f042a0bc432181050c960864096854d0b2205842d28da901fe197428e86611dda231403b91430c6616ac4e68845104e23a44ad957e80ef10d4325801b001e01dc03c90bd04623ecc7368f631f4a0d74171808f27b63e5c41a8f4c829b060446d8c8e820b02ec3dc80630e3a369a05dd44f0c9619842d2867a80c7041400f80bb00c65edc47a8873234e04cc632406380c6041400f80bb0299018e0ae8423006e018c082859f030610ec230886b219e547c38a80030ab5060e082801f017631940ae803713ca04b4697816994ba03ce434886b218e03ca0aec063289e0416082843b0846118443788cf2b662c6c6e5805f19dd041605d8ae900c604145bd854d006e057463297c110d2431cb208d2e82bb02ec0828b7b08ae53940c34105817654ac43590cf2f6e34b408290bf006d041605d810518ca54ac43590cf2236079c22c8357119222ac0ba8d0d0eae0d240cc410582ba02ee08280bb0306) (q (ReplayFast.packedGroup 6 0xb6e9be806304ee01dc04bc76f012e06744568f1c85ab2a64336848285933e947cb828d1f610b1601d8063034601443a1842903a616fc2c487f9281a1d8447788f10fa6233ca7687450e760f2c37c8352858700ec03142b791ae433c977805e85670acc0e9c1d30ea5036e06d96bb14910ace3dc82b2856b0afc2269113137d037618f8447057e10b48c8969101ba0e9420282e506b6511a159c1610c9252d206cc2b101b10abe2e88f7285271e547734289856239a213dc70505b909ce382800684df0034a4542618f121e3c7c7421f80021e3cbe6408981120012101c2791cdd07f616e8053070d04c60c381311f4d07ae43e88b1058506166c582b880cb01942b28185056d073e05f91ff113204920dbc049095a1a1c26541af824e049403a9758830b228c1644173801e12ba0afc7bb1fdd04de1758f98822b068c031410988b2068a07bc187055e42b2047ce6703e23caa043c051026e04ec06585772eda1fdc4bb8e5080bf1ff43308087192a316c0848acf00be096c5ad83db011e10d4211954310d621bc43690cf107e203ca558ca7268203dc0ba81fd034a1be401b8601056a0044314800504c2047c4b6953c80bf04245678c5b010e32545ec842107ba017c5ad808f0c8e550cacc886b10de31ec88d90cf107e10c4112951f01961c54a9e82611271017e0848acf18b6021c64a8bd90842017c0e78ca707ba191c231886b10de446c867883f119e0894b318cad019616243eb80fb022a29dc15f845502be09e43a088ed0565057e22a87fd0cc2316c2cd8011052638b437c827b06fe3ae202fcc5b010e32545ec83dd0ffa19842108109159e020c049864708c65be4435886f194e446c86788cf0c92166c112951f2cc632b406581350e2a0a4c02f801115e6157463587250c62148422a878d0a0e42ca08dc00d1edd021e3fe87b918b60424567808716b6023c3fe811b17b239e4b7c80b52fd2329a08dd4bf0ff9021e3fe87b90ffa316ca02808718d63224139866108965324b5582930ede40a2084c7fd28323254330944f17b2191c001810918f6316c1e7811b11be0a4c3b784370df2414471c90548213042403f8c6a82131ff4a278bd90c8e316c0848c95087619841ee88df02371ff438e9485194d0426a0c87fc820b1134084409f8a2a0b72043c42d27c9019e2f785030a010036082800d004a087405180a907d20f9c1018205010e112c8c697370f72019cb04924d2b3e49d42dc8751279e09bc1bf82c5083611b44e04087820a003401280ab07d20f9c101918d2e6e482c03386e5150a00148c080e1010d0096006810504060094033d18d241652f4542862128d900960068105004a1924a5e4025820a0034012806707ce49348c687b9083a4f3a033c1052e6e0032012c00d020a1ee4a148104801b04141018205004a00349218173030a571a006c0250236003410182050772079c0c38f191e62057c0c38083013e325462d963910de21b47bb883f0fa608f415a82b305e2019c0d782a1036d06be033815f101220343ff883924e61e641c186d8813f171c2e28fc12f363e6202cc92528650096055811b001a027c0828203035e12dc1dc9255010a00941f2878300b100960f58439004a1b3c5ea402588721084012886b219e2484be88a8683d72b145e796f9190906be055811b040600140d780010f160a220d7c20324aa0b54976821d0156046c04f8105040606bcacf964f07da1984351872303d61e9c3d482db082e4bc48a583911ef9087610f821d06fd0b6e218841b2ae6559411e8569074507ae2188661000a25c48a5808706d207ac22a823d072107ae4ec87b4835f0f940558005001a080c149876f010d046e006810504061c1405585050a1a0dbca3680051e5a49d494883e5283a0a4c043c11b1e6900360f5800d020a021c4c086490cee19840824087820a06bc3308086835f00340f581af1301021e0f59501001a021c91d810504064d4c2d28005003619242a485391e5a5dcca548633081e54f20f6c4312a7907ae0f5800d0e0907ae043800d24760b72043c00d020a080c11782db2866021c02489812a0227bc0d785490a724d4c98180730bde5dcc0f6953d091a08f4206831c810f080c082800d05b608bc382865f05ba4fdca708979070a003438282dd099645bc03992f30b9a08dc1dc90e922c6021c12881ea85bb0b747d382871f3109fe158827f1f2d0bae0be8fb085c73e8c1588fc483d708f48ce91c503d62b5216ec29905623e5216dc621124a4fdca3642d58a0613fc282890085131754798400d81560b6c002809f020a1984351828905aa0ee400686a3042a2c3c58897bb11d2191428e895f16250a2608286610d4602ac16d80050cb6027c1dc808305120b74b7c8db101fe162498c813b1b021fc41f290cf1026355a16ec3b9020a027c05582db000a0a24006c421087a116c43490c72a960032144c6610d46020c144843d0dea1b3c61c42898cc21a8c6128643184e164432d821501fe147455987ef218e4534422828904750b6e04f8105077212dc16d82dd05c62f946128c27185215f431e857285c710f437a968d18810b7625b808305ba5be46d98db1281603fc2c4968111e10b7625b843d08422384be8886910d6431c8679641281a375216dc2db0156041425b83b905ba10f409982e1ad1a2c8a16ecb0f1626) (ReplayFast.packedGroup 6 0x222c15c40df80ee018c00187bb110e0fcc81840dd8f760372038c0770776018a018c0df0062045c038807700c6526c32b810d0e3a03ec1f4808102c103ee39496bf14c101c608b80df001200bc061807700c6000c21487130e0a1cecb6e872921861ba408488e911e6431c85d830f25c603ec038410980ee018ca5581090cad045e08b80df018618ba08bc07700c60e6406f811d0dba053c0a981170f75054e08e8fcc829f01dc031871d027a195c35e81090e05047603b806326520e62018c031023904f603b80630e3a095c32b411d80ee018c06f87bb023a3e4c44382ff126104763dd8729019a5afc70e403180ee00c208bc2bf00ee018c001842d02e25f1c173826d23ad04364d2809c81bf01dc031800301ba1eec7ad8e6501be0a7c1268f470cca4e9c787800903ee0aca084c0030b3a51aa06fcf5b1ede0a8c73240dd80ee018c0018f8081b7400c14f8e96809f000c024804e818701dc161408d850240fa03bc0dd00ee068c2df80df10ba1974046833b0186036c3a140c381ba030a06fc0dd00ee0b1206ec0090345030e03b8240811b0234084875500ee00243ad408f81220a9c09e40779466023c06181a303ce04b406f807702a6165c2c48f74818704b416d408f8346023c0468237025a279c0618077033e0794a92810d01fa0f6477340c3846e04b4061812703ae3b92061c08f0f06279c332812d011a08dc0f380c3085e42fc1d783190ab20e9411181ce818702340f380c2811f079c046808f0187045c086408f83ce02340d1844b00ee24aa043ce5b03e6023a03bd4bf025a08ac08e8009025a01dc0cf82f103ca030c2178051034a2214733814f01fa110c9f18086818752fc09680c30112074c3008004818706ac0f394bf00a204b403b80c301ba0ebc1d28127136602fc01941ab81ba020c09681aa81870374041812d018606ae0d5824081870374a5f812d00a207ec0f281ad03a2076406181f483f752fc04181532d310376a5f8051217e0024041812d02c202442d381f523b6049cab49405063e3bac06e8e9523fe13144e141f5825a169c0419699025a169c18f921503ea3bb20f8c1f11e510796239822a835b020c0fd808e835702241f3927c82a704b44eb411d84424954239819f0006018c03b90bf0012054c0b08a91035606b4389811d03c906b607e81a91dce00144d388e313cd06ae0a9822105e206ac4448275034e20a412781ac84eb1c4c3e083bd03c9099606380bf22a104e63608556811716dca364019803246b418e83210f7616a40019337081652da00cd1ad063a072c32f867304ca006400689c91c0a51b402286ef0c5a2c2413a913d04f5006613291ad063a19cc0e5820f07ca1c1400c81390412197ca36808b0c5a0c8e4ac8b088273072c1048139041d099632f94850396099410487c3064509968d6831d0ce6197c0e5800d0dde051405289c91c0a51b431685b716120994513432383961c141078209011604e61f283e7064604e490f4323a5e6279a18ec31d23590c861f387ba863b14f40e5916f0f060ecc1f385010f750c4e0b082e12f7623c4467871d00c64634392873d0c162b72170c32115ea0b84587806329920c72170cadf07ba0c4c565843d05c10c865918321161e0f4c1898acb087a5a32190cb2300c60c8458185f7068a0d32190c06306560f04a5f947515690c4e189831d82c2182c591431388ae539400285f716450c4696b97370479013e027815a861f1104aaa42fd80fe0bf2146d043051a40f2182c65d06f90bfea97811485fb04541f642f99466074a13bc8832b29097603f817083272a7425841798f72502201dd0bf00a205e409c8179007601dc00c4179832605e401d807682f305e40c9c16100a20be4096827705fa0fac0c9825d1edd064e028819285fb186413b42f985f203ac3e6806285f342f413bc2f904ee018a17cd44f00750bae32492ea8193000c064414d85d6053414c908685df19d4b46894300bd0bb62f1941a85c75f8428842c98c1636e2152ccfd24262faa0c7c64b031d02b65f580ad18810a5667285f719cd0a2679d8e5f053e3cf2141d30b28361eda13fc4c5099e08243488350806b197c952803528d907260e48ead05623aea0e4c01f0502423a0a6c2eb211d02660e4814d013109ae14c8e6a844f0a2473741efa77e26040ad41b580064eea09bc2e30ce609fc09b4151859205447cc82831f4d054615282951f29045608a81b502a207bc30b807f021d07be0a8960f000606d43dd8617021e0f94abb862e836b185c11383d082a3221c08887bb1311044603b80032ccd00be17686ab0222108c31c82fd0f96054403f8603005e46a48638869110e53d2017c02f05f205461768111005e0bf43e5868d0c2e0bba017c659005e20b4176811105fa1f2c00187bb04d61be479f9053036a27cc8eb87df2c6e1c02017c11105da000c01787bb030e1c14829402f85da1aac211882d0c720bf43e5865d034a226c3a18111015618e417e87cb0cba0bb4355843d000609ac0a881ef01f651ec017426b8c72044417686ab019603bc135869c85fb00ec088c06302220bb43dd42f980ee19641f2800305da1aac3dd957685df0cec17686ab0fbe043c48a8742806300c403142ed85da00243a142ed8c161a12175c2b1050e426a06fc063011a037a086c10d0d190b9634c93d92c45))) (q (ReplayFast.packedGroup 6 0x6320f0c6b50d5a3fe203bc0b1008a088c0df80ab04b6054c052827b269201dc7d840b1837e01cc051827a808b00340588045041602a40f085e72692061c38341e181521c1400680a903f902c60a980a50162140c00681e10f2e3e120f5c3670edd07860a980a50162140c2868fa6837f06fc0a980a501b600347c241bf9bfe054c05280db0f2e3e9a071d3bd01c60a5a06dc04900e613fc058405d81fe03f469b4017832a1b849cf86ef0e0a065426286e124ba05f43128705032a141427e86e100ba1c048cd86a501b608f47ae845504fe005c7aa8e75053e3da206dc5cd03ce3fb47a380db0082170c0c6c1eb058101769be812b02fa189438281950a0a13f4370805d0006466c11e845525e244ec2f3800104c20ee40c6979700be339457186f519f901760f3919b1ee239947ad8f7d00ba17c20cac153046217a44f08195037e59ac00681818a2206020dfc153046217a40959371015606fc382837f0a2106560a98195046217ac0ff81e10a221c120f0c6bb03c10b0e16182e10b1236c2161c5910af62c42102c1532e3902ae0be80c9021a05f405582c3030608140ff824d25a622f2055c0ab02fa032472540ab858a0034105817d019204e408682db0a1e02ac3ca82cc85b7179c1a542c582fa0324104821103960b149de86c105b6001c2f382e71c964b34640963485cf05f406486c10aaa4ef409583ed08e610b44cd42db858a05f436080c926fe08c40a984fd253d0b160be80c9021a060a161c0532311080601680bf02b106361008153046217ac262818d032a05f4312824d0f5228fc1a8428381ce0a0a15ac0e70f6d0a4684e829b1d790a1e154809f04e3000c138401980320fb2055c287052202aa143d05f050e418a154c0e7014903a615880e884cb3bf41588efa80130994004408b81160022151c31100110a5e175800882f305e4004427794d200220c7c18f001100d601a800880cf019c004405980b2002213ad4bd001106be0d7800884db15340044263896e0022117c22f001109768a4800884b74c5c004425792e20022127c629001107760ee800882ef05dc004410b82160022126c5010011092e36a800883c30784004401180220022119c369001108c61b780088457488c00442238a4a0022016c02d0011081ea19800883f70e0400441f5a41600220f7c2f50011079612d800880df01bc00441d7a83200220e9c6a3001106de1c78008836b5cdc00441b1afd200220d6d423001106aea01800883475d64004419faee600220c8d233001105f691c800882e348740044169a81e00220b2d44f0011057e914800882bb480c0044155a31a00220a9c65f0011053e3318008828f1ee4004413d8b42002209bc59f001104be2cd8008825719f4004411d8cf2002208bc677001104563398008822319c400441098c960022064c649001102ae0be905c814b002405294850156260413d40a5a6920024a4280ab014a000c064867703de04da064c009000627bc0a584cb134a032417441038416003410440f380121684a84809e81e30a041588e9681d71c340d840e98012167c0018a85036e40dc399903881cf198400440df81ce002206ec4df001103360b2800881871df403140bd8e3a324204bc009289e1534040882b001210d415f864b08aa08cc418877c812b3cac2e98f84810f01cc98e4081801210d4a2c407b8af62b82017c009086a192c017823080ef0a9c0ae82e080e306b40434063a17a0022017c009005e03c485e4031825e0022017c009086a0864a27854d05690086a5f800880371b9c005d17b000601cc081400980160204004400b801601dc03180032ba900260048161003601dc51680628013006c004807700c654bc038400980ee006c031949b0012058200dc0210036025c010807700c6000c861873b0df201fc39d874503a6002c03b80630006136442340218012006e08a81110036030c441802f004256542c94021805e030c44188a7004209dc3df4021818622a40178077017a5a34182401b8222229c125400b81ba002c03b8063003609749fd401b80161b8c06e807700c6051c9c48003085a064400d89e705f1006e03b80630042006c0a3803107ca01c603b815500c500c6010801b00ee018c0a382ff00ee018c010801b028e1eec00180cd2061006e038802100161b8c03b8063000600c40da979507ce0a5cb08801b001e081a018c07700c61eec005938900e200840f386e300064e4cb088701013a3cfc35d905702be3a84821903d027a0aa44599031073e416a010c00900161b8c03b8063000600849fd892305f9008603b8063004201fc13140218016255c371916b00f6083a005c031018601dc0318003001638cc02386bd0862008400490c308960254936870523ae1c04716834f274e241405092890c4e077c4f5841a8043002c35e802101be1eec22895ba804301c4018400b81d603a408a803100ee018c0748705014e10b4050812b028e000c861800b018600848ce86dd032103a60748009085a00c4061807700c6000c22580950e0a0fc428280a7014204ac07986650b6e38e42f585e922ce4a44a0840f394660aca074c0eb0062020c038802f018601dc0318003114a10a41ca886b0212115403f80e901e605a2084c0c300ee018c001869508be561c48f86cc81d701dc0318003086a03ac85f884081f7) (q (ReplayFast.packedGroup 6 0xaa400d802b0206000c016804b02b203bcbf08340802f00ac005810b002a093400b838c8057002c08580150056072c00b83ec805759f4085802b07ca006c001802d0552002c0ac839702e203240db810d14ce504493d834080570aa4005800302b201d4085801b040200541f681bd0056013c171408b851217547609025053e3ff2030c06101da022c15480610152059c0b5800d117a087c75182a900c20034054816702d622f4105821f23de022c00287810332140c04a87970381022e15480610152059c0b5800d041622f410f826d043a028c062803f096607ac04581a106b209f20ccd2fb00c105ae286934b04623cbc97b81bf0009059e1548050829b08f422a814c82a30b4c555406180c212cc01f923a80c303141548061022204542d28099000a05ac0e08f2d05ba05440b3823482d7545403041678a7205aa030c22f0e0a0182062c0c5055204ac0b38503000a3ebc2e98f3882cf059c08ec0c90239059e09582a90b49031601f8207096627a200ac04500ee0f9c00a81fa80ef0c7c0d64061a476066202cc0c904e9014e00180c5060206ba01ac68b2ce9005600a814700c1005603b805307d200541348391002b014c1f4801526ba0f9c23982070c4200d402c8e6101c1016602983e908e65b3a00ac1670412014c1f383e9283e083c239846d08ce095c02c94a508360b3c16582e50d960052107c16700a6083c104941f1ef9083e02983e901c2059c104805307ce027c95283e92e723984239846704ae0164a5283ac80a7083c0298167813e179c0da4053841e08440b38053028e0084bb04235801a082a116c23508c505263cb8f76816302c40a4411d81ce0472085c0030216006a0b2c165000901b603681ce81db039c0e9407b80160424076817d00f5089e2a884b083fb57048c492fa83c30d440ce41b7800600b41548201036e09240cbc04f29d105ce0b982810511007600e8196820332940808c6683bb006c108804929110726064855c838f27c408b414382a617ac97c85ec8267050c060407b92d64b3a028c577038e07240e3857b03ba01440e3857b0b222b3403d8021058501eebdb82f711e9014601d8051058604cc0b081c70af6164455b8a6510d6550c03d4051826605840e3857b00a207762c889828267071c2bb813283930584099c1f50265071e0e382c30aee07d20e3c2e10b12071c652843d020d071e1708589007630e40e381612c1e364c2478dd4838f0b842c493751ba904ce2bd82c30b221c744ee88f510e604cc0e38b0482670b0cb078132838f1f74161408983ba0222099c2e10af604cc56641bf8ba63e920cbc96f1d0103ce22780f32345063672c82991cad05ce72e82b11cbd0186a02806102a905361d4823c829725f498d414599c63164b0b8cfe827b002c2d24137826e1bac8bd800f095504de064853905d903ae26484c70d0e05ca00dc01b019a09c2074c0c902e103661ef83cd1b05006e382800b03060aa40c6400b827a1c1409e80e922de12cc06c801b026e06fc254814b0006413476b90350016007c80285310dce051491d803f04ca413c0cb80dd05e608b469c40e9827a04dc0df84a905b9036600d813d026e03ac7e2401b827a04dc0df84a90006006c07589a500160a3200dc0e9027a000c00d80d881d304f400180e90e660ac481c40e9827a053407481c8837f1a1c09b813d00161c14143818d806e037200dc14b027a006a046c18d053602320c6ce9905323a6a0a8c2991c29002e0a5813d0015052e0c68151029604f4001801e831b04f43824151826e04f49df41499cde0a6c7d340f3889e07342ed40f18ae20a52075c70501e603c49bf80eb016a060a079c0f126fe16940a880ab038d03c69bf89a50e0a03ac001847902a103ae0888705029203cc2d28003134a0a1c70680eb098e09dc2ee8e4b0ca1007e0789035003e3a6a079c5a502921c140888003134a03ac0798e0d04ee131c8bd85df02f60594b4941498e0a23dc4d2814389960b72060c2270502007c7cc40b1850209aa052c0e7098502660a981d3004901de0068045885a05e2012c705004a00fc25982dc804b009402490f11bfe22f2020c63f0f3900fe0df80b1008a00fc04c8187014a1bc428786a902a6045c31280ab0256003483790a30bce1dbc8a5820b0676286c36381eb1e9a050c02089bb04ce20bc43f82bd00ee03043d487ae814b054c11180ab04b6029437c807b831a164403d4099807e02c402281bf001a0264055800d0f2e1ce483040998f2e417a03bc797013100fe0df803f00ee3e620a1c00d04161bb44ea933280ef02c4022823102a601dc9a481490bd101de9a481530162011411881bf001a17a42f5905d1fea45b494881ff202e42241b8829d01c100fe0a980b1008a06fc118800d00ee00fc28285e925223e143ca8faa807f00fc28780a902a6045c31280ab001a02940f0965f041621e42f3814306964de48bc94728287088c093814305ae274a0f0c03f276a019e00688bc807f00fc0e5878300cd00fe055850f02a6088c12d812b046200340528035007e179c0f090a120ce26ec80d8f4106f61c7466c41e184c207840fe82ab1fc23cec295837b05c216246c942618f4e008a0fec1e1053a0aac3d38735204107860c6852b1f790636170858919e900fe05581e102a6045c2e681e7124a07fc78c85c5007e) (ReplayFast.packedGroup 6 0xac7bb86b724da0004045888d013a498c41d80228057000c00d806f1cca029c00580650de201542874023805608a47ad4017804600a400b81df06ee000c7b9803905e2006c0248f6f073a0e847ad802d00d61b6c07d828a8093000c0118029002e01bc73293df1e1e07e406e403980520194011801b002e000c04680390092013c28280dd1ef63dbc02b81f927be3c3a02bc0930052005c0018f6f1ee63ca42b181f30ba62efa027c00b0006019405d8049803649bc07381d3134900e60eb800b0462013c01480650036005c1f983770072015c03a8087265649bc28780e7009101d60328715009e002c00b83f507e60ddc01c818f000601d40ab80cb00fe0074970919c80ff3a1c5ef4075804600a41dc804f002e0fcc1bb803900ea020c03f931d22ba007203fc023002e00a44bd800b0256000c0498f2d0f4e3dcc2b1807e810705145b6407f8ba63cca03accc319ce33fc2428c5c80af008c005800302b2282c0ad403980de019400d800b0006015c0508159007206e403c8e5b1cc639ac2e98094809f00a4032801b0016039c0668117005604340fe402b8d26001c4d240298016006c0a9824b04c601940118017000600ac01481590072066c0bd402980ca006c0058231009e1adc282926d0051013e00d802b00ca098c4d2926f009d00ae032800b0036098c9f5801702c2054c125817700ea00e409c808306f2125c361807f00560aea041c01b00ca01d401c8263134a028400580a703160744b3c82bf08aa0ed203ac00b003605f41318177002e05840958003124a1e9c03a817b0eea026cb7883f280eb002c00b8153049601fc0ce406f80ca01d4001800b01061adc0ad85430aaa4ae4037872280eb000c005808302b601942aa81828073000c005815902b602fc0118e47072e006c03a82630376155401c8183092e564a03ac00b0006056401180750036005c090805529d1026e01c92ed1249019600582230036000c7ba8f7901363ddc046850b0a0a3dc412d852b00ca3b9409f87351ef65af48eb4065802e05840018f7300163dd400d812d0c020192046c003001605640ad8e65011a07c40fb83971e1d026e0018f7900160502027c00b000602ea015c00b0006206c01c91c48047033400581f524aa00ac00b97bd0036002c98d8113009e029c07283f303aa0b5418d850f096204e4af48022809f000c005815b009e16cc16a402b8036002c2c1802b29da029c0cb404f8016060400d81ef009e0d0204ac6db0309024e00580031ee9023600b80dc8117176436b82b880ab1b04115404980062a344d240438e0a070a01fc015056500c60248e928033054c127400d8e961b1406b863280130034bbe400781da1c1401f8009003201640188007013e151c2a4809f000e067c00d953d0862010c04982028087067400d892904f2063414d8f248063006c02c8019007e00c4382809f0a8e15240cf8043047a07b404b4043803200fc01ec705011900c600c803f04e500ae0a780f2803b039ca2f4019801203a4005812f0169002601f80c9002e006400e812f02ba00ac28781810d7a0874004936b007a022c8eb8316805700740978019007e01549ae8431005629dc018800701460874998809b007b005411e8032806300fc00a801700321b2402a801d005600c409780c726ba065400286e30dbe1b740739211029a10542438f2d0da2089a018c01d00324d7436480c9025e005c01f854105ae00cc0038031082a039c0ca8633000a49b42dd816f1e5900c600e812f007e006436482d70066001c0738e2c8057007400c935d019204bc0ae8017007e476c093803d057e00ac540803101c6048c02182d708aa278c18a4043857e03242ae82450c620c241b2835b041900c600e8017019204bc0ae8127005600fc003871f0dba141c06f402b802e032400e812f02ba006405196332286157416c8032803b00649d9803f0032005c382809f008e00340159488803300c400c80328013002486640198062006400e8dff012a0b7c111825c806300fc02180190062060435d84a30455010e38280188063006400ec12f0e09006601f8019003a001c2a4809e803b006400b803f008600ac137812f003a143a00cc03f003204bc287830b025e0076250822a803300fc00c802b001a077416e4019802a001c097809f0a8e023400b953d086200640038017002a09b411e8303060e027c29c80c9006204443db916d0646082200cc007025e027c2a38017002a0074a9e843101b6005c00a8007025e39ec00c800481b70a6473d85d30d2e0a22063c0c904b21c7cbaa403f81da00fa04ac0c9038d022e16c82d702bd00fe00d803f22c6031a01fc0950e0a022c259801b018e00fc05a40c7812a031638280c0803f08f400f408ba2de48eca0d93e7003600140b9808b0baa0ac41408eae812b49e49d9916f012a3982059c1c527cd025603980db09fe012400b80b280f703842488f1c80bb017408040338066052408d404baade4c6c8d78255018e045478040338e0a14347ba801701da0142016c2af000100ae0ff8060802f0aa4005800302b2006c0168017000e060cade807b040208c400a817101924ef4902802b009600cc8ab853b021e03c2025c015001605c4064802b07da042a015c01b000600b4154800b02b2005c00381832b7a080490293bd0aaa046200bc0170016)))) (q (q (ReplayFast.packedGroup 6 0x59401080690bee008a017c06d0015008e005806d174d000e0348241021205c400980210102002c00180370c1604bc6d985331a4e11540058db30a66349c15f807d04321c747788e4b012e0d441498ef48007020403482370152033c01180eb000601e41cb802100d201c42f7878307e5004e005807d0cba1aba004c00b00fa197400497e28017002c009802f168a0054613843d015900be0058013005e309c21e86d2805f002c009823700ee006c5fe8089028e3be2009c069005e0084009402f886a01a410c802100ae0afc017809708aa01fcad08049087a585c367800504a20b1c21e968d1ba9012610c82bf086a025cad0804900a236c4321871d19c61be4a1f87611b71015e0108057059201a403f805b046e5c9c3678869218e42fc02e830f1b25015e010805b00ae431c43486f30042016c02b88230fea08dc06690bf00a20364671405b887a110c6924057846e0084a83800513ce1c9485f8057047206943c18109006e021ca7080d50185015e066805700b90116382818701c23ec201cc03902c200769ba8db28017002c00e8161008a0f7c21e82532bae3752022c00b00b6088411b814700c2011202dc0a31b61011611b801b001600740b082210126011405781a71e72031c02d40af8146364a02dc0d700b501160b091ad000a06a40228f388127006c0668ef8808b06441d0804480c308cc04981b5089610b423b831f0ab2383406280af2442584a00ec00b003a10f405c8106803b002c051806e801703b40054013974a10045de400b8e0a00dc15082ad000a03240b880e7002614e406a80b1177a061c70d8137003a1944030800a81cf02645de40a78842432a04fd11b013d015e21180a68013015c004405580aa0022027c04f001101b687080088007000c036400d81ce003202ec05d001100c6001803080a3000c028408f811e0022077c2ef001103ae00181ce81cb0b44004408580060212071c0031559038615380088123024400440dd81ce17d206dc003118903664c2800880b7016c004404d8006013206bc00326c50356073897881a3000c97340cf80060e92066c6750011031e00181da818b000c1a140bf81ce227a05dc0030f0d001600180048173594400440b5800654f2059d551001102be00180f8815743fc00440a98006476a053d4270011028eb7c800881435954004409fa532002204ed5490011026e0019208812b3c0c004409381ce11fa046c13b0011022607e800880fb03fc004407581a20022039c135001101ae001812480c716240044059815200cc023c35504790096073830b04aa09da00fc0e72636115c0a58465127d007607380c9022e02c406085df2761003e07381d30fa2003a009c1b323420302004c0090025005e0738003047e068c551821b028e11fc2258015085611ec03a8179017249dc15195648013000c0108009002a0584189860b1571004e00180130112000c00482e10026190c588851d0586005c55897bb0a9623a447c800304260024170851d00262c4c0bf85c1153e21149be865d158d005e001800905c2004c321871d16222c4c3b0879d11e2224c29b80cb00c5004e0018009002605841ef822d05c1004e0018013002e10dc21c94e50039005e0018013002e4df400ec34d0006004cb0785f7160d005e00183c700120b8412980030026583c136800905c22abc21c871d002d004e001826d0026000c22c800902a20b82009c00300120b8432297b711ea21ccb1c87dd234e004c00e911515ad00760018abe8027000c009810515a9005e001800905c2190c1e388de8027000c56c400f8e0a02c2004c0e700b2116407680090e0a025400784cf27ce01f42ef87b7003a1e34ab7840908261054009801f276602cc2a9401380060094b43400f81ce000c04a80ed0012016422c801313ce003c265807327ee0094b5c87b7015e4aa4067804700d6320407a400f801e03b4062401381da024a007c00901da03ac076811d0e0a0814ad280170026003c2538143011a194200bc0e70192045c076800900b211648b78095095e1a1c1ba93b3029a005a04ac00301da002498592f300fa081400382ad15c50026076870501da02c407680952f36002445e409581da0b72004c0ed0e0a0b74076870501d2067c00b80090161024e00182a10699023608f94a8810f0764b1e405980b2021a045c1470085021e0018087153e000c3058b12810f039c00180c9010e2b1c22b815d26fa4354097834d2abe1c140988b10810f000c043812f055a2c4a043c003010e02260c4834c810f000c0448ab10c8e08540558b1328165a2447488f321764b8c06581c91622146c32e85bd1089020e00c8042801701a4005404b8096495203fc0d904850186030836280eb051cb45406f802a00e2035c10901a901a6001826c80cb00542444057a29a235402ac2d117c9013e2c8871d28861be446a9549218e0fdcabf8423184d01260038ce28073000c17081e5184a191c2148db3281623cc85d822501965b9c6ab84312d1205d43b08ce10df200e47e097a71c963e649de953c807310c4073967d04be38b4bcb8411032500ae0018b07183a5be46ca402985220a641408eb680470424468401b8006049a00bc547138d002e10489590341000e014806f0036002c0018e650142005c282931d0175005e00d800300ca3dcc00b8f2900d2) (q (ReplayFast.packedGroup 5 0x2c008805f192202f43b0804111e2233c0728c528017000c008805f0016007485f801517a10076001801100160f7c5474011806e015c008401987be0052008c00b007600441ef8015045a30ea00ad10525dd0046005803b185230943b0871d00820124478400b8016018c00a83df08c621bc41f886b219e446c3e784210442191cb6e92e30f4635cc06580730e2a1ce421882a50f3e02d2005c01d002a0f7c231886b223602ac437883f219e1f3c1108601000a1e0c005802b0c8e5b7497183572cc610e46b680cb02ea00640fb87910f3e009a005c601000a00dc00a83df08c621bc3fa81b1023e0044065800a803b000c00a83df0f9e017c231886f119e55bc39282850e81006600a83df08c621ac88d80ab0442091a00ac0a3003a00649ba80148033000c9ba805f08ae086cb6e8d5b03ce33941f080070d161a4c34c90b30e62029467283f323a900566728035000d002e02b808e8007002c031802903ce01f411b8003002a00dc0144015825e098c776800501c65ed2001c019028e000a009c13d0089000e00180290026005401c4019800600a40098015005e4dd400c8db2805f000c1108237003200bc030801a805f002c03e8ef88033002c031802903ce01f432e8237005e08ec79c88230fea0234048812f0032038c782402f805206a404180048053000c005807d0cba029c00a802900a20054014806f030e032411b8171005e006c03687050132094406089b5016100be005807d2bb100a6005807d046e008c0c380450052006caec4029830e08dc005807d00da1c141288eef026626d406d80b0804703b40b040158006002c03a80b301421fc41fb809e8013005401f8161028e00640454003805e016c0c3800b00c6008c001807d00120174221872b0e82235446b90d9219e0bec1fc8043028e50346144009805e008c0018071005205840378055001100a6017805b0046000c014808b167d00a6038805b005e061c005800300fa005408e802900da03742da804e80531c1406f8f070ee60a840148099000901c602d802f0046000c392815501be2cfc038804f809e2f9203bc70505060b72027c02f009e001c03740718ef601b6150800480b7002c03680230006016c00a80ed00de2f94027c003002a013a02ecb39002a2fda02dc161167e098c01f405181da01ba011c037046e002c028801b0046000c03e805700b6051c0da81550efe182c9378f090e3a30ea02dc01300a2000c0b1405784c6008a028c02300a2051c0418055828e000c11b806080a3004c00580230006197401b8263184a002439289e7182a46ac4118049919e0152011c6010009000e00181650c02) (ReplayFast.packedGroup 4 0x2f5c031801b1796007407b812f012a1e9c008401d80060ada00cc003023a2f5200bc00300be502c47a88730006028c39380ed00060056156805e8023000c00885f700be002c2e68045004600240228059263655bc14789e28023001400a937d0016004200ac0010f1e005439280df056a10dc004801b01de3bb200ac00b000600243c7878b2bc22d4c03480e9010900260058008802303a40b0400b8006005400580ed006d002e005842d00161124551821b00220064069801d0042014c20d816d004e4fac00b8338804f00840058449258a2a8c10d80110032078c00e81ab03ce01341f89391013500860b4800a803b0084005801d29da111496281a3039a2a8c10d81e7085a11d410b841b0a7e02ec05f40218042002c00e8445258a53b40d18aa30436079c013842d063e00a410b8053083500a600881e90ede002c00c81ab00f5009e005801d088a4b140d194ed0436079c01382170759009e00c801103c50086005801d003227da00ec0030029006600581470032079c0ce8021001500660058021001610ac0f396930032007475288bb22cd00760f39693001610ac1f1916704362a8c224932d00a6078200cc56b0023000c00880158c16017a008c00b036a051c22481a31546079c06896d5016e0e84032400b8006004402f80190006))) (q (ReplayFast.packedGroup 3 0x2c0068003006600543e88128802b002c008801500661e9c0068007000608fc98d82d5017601ac0258340802b003c001800b000e0034019959f24aa0d5416a801f007a49b40124011801e000c92d964f2db655f2007c00b2c1e000a005c00d00160582006c011000e000c074812f08ae4df403b80c90a7200343828067001d004600180e9025e1f4438282dd006202c2003c21b0007000c00380ed0029001e00580090006001c5a980690109001e005800700d20902003c003002e108c0038adb0139001e001801717aa006415b80030022005c5eb806301d204bc0c3806d0e821c9406f8bc90ef6001a008c003002e) (q (ReplayFast.packedGroup 1 0x240028457263608fc0008777056a4c74016830d04790006000800d0026003cacf926d00060024003800b001a495400a801105aa007c0128046802b) (ReplayFast.packedGroup 0 0x100064df400540018006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36679 : (runProg 6 (evenMask 217) (s36679,get4 s36679 0) p36679).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H4 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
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
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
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
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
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
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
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
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4261 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4269 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4287 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4473 := (m.poolC true [26, 35] [16] 0 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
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
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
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
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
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
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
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
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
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
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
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
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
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
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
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
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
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
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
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
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6317 := (m.poolC false [15, 39] [12] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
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
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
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
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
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
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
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
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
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
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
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
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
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
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  intro h16 h24 h44 h56 h60 h62 h64 h80 h84 h86 h103 h106 h120 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u22 := (R u86 Z1095 86)
  have u29 := Z1466
  have u93 := Z1467
  have u108 := (R u44 Z2242 44)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have good : Claims4 f s36679 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3417,(R Z7567 u24 24),(R u1 Z3 1)⟩,⟨Z594,Z4425,Z594,Z594⟩,⟨(R u29 Z1475 29),Z5109,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u60 (R u44 Z2252 44) 60),Z6182,(R u60 (R u44 Z2252 44) 60),(R u60 (R u44 Z2252 44) 60)⟩⟩,⟨⟨Z139,Z3641,(R Z7731 u64 64),Z139⟩,⟨Z955,(R Z4631 u103 103),Z955,Z955⟩,⟨Z1659,Z5247,Z1659,Z1659⟩,⟨(R u49 Z2493 49),Z6797,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z310,Z3982,Z310,Z310⟩,⟨Z1177,Z4839,Z1177,Z1177⟩,⟨Z1850,(R (R Z5392 u84 84) u103 103),Z1850,Z1850⟩,⟨(R (R (R Z2676 u84 84) u120 120) u124 124),Z7132,(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R (R Z2676 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z475,Z4156,Z475,Z475⟩,⟨Z1374,(R Z4972 u106 106),Z1374,Z1374⟩,⟨(R u56 Z2036 56),Z5654,(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R u127 Z3043 127),(R (R (R (R Z7433 u16 16) u24 24) u64 64) u80 80),(R u127 Z3043 127),(R u127 Z3043 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3463,Z7619,(R u65 Z28 65)⟩,⟨Z671,Z4476,Z671,Z671⟩,⟨(R u29 Z1503 29),Z5133,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2314 109),(R (R Z6337 u16 16) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z174,Z3688,Z7803,Z174⟩,⟨Z993,Z4741,Z993,Z993⟩,⟨Z1750,Z5271,Z1750,Z1750⟩,⟨(R u113 Z2519 113),(R (R Z6828 u24 24) u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z347,(R Z4019 u103 103),Z347,Z347⟩,⟨(R u86 Z1230 86),(R Z4868 u103 103),(R u86 Z1230 86),(R u86 Z1230 86)⟩,⟨(R u109 Z1905 109),Z5532,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u86 Z2779 86),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u86 Z2779 86),(R u86 Z2779 86)⟩⟩,⟨⟨(R Z510 u106 106),Z4203,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1396,Z5002,Z1396,Z1396⟩,⟨Z2074,(R Z5687 u106 106),Z2074,Z2074⟩,⟨(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R Z7451 u16 16) u80 80),(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3517,(R Z7657 u24 24),(R u1 Z45 1)⟩,⟨Z750,(R Z4527 u106 106),Z750,Z750⟩,⟨(R u29 Z1565 29),(R (R Z5165 u103 103) u106 106),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2336 45),Z6534,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R u65 Z226 65),Z3758,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u93 (R u86 Z1076 86) 93),Z4770,(R u93 (R u86 Z1076 86) 93),(R u93 (R u86 Z1076 86) 93)⟩,⟨Z1791,(R (R Z5333 u84 84) u106 106),Z1791,Z1791⟩,⟨(R u113 Z2554 113),Z6872,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z382,Z4067,Z382,Z382⟩,⟨Z1322,Z4911,Z1322,Z1322⟩,⟨Z1957,(R Z5560 u103 103),Z1957,Z1957⟩,⟨(R (R u56 (R Z2865 u24 24) 56) u64 64),Z7371,(R (R u56 (R Z2865 u24 24) 56) u64 64),(R (R u56 (R Z2865 u24 24) 56) u64 64)⟩⟩,⟨⟨Z543,Z4234,Z543,Z543⟩,⟨(R u60 Z1417 60),(R Z5031 u103 103),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2145,(R Z5733 u106 106),Z2145,Z2145⟩,⟨Z3319,(R (R Z7476 u16 16) u80 80),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3589,Z7692,(R u1 Z99 1)⟩,⟨Z883,Z4572,Z883,Z883⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5222,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u127 (R u109 Z2411 109) 127),(R (R Z6779 u16 16) u80 80),(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩⟩,⟨⟨Z282,Z3860,Z282,Z282⟩,⟨(R u86 Z1139 86),(R (R Z4791 u84 84) u103 103),(R u86 Z1139 86),(R u86 Z1139 86)⟩,⟨(R u44 Z1826 44),(R Z5364 u84 84),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u113 Z2604 113),(R (R Z7053 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u1 Z415 1),Z4122,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1348,(R Z4938 u84 84),Z1348,Z1348⟩,⟨Z1976,Z5608,Z1976,Z1976⟩,⟨(R u62 (R u60 Z2958 60) 62),(R (R Z7414 u16 16) u80 80),(R u62 (R u60 Z2958 60) 62),(R u62 (R u60 Z2958 60) 62)⟩⟩,⟨⟨Z562,Z4378,Z562,Z562⟩,⟨(R u60 Z1433 60),(R Z5075 u84 84),(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨Z2231,(R (R Z5817 u103 103) u106 106),Z2231,Z2231⟩,⟨Z3357,Z7495,Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3424,(R Z7575 u24 24),(R u1 Z12 1)⟩,⟨(R (R Z613 u80 80) u108 108),Z4429,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u93 Z1484 93),Z5117,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u44 Z2257 44),(R (R Z6294 u16 16) u80 80),(R u44 Z2257 44),(R u44 Z2257 44)⟩⟩,⟨⟨Z148,Z3647,Z7738,Z148⟩,⟨Z960,(R Z4652 u106 106),Z960,Z960⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5251 u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2507 113),(R Z6806 u24 24),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z317,Z3994,Z317,Z317⟩,⟨Z1182,Z4843,Z1182,Z1182⟩,⟨Z1857,Z5509,Z1857,Z1857⟩,⟨(R u49 Z2682 49),(R Z7166 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z483,(R Z4163 u106 106),Z483,Z483⟩,⟨Z1383,Z4980,Z1383,Z1383⟩,⟨(R u56 Z2040 56),Z5663,(R u56 Z2040 56),(R u56 Z2040 56)⟩,⟨(R u60 (R u44 Z3055 44) 60),(R (R Z7438 u16 16) u80 80),(R u60 (R u44 Z3055 44) 60),(R u60 (R u44 Z3055 44) 60)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3488,(R Z7631 u64 64),(R u65 Z32 65)⟩,⟨Z714,(R Z4487 u106 106),Z714,Z714⟩,⟨(R u62 (R u29 Z1510 29) 62),(R Z5141 u106 106),(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u109 Z2319 109),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z182,Z3710,(R Z7816 u64 64),Z182⟩,⟨Z1003,Z4746,Z1003,Z1003⟩,⟨(R Z1759 u106 106),Z5279,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u49 Z2525 49),Z6840,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R Z351 u103 103),Z4025,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1254,(R (R Z4876 u103 103) u106 106),Z1254,Z1254⟩,⟨Z1924,Z5536,Z1924,Z1924⟩,⟨(R u56 Z2794 56),(R (R (R Z7295 u16 16) u24 24) u80 80),(R u56 Z2794 56),(R u56 Z2794 56)⟩⟩,⟨⟨Z519,Z4211,Z519,Z519⟩,⟨Z1403,Z5006,Z1403,Z1403⟩,⟨(R (R Z2081 u103 103) u120 120),(R Z5709 u103 103),(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,⟨(R u127 Z3244 127),(R (R Z7457 u16 16) u80 80),(R u127 Z3244 127),(R u127 Z3244 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3538,(R Z7665 u24 24),(R u65 Z65 65)⟩,⟨(R Z772 u80 80),Z4534,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1582 93),(R Z5173 u106 106),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 Z2357 109),Z6578,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z244,Z3763,Z244,Z244⟩,⟨(R u93 Z1088 93),Z4774,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R Z1813 u103 103),(R Z5342 u84 84),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2558 113),(R (R Z6936 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z391,Z4075,Z391,Z391⟩,⟨Z1329,Z4916,Z1329,Z1329⟩,⟨Z1963,Z5572,Z1963,Z1963⟩,⟨(R u113 Z2921 113),(R (R Z7400 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z547,(R Z4261 u84 84),Z547,Z547⟩,⟨Z1421,(R Z5057 u84 84),Z1421,Z1421⟩,⟨Z2156,Z5756,Z2156,Z2156⟩,⟨Z3325,(R (R Z7480 u16 16) u80 80),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3614,Z7707,(R u1 Z103 1)⟩,⟨(R Z908 u22 22),(R Z4596 u106 106),(R Z908 u22 22),(R Z908 u22 22)⟩,⟨Z1639,(R Z5227 u103 103),Z1639,Z1639⟩,⟨(R u127 (R u109 Z2424 109) 127),(R (R Z6783 u16 16) u80 80),(R u127 (R u109 Z2424 109) 127),(R u127 (R u109 Z2424 109) 127)⟩⟩,⟨⟨Z286,Z3873,Z286,Z286⟩,⟨(R u86 Z1144 86),Z4816,(R u86 Z1144 86),(R u86 Z1144 86)⟩,⟨Z1830,(R Z5368 u84 84),Z1830,Z1830⟩,⟨(R u113 Z2614 113),(R (R Z7072 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z440 65),Z4134,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1353,(R Z4942 u84 84),Z1353,Z1353⟩,⟨Z1989,Z5612,Z1989,Z1989⟩,⟨(R u62 Z2965 62),(R (R Z7420 u16 16) u80 80),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨Z567,Z4387,Z567,Z567⟩,⟨Z1451,(R Z5079 u84 84),Z1451,Z1451⟩,⟨(R Z2236 u108 108),(R (R Z5970 u16 16) u80 80),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3375,(R Z7506 u24 24),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3451,Z7582,(R u65 Z20 65)⟩,⟨(R (R Z617 u80 80) u108 108),Z4446,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u93 Z1489 93),Z5121,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u60 (R u44 Z2262 44) 60),(R (R Z6309 u16 16) u80 80),(R u60 (R u44 Z2262 44) 60),(R u60 (R u44 Z2262 44) 60)⟩⟩,⟨⟨Z159,Z3671,Z7755,Z159⟩,⟨Z981,Z4675,Z981,Z981⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5259,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2511 113),Z6815,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z323,Z4006,Z323,Z323⟩,⟨Z1193,(R Z4851 u103 103),Z1193,Z1193⟩,⟨(R Z1866 u108 108),(R Z5513 u103 103),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u113 Z2720 113),(R (R Z7191 u16 16) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z496,Z4167,Z496,Z496⟩,⟨Z1388,Z4985,Z1388,Z1388⟩,⟨(R u56 Z2046 56),Z5667,(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨(R u60 (R u44 Z3066 44) 60),(R (R Z7442 u16 16) u80 80),(R u60 (R u44 Z3066 44) 60),(R u60 (R u44 Z3066 44) 60)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3496,(R (R Z7642 u24 24) u64 64),(R u1 Z37 1)⟩,⟨(R Z720 u80 80),Z4514,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 (R u86 Z1531 86) 93),(R Z5149 u103 103),(R u93 (R u86 Z1531 86) 93),(R u93 (R u86 Z1531 86) 93)⟩,⟨(R u109 Z2326 109),Z6366,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R Z190 u84 84),Z3729,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R Z1011 u24 24),Z4757,(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨(R Z1763 u106 106),(R Z5287 u103 103),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u49 Z2530 49),Z6848,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z357,Z4030,Z357,Z357⟩,⟨(R u93 Z1286 93),(R Z4884 u106 106),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1943,(R Z5544 u106 106),Z1943,Z1943⟩,⟨(R (R Z2836 u103 103) u120 120),(R (R Z7301 u16 16) u80 80),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z529,(R Z4222 u103 103),Z529,Z529⟩,⟨Z1409,Z5015,Z1409,Z1409⟩,⟨(R u45 Z2090 45),(R Z5717 u103 103),(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R u127 (R Z3259 u125 125) 127),(R (R Z7462 u16 16) u80 80),(R u127 (R Z3259 u125 125) 127),(R u127 (R Z3259 u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3559,(R Z7675 u24 24),(R u65 Z69 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4556,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u127 (R u93 Z1592 93) 127),(R Z5196 u84 84),(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨Z2382,(R (R Z6716 u16 16) u80 80),Z2382,Z2382⟩⟩,⟨⟨Z262,Z3773,Z262,Z262⟩,⟨(R u86 Z1127 86),Z4778,(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨Z1818,(R Z5346 u84 84),Z1818,Z1818⟩,⟨(R u49 Z2579 49),(R (R Z6942 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z400 u80 80),(R Z4091 u103 103),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1336,Z4925,Z1336,Z1336⟩,⟨Z1967,Z5592,Z1967,Z1967⟩,⟨(R u113 Z2934 113),(R (R Z7406 u16 16) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z554,(R Z4270 u84 84),Z554,Z554⟩,⟨Z1425,Z5062,Z1425,Z1425⟩,⟨(R u44 Z2197 44),(R Z5769 u106 106),(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z3331,(R (R Z7484 u16 16) u80 80),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3618,(R Z7711 u64 64),(R u65 Z117 65)⟩,⟨Z936,Z4603,Z936,Z936⟩,⟨Z1647,Z5235,Z1647,Z1647⟩,⟨Z2469,(R (R Z6788 u16 16) u80 80),Z2469,Z2469⟩⟩,⟨⟨(R u86 Z290 86),Z3877,(R u86 Z290 86),(R u86 Z290 86)⟩,⟨Z1148,Z4827,Z1148,Z1148⟩,⟨Z1834,(R Z5376 u84 84),Z1834,Z1834⟩,⟨Z2628,(R (R Z7077 u16 16) u80 80),Z2628,Z2628⟩⟩,⟨⟨(R u65 Z452 65),Z4142,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1357,(R Z4946 u84 84),Z1357,Z1357⟩,⟨Z2000,Z5620,Z2000,Z2000⟩,⟨(R (R Z2996 u106 106) u124 124),(R (R (R Z7424 u16 16) u24 24) u80 80),(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩,⟨⟨(R u44 Z574 44),(R Z4394 u106 106),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R (R Z1463 u84 84) u124 124),(R Z5083 u84 84),(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨(R Z2240 u108 108),Z6006,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3393,Z7516,Z3393,Z3393⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3456,Z7599,(R u65 Z24 65)⟩,⟨(R u109 (R u93 Z654 93) 109),Z4452,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1494 93),Z5129,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2303 45),(R (R Z6318 u16 16) u80 80),(R u45 Z2303 45),(R u45 Z2303 45)⟩⟩,⟨⟨Z165,Z3679,Z7773,Z165⟩,⟨(R Z986 u84 84),Z4737,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1734,Z5263,Z1734,Z1734⟩,⟨(R u113 Z2515 113),(R Z6820 u24 24),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z332,Z4012,Z332,Z332⟩,⟨Z1198,(R Z4860 u103 103),Z1198,Z1198⟩,⟨(R Z1870 u108 108),Z5522,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u62 (R u56 Z2745 56) 62),(R (R Z7196 u16 16) u80 80),(R u62 (R u56 Z2745 56) 62),(R u62 (R u56 Z2745 56) 62)⟩⟩,⟨⟨Z506,(R Z4190 u84 84),Z506,Z506⟩,⟨Z1392,Z4993,Z1392,Z1392⟩,⟨Z2052,Z5675,Z2052,Z2052⟩,⟨(R (R u60 Z3074 60) u64 64),(R (R Z7447 u16 16) u80 80),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3505,(R Z7648 u24 24),(R u1 Z41 1)⟩,⟨(R Z745 u16 16),Z4519,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1554 29),(R Z5157 u103 103),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u62 (R u45 Z2332 45) 62),Z6426,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩⟩,⟨⟨Z194,Z3738,Z194,Z194⟩,⟨(R u29 Z1056 29),(R Z4761 u106 106),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1783,(R Z5329 u84 84),Z1783,Z1783⟩,⟨(R u113 Z2550 113),Z6857,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z4051,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1304,Z4907,Z1304,Z1304⟩,⟨Z1951,(R Z5552 u106 106),Z1951,Z1951⟩,⟨(R u56 Z2852 56),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z536,(R Z4227 u106 106),Z536,Z536⟩,⟨Z1413,Z5023,Z1413,Z1413⟩,⟨(R u109 Z2128 109),(R (R Z5725 u103 103) u106 106),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u127 Z3300 127),(R (R Z7466 u16 16) u80 80),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3569,(R (R Z7686 u24 24) u64 64),(R u1 Z89 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4564 u106 106),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1606,(R (R Z5200 u84 84) u103 103),Z1606,Z1606⟩,⟨(R u45 Z2393 45),Z6758,(R u45 Z2393 45),(R u45 Z2393 45)⟩⟩,⟨⟨Z275,Z3829,Z275,Z275⟩,⟨(R u86 Z1134 86),(R Z4787 u84 84),(R u86 Z1134 86),(R u86 Z1134 86)⟩,⟨Z1822,(R Z5354 u84 84),Z1822,Z1822⟩,⟨(R u49 Z2590 49),Z6982,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R Z404 u80 80),Z4099,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1343,(R Z4929 u103 103),Z1343,Z1343⟩,⟨Z1972,(R Z5600 u103 103),Z1972,Z1972⟩,⟨(R u62 (R u60 Z2947 60) 62),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u62 (R u60 Z2947 60) 62),(R u62 (R u60 Z2947 60) 62)⟩⟩,⟨⟨Z558,(R Z4295 u84 84),Z558,Z558⟩,⟨(R u60 Z1429 60),(R Z5066 u106 106),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨Z2209,(R Z5791 u103 103),Z2209,Z2209⟩,⟨Z3339,(R (R (R Z7488 u16 16) u64 64) u80 80),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3633,Z7721,(R u65 Z127 65)⟩,⟨Z944,(R (R Z4623 u103 103) u106 106),Z944,Z944⟩,⟨(R Z1655 u80 80),(R Z5239 u103 103),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R (R Z2484 u80 80) u108 108),(R (R (R Z6792 u16 16) u64 64) u80 80),(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩⟩,⟨⟨Z295,(R Z3946 u106 106),Z295,Z295⟩,⟨(R Z1171 u24 24),(R Z4831 u106 106),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R u44 Z1838 44),(R Z5384 u84 84),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u60 (R u56 Z2646 56) 60),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u60 (R u56 Z2646 56) 60),(R u60 (R u56 Z2646 56) 60)⟩⟩,⟨⟨Z465,Z4148,Z465,Z465⟩,⟨Z1362,Z4968,Z1362,Z1362⟩,⟨Z2032,(R Z5632 u106 106),Z2032,Z2032⟩,⟨(R u60 Z3009 60),(R (R (R Z7429 u16 16) u24 24) u80 80),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R u44 Z581 44),Z4399,(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R u29 Z1470 29),Z5105,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u44 Z2246 44),(R Z6122 u24 24),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z3399,Z7552,Z3399,Z3399⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3418,(R Z7568 u24 24),(R u1 Z5 1)⟩,⟨Z599,Z4426,Z599,Z599⟩,⟨(R u29 Z1477 29),Z5110,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u60 (R u44 Z2254 44) 60),(R Z6186 u24 24),(R u60 (R u44 Z2254 44) 60),(R u60 (R u44 Z2254 44) 60)⟩⟩,⟨⟨Z141,Z3642,Z7733,Z141⟩,⟨Z957,(R Z4632 u103 103),Z957,Z957⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5248,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2494 49),Z6800,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z314,Z3983,Z314,Z314⟩,⟨Z1179,Z4840,Z1179,Z1179⟩,⟨Z1851,(R (R Z5397 u84 84) u106 106),Z1851,Z1851⟩,⟨(R (R Z2677 u84 84) u120 120),Z7148,(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨Z476,(R Z4159 u103 103),Z476,Z476⟩,⟨Z1380,Z4973,Z1380,Z1380⟩,⟨Z2037,(R Z5655 u103 103),Z2037,Z2037⟩,⟨(R u127 Z3044 127),(R (R Z7434 u16 16) u80 80),(R u127 Z3044 127),(R u127 Z3044 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3464,Z7620,(R u65 Z29 65)⟩,⟨(R Z694 u16 16),Z4478,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u62 (R u29 Z1504 29) 62),Z5138,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u109 Z2315 109),(R (R Z6338 u16 16) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z176,Z3689,Z7805,Z176⟩,⟨Z997,Z4742,Z997,Z997⟩,⟨Z1751,Z5272,Z1751,Z1751⟩,⟨(R u113 Z2521 113),Z6833,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z348 u103 103),(R Z4020 u103 103),(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1235,(R Z4869 u106 106),Z1235,Z1235⟩,⟨(R u109 Z1906 109),Z5533,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R (R Z2781 u120 120) u126 126),Z7245,(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨(R Z511 u106 106),Z4206,(R Z511 u106 106),(R Z511 u106 106)⟩,⟨Z1400,Z5003,Z1400,Z1400⟩,⟨(R (R Z2077 u103 103) u120 120),(R Z5688 u106 106),(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R (R Z7452 u16 16) u64 64) u80 80),(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3521,(R (R Z7659 u24 24) u64 64),(R u65 Z62 65)⟩,⟨Z767,(R Z4528 u106 106),Z767,Z767⟩,⟨(R u29 Z1567 29),(R Z5166 u103 103),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u62 (R u45 Z2337 45) 62),Z6538,(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩⟩,⟨⟨(R u65 Z227 65),Z3759,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u93 (R u86 Z1077 86) 93),Z4771,(R u93 (R u86 Z1077 86) 93),(R u93 (R u86 Z1077 86) 93)⟩,⟨Z1799,(R Z5334 u84 84),Z1799,Z1799⟩,⟨(R u113 Z2555 113),(R Z6873 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z385,Z4070,Z385,Z385⟩,⟨Z1323,Z4912,Z1323,Z1323⟩,⟨Z1960,(R Z5561 u103 103),Z1960,Z1960⟩,⟨(R (R u56 (R Z2866 u24 24) 56) u64 64),(R Z7376 u64 64),(R (R u56 (R Z2866 u24 24) 56) u64 64),(R (R u56 (R Z2866 u24 24) 56) u64 64)⟩⟩,⟨⟨Z544,Z4235,Z544,Z544⟩,⟨Z1418,(R Z5036 u106 106),Z1418,Z1418⟩,⟨(R u44 Z2150 44),Z5738,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z3320,(R (R Z7477 u16 16) u80 80),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3591,Z7697,(R u1 Z100 1)⟩,⟨(R Z905 u22 22),(R Z4591 u103 103),(R Z905 u22 22),(R Z905 u22 22)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z5224,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u109 Z2412 109),(R (R Z6780 u16 16) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨(R u86 Z283 86),Z3861,(R u86 Z283 86),(R u86 Z283 86)⟩,⟨(R u86 Z1140 86),(R (R Z4792 u84 84) u106 106),(R u86 Z1140 86),(R u86 Z1140 86)⟩,⟨(R u44 Z1827 44),(R (R Z5365 u84 84) u103 103),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u113 Z2605 113),(R (R Z7069 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u1 Z421 1),Z4123,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1349,(R Z4939 u84 84),Z1349,Z1349⟩,⟨Z1983,(R Z5609 u103 103),Z1983,Z1983⟩,⟨(R u62 (R u60 Z2959 60) 62),(R (R Z7415 u16 16) u80 80),(R u62 (R u60 Z2959 60) 62),(R u62 (R u60 Z2959 60) 62)⟩⟩,⟨⟨Z563,Z4379,Z563,Z563⟩,⟨Z1440,(R Z5076 u84 84),Z1440,Z1440⟩,⟨Z2232,(R (R Z5818 u103 103) u106 106),Z2232,Z2232⟩,⟨Z3359,Z7496,Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3427,(R (R Z7577 u24 24) u64 64),(R u1 Z16 1)⟩,⟨(R (R Z614 u80 80) u108 108),Z4435,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u93 Z1485 93),Z5118,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u60 (R u44 Z2258 44) 60),(R (R Z6298 u16 16) u80 80),(R u60 (R u44 Z2258 44) 60),(R u60 (R u44 Z2258 44) 60)⟩⟩,⟨⟨Z152,Z3649,Z7742,Z152⟩,⟨Z962,(R Z4654 u106 106),Z962,Z962⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5252,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2508 113),Z6807,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z318,Z3996,Z318,Z318⟩,⟨Z1183,Z4844,Z1183,Z1183⟩,⟨Z1860,Z5510,Z1860,Z1860⟩,⟨(R u113 Z2708 113),(R Z7171 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z486,(R Z4164 u106 106),Z486,Z486⟩,⟨Z1384,Z4981,Z1384,Z1384⟩,⟨(R u56 Z2042 56),(R Z5664 u103 103),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u60 (R u44 Z3060 44) 60),(R (R Z7439 u16 16) u80 80),(R u60 (R u44 Z3060 44) 60),(R u60 (R u44 Z3060 44) 60)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3489,(R Z7635 u24 24),(R u65 Z34 65)⟩,⟨Z715,Z4491,Z715,Z715⟩,⟨(R u93 Z1527 93),Z5142,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2321 109),Z6350,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z185,Z3716,Z7840,Z185⟩,⟨Z1004,Z4751,Z1004,Z1004⟩,⟨(R Z1760 u106 106),Z5280,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u49 Z2526 49),Z6842,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R Z352 u103 103),Z4027,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u29 Z1255 29),(R Z4877 u103 103),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1936,Z5537,Z1936,Z1936⟩,⟨(R u56 Z2797 56),(R (R Z7296 u16 16) u80 80),(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨Z522,Z4212,Z522,Z522⟩,⟨Z1406,Z5007,Z1406,Z1406⟩,⟨Z2083,(R Z5710 u106 106),Z2083,Z2083⟩,⟨(R u127 Z3245 127),(R (R Z7458 u16 16) u80 80),(R u127 Z3245 127),(R u127 Z3245 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3540,(R (R Z7666 u24 24) u64 64),(R u65 Z66 65)⟩,⟨(R Z773 u80 80),Z4535,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u127 (R u93 Z1583 93) 127),Z5178,(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R u109 Z2359 109),Z6606,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z247,Z3764,Z247,Z247⟩,⟨(R u86 Z1122 86),Z4775,(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨(R Z1814 u103 103),(R Z5343 u84 84),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2574,(R (R Z6938 u16 16) u80 80),Z2574,Z2574⟩⟩,⟨⟨Z392,Z4078,Z392,Z392⟩,⟨Z1330,(R Z4921 u84 84),Z1330,Z1330⟩,⟨Z1964,Z5587,Z1964,Z1964⟩,⟨(R u113 Z2927 113),(R (R Z7401 u16 16) u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z548,(R Z4262 u84 84),Z548,Z548⟩,⟨(R u60 Z1422 60),Z5059,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨Z2161,(R (R Z5761 u103 103) u106 106),Z2161,Z2161⟩,⟨Z3326,(R (R Z7481 u16 16) u80 80),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3615,Z7708,(R u1 Z104 1)⟩,⟨(R u86 Z926 86),Z4597,(R u86 Z926 86),(R u86 Z926 86)⟩,⟨Z1641,(R Z5228 u106 106),Z1641,Z1641⟩,⟨Z2435,(R (R Z6784 u16 16) u80 80),Z2435,Z2435⟩⟩,⟨⟨(R u86 Z287 86),Z3874,(R u86 Z287 86),(R u86 Z287 86)⟩,⟨(R u86 Z1145 86),(R Z4819 u106 106),(R u86 Z1145 86),(R u86 Z1145 86)⟩,⟨Z1831,(R Z5373 u84 84),Z1831,Z1831⟩,⟨(R u113 Z2615 113),(R (R Z7073 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u65 Z441 65),Z4135,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1354,(R Z4943 u84 84),Z1354,Z1354⟩,⟨Z1996,(R Z5617 u103 103),Z1996,Z1996⟩,⟨(R (R (R Z2993 u106 106) u124 124) u126 126),(R (R Z7421 u16 16) u80 80),(R (R (R Z2993 u106 106) u124 124) u126 126),(R (R (R Z2993 u106 106) u124 124) u126 126)⟩⟩,⟨⟨Z568,(R Z4390 u103 103),Z568,Z568⟩,⟨(R Z1460 u84 84),(R (R Z5080 u84 84) u103 103),(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R Z2237 u108 108),Z5974,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3378,(R Z7508 u24 24),Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3452,Z7583,(R u65 Z21 65)⟩,⟨(R u45 (R u29 Z628 29) 45),Z4449,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1490 93),Z5122,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u44 Z2264 44),(R (R Z6310 u16 16) u80 80),(R u44 Z2264 44),(R u44 Z2264 44)⟩⟩,⟨⟨Z160,Z3672,Z7756,Z160⟩,⟨(R Z983 u84 84),Z4676,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1712,(R Z5260 u103 103),Z1712,Z1712⟩,⟨(R u113 Z2512 113),(R Z6817 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z328,Z4007,Z328,Z328⟩,⟨Z1195,(R Z4852 u106 106),Z1195,Z1195⟩,⟨Z1867,(R Z5514 u106 106),Z1867,Z1867⟩,⟨(R Z2731 u125 125),(R (R Z7192 u16 16) u80 80),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z497,Z4170,Z497,Z497⟩,⟨Z1389,Z4986,Z1389,Z1389⟩,⟨(R u56 Z2047 56),(R Z5672 u103 103),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u60 Z3067 60),(R (R (R Z7443 u16 16) u64 64) u80 80),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3498,(R Z7643 u24 24),(R u1 Z38 1)⟩,⟨(R Z721 u80 80),Z4515,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1532 93),(R Z5150 u106 106),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R (R u109 Z2328 109) u125 125),Z6406,(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩⟩,⟨⟨(R Z191 u84 84),Z3733,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R Z1014 u24 24),Z4758,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨Z1765,(R Z5292 u106 106),Z1765,Z1765⟩,⟨(R u49 Z2531 49),Z6850,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z360,Z4031,Z360,Z360⟩,⟨(R u93 Z1287 93),Z4889,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1945,Z5545,Z1945,Z1945⟩,⟨(R u56 Z2841 56),(R (R Z7303 u16 16) u80 80),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z530,(R Z4223 u103 103),Z530,Z530⟩,⟨Z1410,Z5016,Z1410,Z1410⟩,⟨Z2107,(R Z5718 u106 106),Z2107,Z2107⟩,⟨(R u127 (R Z3260 u125 125) 127),(R (R Z7463 u16 16) u80 80),(R u127 (R Z3260 u125 125) 127),(R u127 (R Z3260 u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3563,(R (R Z7677 u24 24) u64 64),(R u65 Z70 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4559 u103 103),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1593 93),(R Z5197 u84 84),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u45 Z2383 45),(R (R Z6733 u16 16) u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z265,Z3823,Z265,Z265⟩,⟨(R u86 Z1128 86),Z4779,(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨Z1819,(R Z5347 u84 84),Z1819,Z1819⟩,⟨(R u49 Z2587 49),(R (R Z6944 u16 16) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R Z401 u80 80),(R Z4094 u106 106),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1337,Z4926,Z1337,Z1337⟩,⟨Z1968,Z5593,Z1968,Z1968⟩,⟨(R u113 Z2939 113),(R (R Z7407 u16 16) u80 80),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z555,(R Z4278 u84 84),Z555,Z555⟩,⟨(R u60 Z1426 60),Z5063,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u44 Z2198 44),Z5774,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z3333,(R (R (R Z7485 u16 16) u64 64) u80 80),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3619,Z7718,(R u65 Z118 65)⟩,⟨Z941,Z4604,Z941,Z941⟩,⟨Z1650,Z5236,Z1650,Z1650⟩,⟨Z2475,(R (R Z6789 u16 16) u80 80),Z2475,Z2475⟩⟩,⟨⟨Z291,Z3878,Z291,Z291⟩,⟨Z1167,Z4828,Z1167,Z1167⟩,⟨(R u44 Z1835 44),(R Z5377 u84 84),(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R u60 (R u56 Z2633 56) 60),(R (R Z7078 u16 16) u80 80),(R u60 (R u56 Z2633 56) 60),(R u60 (R u56 Z2633 56) 60)⟩⟩,⟨⟨Z455,Z4145,Z455,Z455⟩,⟨Z1358,(R Z4947 u84 84),Z1358,Z1358⟩,⟨Z2001,(R (R Z5625 u103 103) u106 106),Z2001,Z2001⟩,⟨(R (R Z2997 u106 106) u126 126),(R (R (R Z7425 u16 16) u24 24) u80 80),(R (R Z2997 u106 106) u126 126),(R (R Z2997 u106 106) u126 126)⟩⟩,⟨⟨(R u44 Z575 44),(R Z4395 u106 106),(R u44 Z575 44),(R u44 Z575 44)⟩,⟨(R (R Z1464 u84 84) u124 124),Z5102,(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨Z2241,(R (R Z6042 u16 16) u80 80),Z2241,Z2241⟩,⟨Z3394,Z7517,Z3394,Z3394⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3458,Z7606,(R u65 Z25 65)⟩,⟨(R u109 (R u93 Z660 93) 109),Z4470,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z5130 u103 103),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u45 Z2305 45),(R (R Z6326 u16 16) u80 80),(R u45 Z2305 45),(R u45 Z2305 45)⟩⟩,⟨⟨Z166,Z3680,Z7782,Z166⟩,⟨Z988,Z4738,Z988,Z988⟩,⟨Z1735,Z5268,Z1735,Z1735⟩,⟨(R u113 Z2516 113),(R Z6823 u24 24),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z334,Z4014,Z334,Z334⟩,⟨Z1199,(R Z4861 u106 106),Z1199,Z1199⟩,⟨Z1871,(R Z5525 u106 106),Z1871,Z1871⟩,⟨(R u56 Z2746 56),(R (R Z7197 u16 16) u80 80),(R u56 Z2746 56),(R u56 Z2746 56)⟩⟩,⟨⟨(R Z507 u106 106),Z4198,(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1393,(R Z4994 u103 103),Z1393,Z1393⟩,⟨Z2067,(R (R Z5680 u103 103) u106 106),Z2067,Z2067⟩,⟨(R u62 Z3175 62),(R (R Z7448 u16 16) u80 80),(R u62 Z3175 62),(R u62 Z3175 62)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3506,(R Z7649 u24 24),(R u1 Z42 1)⟩,⟨(R Z746 u16 16),(R Z4522 u103 103),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1555 29),(R Z5158 u106 106),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2333 45),(R Z6458 u24 24),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨(R u1 Z195 1),Z3739,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u29 Z1057 29),Z4762,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1787,(R Z5330 u84 84),Z1787,Z1787⟩,⟨(R u113 Z2551 113),Z6869,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z4052,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1307,Z4908,Z1307,Z1307⟩,⟨Z1953,Z5553,Z1953,Z1953⟩,⟨(R (R u56 Z2861 56) u64 64),Z7314,(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨Z539,(R Z4228 u106 106),Z539,Z539⟩,⟨Z1414,Z5024,Z1414,Z1414⟩,⟨(R Z2133 u106 106),(R Z5726 u103 103),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R (R (R Z3316 u120 120) u124 124) u126 126),(R (R (R Z7467 u16 16) u64 64) u80 80),(R (R (R Z3316 u120 120) u124 124) u126 126),(R (R (R Z3316 u120 120) u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3572,(R (R Z7687 u24 24) u64 64),(R u1 Z90 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4567,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1627 u16 16) u24 24),(R (R Z5201 u84 84) u106 106),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u45 Z2395 45),(R (R Z6764 u16 16) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R u86 Z276 86),Z3830,(R u86 Z276 86),(R u86 Z276 86)⟩,⟨(R u86 Z1135 86),(R Z4788 u84 84),(R u86 Z1135 86),(R u86 Z1135 86)⟩,⟨(R u44 Z1823 44),(R Z5357 u84 84),(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u49 Z2591 49),Z6984,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z405 u80 80),Z4100,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1344,(R Z4930 u106 106),Z1344,Z1344⟩,⟨Z1973,(R Z5601 u106 106),Z1973,Z1973⟩,⟨(R u62 Z2952 62),(R (R (R Z7411 u16 16) u24 24) u80 80),(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨Z559,(R Z4296 u84 84),Z559,Z559⟩,⟨Z1430,Z5067,Z1430,Z1430⟩,⟨Z2215,(R Z5796 u106 106),Z2215,Z2215⟩,⟨Z3341,(R Z7489 u24 24),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3635,(R Z7722 u64 64),(R u65 Z128 65)⟩,⟨Z945,(R (R Z4624 u103 103) u106 106),Z945,Z945⟩,⟨(R Z1656 u80 80),(R Z5240 u106 106),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R Z2485 u80 80),Z6793,(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨Z300,Z3975,Z300,Z300⟩,⟨(R Z1172 u24 24),Z4832,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1845,(R Z5385 u84 84),Z1845,Z1845⟩,⟨(R u56 Z2647 56),(R Z7108 u24 24),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨Z470,Z4151,Z470,Z470⟩,⟨Z1368,Z4969,Z1368,Z1368⟩,⟨(R u56 Z2033 56),(R Z5633 u106 106),(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨(R u127 Z3037 127),(R (R (R Z7430 u16 16) u24 24) u80 80),(R u127 Z3037 127),(R u127 Z3037 127)⟩⟩,⟨⟨(R u44 Z585 44),Z4402,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u29 Z1471 29),Z5106,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u60 (R u44 Z2248 44) 60),(R Z6166 u64 64),(R u60 (R u44 Z2248 44) 60),(R u60 (R u44 Z2248 44) 60)⟩,⟨Z3410,Z7554,Z3410,Z3410⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3420,(R Z7572 u24 24),(R u1 Z7 1)⟩,⟨Z605,Z4427,Z605,Z605⟩,⟨(R u29 Z1478 29),Z5115,(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨(R u44 Z2255 44),Z6210,(R u44 Z2255 44),(R u44 Z2255 44)⟩⟩,⟨⟨Z146,Z3644,Z7735,Z146⟩,⟨Z958,(R Z4650 u106 106),Z958,Z958⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5249,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2505 49),Z6803,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z315,Z3984,Z315,Z315⟩,⟨Z1180,(R Z4841 u103 103),Z1180,Z1180⟩,⟨Z1854,(R (R Z5398 u84 84) u106 106),Z1854,Z1854⟩,⟨(R (R (R Z2679 u84 84) u120 120) u124 124),(R Z7151 u64 64),(R (R (R Z2679 u84 84) u120 120) u124 124),(R (R (R Z2679 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z478,(R Z4160 u103 103),Z478,Z478⟩,⟨Z1381,Z4974,Z1381,Z1381⟩,⟨(R u56 Z2038 56),Z5657,(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R Z3049 u124 124),(R (R Z7435 u16 16) u80 80),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3465,Z7621,(R u65 Z30 65)⟩,⟨(R Z695 u16 16),Z4479,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1506 29),Z5139,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2317 109),(R (R Z6341 u16 16) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z178,Z3691,Z7806,Z178⟩,⟨Z998,(R Z4744 u106 106),Z998,Z998⟩,⟨Z1754,(R Z5277 u103 103),Z1754,Z1754⟩,⟨Z2522,(R Z6838 u64 64),Z2522,Z2522⟩⟩,⟨⟨(R Z349 u103 103),(R Z4023 u106 106),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨(R u86 Z1241 86),Z4870,(R u86 Z1241 86),(R u86 Z1241 86)⟩,⟨(R u109 Z1917 109),(R Z5534 u103 103),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2787,Z7259,Z2787,Z2787⟩⟩,⟨⟨Z512,Z4207,Z512,Z512⟩,⟨Z1401,(R Z5004 u103 103),Z1401,Z1401⟩,⟨(R (R Z2079 u103 103) u120 120),Z5693,(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,⟨(R u62 (R Z3183 u61 61) 62),(R (R Z7453 u16 16) u80 80),(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3524,(R Z7661 u24 24),(R u65 Z63 65)⟩,⟨Z768,Z4531,Z768,Z768⟩,⟨(R u93 Z1580 93),(R Z5167 u103 103),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2338 45),Z6546,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨(R u65 Z232 65),Z3761,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 Z1082 93),Z4772,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1800,(R Z5335 u84 84),Z1800,Z1800⟩,⟨(R u113 Z2556 113),(R (R Z6886 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z386,Z4071,Z386,Z386⟩,⟨Z1327,(R Z4913 u103 103),Z1327,Z1327⟩,⟨Z1961,(R Z5566 u106 106),Z1961,Z1961⟩,⟨(R u49 Z2901 49),(R (R Z7398 u16 16) u80 80),(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨Z545,Z4236,Z545,Z545⟩,⟨Z1419,(R Z5037 u106 106),Z1419,Z1419⟩,⟨(R u44 Z2151 44),(R Z5753 u103 103),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z3321,(R (R (R Z7478 u16 16) u64 64) u80 80),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3596,Z7702,(R u1 Z101 1)⟩,⟨(R Z906 u22 22),(R Z4592 u103 103),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z5225,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u127 (R u109 Z2420 109) 127),(R (R (R Z6781 u16 16) u24 24) u80 80),(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩⟩,⟨⟨Z284,Z3866,Z284,Z284⟩,⟨(R u86 Z1142 86),(R Z4793 u84 84),(R u86 Z1142 86),(R u86 Z1142 86)⟩,⟨Z1828,(R (R Z5366 u84 84) u106 106),Z1828,Z1828⟩,⟨(R u113 Z2612 113),(R (R (R Z7070 u16 16) u24 24) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z429,(R Z4126 u84 84),Z429,Z429⟩,⟨Z1350,(R Z4940 u84 84),Z1350,Z1350⟩,⟨Z1984,(R Z5610 u106 106),Z1984,Z1984⟩,⟨(R u60 Z2962 60),(R (R Z7417 u16 16) u80 80),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z564,Z4381,Z564,Z564⟩,⟨Z1442,(R Z5077 u84 84),Z1442,Z1442⟩,⟨Z2233,(R Z5823 u103 103),Z2233,Z2233⟩,⟨Z3372,Z7498,Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3428,Z7578,(R u1 Z18 1)⟩,⟨(R Z615 u108 108),(R Z4442 u106 106),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u93 Z1486 93),(R Z5119 u103 103),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u60 (R u44 Z2259 44) 60),(R (R (R Z6302 u16 16) u24 24) u80 80),(R u60 (R u44 Z2259 44) 60),(R u60 (R u44 Z2259 44) 60)⟩⟩,⟨⟨Z153,Z3651,Z7745,Z153⟩,⟨Z979,(R Z4655 u106 106),Z979,Z979⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5253,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2509 113),Z6809,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z320,Z3998,Z320,Z320⟩,⟨Z1184,Z4849,Z1184,Z1184⟩,⟨Z1863,Z5511,Z1863,Z1863⟩,⟨(R u113 Z2713 113),(R (R Z7173 u16 16) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z488,Z4165,Z488,Z488⟩,⟨Z1385,Z4982,Z1385,Z1385⟩,⟨(R u56 Z2044 56),(R Z5665 u106 106),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u60 Z3061 60),(R (R Z7440 u16 16) u80 80),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩⟩,⟨⟨⟨Z35,Z3491,(R Z7637 u24 24),Z35⟩,⟨(R Z718 u80 80),Z4496,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 (R u86 Z1528 86) 93),Z5143,(R u93 (R u86 Z1528 86) 93),(R u93 (R u86 Z1528 86) 93)⟩,⟨(R u109 Z2322 109),Z6358,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨(R Z188 u84 84),Z3719,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1005,Z4755,Z1005,Z1005⟩,⟨Z1761,(R (R Z5285 u103 103) u106 106),Z1761,Z1761⟩,⟨(R u49 Z2528 49),Z6843,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z353,Z4028,Z353,Z353⟩,⟨Z1278,(R Z4878 u103 103),Z1278,Z1278⟩,⟨Z1937,Z5542,Z1937,Z1937⟩,⟨(R u127 Z2828 127),(R (R Z7298 u16 16) u80 80),(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩,⟨⟨Z524,Z4218,Z524,Z524⟩,⟨Z1407,(R Z5013 u103 103),Z1407,Z1407⟩,⟨(R u45 Z2084 45),Z5711,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u127 Z3246 127),(R (R Z7459 u16 16) u80 80),(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3542,(R Z7673 u24 24),(R u65 Z67 65)⟩,⟨(R Z774 u80 80),Z4536,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1590 93),(R Z5194 u84 84),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2364 109),(R Z6626 u64 64),(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z249,Z3765,Z249,Z249⟩,⟨(R u86 Z1124 86),(R Z4776 u103 103),(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨Z1815,(R (R Z5344 u84 84) u103 103),Z1815,Z1815⟩,⟨(R u49 Z2576 49),(R (R Z6940 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z395,Z4079,Z395,Z395⟩,⟨Z1333,Z4923,Z1333,Z1333⟩,⟨Z1965,Z5588,Z1965,Z1965⟩,⟨(R u113 Z2928 113),(R (R Z7403 u16 16) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z550,(R Z4263 u84 84),Z550,Z550⟩,⟨(R u60 Z1423 60),Z5060,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨Z2189,(R Z5762 u103 103),Z2189,Z2189⟩,⟨Z3327,(R (R (R Z7482 u16 16) u64 64) u80 80),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3616,Z7709,(R u65 Z115 65)⟩,⟨(R u86 Z927 86),Z4599,(R u86 Z927 86),(R u86 Z927 86)⟩,⟨Z1643,Z5229,Z1643,Z1643⟩,⟨(R u44 Z2440 44),(R (R Z6785 u16 16) u80 80),(R u44 Z2440 44),(R u44 Z2440 44)⟩⟩,⟨⟨Z288,Z3875,Z288,Z288⟩,⟨(R u86 Z1146 86),Z4820,(R u86 Z1146 86),(R u86 Z1146 86)⟩,⟨(R u44 Z1832 44),(R (R Z5374 u84 84) u103 103),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u113 Z2616 113),(R (R Z7074 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z446 65),Z4136,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1355,(R (R Z4944 u84 84) u103 103),Z1355,Z1355⟩,⟨Z1998,(R Z5618 u106 106),Z1998,Z1998⟩,⟨(R (R Z2994 u124 124) u126 126),(R (R (R Z7422 u16 16) u64 64) u80 80),(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨(R u44 Z569 44),(R Z4391 u103 103),(R u44 Z569 44),(R u44 Z569 44)⟩,⟨(R (R Z1461 u84 84) u124 124),(R (R Z5081 u84 84) u106 106),(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R Z2238 u108 108),Z5978,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3385,(R Z7509 u24 24),Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3454,Z7585,(R u65 Z22 65)⟩,⟨(R u45 (R u29 Z634 29) 45),Z4450,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1491 93),Z5127,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2297 45),(R (R Z6314 u16 16) u80 80),(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨Z163,Z3675,Z7770,Z163⟩,⟨(R Z984 u84 84),Z4733,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1723,(R Z5261 u106 106),Z1723,Z1723⟩,⟨(R u113 Z2513 113),(R Z6818 u24 24),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z329,Z4008,Z329,Z329⟩,⟨Z1196,Z4853,Z1196,Z1196⟩,⟨(R Z1868 u108 108),Z5515,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2734,(R (R Z7193 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨Z499,Z4171,Z499,Z499⟩,⟨Z1390,Z4991,Z1390,Z1390⟩,⟨(R u56 Z2049 56),(R Z5673 u106 106),(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R u60 (R u44 Z3068 44) 60),(R (R Z7444 u16 16) u80 80),(R u60 (R u44 Z3068 44) 60),(R u60 (R u44 Z3068 44) 60)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3500,(R Z7646 u24 24),(R u1 Z39 1)⟩,⟨Z722,Z4516,Z722,Z722⟩,⟨(R u93 (R u86 Z1534 86) 93),Z5151,(R u93 (R u86 Z1534 86) 93),(R u93 (R u86 Z1534 86) 93)⟩,⟨Z2329,Z6410,Z2329,Z2329⟩⟩,⟨⟨(R Z192 u84 84),Z3735,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R Z1015 u24 24),Z4759,(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨Z1770,(R Z5293 u106 106),Z1770,Z1770⟩,⟨(R u49 Z2532 49),Z6851,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z366,Z4032,Z366,Z366⟩,⟨(R u93 Z1292 93),Z4904,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1946,Z5546,Z1946,Z1946⟩,⟨(R u56 Z2843 56),(R (R Z7304 u16 16) u80 80),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z531,(R Z4224 u103 103),Z531,Z531⟩,⟨Z1411,(R Z5021 u103 103),Z1411,Z1411⟩,⟨(R u109 Z2121 109),Z5719,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u127 (R Z3261 u125 125) 127),(R (R Z7464 u16 16) u80 80),(R u127 (R Z3261 u125 125) 127),(R u127 (R Z3261 u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3564,(R Z7679 u24 24),(R u65 Z71 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z4560 u103 103),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u127 (R u93 Z1594 93) 127),(R Z5198 u84 84),(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u45 Z2384 45),(R (R Z6749 u16 16) u80 80),(R u45 Z2384 45),(R u45 Z2384 45)⟩⟩,⟨⟨(R Z270 u22 22),Z3826,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R u86 Z1132 86),(R Z4785 u84 84),(R u86 Z1132 86),(R u86 Z1132 86)⟩,⟨(R u44 Z1820 44),(R Z5352 u84 84),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u49 Z2588 49),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z402,(R Z4095 u106 106),Z402,Z402⟩,⟨Z1341,Z4927,Z1341,Z1341⟩,⟨Z1969,Z5598,Z1969,Z1969⟩,⟨(R Z2942 u125 125),(R (R Z7408 u16 16) u80 80),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨Z556,(R (R Z4287 u84 84) u106 106),Z556,Z556⟩,⟨Z1427,Z5064,Z1427,Z1427⟩,⟨(R u44 Z2199 44),(R (R Z5789 u103 103) u106 106),(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨Z3335,(R (R Z7486 u16 16) u80 80),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3620,Z7719,(R u65 Z125 65)⟩,⟨Z942,(R (R Z4621 u103 103) u106 106),Z942,Z942⟩,⟨(R Z1653 u80 80),Z5237,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R Z2482 u108 108),(R (R Z6790 u16 16) u80 80),(R Z2482 u108 108),(R Z2482 u108 108)⟩⟩,⟨⟨(R u86 Z292 86),Z3879,(R u86 Z292 86),(R u86 Z292 86)⟩,⟨(R Z1169 u24 24),Z4829,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u44 Z1836 44),(R (R Z5382 u84 84) u103 103),(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R u60 Z2637 60),(R (R Z7079 u16 16) u80 80),(R u60 Z2637 60),(R u60 Z2637 60)⟩⟩,⟨⟨Z459,Z4146,Z459,Z459⟩,⟨Z1359,Z4966,Z1359,Z1359⟩,⟨Z2002,(R Z5626 u103 103),Z2002,Z2002⟩,⟨(R (R (R Z2998 u106 106) u124 124) u126 126),(R (R (R Z7426 u16 16) u24 24) u80 80),(R (R (R Z2998 u106 106) u124 124) u126 126),(R (R (R Z2998 u106 106) u124 124) u126 126)⟩⟩,⟨⟨Z579,(R Z4396 u106 106),Z579,Z579⟩,⟨(R (R Z1465 u84 84) u124 124),Z5103,(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R u44 Z2243 44),(R Z6054 u24 24),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3395,Z7522,Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3460,(R Z7611 u64 64),(R u65 Z26 65)⟩,⟨(R u109 (R u93 Z663 93) 109),Z4473,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1500,(R Z5131 u106 106),Z1500,Z1500⟩,⟨(R (R u45 Z2312 45) u61 61),(R (R Z6330 u16 16) u80 80),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩⟩,⟨⟨Z167,Z3682,Z7783,Z167⟩,⟨Z991,Z4739,Z991,Z991⟩,⟨Z1736,(R Z5269 u103 103),Z1736,Z1736⟩,⟨(R u113 Z2517 113),(R Z6825 u24 24),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z340,Z4015,Z340,Z340⟩,⟨Z1200,Z4862,Z1200,Z1200⟩,⟨(R u45 Z1873 45),Z5526,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u62 (R u56 Z2748 56) 62),(R (R Z7199 u16 16) u80 80),(R u62 (R u56 Z2748 56) 62),(R u62 (R u56 Z2748 56) 62)⟩⟩,⟨⟨(R Z508 u106 106),Z4200,(R Z508 u106 106),(R Z508 u106 106)⟩,⟨Z1394,Z4996,Z1394,Z1394⟩,⟨Z2069,(R Z5681 u103 103),Z2069,Z2069⟩,⟨(R (R u62 (R Z3179 u61 61) 62) u64 64),(R (R Z7449 u16 16) u80 80),(R (R u62 (R Z3179 u61 61) 62) u64 64),(R (R u62 (R Z3179 u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3510,(R (R Z7651 u24 24) u64 64),(R u1 Z43 1)⟩,⟨(R Z747 u16 16),(R Z4523 u103 103),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1556 29),Z5159,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2334 45),(R (R Z6490 u24 24) u64 64),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R u1 Z200 1),Z3741,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1065 u22 22),Z4763,(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨Z1788,(R Z5331 u84 84),Z1788,Z1788⟩,⟨(R u113 Z2552 113),Z6870,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z4054,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1317,Z4909,Z1317,Z1317⟩,⟨Z1954,Z5554,Z1954,Z1954⟩,⟨(R (R u56 (R Z2862 u24 24) 56) u64 64),Z7326,(R (R u56 (R Z2862 u24 24) 56) u64 64),(R (R u56 (R Z2862 u24 24) 56) u64 64)⟩⟩,⟨⟨Z541,Z4231,Z541,Z541⟩,⟨Z1415,(R (R Z5029 u103 103) u106 106),Z1415,Z1415⟩,⟨(R u44 Z2140 44),(R Z5727 u103 103),(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨Z3317,(R (R Z7474 u16 16) u80 80),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3574,Z7688,(R u1 Z91 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4568,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1628 u24 24) u64 64),(R Z5202 u84 84),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u45 Z2397 45),Z6769,(R u45 Z2397 45),(R u45 Z2397 45)⟩⟩,⟨⟨Z277,Z3832,Z277,Z277⟩,⟨(R u86 Z1136 86),(R Z4789 u84 84),(R u86 Z1136 86),(R u86 Z1136 86)⟩,⟨Z1824,(R Z5358 u84 84),Z1824,Z1824⟩,⟨(R u113 Z2602 113),Z6987,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z406,Z4103,Z406,Z406⟩,⟨Z1345,Z4931,Z1345,Z1345⟩,⟨Z1974,Z5602,Z1974,Z1974⟩,⟨(R u62 Z2953 62),(R (R Z7412 u16 16) u80 80),(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨Z560,Z4370,Z560,Z560⟩,⟨(R u60 Z1431 60),Z5068,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨Z2229,(R Z5797 u106 106),Z2229,Z2229⟩,⟨Z3351,Z7490,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3637,Z7723,(R u65 Z129 65)⟩,⟨Z953,(R Z4628 u103 103),Z953,Z953⟩,⟨(R Z1657 u80 80),Z5241,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R (R Z2486 u80 80) u108 108),(R Z6794 u24 24),(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩⟩,⟨⟨Z308,Z3979,Z308,Z308⟩,⟨(R Z1173 u24 24),Z4833,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1847,(R (R (R Z5390 u84 84) u103 103) u106 106),Z1847,Z1847⟩,⟨(R u60 Z2648 60),(R Z7112 u24 24),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z471,Z4152,Z471,Z471⟩,⟨Z1369,Z4970,Z1369,Z1369⟩,⟨Z2034,Z5638,Z2034,Z2034⟩,⟨(R u127 Z3038 127),(R (R (R Z7431 u16 16) u24 24) u80 80),(R u127 Z3038 127),(R u127 Z3038 127)⟩⟩,⟨⟨(R Z586 u16 16),Z4404,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u29 Z1473 29),(R Z5107 u103 103),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u44 Z2249 44),(R (R Z6174 u16 16) u80 80),(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z3412,Z7555,Z3412,Z3412⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3422,(R Z7573 u24 24),(R u1 Z8 1)⟩,⟨(R Z612 u80 80),Z4428,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R (R u29 Z1483 29) u61 61),Z5116,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u60 (R u44 Z2256 44) 60),(R (R Z6234 u16 16) u80 80),(R u60 (R u44 Z2256 44) 60),(R u60 (R u44 Z2256 44) 60)⟩⟩,⟨⟨Z147,Z3645,Z7736,Z147⟩,⟨Z959,(R Z4651 u106 106),Z959,Z959⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5250 u103 103),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2506 113),(R Z6805 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z316,(R Z3986 u84 84),Z316,Z316⟩,⟨Z1181,(R Z4842 u106 106),Z1181,Z1181⟩,⟨Z1856,(R Z5403 u84 84),Z1856,Z1856⟩,⟨(R (R (R Z2680 u84 84) u120 120) u124 124),Z7159,(R (R (R Z2680 u84 84) u120 120) u124 124),(R (R (R Z2680 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z481,(R Z4162 u106 106),Z481,Z481⟩,⟨Z1382,Z4979,Z1382,Z1382⟩,⟨Z2039,Z5658,Z2039,Z2039⟩,⟨(R u60 Z3054 60),(R (R Z7436 u16 16) u80 80),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3467,(R Z7622 u64 64),(R u65 Z31 65)⟩,⟨Z696,(R Z4486 u106 106),Z696,Z696⟩,⟨(R u62 (R u29 Z1507 29) 62),(R Z5140 u103 103),(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u109 Z2318 109),(R (R Z6342 u16 16) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨Z180,Z3706,(R Z7811 u64 64),Z180⟩,⟨Z999,Z4745,Z999,Z999⟩,⟨Z1757,(R Z5278 u106 106),Z1757,Z1757⟩,⟨(R u49 Z2524 49),Z6839,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R Z350 u103 103),(R Z4024 u106 106),(R Z350 u103 103),(R Z350 u103 103)⟩,⟨(R (R Z1252 u84 84) u120 120),Z4871,(R (R Z1252 u84 84) u120 120),(R (R Z1252 u84 84) u120 120)⟩,⟨(R Z1920 u103 103),(R Z5535 u106 106),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u56 Z2793 56),(R (R Z7294 u16 16) u80 80),(R u56 Z2793 56),(R u56 Z2793 56)⟩⟩,⟨⟨Z518,Z4210,Z518,Z518⟩,⟨Z1402,(R Z5005 u106 106),Z1402,Z1402⟩,⟨(R (R Z2080 u103 103) u120 120),Z5708,(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,⟨(R u127 Z3242 127),(R (R Z7455 u16 16) u80 80),(R u127 Z3242 127),(R u127 Z3242 127)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3536,(R Z7664 u24 24),(R u65 Z64 65)⟩,⟨(R Z771 u80 80),Z4533,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1581 93),(R Z5172 u106 106),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u62 (R u45 Z2339 45) 62),Z6570,(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩⟩,⟨⟨(R u65 Z233 65),Z3762,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u93 Z1083 93),Z4773,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1812 u103 103),(R Z5341 u84 84),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2557 113),(R (R (R Z6934 u16 16) u24 24) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z389,Z4074,Z389,Z389⟩,⟨Z1328,Z4915,Z1328,Z1328⟩,⟨Z1962,(R Z5567 u106 106),Z1962,Z1962⟩,⟨(R u49 Z2913 49),(R (R (R Z7399 u16 16) u24 24) u80 80),(R u49 Z2913 49),(R u49 Z2913 49)⟩⟩,⟨⟨Z546,(R Z4258 u84 84),Z546,Z546⟩,⟨(R u60 Z1420 60),Z5042,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u44 Z2152 44),(R Z5754 u106 106),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z3323,(R (R Z7479 u16 16) u80 80),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3613,Z7706,(R u1 Z102 1)⟩,⟨Z907,(R Z4595 u106 106),Z907,Z907⟩,⟨Z1637,Z5226,Z1637,Z1637⟩,⟨(R u109 Z2421 109),(R (R Z6782 u16 16) u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R u86 Z285 86),Z3868,(R u86 Z285 86),(R u86 Z285 86)⟩,⟨(R u86 Z1143 86),(R Z4794 u84 84),(R u86 Z1143 86),(R u86 Z1143 86)⟩,⟨(R u44 Z1829 44),(R Z5367 u84 84),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u113 Z2613 113),(R (R Z7071 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4128 u84 84),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1352,(R Z4941 u84 84),Z1352,Z1352⟩,⟨Z1987,Z5611,Z1987,Z1987⟩,⟨(R u62 Z2964 62),(R (R Z7419 u16 16) u80 80),(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩,⟨⟨Z565,Z4386,Z565,Z565⟩,⟨Z1445,(R Z5078 u84 84),Z1445,Z1445⟩,⟨Z2235,(R Z5838 u106 106),Z2235,Z2235⟩,⟨Z3373,(R Z7500 u64 64),Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3434,Z7580,(R u65 Z19 65)⟩,⟨(R (R Z616 u80 80) u108 108),(R Z4443 u106 106),(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u93 Z1487 93),(R Z5120 u106 106),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u60 (R u44 Z2261 44) 60),(R (R Z6306 u16 16) u80 80),(R u60 (R u44 Z2261 44) 60),(R u60 (R u44 Z2261 44) 60)⟩⟩,⟨⟨Z158,Z3665,Z7754,Z158⟩,⟨Z980,(R Z4656 u106 106),Z980,Z980⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5258,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2510 113),Z6812,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z322,Z4002,Z322,Z322⟩,⟨Z1186,Z4850,Z1186,Z1186⟩,⟨(R Z1865 u108 108),Z5512,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u113 Z2719 113),(R (R (R Z7190 u16 16) u24 24) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z491,Z4166,Z491,Z491⟩,⟨Z1386,(R Z4983 u103 103),Z1386,Z1386⟩,⟨Z2045,Z5666,Z2045,Z2045⟩,⟨(R u60 (R u44 Z3062 44) 60),(R (R Z7441 u16 16) u80 80),(R u60 (R u44 Z3062 44) 60),(R u60 (R u44 Z3062 44) 60)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3495,(R Z7640 u24 24),(R u1 Z36 1)⟩,⟨(R Z719 u80 80),Z4513,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1529 93),Z5148,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2324 109),Z6362,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z189,Z3726,Z189,Z189⟩,⟨Z1009,Z4756,Z1009,Z1009⟩,⟨(R Z1762 u106 106),(R Z5286 u103 103),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u49 Z2529 49),Z6846,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z354,Z4029,Z354,Z354⟩,⟨(R u93 Z1281 93),(R Z4883 u106 106),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1940,(R Z5543 u103 103),Z1940,Z1940⟩,⟨(R u127 Z2831 127),(R (R Z7299 u16 16) u80 80),(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩,⟨⟨Z525,Z4219,Z525,Z525⟩,⟨Z1408,(R Z5014 u106 106),Z1408,Z1408⟩,⟨(R u45 Z2089 45),Z5712,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R u127 (R Z3258 u125 125) 127),(R (R (R Z7460 u16 16) u64 64) u80 80),(R u127 (R Z3258 u125 125) 127),(R u127 (R Z3258 u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3543,(R Z7674 u24 24),(R u65 Z68 65)⟩,⟨Z776,Z4555,Z776,Z776⟩,⟨(R u93 Z1591 93),(R Z5195 u84 84),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R (R Z2381 u106 106) u126 126),Z6662,(R (R Z2381 u106 106) u126 126),(R (R Z2381 u106 106) u126 126)⟩⟩,⟨⟨Z258,Z3767,Z258,Z258⟩,⟨(R u86 Z1125 86),(R Z4777 u106 106),(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨(R Z1817 u103 103),(R (R Z5345 u84 84) u106 106),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2578 49),(R (R Z6941 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z398,Z4087,Z398,Z398⟩,⟨Z1335,Z4924,Z1335,Z1335⟩,⟨Z1966,(R Z5591 u106 106),Z1966,Z1966⟩,⟨(R u113 Z2933 113),(R (R Z7405 u16 16) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z551,(R Z4269 u84 84),Z551,Z551⟩,⟨Z1424,Z5061,Z1424,Z1424⟩,⟨(R u44 Z2192 44),(R Z5763 u103 103),(R u44 Z2192 44),(R u44 Z2192 44)⟩,⟨Z3328,(R (R Z7483 u16 16) u80 80),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3617,Z7710,(R u65 Z116 65)⟩,⟨(R Z933 u84 84),Z4602,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1645,Z5230,Z1645,Z1645⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z6787 u16 16) u80 80),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨(R u86 Z289 86),Z3876,(R u86 Z289 86),(R u86 Z289 86)⟩,⟨(R u86 Z1147 86),Z4821,(R u86 Z1147 86),(R u86 Z1147 86)⟩,⟨(R u44 Z1833 44),(R (R Z5375 u84 84) u106 106),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u113 Z2617 113),(R (R Z7076 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u65 Z447 65),Z4138,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1356,(R (R Z4945 u84 84) u106 106),Z1356,Z1356⟩,⟨Z1999,Z5619,Z1999,Z1999⟩,⟨(R (R (R Z2995 u106 106) u124 124) u126 126),(R (R (R Z7423 u16 16) u24 24) u80 80),(R (R (R Z2995 u106 106) u124 124) u126 126),(R (R (R Z2995 u106 106) u124 124) u126 126)⟩⟩,⟨⟨Z573,(R Z4392 u103 103),Z573,Z573⟩,⟨(R Z1462 u124 124),(R Z5082 u84 84),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R Z2239 u108 108),Z5986,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3392,(R (R Z7511 u24 24) u64 64),Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3455,Z7588,(R u65 Z23 65)⟩,⟨(R u45 (R u29 Z637 29) 45),Z4451,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1493 93),Z5128,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2299 45),(R (R Z6317 u16 16) u80 80),(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z164,Z3677,Z7771,Z164⟩,⟨(R Z985 u84 84),(R Z4735 u84 84),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1729,Z5262,Z1729,Z1729⟩,⟨(R u113 Z2514 113),(R Z6819 u24 24),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z331,Z4009,Z331,Z331⟩,⟨Z1197,Z4854,Z1197,Z1197⟩,⟨(R Z1869 u108 108),Z5516,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u62 (R u56 Z2736 56) 62),(R (R Z7194 u16 16) u80 80),(R u62 (R u56 Z2736 56) 62),(R u62 (R u56 Z2736 56) 62)⟩⟩,⟨⟨Z502,Z4172,Z502,Z502⟩,⟨Z1391,Z4992,Z1391,Z1391⟩,⟨(R u56 Z2050 56),Z5674,(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨(R u60 (R u44 Z3072 44) 60),(R (R Z7445 u16 16) u80 80),(R u60 (R u44 Z3072 44) 60),(R u60 (R u44 Z3072 44) 60)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3501,(R Z7647 u24 24),(R u1 Z40 1)⟩,⟨Z724,Z4518,Z724,Z724⟩,⟨Z1553,Z5152,Z1553,Z1553⟩,⟨(R u45 Z2331 45),Z6414,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R Z193 u84 84),Z3737,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨Z1042,(R Z4760 u103 103),Z1042,Z1042⟩,⟨Z1782,Z5298,Z1782,Z1782⟩,⟨(R u113 Z2549 113),Z6852,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z4050,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨(R u93 Z1293 93),(R Z4905 u84 84),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1948,(R Z5551 u103 103),Z1948,Z1948⟩,⟨(R u56 Z2846 56),(R (R Z7305 u16 16) u80 80),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z534,(R Z4226 u106 106),Z534,Z534⟩,⟨Z1412,(R Z5022 u106 106),Z1412,Z1412⟩,⟨(R u109 Z2122 109),Z5720,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u127 (R Z3263 u125 125) 127),(R (R Z7465 u16 16) u80 80),(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩⟩,⟨⟨⟨Z88,Z3566,(R (R Z7681 u24 24) u64 64),Z88⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4563 u106 106),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u127 (R u93 Z1595 93) 127),(R Z5199 u84 84),(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R u45 Z2386 45),Z6755,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R Z272 u22 22),Z3827,(R Z272 u22 22),(R Z272 u22 22)⟩,⟨(R u86 Z1133 86),(R Z4786 u84 84),(R u86 Z1133 86),(R u86 Z1133 86)⟩,⟨Z1821,(R Z5353 u84 84),Z1821,Z1821⟩,⟨(R u49 Z2589 49),(R Z6976 u24 24),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R Z403 u80 80),(R Z4096 u106 106),(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1342,Z4928,Z1342,Z1342⟩,⟨Z1971,Z5599,Z1971,Z1971⟩,⟨Z2946,(R (R Z7409 u16 16) u80 80),Z2946,Z2946⟩⟩,⟨⟨Z557,(R (R Z4288 u84 84) u106 106),Z557,Z557⟩,⟨(R u60 Z1428 60),(R Z5065 u103 103),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨Z2204,(R Z5790 u103 103),Z2204,Z2204⟩,⟨Z3337,(R (R (R Z7487 u16 16) u64 64) u80 80),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3632,Z7720,(R u65 Z126 65)⟩,⟨Z943,(R (R Z4622 u103 103) u106 106),Z943,Z943⟩,⟨Z1654,Z5238,Z1654,Z1654⟩,⟨(R (R Z2483 u80 80) u108 108),(R (R Z6791 u16 16) u80 80),(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩⟩,⟨⟨(R u86 Z293 86),Z3881,(R u86 Z293 86),(R u86 Z293 86)⟩,⟨(R Z1170 u24 24),(R Z4830 u103 103),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1837,(R (R Z5383 u84 84) u106 106),Z1837,Z1837⟩,⟨(R u60 (R u56 Z2645 56) 60),(R (R Z7080 u16 16) u80 80),(R u60 (R u56 Z2645 56) 60),(R u60 (R u56 Z2645 56) 60)⟩⟩,⟨⟨Z460,Z4147,Z460,Z460⟩,⟨Z1360,Z4967,Z1360,Z1360⟩,⟨Z2030,(R Z5627 u103 103),Z2030,Z2030⟩,⟨Z2999,(R (R (R Z7428 u16 16) u24 24) u80 80),Z2999,Z2999⟩⟩,⟨⟨(R u44 Z580 44),Z4397,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R u29 Z1468 29),Z5104,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u60 (R u44 Z2245 44) 60),(R (R Z6110 u16 16) u80 80),(R u60 (R u44 Z2245 44) 60),(R u60 (R u44 Z2245 44) 60)⟩,⟨Z3397,Z7533,Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3462,Z7618,(R u65 Z27 65)⟩,⟨(R u109 (R u93 Z664 93) 109),Z4475,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1501 29),Z5132,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2313 109),(R (R Z6334 u16 16) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z172,Z3684,Z7784,Z172⟩,⟨Z992,Z4740,Z992,Z992⟩,⟨Z1737,(R Z5270 u106 106),Z1737,Z1737⟩,⟨(R u113 Z2518 113),(R Z6826 u24 24),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z343,(R Z4018 u103 103),Z343,Z343⟩,⟨(R u86 Z1229 86),Z4863,(R u86 Z1229 86),(R u86 Z1229 86)⟩,⟨Z1894,Z5527,Z1894,Z1894⟩,⟨(R u86 Z2770 86),(R (R Z7200 u16 16) u80 80),(R u86 Z2770 86),(R u86 Z2770 86)⟩⟩,⟨⟨(R Z509 u106 106),Z4202,(R Z509 u106 106),(R Z509 u106 106)⟩,⟨Z1395,Z4997,Z1395,Z1395⟩,⟨Z2071,(R Z5682 u103 103),Z2071,Z2071⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R Z7450 u16 16) u80 80),(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3512,(R Z7654 u24 24),(R u1 Z44 1)⟩,⟨(R Z748 u16 16),(R Z4524 u103 103),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1564 29),Z5160,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u62 (R u45 Z2335 45) 62),Z6510,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩⟩,⟨⟨(R u65 Z221 65),Z3756,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 (R u86 Z1070 86) 93),(R Z4768 u84 84),(R u93 (R u86 Z1070 86) 93),(R u93 (R u86 Z1070 86) 93)⟩,⟨Z1789,(R (R Z5332 u84 84) u103 103),Z1789,Z1789⟩,⟨(R u113 Z2553 113),Z6871,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z380,Z4055,Z380,Z380⟩,⟨Z1321,Z4910,Z1321,Z1321⟩,⟨Z1956,(R (R Z5559 u103 103) u106 106),Z1956,Z1956⟩,⟨(R (R u56 (R Z2864 u24 24) 56) u64 64),(R (R Z7342 u24 24) u64 64),(R (R u56 (R Z2864 u24 24) 56) u64 64),(R (R u56 (R Z2864 u24 24) 56) u64 64)⟩⟩,⟨⟨Z542,Z4232,Z542,Z542⟩,⟨Z1416,(R Z5030 u103 103),Z1416,Z1416⟩,⟨Z2144,(R Z5732 u106 106),Z2144,Z2144⟩,⟨Z3318,(R (R Z7475 u16 16) u80 80),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3575,Z7689,(R u1 Z92 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4571,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z5203 u84 84),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u109 Z2409 109),Z6773,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R u86 Z281 86),Z3854,(R u86 Z281 86),(R u86 Z281 86)⟩,⟨(R u86 Z1137 86),(R Z4790 u84 84),(R u86 Z1137 86),(R u86 Z1137 86)⟩,⟨Z1825,(R Z5363 u84 84),Z1825,Z1825⟩,⟨(R u113 Z2603 113),(R (R Z7038 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u1 Z408 1),Z4104,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1347,Z4932,Z1347,Z1347⟩,⟨Z1975,Z5603,Z1975,Z1975⟩,⟨(R u62 (R u60 Z2957 60) 62),(R (R Z7413 u16 16) u80 80),(R u62 (R u60 Z2957 60) 62),(R u62 (R u60 Z2957 60) 62)⟩⟩,⟨⟨Z561,Z4374,Z561,Z561⟩,⟨(R u60 Z1432 60),(R Z5074 u84 84),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨Z2230,Z5802,Z2230,Z2230⟩,⟨Z3352,Z7492,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3639,Z7730,(R u65 Z130 65)⟩,⟨Z954,(R Z4630 u103 103),Z954,Z954⟩,⟨(R Z1658 u80 80),Z5242,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R (R Z2487 u80 80) u108 108),Z6795,(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩⟩,⟨⟨Z309,Z3980,Z309,Z309⟩,⟨Z1175,Z4838,Z1175,Z1175⟩,⟨Z1848,(R (R Z5391 u84 84) u103 103),Z1848,Z1848⟩,⟨(R (R Z2675 u120 120) u124 124),(R (R Z7117 u24 24) u64 64),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z472,Z4155,Z472,Z472⟩,⟨Z1370,(R Z4971 u103 103),Z1370,Z1370⟩,⟨Z2035,Z5653,Z2035,Z2035⟩,⟨(R u127 Z3042 127),(R (R (R Z7432 u16 16) u24 24) u80 80),(R u127 Z3042 127),(R u127 Z3042 127)⟩⟩,⟨⟨Z593,Z4422,Z593,Z593⟩,⟨(R u29 Z1474 29),(R Z5108 u106 106),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u60 (R u44 Z2250 44) 60),Z6178,(R u60 (R u44 Z2250 44) 60),(R u60 (R u44 Z2250 44) 60)⟩,⟨Z3413,(R Z7556 u64 64),Z3413,Z3413⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36679 ok36679)
