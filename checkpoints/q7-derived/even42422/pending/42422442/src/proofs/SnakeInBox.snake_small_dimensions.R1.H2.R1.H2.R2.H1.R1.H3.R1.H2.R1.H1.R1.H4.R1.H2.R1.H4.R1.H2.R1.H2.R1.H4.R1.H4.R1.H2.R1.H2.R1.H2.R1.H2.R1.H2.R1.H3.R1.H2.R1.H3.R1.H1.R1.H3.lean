import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1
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
private def s21585 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 123158725681248) (lf 57349) (lf 57349)) (node (lf 26941055131685) (lf 698136016963354636) (lf 26941055131685) (lf 26941055131685)) (node (lf 8707854107422429315212) (lf 1108015258624950320) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 2056435)) (node (node (lf 900803498022609028) (lf 9371954874934276915216) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 93089501971846011145191444) (lf 1130522264866586662) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 5973401625) (lf 3375405)) (node (node (lf 29139004465157) (lf 131953475354652) (lf 29139004465157) (lf 29139004465157)) (node (lf 516157) (lf 7969741112153366380552) (lf 516157) (lf 516157)) (lf 141302345474265) (lf 3375481)) (node (node (lf 794649) (lf 9298167915131978907694) (lf 794649) (lf 794649)) (node (lf 140750441922748) (lf 1153056754604359702) (lf 140750441922748) (lf 140750441922748)) (lf 16175194347) (lf 13423370268))) (node (node (node (lf 1335443) (lf 1144037461594194016) (lf 1335443) (lf 1335443)) (node (lf 103915460010125) (lf 1130538755796418572) (lf 103915460010125) (lf 103915460010125)) (node (lf 1513262256791060496) (lf 9076897081329353392216) (lf 1513262256791060496) (lf 1513262256791060496)) (lf 2089087)) (node (node (lf 112709673787525) (lf 8264916047727113371672) (lf 112709673787525) (lf 112709673787525)) (node (lf 9002857884217955877012) (lf 129752774836272) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 1007699) (lf 3522871)) (node (node (lf 118207768879251) (lf 1144019866924613660) (lf 118207768879251) (lf 118207768879251)) (node (lf 1466523) (lf 738667310071709708) (lf 1466523) (lf 1466523)) (lf 1892515) (lf 3441023)) (node (node (lf 1351717) (lf 1080987068085829686) (lf 1351717) (lf 1351717)) (node (lf 112713432342661) (lf 1107975676205858852) (lf 112713432342661) (lf 112713432342661)) (lf 140753663541484) (lf 810742501865848876))) (node (node (node (lf 7231862348606289805445) (lf 864770297587531792) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 91277957943849737030778894) (lf 1098963531162615828) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (lf 14564237461) (lf 141304358904033)) (node (node (lf 11745222795) (lf 1008916277895102488) (lf 11745222795) (lf 11745222795)) (node (lf 135802102669479) (lf 1071964473856475204) (lf 135802102669479) (lf 135802102669479)) (lf 9224371956932425629850) (lf 3342661)) (node (node (lf 5972893719) (lf 1144037459110920220) (lf 5972893719) (lf 5972893719)) (node (lf 8389107741) (lf 7969732108252646506510) (lf 8389107741) (lf 8389107741)) (lf 16040911015) (lf 131952335257616)) (node (node (lf 1035927981531652258) (lf 1144052857240010876) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 119310502125765) (lf 9076689887159191650340) (lf 119310502125765) (lf 119310502125765)) (lf 16980549813) (lf 1008913530592428078))) (node (node (node (lf 11208417415) (lf 8264952072126085890064) (lf 11208417415) (lf 11208417415)) (node (lf 3288702993) (lf 90170356006948) (lf 3288702993) (lf 3288702993)) (lf 103367511432038939215151174) (lf 3178761)) (node (node (lf 5436219409) (lf 963864884028997660) (lf 5436219409) (lf 5436219409)) (node (lf 4362543157) (lf 1130537662727225452) (lf 4362543157) (lf 4362543157)) (lf 8523620447) (lf 3211609)) (node (node (lf 972861642219094152) (lf 9298167914032467279916) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 516143) (lf 9002749779680795328532) (lf 516143) (lf 516143)) (lf 132507057873101) (lf 1008913529116033048)) (node (node (lf 3825508361) (lf 747682759421771784) (lf 3825508361) (lf 3825508361)) (node (lf 59928820162635) (lf 140748628820006) (lf 59928820162635) (lf 59928820162635)) (lf 1112522164304265398) (lf 1008906378532118582)))) (node (node (node (node (lf 1106053) (lf 131955087138892) (lf 1106053) (lf 1106053)) (node (lf 59926672416805) (lf 1130494775330652172) (lf 59926672416805) (lf 59926672416805)) (node (lf 16040648847) (lf 140749837041720) (lf 16040648847) (lf 16040648847)) (lf 14020088513050675216444)) (node (node (lf 13624254603) (lf 783709901133414424) (lf 13624254603) (lf 13624254603)) (node (lf 101716973740197) (lf 1130537658029604902) (lf 101716973740197) (lf 101716973740197)) (lf 14564384969) (lf 3359023)) (node (node (lf 99516071190661) (lf 918834384642424860) (lf 99516071190661) (lf 99516071190661)) (node (lf 417835) (lf 828737101985349640) (lf 417835) (lf 417835)) (lf 140752589668572) (lf 3187075)) (node (node (lf 1946361873) (lf 1008916279774150708) (lf 1946361873) (lf 1946361873)) (node (lf 581699) (lf 7305658340891777351716) (lf 581699) (lf 581699)) (lf 132507192058031) (lf 117660831105052))) (node (node (node (lf 872488965) (lf 139654084190334) (lf 872488965) (lf 872488965)) (node (lf 1062952877763674276) (lf 1130494775464869902) (lf 1062952877763674276) (lf 1062952877763674276)) (lf 1990867) (lf 141304358953199)) (node (node (lf 918813498284261508) (lf 8264952076524132401176) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 65424767508519) (lf 135250333057072) (lf 65424767508519) (lf 65424767508519)) (lf 1810635) (lf 3473723)) (node (node (lf 118209782145171) (lf 138551887888412) (lf 118209782145171) (lf 118209782145171)) (node (lf 2056347) (lf 76971183046668) (lf 2056347) (lf 2056347)) (lf 1990851) (lf 734170311808974864)) (node (node (lf 125906229436549) (lf 8265060184905422045248) (lf 125906229436549) (lf 125906229436549)) (node (lf 8412634141899923931268) (lf 828752496758816804) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 17181843692) (lf 918828892922937388))) (node (node (node (lf 1543626759) (lf 1008885487810871312) (lf 1543626759) (lf 1543626759)) (node (lf 131403384938639) (lf 1107970730551590934) (lf 131403384938639) (lf 131403384938639)) (lf 16443285653) (lf 141304224686273)) (node (node (lf 1140973581) (lf 8265060162915189489688) (lf 1140973581) (lf 1140973581)) (node (lf 9076653869361651925158) (lf 138003205521488) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 6510321693) (lf 3260743)) (node (node (lf 3825410057) (lf 8264952087519248678956) (lf 3825410057) (lf 3825410057)) (node (lf 12685058221) (lf 828740400520232974) (lf 12685058221) (lf 12685058221)) (lf 1108016365720617126) (lf 83567380234264)) (node (node (lf 3288653861) (lf 9371954907919625748556) (lf 3288653861) (lf 3288653861)) (node (lf 118760746303684) (lf 1107975676206120996) (lf 118760746303684) (lf 118760746303684)) (lf 8523800663) (lf 819754099167117364))) (node (node (node (lf 1122313) (lf 7896071233846752313360) (lf 1122313) (lf 1122313)) (node (lf 7717969971) (lf 1098968479434702884) (lf 7717969971) (lf 7717969971)) (lf 103367511432038389123694614) (lf 3244303)) (node (node (lf 79724123619464) (lf 864786790262095900) (lf 79724123619464) (lf 79724123619464)) (node (lf 466997) (lf 6789068426640514777096) (lf 466997) (lf 466997)) (lf 1040479) (lf 3440987)) (node (node (lf 1269907) (lf 900818893197967406) (lf 1269907) (lf 1269907)) (node (lf 12953575599) (lf 6125057705276382412822) (lf 12953575599) (lf 12953575599)) (lf 132507057823917) (lf 1143997876692082712)) (node (node (lf 401417) (lf 1130504670667014152) (lf 401417) (lf 401417)) (node (lf 59928820162573) (lf 9076861025044543668262) (lf 59928820162573) (lf 59928820162573)) (lf 974937) (lf 1144014371850010678)))) (node (node (node (node (lf 1597573) (lf 131956428505123) (lf 1597573) (lf 1597573)) (node (lf 90673421238059478307651620) (lf 882790748511567884) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 130855441318030) (lf 9076897063737167347768) (lf 130855441318030) (lf 130855441318030)) (lf 141304224719037)) (node (node (lf 42333143965709) (lf 109961363554328) (lf 42333143965709) (lf 42333143965709)) (node (lf 101716973625493) (lf 107762541953072) (lf 101716973625493) (lf 101716973625493)) (lf 119311441666201) (lf 3424565)) (node (node (lf 810731505810817156) (lf 1135007169977434140) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1548459) (lf 9076861008551869251592) (lf 1548459) (lf 1548459)) (lf 1892581) (lf 3416479)) (node (node (lf 4362280977) (lf 1080987067951611956) (lf 4362280977) (lf 4362280977)) (node (lf 1630403) (lf 9076545771971115532324) (lf 1630403) (lf 1630403)) (lf 17114718443) (lf 16107462684))) (node (node (node (lf 10000343173) (lf 7084234350616960499728) (lf 10000343173) (lf 10000343173)) (node (lf 1433647) (lf 882790748645785614) (lf 1433647) (lf 1433647)) (lf 16443449555) (lf 9445881521099734106334)) (node (node (lf 1171471) (lf 1080963976328036376) (lf 1171471) (lf 1171471)) (node (lf 93694038668630720082395158) (lf 101165472284728) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 1827019) (lf 3408193)) (node (node (lf 963870386017198226) (lf 131955086163996) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 4362575917) (lf 9076626823570268815372) (lf 4362575917) (lf 4362575917)) (lf 15906676933) (lf 774708755769425936)) (node (node (lf 1026919682161262724) (lf 9371954901322555981888) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 179225160597510) (lf 9076626836764408348708) (lf 179225160597510) (lf 179225160597510)) (lf 16309182643) (lf 1135001675037114412))) (node (node (node (lf 4765048839) (lf 7527046280379342618640) (lf 4765048839) (lf 4765048839)) (node (lf 1071961176664260750) (lf 1130494776941264932) (lf 1071961176664260750) (lf 1071961176664260750)) (lf 1098997070428668052) (lf 1157564759124345024)) (node (node (lf 44533509398543) (lf 1080987066072563736) (lf 44533509398543) (lf 44533509398543)) (node (lf 35737953558581) (lf 135250333057104) (lf 35737953558581) (lf 35737953558581)) (lf 1843421) (lf 3244369)) (node (node (lf 101715094462601) (lf 1008916279237279788) (lf 101715094462601) (lf 101715094462601)) (node (lf 1564735) (lf 9076626824669780443150) (lf 1564735) (lf 1564735)) (lf 15906726059) (lf 810737553325326360)) (node (node (lf 3825606695) (lf 1135039062526099552) (lf 3825606695) (lf 3825606695)) (node (lf 118760746303624) (lf 9076861023945032040484) (lf 118760746303624) (lf 118760746303624)) (lf 140204310421719) (lf 1008905283517022260))) (node (node (node (lf 84122371432581) (lf 131954818285584) (lf 84122371432581) (lf 84122371432581)) (node (lf 12282388627) (lf 137999849750566) (lf 12282388627) (lf 12282388627)) (lf 135804653068439) (lf 3375389)) (node (node (lf 1543675923) (lf 1008901980485435420) (lf 1543675923) (lf 1543675923)) (node (lf 106115288719541) (lf 738665111048454152) (lf 106115288719541) (lf 106115288719541)) (lf 1827031) (lf 3408225)) (node (node (lf 188431) (lf 1008916279371497518) (lf 188431) (lf 188431)) (node (lf 17114325167) (lf 738672807629848598) (lf 17114325167) (lf 17114325167)) (lf 139104127393965) (lf 98960543219740)) (node (node (lf 3020251147) (lf 85221278613512) (lf 3020251147) (lf 3020251147)) (node (lf 130305886871693) (lf 101160438923312) (lf 130305886871693) (lf 130305886871693)) (lf 958521) (lf 1008911876090257472)))) (node (node (node (node (lf 1597575) (lf 1135030259721961507) (lf 1597575) (lf 1597575)) (node (lf 90673421238059478307602444) (lf 1130522263121756172) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 53331750395921) (lf 1108015258624950352) (lf 53331750395921) (lf 53331750395921)) (lf 9445872513900345131196)) (node (node (lf 95117487743115) (lf 131951596109848) (lf 95117487743115) (lf 95117487743115)) (node (lf 6936804533563976614036) (lf 10402529328) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 123709622395033) (lf 3408183)) (node (node (lf 3691175955) (lf 963875879145439260) (lf 3691175955) (lf 3691175955)) (node (lf 1564843) (lf 639588116121894924) (lf 1564843) (lf 1564843)) (lf 1876131) (lf 3539325)) (node (node (lf 1351843) (lf 1008916279908368438) (lf 1351843) (lf 1351843)) (node (lf 178125984538690) (lf 891802890870849572) (lf 178125984538690) (lf 178125984538690)) (lf 17114718383) (lf 138546787147804))) (node (node (node (lf 11074117765) (lf 774698303697944592) (lf 11074117765) (lf 11074117765)) (node (lf 61026049810447) (lf 747682760227078164) (lf 61026049810447) (lf 61026049810447)) (lf 16443400341) (lf 9408965512754617893054)) (node (node (lf 9731956875) (lf 1080969473886257176) (lf 9731956875) (lf 9731956875)) (node (lf 93696104730989123407757334) (lf 891820488761327684) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 2056403) (lf 3178821)) (node (node (lf 1677910037) (lf 131955757334556) (lf 1677910037) (lf 1677910037)) (node (lf 4094074909) (lf 738668407435853838) (lf 4094074909) (lf 4094074909)) (lf 15369543845) (lf 878307490117713936)) (node (node (lf 10846928735012479320070) (lf 1135030264822464608) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 13490512007) (lf 7969876235535350530084) (lf 13490512007) (lf 13490512007)) (lf 8389566517) (lf 819750800632234030))) (node (node (node (lf 13355786375) (lf 7895990169053459496976) (lf 13355786375) (lf 13355786375)) (node (lf 26941189365777) (lf 828752499644497956) (lf 26941189365777) (lf 26941189365777)) (lf 65426915254343) (lf 3326211)) (node (node (lf 5435957261) (lf 1144046256949018648) (lf 5435957261) (lf 5435957261)) (node (lf 4362543159) (lf 1130533263338471512) (lf 4362543159) (lf 4362543159)) (lf 2072797) (lf 3424599)) (node (node (lf 119307280490633) (lf 1080976072298299436) (lf 119307280490633) (lf 119307280490633)) (node (lf 8523358271) (lf 6789077440436839301140) (lf 8523358271) (lf 8523358271)) (lf 1941613) (lf 918841536568459288)) (node (node (lf 319497) (lf 698134917183275016) (lf 319497) (lf 319497)) (node (lf 13758980235) (lf 828753594659766310) (lf 13758980235) (lf 13758980235)) (lf 140204310192311) (lf 1135006073083625524))) (node (node (node (lf 684626317392527492) (lf 9298122862643030704144) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1482805) (lf 1130512369261789222) (lf 1482805) (lf 1482805)) (lf 9076798002144061571222) (lf 3359007)) (node (node (lf 7748434236364146507923) (lf 864790088797028380) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105565532897460) (lf 1153011673687425032) (lf 105565532897460) (lf 105565532897460)) (lf 6510321745) (lf 3309933)) (node (node (lf 532509) (lf 8265060175009817395246) (lf 532509) (lf 532509)) (node (lf 141300197728441) (lf 9076545764274534137878) (lf 141300197728441) (lf 141300197728441)) (lf 9298226494919463764140) (lf 105557613084700)) (node (node (lf 11745452171) (lf 1130533257969762312) (lf 11745452171) (lf 11745452171)) (node (lf 130306960629901) (lf 140749836845104) (lf 130306960629901) (lf 130306960629901)) (lf 1024123) (lf 1144019869408149568))))) (node (node (node (node (node (lf 90117) (lf 138551887888451) (lf 90117) (lf 90117)) (node (lf 59926672416811) (lf 1130484879725854732) (lf 59926672416811) (lf 59926672416811)) (node (lf 1062970472097415308) (lf 1108019656671526960) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 2056427)) (node (node (lf 1006739467) (lf 1135039057157390352) (lf 1006739467) (lf 1006739467)) (node (lf 93091568025198314593337380) (lf 1062940781927301158) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 6510288921) (lf 3391789)) (node (node (lf 99516071190675) (lf 1144013269854748700) (lf 99516071190675) (lf 99516071190675)) (node (lf 499763) (lf 9002758780282980319240) (lf 499763) (lf 499763)) (lf 1153045214564942040) (lf 3408249)) (node (node (lf 532497) (lf 9371954891426951331886) (lf 532497) (lf 532497)) (node (lf 140750441922744) (lf 747687701318516772) (lf 140750441922744) (lf 140750441922744)) (lf 132507192090799) (lf 112155286855708))) (node (node (node (lf 1597587) (lf 1144037459110920259) (lf 1597587) (lf 1597587)) (node (lf 130303739076749) (lf 738675560569667598) (lf 130303739076749) (lf 130303739076749)) (node (lf 1728595) (lf 9076897092324469669996) (lf 1728595) (lf 1728595)) (lf 14093884496544902398014)) (node (node (lf 112711552868493) (lf 1080958478769815576) (lf 112711552868493) (lf 112711552868493)) (node (lf 9002857885867424645268) (lf 138004682096688) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 12765696389844770111562) (lf 3359035)) (node (node (lf 100615582834823) (lf 117661166649372) (lf 100615582834823) (lf 100615582834823)) (node (lf 2056371) (lf 9002749775282748817420) (lf 2056371) (lf 2056371)) (lf 1990891) (lf 3473791)) (node (node (lf 3557138469) (lf 9298167919530025418806) (lf 3557138469) (lf 3557138469)) (node (lf 13490495621) (lf 140748494602276) (lf 13490495621) (lf 13490495621)) (lf 16175186156) (lf 819749701120606252))) (node (node (node (lf 1543577607) (lf 109960826683408) (lf 1543577607) (lf 1543577607)) (node (lf 96218744414351) (lf 747682760361295894) (lf 96218744414351) (lf 96218744414351)) (lf 16443449493) (lf 141304358904001)) (node (node (lf 11745222791) (lf 131954818351128) (lf 11745222791) (lf 11745222791)) (node (lf 135802102669463) (lf 1130537660042870852) (lf 135802102669463) (lf 135802102669463)) (lf 1810525) (lf 3162439)) (node (node (lf 48929945346057) (lf 138554572242972) (lf 48929945346057) (lf 48929945346057)) (node (lf 12953559221) (lf 9002749776382260445198) (lf 12953559221) (lf 12953559221)) (lf 16577781959) (lf 131954482741264)) (node (node (lf 1035923583015338118) (lf 8265105227498765598796) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 110514274869385) (lf 1153030367264423972) (lf 110514274869385) (lf 110514274869385)) (lf 16443547829) (lf 131953073610798))) (node (node (node (lf 13355901063) (lf 7896026197850478526480) (lf 13355901063) (lf 13355901063)) (node (lf 1466419) (lf 137999715794980) (lf 1466419) (lf 1466419)) (lf 103366625961301253300994070) (lf 3211529)) (node (node (lf 79724190736521) (lf 1008900880973791260) (lf 79724190736521) (lf 79724190736521)) (node (lf 35737953542169) (lf 1108015261108060268) (lf 35737953542169) (lf 35737953542169)) (lf 794719) (lf 3277145)) (node (node (lf 972878684850667668) (lf 9371954890327439704108) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 8523341871) (lf 9002758786880050085908) (lf 8523341871) (lf 8523341871)) (lf 132507057873069) (lf 131952335323160)) (node (node (lf 466981) (lf 1130494775062216712) (lf 466981) (lf 466981)) (node (lf 59928551710733) (lf 9076626837863919976486) (lf 59928551710733) (lf 59928551710733)) (lf 1144050110474928310) (lf 1008913531129298998)))) (node (node (node (node (lf 1138821) (lf 1135019269370642508) (lf 1138821) (lf 1138821)) (node (lf 59926672416781) (lf 85221546786828) (lf 59926672416781) (lf 59926672416781)) (node (lf 16040845455) (lf 9002983986652628320312) (lf 16040845455) (lf 16040845455)) (lf 14020088513050138345532)) (node (node (lf 7453250302387237781643) (lf 810731499300290584) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 134702591025331) (lf 140748629434406) (lf 134702591025331) (lf 134702591025331)) (lf 14564384921) (lf 3457327)) (node (node (lf 10268876933) (lf 963870381587218460) (lf 10268876933) (lf 10268876933)) (node (lf 11585104751533025017898) (lf 1098953083654111240) (lf 11585104751533025017898) (lf 11585104751533025017898)) (lf 140752589668568) (lf 3219847)) (node (node (lf 4362313753) (lf 131954818580532) (lf 4362313753) (lf 4362313753)) (node (lf 614467) (lf 747687703466000420) (lf 614467) (lf 614467)) (lf 17114734831) (lf 123156241842204))) (node (node (node (lf 4630618117) (lf 1144052854756982908) (lf 4630618117) (lf 4630618117)) (node (lf 1062944631225090188) (lf 85221681004558) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 1728659) (lf 141304358953151)) (node (node (lf 918828891648401546) (lf 1080962876816392216) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 65424767508503) (lf 138005219033136) (lf 65424767508503) (lf 65424767508503)) (lf 2056413) (lf 3522875)) (node (node (lf 118209782145159) (lf 139651399532572) (lf 118209782145159) (lf 118209782145159)) (node (lf 9224227824150015983770) (lf 1062926485121531916) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 1990819) (lf 89619861569552)) (node (node (lf 810742502000967812) (lf 8265105220901695832128) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1630279) (lf 7969822192339821985828) (lf 1630279) (lf 1630279)) (lf 16577896691) (lf 918841537910636588))) (node (node (node (lf 4764852231) (lf 131951059238928) (lf 4764852231) (lf 4764852231)) (node (lf 855780147877691534) (lf 1130538756467507222) (lf 855780147877691534) (lf 855780147877691534)) (lf 1098999269854691524) (lf 141304224555201)) (node (node (lf 44531361898505) (lf 9298077831044803428376) (lf 44531361898505) (lf 44531361898505)) (node (lf 9076653869361651925142) (lf 129752774836304) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 8389369933) (lf 3342663)) (node (node (lf 5972893705) (lf 8264961094718503436332) (lf 5972893705) (lf 5972893705)) (node (lf 16980091061) (lf 78070694674446) (lf 16980091061) (lf 16980091061)) (lf 7449976939) (lf 107212584484888)) (node (node (lf 3825524773) (lf 1080987070233313366) (lf 3825524773) (lf 3825524773)) (node (lf 972888033719779464) (lf 140748494864420) (lf 972888033719779464) (lf 972888033719779464)) (lf 8523800631) (lf 864790095440904244))) (node (node (node (lf 9739988966106397196292) (lf 8265006115321614434320) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 12282405043) (lf 1107975678689460260) (lf 12282405043) (lf 12282405043)) (lf 135804250415303) (lf 3260687)) (node (node (lf 9731948684) (lf 109962840096796) (lf 9731948684) (lf 9731948684)) (node (lf 3825639449) (lf 6789077433839769534472) (lf 3825639449) (lf 3825639449)) (lf 15101321431) (lf 3490139)) (node (node (lf 1269899) (lf 8264952088618760306734) (lf 1269899) (lf 1269899)) (node (lf 17114341567) (lf 738672805482364950) (lf 17114341567) (lf 17114341567)) (lf 139104396091597) (lf 94568939094044)) (node (node (lf 466953) (lf 882790748243132424) (lf 466953) (lf 466953)) (node (lf 59928551661581) (lf 9076897053841562697766) (lf 59928551661581) (lf 59928551661581)) (lf 974905) (lf 109964048228416)))) (node (node (node (node (lf 1138823) (lf 131956429054048) (lf 1138823) (lf 1138823)) (node (lf 90673421184014633310388236) (lf 1130511268005314572) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 130856783528078) (lf 1153055657374416952) (lf 130856783528078) (lf 130856783528078)) (lf 141304224653533)) (node (node (lf 42334217707533) (lf 918817891967795224) (lf 42334217707533) (lf 42334217707533)) (node (lf 134702591025317) (lf 138001863180336) (lf 134702591025317) (lf 134702591025317)) (lf 15101272265) (lf 3473717)) (node (node (lf 1237015) (lf 1144014369366392860) (lf 1237015) (lf 1237015)) (node (lf 1548443) (lf 9076897037348888281096) (lf 1548443) (lf 1548443)) (lf 1925349) (lf 3441021)) (node (node (lf 6509764625) (lf 9298167918430513791028) (lf 6509764625) (lf 6509764625)) (node (lf 1663171) (lf 1153012775078117412) (lf 1663171) (lf 1663171)) (lf 17114718439) (lf 16106676252))) (node (node (node (lf 11074084997) (lf 7895891089861657165840) (lf 11074084997) (lf 11074084997)) (node (lf 26941189316623) (lf 1062934733740933134) (lf 26941189316623) (lf 26941189316623)) (lf 14564352149) (lf 9445881521099734106302)) (node (node (lf 3154255887) (lf 9371765728147973521432) (lf 3154255887) (lf 3154255887)) (node (lf 93696104730989123407855654) (lf 138001057972280) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 2056415) (lf 3440961)) (node (node (lf 963870386017198214) (lf 1135019264605519900) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 4362575901) (lf 9076861010750892507148) (lf 4362575901) (lf 4362575901)) (lf 15906676901) (lf 783715955024183312)) (node (node (lf 8412526040113556504708) (lf 131955087179852) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1468220762288046086) (lf 1153022670682914852) (lf 1468220762288046086) (lf 1468220762288046086)) (lf 9224480056519836713138) (lf 1144008874291871788))) (node (node (node (lf 9597689991) (lf 7895981161854204739600) (lf 9597689991) (lf 9597689991)) (node (lf 1071961176664227982) (lf 90170355744804) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 1098999269451923604) (lf 1157564759124213952)) (node (node (lf 1140957193) (lf 9298167903037351002136) (lf 1140957193) (lf 1140957193)) (node (lf 3825655861) (lf 138005219033168) (lf 3825655861) (lf 3825655861)) (lf 15101305037) (lf 3277139)) (node (node (lf 119307280507017) (lf 131954818514988) (lf 119307280507017) (lf 119307280507017)) (node (lf 4362592311) (lf 9002983963562884136974) (lf 4362592311) (lf 4362592311)) (lf 16040943819) (lf 819744752580083736)) (node (node (lf 3288653833) (lf 1144046261780856928) (lf 3288653833) (lf 3288653833)) (node (lf 118760746287240) (lf 9076897052742051069988) (lf 118760746287240) (lf 118760746287240)) (lf 140204310421687) (lf 1008905279020490804))) (node (node (node (lf 110510650499205) (lf 8265060158517142978576) (lf 110510650499205) (lf 110510650499205)) (node (lf 16308953267) (lf 1130504672680280102) (lf 16308953267) (lf 16308953267)) (lf 135804116066455) (lf 3391773)) (node (node (lf 10134659219) (lf 131953072652316) (lf 10134659219) (lf 10134659219)) (node (lf 101717107974297) (lf 7969732104954111623176) (lf 101717107974297) (lf 101717107974297)) (lf 17114587351) (lf 3514795)) (node (node (lf 1288081174635397134) (lf 131954818531374) (lf 1288081174635397134) (lf 1288081174635397134)) (node (lf 1581121) (lf 7969732112650693017622) (lf 1581121) (lf 1581121)) (lf 9298240007368016167116) (lf 100066497314844)) (node (node (lf 7181017131) (lf 137997836746760) (lf 7181017131) (lf 7181017131)) (node (lf 130306960629957) (lf 972878680487821360) (lf 130306960629957) (lf 130306960629957)) (lf 7852466233) (lf 1008913531800387648)))) (node (node (node (node (lf 1204363) (lf 1135030262339436640) (lf 1204363) (lf 1204363)) (node (lf 95119232770189) (lf 1062934733606715404) (lf 95119232770189) (lf 95119232770189)) (node (lf 184724396580940) (lf 140753863868496) (lf 184724396580940) (lf 184724396580940)) (lf 9445872513900345000124)) (node (node (lf 112709673787531) (lf 1134990677302804504) (lf 112709673787531) (lf 112709673787531)) (node (lf 9002857885867424759972) (lf 16844980272) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 1008925627905540248) (lf 3424567)) (node (node (lf 5838921751) (lf 1008911876090232860) (lf 5838921751) (lf 5838921751)) (node (lf 1564827) (lf 639588118269378572) (lf 1564827) (lf 1564827)) (lf 1925351) (lf 3359103)) (node (node (lf 1368227) (lf 131954818596918) (lf 1368227) (lf 1368227)) (node (lf 1459208065340948484) (lf 90165322580004) (lf 1459208065340948484) (lf 1459208065340948484)) (lf 9372026984762366017710) (lf 139646432993308))) (node (node (node (lf 13221601413) (lf 783705503086903312) (lf 13221601413) (lf 13221601413)) (node (lf 91276186993368266130636814) (lf 85222083657748) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (lf 16443482329) (lf 141304359002353)) (node (node (lf 96216999387271) (lf 9298023787849274884120) (lf 96216999387271) (lf 96216999387271)) (node (lf 101717107957927) (lf 1130512371275055172) (lf 101717107957927) (lf 101717107957927)) (lf 1728667) (lf 3195205)) (node (node (lf 13745439023113) (lf 1144031961552699420) (lf 13745439023113) (lf 13745439023113)) (node (lf 8389107765) (lf 6789140487533087719438) (lf 8389107765) (lf 8389107765)) (lf 1099008066820014244) (lf 918841536031588368)) (node (node (lf 100617059360903) (lf 1144037464077221984) (lf 100617059360903) (lf 100617059360903)) (node (lf 15503909063) (lf 891802891542118436) (lf 15503909063) (lf 15503909063)) (lf 16980549875) (lf 864786796906020910))) (node (node (node (lf 10134610055) (lf 8264925050528321617936) (lf 10134610055) (lf 10134610055)) (node (lf 4362477615) (lf 882795697320525860) (lf 4362477615) (lf 4362477615)) (lf 48934106488855) (lf 3449251)) (node (node (lf 44533509398541) (lf 864785690750451740) (lf 44533509398541) (lf 44533509398541)) (node (lf 4362543159) (lf 1130537661385048152) (lf 4362543159) (lf 4362543159)) (lf 16980353229) (lf 3490135)) (node (node (lf 119309428007061) (lf 8265105209906579554348) (lf 119309428007061) (lf 119309428007061)) (node (lf 4228309039) (lf 6125057704176870785044) (lf 4228309039) (lf 4228309039)) (lf 68726792233005) (lf 963853888912908312)) (node (node (lf 3825606693) (lf 698136016694919176) (lf 3825606693) (lf 3825606693)) (node (lf 1925323) (lf 91264834207782) (lf 1925323) (lf 1925323)) (lf 1144050111280365782) (lf 1144013272338382900))) (node (node (node (lf 900799099506311300) (lf 9371909838938003128336) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 29140480991253) (lf 91269867634726) (lf 29140480991253) (lf 29140480991253)) (lf 9076798001593970114710) (lf 3440927)) (node (node (lf 1220629) (lf 109963242799132) (lf 1220629) (lf 1220629)) (node (lf 101717040857240) (lf 747672308155727880) (lf 101717040857240) (lf 101717040857240)) (lf 6510288977) (lf 3285391)) (node (node (lf 794653) (lf 1080976072432517166) (lf 794653) (lf 794653)) (node (lf 106115624304824) (lf 828744798566744086) (lf 106115624304824) (lf 106115624304824)) (lf 1957999) (lf 107215269134364)) (node (node (lf 15772016811) (lf 1130534357481406472) (lf 15772016811) (lf 15772016811)) (node (lf 1062970472097464516) (lf 129749620490288) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 1040507) (lf 112163608428611))))) (node (node (node (node (node (lf 90119) (lf 963882476215304259) (lf 90119) (lf 90119)) (node (lf 59926403964941) (lf 738675560435449868) (lf 59926403964941) (lf 59926403964941)) (node (lf 13624729743) (lf 140753863868464) (lf 13624729743) (lf 13624729743)) (lf 2072701)) (node (node (lf 9597722763) (lf 1144046256412147728) (lf 9597722763) (lf 9597722763)) (node (lf 93091568025198314593337364) (lf 1130534359494672422) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 1549291054346977304) (lf 3440941)) (node (node (lf 10268876947) (lf 864791188308672540) (lf 10268876947) (lf 10268876947)) (node (lf 499755) (lf 9076545756577952743432) (lf 499755) (lf 499755)) (lf 123709958095064) (lf 3424633)) (node (node (lf 794641) (lf 8264961099116549947444) (lf 794641) (lf 794641)) (node (lf 140750441906360) (lf 6789149506826970382372) (lf 140750441906360) (lf 140750441906360)) (lf 140203907735783) (lf 112163272884252))) (node (node (node (lf 7158066364012550996100) (lf 1144037463741677664) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 130304812884109) (lf 1130493675953225742) (lf 130304812884109) (lf 130304812884109)) (node (lf 12470512451469747699730) (lf 1153056760912593012) (lf 12470512451469747699730) (lf 12470512451469747699730)) (lf 14093884496544365527102)) (node (node (lf 112711552835717) (lf 8264925054926368129048) (lf 112711552835717) (lf 112711552835717)) (node (lf 1499191) (lf 134150821412912) (lf 1499191) (lf 1499191)) (lf 1827037) (lf 3391803)) (node (node (lf 118207768879239) (lf 123158724870172) (lf 118207768879239) (lf 118207768879239)) (node (lf 1400987) (lf 6789149493632830849036) (lf 1400987) (lf 1400987)) (lf 1925315) (lf 3506559)) (node (node (lf 99517413499013) (lf 9371954895824997842998) (lf 99517413499013) (lf 99517413499013)) (node (lf 15369609413) (lf 7231952429390097743908) (lf 15369609413) (lf 15369609413)) (lf 140753663541484) (lf 864785697394393132))) (node (node (node (lf 2617319431) (lf 918813493921284112) (lf 2617319431) (lf 2617319431)) (node (lf 131403384971431) (lf 85222217875478) (lf 131403384971431) (lf 131403384971431)) (lf 16443482309) (lf 141304358772929)) (node (node (lf 783705509597364358) (lf 1144024266716463128) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 135801968320663) (lf 1130538759554515012) (lf 135801968320663) (lf 135801968320663)) (lf 6510321741) (lf 3211591)) (node (node (lf 1677893641) (lf 139654083887132) (lf 1677893641) (lf 1677893641)) (node (lf 12953559213) (lf 9076536752677232869390) (lf 12953559213) (lf 12953559213)) (lf 16577781927) (lf 1134996725959720976)) (node (node (lf 1035927981061849222) (lf 1080987069562224716) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 119310502125705) (lf 972867685371740196) (lf 119310502125705) (lf 119310502125705)) (lf 1135041812513980596) (lf 1135002774548742190))) (node (node (node (lf 13356032135) (lf 8264961079325340647440) (lf 13356032135) (lf 13356032135)) (node (lf 3691421747) (lf 972867689868099620) (lf 3691421747) (lf 3691421747)) (lf 103367511432038939215151126) (lf 3326217)) (node (node (lf 79724123619464) (lf 131952938418204) (lf 79724123619464) (lf 79724123619464)) (node (lf 4362543157) (lf 1130538762238869612) (lf 4362543157) (lf 4362543157)) (lf 8523604055) (lf 3359067)) (node (node (lf 972878684850667656) (lf 1135039059036438572) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 1040447) (lf 1098959680723877908) (lf 1040447) (lf 1040447)) (lf 139104396091621) (lf 1134996726496591896)) (node (node (lf 303113) (lf 85221278351368) (lf 303113) (lf 303113)) (node (lf 59928820162629) (lf 140748629082150) (lf 59928820162629) (lf 59928820162629)) (lf 974965) (lf 131953610481718)))) (node (node (node (node (lf 1204357) (lf 1144026468625399884) (lf 1204357) (lf 1204357)) (node (lf 59926403915789) (lf 137998104920076) (lf 59926403915789) (lf 59926403915789)) (node (lf 130856783528134) (lf 9076770962947600744504) (lf 130856783528134) (lf 130856783528134)) (lf 114852565098911132447113276)) (node (node (lf 1155085) (lf 819738698689249304) (lf 1155085) (lf 1155085)) (node (lf 103916265447589) (lf 101165472088112) (lf 103916265447589) (lf 103916265447589)) (lf 123709622509769) (lf 3375413)) (node (node (lf 12147957909) (lf 1008906378532012060) (lf 12147957909) (lf 12147957909)) (node (lf 1564861) (lf 140746615554056) (lf 1564861) (lf 1564861)) (lf 140752589652184) (lf 3375485)) (node (node (lf 4362313745) (lf 8265060178308352278580) (lf 4362313745) (lf 4362313745)) (node (lf 680003) (lf 7969741127546529169444) (lf 680003) (lf 680003)) (lf 140203907735727) (lf 123151745310748))) (node (node (node (lf 4630683653) (lf 1144052856904466556) (lf 4630683653) (lf 4630683653)) (node (lf 1062952877763674252) (lf 137998239137806) (lf 1062952877763674252) (lf 1062952877763674252)) (lf 14430134419) (lf 141304358887647)) (node (node (lf 918828891447050372) (lf 900819991233216536) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 65424633258007) (lf 882806692436803640) (lf 65424633258007) (lf 65424633258007)) (lf 1810587) (lf 3350935)) (node (node (lf 819738705199775878) (lf 963882476215304220) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 1548349) (lf 1098955282677366796) (lf 1548349) (lf 1548349)) (lf 8929278100447367282850) (lf 79169333723152)) (node (node (lf 1026919682631049378) (lf 1080987068756918336) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 179226167271490) (lf 8707691955289546227748) (lf 179226167271490) (lf 179226167271490)) (lf 16443662547) (lf 1008900885470511148))) (node (node (node (lf 2617434119) (lf 1134986279256293392) (lf 2617434119) (lf 2617434119)) (node (lf 1071961176664260774) (lf 140747555692566) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 990910679371776148) (lf 141303419248833)) (node (node (lf 3288473615) (lf 8265105198911463276568) (lf 3288473615) (lf 3288473615)) (node (lf 9076653868811560468630) (lf 134150821412944) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 6241755165) (lf 3178833)) (node (node (lf 84628054252196339615170568) (lf 8265006130714777223212) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 16980091053) (lf 7969822180245194080270) (lf 16980091053) (lf 16980091053)) (lf 16040960235) (lf 774708756306296856)) (node (node (lf 2617548809) (lf 9298167937122211463254) (lf 2617548809) (lf 2617548809)) (node (lf 110514207752328) (lf 9076770951952484466724) (lf 110514207752328) (lf 110514207752328)) (lf 7986667575) (lf 109963243708468))) (node (node (node (lf 84122371432583) (lf 1080969473349386256) (lf 84122371432583) (lf 84122371432583)) (node (lf 12148170899) (lf 140748495216676) (lf 12148170899) (lf 12148170899)) (lf 119311441649815) (lf 3277079)) (node (node (lf 9731948680) (lf 918829986595848220) (lf 9731948680) (lf 9731948680)) (node (lf 532537) (lf 6125057697579801018376) (lf 532537) (lf 532537)) (lf 1843423) (lf 3318163)) (node (node (lf 1946329101) (lf 8264961095818015064110) (lf 1946329101) (lf 1946329101)) (node (lf 12819292335) (lf 6789140491931134230550) (lf 12819292335) (lf 12819292335)) (lf 139104396091565) (lf 95668450738204)) (node (node (lf 1400875) (lf 1130511267736879112) (lf 1400875) (lf 1400875)) (node (lf 130305886871749) (lf 1153055656166457382) (lf 130305886871749) (lf 130305886871749)) (lf 7986683961) (lf 963875884313002048)))) (node (node (node (node (lf 1204359) (lf 131956428505155) (lf 1204359) (lf 1204359)) (node (lf 90673421238059478307651596) (lf 891797947766325260) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 130856783495310) (lf 9076861041537218084932) (lf 130856783495310) (lf 130856783495310)) (lf 141304224653501)) (node (node (lf 42334217805837) (lf 963853888912588824) (lf 42334217805837) (lf 42334217805837)) (node (lf 134702591025301) (lf 108862053597232) (lf 134702591025301) (lf 134702591025301)) (lf 15101272217) (lf 3506485)) (node (node (lf 3691192343) (lf 109964048203804) (lf 3691192343) (lf 3691192343)) (node (lf 2056381) (lf 1153056753664835592) (lf 2056381) (lf 2056381)) (lf 1990885) (lf 3473789)) (node (node (lf 6510092305) (lf 9371954894725486215220) (lf 6510092305) (lf 6510092305)) (node (lf 1728707) (lf 828752495148138532) (lf 1728707) (lf 1728707)) (lf 140203773452463) (lf 16107724828))) (node (node (node (lf 13221568645) (lf 8264825971336519286800) (lf 13221568645) (lf 13221568645)) (node (lf 61026184060967) (lf 1098963530759962638) (lf 61026184060967) (lf 61026184060967)) (lf 16443400389) (lf 9445881521099733975230)) (node (node (lf 9961448974183116652550) (lf 900825488791437336) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 93696104730989123407855638) (lf 1130522266074546232) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 1826971) (lf 3522881)) (node (node (lf 963870385950048390) (lf 1144026463994478620) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 8389140541) (lf 6051207674188580175886) (lf 8389140541) (lf 8389140541)) (lf 16443547845) (lf 810737552788455440)) (node (node (lf 1368103) (lf 1008923977697722454) (lf 1368103) (lf 1368103)) (node (lf 14430052551) (lf 7305793448880598712356) (lf 14430052551) (lf 14430052551)) (lf 2007157) (lf 1144021519279570988))) (node (node (node (lf 10134560903) (lf 8264916043329066860560) (lf 10134560903) (lf 10134560903)) (node (lf 3288719405) (lf 90168208261156) (lf 3288719405) (lf 3288719405)) (lf 1098999269854576788) (lf 1157564758318907584)) (node (node (lf 44531361882121) (lf 9371954879332323426328) (lf 44531361882121) (lf 44531361882121)) (node (lf 31339772813337) (lf 17181139024) (lf 31339772813337) (lf 31339772813337)) (lf 16980386013) (lf 3359063)) (node (node (lf 119309428007063) (lf 7896125292435443646508) (lf 119309428007063) (lf 119309428007063)) (node (lf 4362592303) (lf 9076770939857856561166) (lf 4362592303) (lf 4362592303)) (lf 16040943787) (lf 864780748853870616)) (node (node (lf 401447) (lf 9372081019704308629600) (lf 401447) (lf 401447)) (node (lf 1679563) (lf 1153055656032239652) (lf 1679563) (lf 1679563)) (lf 140204310323415) (lf 1008913530995081268))) (node (node (node (lf 110511187370117) (lf 8265105194513416765456) (lf 110511187370117) (lf 110511187370117)) (node (lf 16308920467) (lf 882796796832153638) (lf 16308920467) (lf 16308920467)) (lf 9076798002144061571270) (lf 3490077)) (node (node (lf 12013707411) (lf 1144009971319816220) (lf 12013707411) (lf 12013707411)) (node (lf 106115288719513) (lf 9002749773083725561864) (lf 106115288719513) (lf 106115288719513)) (lf 2089183) (lf 3260771)) (node (node (lf 237593) (lf 1135017068938100782) (lf 237593) (lf 237593)) (node (lf 11806208975238779568176) (lf 9076536757075279380502) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 9298240007368016167084) (lf 100060054863900)) (node (node (lf 11745468587) (lf 1130522262853320712) (lf 11745468587) (lf 11745468587)) (node (lf 121509793800333) (lf 1098979471933243440) (lf 121509793800333) (lf 121509793800333)) (lf 729145) (lf 131954281570368)))) (node (node (node (node (lf 1335435) (lf 1135030259721961539) (lf 1335435) (lf 1335435)) (node (lf 130303739125925) (lf 1071941932861472780) (lf 130303739125925) (lf 130303739125925)) (node (lf 184723389906960) (lf 140753998102608) (lf 184723389906960) (lf 184723389906960)) (lf 9445872513899808129212)) (node (node (lf 112711552835723) (lf 1143997876691763224) (lf 112711552835723) (lf 112711552835723)) (node (lf 9002857885867424759956) (lf 118757658394672) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 778333) (lf 3473719)) (node (node (lf 84023517546404981246148614) (lf 131954280759324) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 2056383) (lf 738667307924226060) (lf 2056383) (lf 2056383)) (lf 1990887) (lf 3383707)) (node (node (lf 1400995) (lf 8265060179407863906358) (lf 1400995) (lf 1400995)) (node (lf 178125514752004) (lf 972867685371478052) (lf 178125514752004) (lf 178125514752004)) (lf 141303419363565) (lf 783720904101576748))) (node (node (node (lf 11074183301) (lf 810727101253779472) (lf 11074183301) (lf 11074183301)) (node (lf 91277957943850287122169894) (lf 1062934734143586324) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 14832836757) (lf 141304359002337)) (node (node (lf 9731956871) (lf 9371810764144247308312) (lf 9731956871) (lf 9731956871)) (node (lf 105015777091751) (lf 107762542051396) (lf 105015777091751) (lf 105015777091751)) (lf 2056395) (lf 3227973)) (node (node (lf 48929945346069) (lf 131956428505116) (lf 48929945346069) (lf 48929945346069)) (node (lf 4094009373) (lf 7305649321597894688782) (lf 4094009373) (lf 4094009373)) (lf 16577847527) (lf 1008885487811190800)) (node (node (lf 127005875364007) (lf 138554572865660) (lf 127005875364007) (lf 127005875364007)) (node (lf 14430036103) (lf 7969885242734605287460) (lf 14430036103) (lf 14430036103)) (lf 16443662517) (lf 1008901984982138926))) (node (node (node (lf 11208351879) (lf 1080959577744588816) (lf 11208351879) (lf 11208351879)) (node (lf 3288719377) (lf 891802896575283236) (lf 3288719377) (lf 3288719377)) (lf 65426915254295) (lf 3514795)) (node (node (lf 3288473609) (lf 109962705862684) (lf 3288473609) (lf 3288473609)) (node (lf 466999) (lf 1130538760896692312) (lf 466999) (lf 466999)) (lf 1826911) (lf 3539287)) (node (node (lf 119309428007049) (lf 1080981569856520236) (lf 119309428007049) (lf 119309428007049)) (node (lf 516151) (lf 738671705970737172) (lf 516151) (lf 516151)) (lf 1639370194860736556) (lf 1008889885857439768)) (node (node (lf 3288637449) (lf 698140414741495816) (lf 3288637449) (lf 3288637449)) (node (lf 1663115) (lf 1098969576328527910) (lf 1663115) (lf 1663115)) (lf 1144050111280365750) (lf 864791194952532022))) (node (node (node (lf 900803497552822404) (lf 1080987065535692816) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 64324987412517) (lf 137999850012710) (lf 64324987412517) (lf 64324987412517)) (lf 1777753) (lf 3490079)) (node (node (lf 29139004465171) (lf 963869282075574300) (lf 29139004465171) (lf 29139004465171)) (node (lf 105565532897432) (lf 6789149491433807593480) (lf 105565532897432) (lf 105565532897432)) (lf 12986944728738600517712) (lf 3482023)) (node (node (lf 204817) (lf 8265105211006091182126) (lf 204817) (lf 204817)) (node (lf 1153027620231151800) (lf 1107967979624464406) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 69826438324271) (lf 13423108124)) (node (node (lf 8633859947400709554314) (lf 1130537656016338952) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 990904631520952460) (lf 17180524592) (lf 990904631520952460) (lf 990904631520952460)) (lf 2072827) (lf 112163609403468))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1008918473160097859) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 26941055082509) (lf 747682759690207244) (lf 26941055082509) (lf 26941055082509)) (node (lf 14966907023) (lf 140753998102576) (lf 14966907023) (lf 14966907023)) (lf 14020088513050675347516)) (node (node (lf 11476770955) (lf 774702701744455704) (lf 11476770955) (lf 11476770955)) (node (lf 93091568025198314593222676) (lf 1098969578946330662) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 15101272279) (lf 3457325)) (node (node (lf 12147925139) (lf 109963377033244) (lf 12147925139) (lf 12147925139)) (node (lf 516147) (lf 1153012773199069192) (lf 516147) (lf 516147)) (lf 1153045214564942040) (lf 3449251)) (node (node (lf 794689) (lf 8265006135112823734324) (lf 794689) (lf 794689)) (node (lf 565315) (lf 7231871364596804927524) (lf 565315) (lf 565315)) (lf 16175194343) (lf 117653516083228))) (node (node (node (lf 1089541) (lf 138554572562556) (lf 1089541) (lf 1089541)) (node (lf 846771849111306380) (lf 747682759824424974) (lf 846771849111306380) (lf 846771849111306380)) (lf 1761491) (lf 115457101795695841518534718)) (node (node (lf 774698310208405636) (lf 1080959578281459736) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 31339772698647) (lf 138005084799024) (lf 31339772698647) (lf 31339772698647)) (lf 1810643) (lf 3440955)) (node (node (lf 118209782161559) (lf 16107765788) (lf 118209782161559) (lf 118209782161559)) (node (lf 2056363) (lf 747674509326467084) (lf 2056363) (lf 2056363)) (lf 1925283) (lf 3539327)) (node (node (lf 125906229502117) (lf 1008916280579457088) (lf 125906229502117) (lf 125906229502117)) (node (lf 13758931077) (lf 7305739405685070168100) (lf 13758931077) (lf 13758931077)) (lf 17181843694) (lf 109962706837548))) (node (node (node (lf 4764803079) (lf 963849490866077712) (lf 4764803079) (lf 4764803079)) (node (lf 131404458746023) (lf 828747553654112278) (lf 131404458746023) (lf 131404458746023)) (lf 14832672917) (lf 141304224686305)) (node (node (lf 1187857) (lf 7896125281440327368728) (lf 1187857) (lf 1187857)) (node (lf 7010591510958326464662) (lf 138001997496390) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 8389402717) (lf 3227975)) (node (node (lf 5972893717) (lf 8264925065921484406828) (lf 5972893717) (lf 5972893717)) (node (lf 16980123837) (lf 1153011674090078222) (lf 16980123837) (lf 16980123837)) (lf 15503777959) (lf 89620398440472)) (node (node (lf 8486322024707295297670) (lf 9298167931624653324364) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 119310502109321) (lf 1098968476817162276) (lf 119310502109321) (lf 119310502109321)) (lf 2023543) (lf 1144009973803499566))) (node (node (node (lf 7305658333200028598407) (lf 1080963975791165456) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 7717953587) (lf 1062939682415673380) (lf 7717953587) (lf 7717953587)) (lf 103367511432038939215052822) (lf 3244301)) (node (node (lf 79724123619464) (lf 810743593928343580) (lf 79724123619464) (lf 79724123619464)) (node (lf 3825639449) (lf 1130538762775740532) (lf 3825639449) (lf 3825639449)) (lf 778327) (lf 3391835)) (node (node (lf 972878684850651272) (lf 1144046258291195948) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 12953575607) (lf 1153055654958497812) (lf 12953575607) (lf 12953575607)) (lf 132507057823949) (lf 1144003925751349272)) (node (node (lf 466993) (lf 137997836484616) (lf 466993) (lf 466993)) (node (lf 44535388872717) (lf 9076770953051996094502) (lf 44535388872717) (lf 44535388872717)) (lf 7986913369) (lf 1135007172595253302)))) (node (node (node (node (lf 1335429) (lf 1008923970718318659) (lf 1335429) (lf 1335429)) (node (lf 90671650296583557193433100) (lf 828739305504964620) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 122059348295822) (lf 9076861034940148318264) (lf 122059348295822) (lf 122059348295822)) (lf 141304224719085)) (node (node (lf 24740957921293) (lf 864774695634042904) (lf 24740957921293) (lf 24740957921293)) (node (lf 134702859493557) (lf 138001057775664) (lf 134702859493557) (lf 134702859493557)) (lf 123709622509721) (lf 3391797)) (node (node (lf 12147925125) (lf 131953609588764) (lf 12147925125) (lf 12147925125)) (node (lf 1548467) (lf 9076626821371245559816) (lf 1548467) (lf 1548467)) (lf 1594336947366019106) (lf 3391869)) (node (node (lf 6509797393) (lf 8265105214304626065460) (lf 6509797393) (lf 6509797393)) (node (lf 1614019) (lf 9002758795676143108132) (lf 1614019) (lf 1614019)) (lf 16175194287) (lf 123158389325852))) (node (node (node (lf 9463472261) (lf 684626310076760080) (lf 9463472261) (lf 9463472261)) (node (lf 1062952877763625100) (lf 828747553117241358) (lf 1062952877763625100) (lf 1062952877763625100)) (lf 14564352197) (lf 141304358887615)) (node (node (lf 918828891648401540) (lf 8264961083723387158552) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 65424633159703) (lf 1130511270958104632) (lf 65424633159703) (lf 65424633159703)) (lf 1827027) (lf 3375425)) (node (node (lf 963853893275631750) (lf 1008918473160097820) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 4362575925) (lf 140746883989516) (lf 4362575925) (lf 4362575925)) (lf 16443613413) (lf 107212047613968)) (node (node (lf 1026915284114751620) (lf 9298167925027583557696) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1468220762288046086) (lf 9002839860469435924516) (lf 1468220762288046086) (lf 1468220762288046086)) (lf 16577880275) (lf 1008913530458210348))) (node (node (node (lf 4764917767) (lf 1143993478645252112) (lf 4764917767) (lf 4764917767)) (node (lf 1071952929991475342) (lf 747687708499165220) (lf 1071952929991475342) (lf 1071952929991475342)) (lf 1098999269854691476) (lf 1157564759124345056)) (node (node (lf 5435957263) (lf 1080981568514342936) (lf 5435957263) (lf 5435957263)) (node (lf 1515577) (lf 138005084799056) (lf 1515577) (lf 1515577)) (lf 8389369885) (lf 3211601)) (node (node (lf 101715094462613) (lf 918844286689706028) (lf 101715094462613) (lf 101715094462613)) (node (lf 1135012671898681516) (lf 9002839848374808018958) (lf 1135012671898681516) (lf 1135012671898681516)) (lf 15906726091) (lf 783715955561054232)) (node (node (lf 319525) (lf 9371954913417183887446) (lf 319525) (lf 319525)) (node (lf 972888033719779464) (lf 1153040262869221412) (lf 972888033719779464) (lf 972888033719779464)) (lf 69826975031351) (lf 918833290969448500))) (node (node (node (lf 110510650499207) (lf 1008916277358231568) (lf 110510650499207) (lf 110510650499207)) (node (lf 16308936883) (lf 91269867372582) (lf 16308936883) (lf 16308936883)) (lf 135804250415255) (lf 3490073)) (node (node (lf 9731932296) (lf 963865983540641820) (lf 9731932296) (lf 9731932296)) (node (lf 466969) (lf 738665108900970504) (lf 466969) (lf 466969)) (lf 17114603743) (lf 3375457)) (node (node (lf 10478164998020038557708) (lf 8265006131814288850990) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 17114325175) (lf 7231862349700968775702) (lf 17114325175) (lf 17114325175)) (lf 132507057627309) (lf 98966985670684)) (node (node (lf 3154485291) (lf 1130512367248523272) (lf 3154485291) (lf 3154485291)) (node (lf 112713566560397) (lf 891813885987192880) (lf 112713566560397) (lf 112713566560397)) (lf 958553) (lf 1008911880586788928)))) (node (node (node (node (lf 1335431) (lf 131956429316192) (lf 1335431) (lf 1335431)) (node (lf 90673421238057828838834188) (lf 85221547048972) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1071978770662473870) (lf 140750776565830) (lf 1071978770662473870) (lf 1071978770662473870)) (lf 9445872513900345131228)) (node (node (lf 81000833945388945089052676) (lf 1008889885857382424) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 134702322458773) (lf 138001997414448) (lf 134702322458773) (lf 134702322458773)) (lf 14564270233) (lf 3359031)) (node (node (lf 5838675991) (lf 918839882200645660) (lf 5838675991) (lf 5838675991)) (node (lf 1564851) (lf 6051171644292049518604) (lf 1564851) (lf 1564851)) (lf 1876163) (lf 3506557)) (node (node (lf 319523) (lf 8265006136212335362102) (lf 319523) (lf 319523)) (node (lf 1613893) (lf 882795691481890852) (lf 1613893) (lf 1613893)) (lf 16040911023) (lf 138549404860444))) (node (node (node (lf 10000375941) (lf 1080947483116503056) (lf 10000375941) (lf 10000375941)) (node (lf 61026184060943) (lf 738675560972320788) (lf 61026184060943) (lf 61026184060943)) (lf 14161584277) (lf 9445881521099197104318)) (node (node (lf 96216999387275) (lf 8265006119719660945432) (lf 96216999387275) (lf 96216999387275)) (node (lf 93696104703966975552176150) (lf 1130538758749208632) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 1728715) (lf 3547567)) (node (node (lf 1253401) (lf 1008923970718318620) (lf 1253401) (lf 1253401)) (node (lf 4094074925) (lf 6125057700878335901710) (lf 4094074925) (lf 4094074925)) (lf 16443547813) (lf 864780748316999696)) (node (node (lf 3691372583) (lf 131956429357152) (lf 3691372583) (lf 3691372583)) (node (lf 15503794375) (lf 882795692287361060) (lf 15503794375) (lf 15503794375)) (lf 7852679221) (lf 810743601377476654))) (node (node (node (lf 11208302727) (lf 1080958478232944656) (lf 11208302727) (lf 11208302727)) (node (lf 35737416622125) (lf 137999715532836) (lf 35737416622125) (lf 35737416622125)) (lf 1761367) (lf 1157563658807279808)) (node (node (lf 3288473613) (lf 1135039057694261272) (lf 3288473613) (lf 3288473613)) (node (lf 3825655861) (lf 17181925456) (lf 3825655861) (lf 3825655861)) (lf 1810637) (lf 3408215)) (node (node (lf 101715094446217) (lf 8265060173910305767468) (lf 101715094446217) (lf 101715094446217)) (node (lf 532543) (lf 6051207677487115059220) (lf 532543) (lf 532543)) (lf 9224444023324234301610) (lf 878307490654584856)) (node (node (lf 466983) (lf 1144052859924365436) (lf 466983) (lf 466983)) (node (lf 15772262603) (lf 1153056755543883812) (lf 15772262603) (lf 15772262603)) (lf 140204310323383) (lf 131953476263988))) (node (node (node (lf 110511187435657) (lf 1080981567977472016) (lf 110511187435657) (lf 110511187435657)) (node (lf 8929043885775664726162) (lf 1130511269750145062) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 8191327264458147414166) (lf 3522845)) (node (node (lf 14161207443) (lf 819754091852234780) (lf 14161207443) (lf 14161207443)) (node (lf 106115288703129) (lf 9076536749378697986056) (lf 106115288703129) (lf 106115288703129)) (lf 1843297) (lf 3342691)) (node (node (lf 237585) (lf 1144024268192858158) (lf 237585) (lf 237585)) (node (lf 141300197744825) (lf 747680004737122326) (lf 141300197744825) (lf 141300197744825)) (lf 8855504637150434525356) (lf 105564055535644)) (node (node (lf 11611234443) (lf 1062934733338279944) (lf 11611234443) (lf 11611234443)) (node (lf 130305886822541) (lf 1107986671322202160) (lf 130305886822541) (lf 130305886822541)) (lf 1693418338862694456) (lf 1135012670153392192)))) (node (node (node (node (lf 1597579) (lf 1135030264486920288) (lf 1597579) (lf 1597579)) (node (lf 130303739125901) (lf 1130537656284774412) (lf 130303739125901) (lf 130303739125901)) (node (lf 184724396580880) (lf 9076861052532334362712) (lf 184724396580880) (lf 184724396580880)) (lf 9335178535360133824700)) (node (node (lf 95117487743109) (lf 7527046284777389129752) (lf 95117487743109) (lf 95117487743109)) (node (lf 9002839869819446395028) (lf 138003205521456) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 761939) (lf 3506487)) (node (node (lf 100615582834835) (lf 1135012667535654940) (lf 100615582834835) (lf 100615582834835)) (node (lf 1466539) (lf 6789140486433576091660) (lf 1466539) (lf 1466539)) (lf 1892547) (lf 3408255)) (node (node (lf 1466531) (lf 8265105215404137693238) (lf 1466531) (lf 1466531)) (node (lf 13758963909) (lf 1098968476816900132) (lf 13758963909) (lf 13758963909)) (lf 140753663541484) (lf 878297596391964716))) (node (node (node (lf 13221798021) (lf 819734300642738192) (lf 13221798021) (lf 13221798021)) (node (lf 91277957943850287122169870) (lf 1071941933398343700) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (lf 16443449541) (lf 141304359002305)) (node (node (lf 11745239183) (lf 963880281621315608) (lf 11745239183) (lf 11745239183)) (node (lf 101717107859607) (lf 1062957274601717828) (lf 101717107859607) (lf 101717107859607)) (lf 1663131) (lf 3293509)) (node (node (lf 1677910025) (lf 1135030259721961500) (lf 1677910025) (lf 1677910025)) (node (lf 8389107757) (lf 738668409583337486) (lf 8389107757) (lf 8389107757)) (lf 16040911047) (lf 1008913528579162128)) (node (node (lf 819750800901554310) (lf 139654084493438) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 8486466154191170060422) (lf 9002902910864219226148) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 16980549861) (lf 1008901980485607470))) (node (node (node (lf 13355835527) (lf 7896017190651223769104) (lf 13355835527) (lf 13355835527)) (node (lf 4362477613) (lf 1130512369127571492) (lf 4362477613) (lf 4362477613)) (lf 65426780905495) (lf 3547567)) (node (node (lf 5435957257) (lf 918828887084204060) (lf 5435957257) (lf 5435957257)) (node (lf 3825655833) (lf 140751984877656) (lf 3825655833) (lf 3825655833)) (lf 6510338135) (lf 3178841)) (node (node (lf 828746454143238280) (lf 1080987067414741036) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 8523341879) (lf 738671708118220820) (lf 8523341879) (lf 8523341879)) (lf 139104396091627) (lf 1008889885857701912)) (node (node (lf 401445) (lf 738675560167014408) (lf 401445) (lf 401445)) (node (lf 1679437) (lf 1107976775717486630) (lf 1679437) (lf 1679437)) (lf 1144050111280234678) (lf 1008906383028650038))) (node (node (node (lf 900803498022609030) (lf 9298167898639304491024) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 64325255864341) (lf 972868789379727398) (lf 64325255864341) (lf 64325255864341)) (lf 6510288983) (lf 3326247)) (node (node (lf 29139004497941) (lf 1008905279020367900) (lf 29139004497941) (lf 29139004497941)) (node (lf 105565532881048) (lf 747672310303211528) (lf 105565532881048) (lf 105565532881048)) (lf 141302345490649) (lf 3252619)) (node (node (lf 532505) (lf 1080987067548958766) (lf 532505) (lf 532505)) (node (lf 1153027620231151800) (lf 140747555340310) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 140203907735787) (lf 13422321692)) (node (node (lf 1417261) (lf 1130538755527983112) (lf 1417261) (lf 1417261)) (node (lf 1062970472097464460) (lf 1108004263508508720) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 2089211) (lf 123158724870211))))))
set_option maxRecDepth 524288 in
private def p21585 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x12dc2588474998b0c7c1254cc3896e11d21fac38f00760fd2660c29505fd15761ea84128a97152c2ae4cbf8a3e0fde290802487eb0fdc1d443ef87ea0fbc2604cbd89aa324a331c66300d515de2a6857699770b040e24cb9817e03b235dc1fb0655198e33186ba8c2318442e24cb78336071265ac171167d32ce291859a9917122c645445f8b5614d429642a3870e013c22f8caf023a0a8c3644cb18286116c45f4caf88be0eca656c15300aa01f2655c54300b20efa334c6ff0cd132a6006800902590a8e37d866c853f0a8c187829e994f1344275850498bb019462e4c6789da1422099c4f50b1618c2098c37118cd00560998015026132960cc80390355328e1ea840e994313442498504993f17e4265809316aa156c10a86fd8e2a1a1e37e8686993b14e40d94437886e130264dc085014d325e2d585c498670db41634b4b81e604ba594c5110a26166a58dc4b3081d08fe11f85fb18652c6658c8b291636035c5a54c95810a03122f1c4f10981177e2ff85fd0ca506462ef851d0bc506260c8818902ee226263bc4a509521032286c4d11925063e0c2818e8a171434252850a8d571c9c18586b70d5522ce15a869b8e420656383869a832717342e488b2831f05f40bb8896831b06340ca8193031e223a594c0cd01922ca2610c085015130360b580a89633033c06c80e116312d660ce81f700492aae417817b106929ae1b4837a8e8302f407645b3885216ca394c0170a590ec61c483b08e171c2c2f885ef18191c2e60885f518411c26135832a8e0b066c2a0852c8d9b150402b81c28d8701f403f805301d5198e38586628cc30524366465b8d861c2433046518bca2aaa317c5e515a518b60fa824a8b5f0d1463d45ad90da0fce0bc884a87db14b430085af09810276297859d0c1e15cc04e83f30aea0fb42d686510c5a10fc28245ad8c8a10fc64a43ed87ee183c297859d0cae193c1b583450bfe0fb4192837b044e16b40cc803f0361181e49e817710f916b61a28293044d0276297859d0c1e15cc04e8c968a030d541ba43f18e2617dc1d6c65b0e0908961c483ac82931c24361413f895a12fc1fe40df922a05fc44840af8bf2181a052c145027e05245ac409d815e18b42ff85ad0a5e167430785730aea028c052822307e202741fc822501be0ee621884c081bf18b40b480df0a5214ac01283b909ff014c02c840e877318bc1dc83cc8643017464c40df86421714221829901be125417b865681bf164c280852d002e01e427f87411476279406f81450e511d0607087408a0300641c88079079a29aa057c5ad0b3a14bc30785750ae6193c28080af097e0ff40518223092a31da64cc065081d31de2498a6b80fe18be27f862f14a607944f244ff9532077c53040af8c1e1674327850109fe194463b83450a5e028c11183f1043e02bc2e2843109820c74535837a815f18040574a6b85163124195849300fe29ac53181df153529ae3178a5710e307944f3462f81c221c22d6c59d0a5e183c2b985ad0c9e134c64a45ad8a5e167430785730aea18a42d684ad097e0ff4111862f0bd22aa40ef8a6a8c5f29940ef8a9c8b5b18bc31685ff0b3a14bc30785750ae632641f883f9043e089428284c10656195c2d6837b0516171264cc52f0b3a183c2b98c9789ae31d21cdc38707350fb6307859d07da0fcc21f8c950c5a10d42604c958c9e324e2768504815f16b426040ab8b82186a005c0ab001602ba648c4d7073e0ff2644c5ff09e6176431a4c818b7e16ec2964b55867e156c305461d8bfe0dac27786450c6a14f41a384d50c3a15341c24b5389de17fc3228b5186d618da0c8c17d113106360c88897031a22da0c8c1890322246a5a7c4db0c390e162fe861b0c3a16ac297852c870706640198537052606c2040c385061a0e0a03fc081001201fa5a6c54719022d3c5aa8b4d08e60b142f085f10b562d4a5a7c5470bea17bc5a88b4f17ff11cc6444bf399222fcc2f58bfe992317d42f48bf6991f0dc431c4c8d83360afc0e24c8b884e11e2644c2c518f1321e2a185ab05861782642c4d707fd320e13582c8990317a42f58b4c8c7317fc31c4c7f871e066401f802498fb135c2604c7b83ea089a376c539007e0ea235fc6ed0d7d31e62d585e0811705ac04546e38df61b8a63bc4d318eb0f541fe4c738af60942638c5450389071e0cd81c698df03cc0964c6d820a042c0124c6b8a461712634c4d70899319e2ff84f50b3218da632c19b0a8e071a333c6ff0ccd318e1a3838098c317f430e4c5f8e161aea62ec54703891b5638e86d48d071c4434146db8de61b6a62dc65b0db1316636d86f30d3d1b8635d870b0dc118ce2ff863298af16e419d860898ab1a4438387128e371c6c38e868c98a7197438b4c5198561c32627c71f189b1c3c6224c4b868a0dea622c3391889312617b8c28988f06740cf832a986f17e461b4c458bf2133c2dc860898870d4c61c46738e2219ca347c7110d1d31061c98395098130fe0fa8349065530f62fc82e50b720dd43038c3b8e1e1ac261cc265056930de2678608986b04340b346b58e4e0dd432fc65f0d6930ce3128c318e461a2e37e868a8d131c743444c2f81e60092616c427089d1c3e388870e8cf31c7433c467d8de619f2615c71d0e3530a61a1837a984f0d2411446758e361c74357465d8cba19d21edc3db0819) (ReplayFast.packedGroup 6 0x1243738cab191b05c45dbc1d516d514d60318059176e1bcc29a815d193a323229ac0630a6a2edc0b88ce499cf07545ce4ce596e617a45ba45358a6a2d0245bc8b7170a07545ca4ce18da21af266acb3d009e332e22d83af0d921b8c27d84848a6b2edc2f48b4487530ea429a844e978b2f145d54caf82e22dca655cb6917122e3427d845b1369329e0ae8c9c98bb17d462e4c9f94ba297c2604c9d90de075c5904c8d968a17ac59d4b2182e22da2437c17116d9018e43780551642018a5e5cbcb174d2c5e5c481d5173121be4378063006a00c40a98d05186e1132437c063001a01540978055178e1bcc0248063005e054c03887070e3a2c5c437470782a2054c3838baa80c732b40314bc78a7e0efa031cbc700aa0124031807b00fa031c0a88b3b17562e9c644c04b09f631c61d88c658cc2107a437c4fb10dd018e5e3805500c631940a8807c98cb2eac62ec5e91761315e1f3839a988714c41d44c37895e12dc2074bcb83ce2e625e4c64d01012c5e06780d9162d2f1e02a8049195a22dc37984110dce15040e1858f16aa2f160f38b9c96ab13ec4db48b783ae079c5c1471d992613b433547118a82070a383c1d717191bfe2f58ba08df7134463346f789da328a37ac8b702f2225a379c547077d1bae06780e116711b9e64984ed1a0504761e1811c8dcb0cfc64f409d8a9a027222fc38f08bd1ade1c48cae8c3b17e45aa40ab8bfa02aa306c61d16a50e662fc860c870f0e1c1cc41b985a2310a0cbc1970371189e2fd86268c4717ec31146ad8bf2315a304c5f90c11182e2fc860a8c4b17ec31246a18d6e1a8233bc6b70ced1aa637986a88cdf1bcc33740078d5a001a332c6ad0cc91a4638386908d4f1c4435346598e221962251c71d09451a5e38e8696884b1bec21246d18dfe1b42287c6f70a1d1b4e37a850e89471b9425146a98dd6128a353c6e709451096369842486171a9c18546a58d520c2a32cc6a50615001e32c80069777121c6534bb7872232aa5d4c19919391b360cd86cc8b6718042d941338bfe04ca5cdc05107612d3e2fe8b4e97170da46254b518bfe2d425b8c061191903e60b480f883fb06740fe46318bfe18c231ac5ff0c6918de2ff86368387066c0e141c1833607020d9c199036506c60cc81b0835b06640d641af833206ba0dfc19b037d155e30185568c3717f430d46198bfa186230bc5fd0c2d0efe1c883be84ef067c13b41ab833206aa30fc5fd0c3d2d7e1a08c3687530e3c1d44b3f80c231c2578c4f519c9018e2a1806294c70dbc64446ed80ca3192336c38f0dd9071618f8319059101260e28af10092298c3368bc5054611b45e485eb175201540a8807d164300340974a6395e20f145e2866d809217d42f485ef17522f245e3822f88e6321a115c22b062208ba335c4a9082501260e28af100922ea43358a63178919ae0248cee823b00d41c885350752111421a841481e3163c2d1404995e22edc02b8b7117362f1402481c501e20f145c5404995e22e6c5e2815d176e015c0cd8b71009e01245dd8b3f0a8e0f1466a40f195e22e6c5e2815d176e015c0cd8b71038a0e442a38c5d078a070c1528cd900fa01fc1df823119a62d7c01780c708ae2cfc0788b21023a020c336866b01692e6e5788bb719c633c2335c6fb0cd52e2e5788cd91995298e1518ce694c300b41ce4443817e03aa151c3c5072211ac65541c59736341c5e48b8b088633845d48af10bca2f1c5e58055054604dc5318a6103360afc17e82fb037e07141bb8379051615046804d0799c22ea45788ce31715338617782a288870a8c5b88ccb1736110c5c5c1d51715110e5788ce11752338c5e485e50bd22f1c2218bc499c317d46708bc49a0b1294681c4a9081d0fd629883f499ff015c0cd86cd0a8209141238cfe85472bc41518bc50bea17a45d48bc9176e338e02b8cba85470a8c5db467f8d5a19fa151caf10546015c6818ba91976338a681c2a319c317c46704cff838a33de15d832a812f05b404b4cf387aa0ffa151c2a3176f2edc5c54cb58a7a33ca5dbc1d517350a8e67f8af100ae32ec5e48cf715e233fc0ae805719762f240cd8b5f1776298c53085e5178e10fc5db8d0316e203c415182a5037e0bec17e834305160da419582431969340e578805719762f242f28bc702ba066c5318a61057e06fc0e282fb05fa15041a1828b06d234061958243082131c60cd82c518e133fe5d481e7173533f625b847a98df0afc0308c6e95e32bc45cd4cfb857e005267cc19b058215140e04cf78bd22f1267ac3d5081932ee0cd8cba87670e241d944478a8a0b0463c4437888e10da679c6290bb533a60cd8ce899e317a45e440c1818200921d9c45b076533be2fa8ba899db066c1608c5c99d7066c1628c5c873b0e1c1ce46e988c21b6625186d90e0e1ba2671cce3179133a615f8c5c99cf17ac5e44cbb8a8a32ea578c1e915e123162e588c499cb16646474ce38bca33862218bc699b3055c66c44338866130266fc4070981018e1c8806308e60efa66ec4d7089d10561ea84c088231044258841499b7082c1f5854a82b3056466cc03100f9335e277850899ab070c669c0bf00fd1a8e38e86a30615100e26b840299a30dac3218380999f16ac2ed43af87120eba666c19b18b91156018807888a311442538454999704e45af4cc9876202d433486c6998f)) (q (ReplayFast.packedGroup 6 0x33442688ba5118a00540c888bf02362e02236c8c102f622420a6c13702ea060445a8c2301be249c4928137185219341c08bc1062e0c641b38b9b013e0264326850b08fa2f2416784e906ca1e043be88eb120e0454617869f0cfa19bc0b980b101da01a42768c671a0a053425384a900b203ec2098025178e11b407c4c2f836e0b3c2e582b8973703ac077822700a62e6a614cbd11255308e0ba817d1085307e3268c66916b0d1406fc0df02f205d445a4c1982f605e44d34c158dfa0842607c3471781300638f870f0d592fa6046816e97a30dac3228380979b31443044bcb8bee0eb43904bc38d521c925e0c36907012efe1b48250977b173c3114bb986be2ede2e58622976b09943514ba589d6121c2834b9b806601f236dc6db0e492e2629b81ac8a4714bc2e285230ae52e1e1b382f118512e1601e81aa96e70d940b9862302262dbe2e382ca96d305d44934b5786ce0bd41bf465b8cb60eba5a6c05b185d10f602e843c883f017420f4b4b8a7200fc0d74b47807206ba5a2cc5908c92d0e00481b0852f00f429b829703612cde36b846096670d9c6244b1183fa0caa572c40519bd2b8e14881b08dcf09ac16546c38a8e070a110cc01044207a458845ab8cb601aa110cae515c630043738b37181e0574361802f16660f140ef81d517a22fa402b807901c616ac146822096671b0c01786e7166e303c0ae8c0100fa015c0ea8be88dd7057437546c398321b9c59b8c0f02ba2ccc01a83c70d852cce6008b3301b617c460a4b3d81b617c259bc1e718012cd629b81b0964309ac1b682ca962f14440d74a5d821a30b2512c12101f1178e21385e2844308840d5471d885603e2373cc1f1802079c0ef86e68e2314e40d84707806606aa37fc4f10ab91bae1e2807c8dcf2f4460783830bde308a22ec6990569116632b864f06ee18e221ec249086715040e3441f84921c421d9c43d0865000e00182ff8dd60122031c04f0765000e20f800308ba018c5128a2308b22cec6718b450bca2d0c17f8b468b5733fc20844598006117422c4063800611740318b4102ba2cec22cc5ab0821018e0018459166a018c03b845d167a012423e84fb08b61b9a2a8c2f506f51166001806300ee117459e841f0092054c59f8b4108b22d1222ec551083e015c2a3800300c60f145a086ff166a05040e187070b1e2ce422e88ce8e0f2d040a0804909f61c7438388cc8dff33a45a64551883e015c2a38063038601dc00183c51682154459a8a5d0b1e2ce443b845d88ba079c37f8b4494bb01245a084fb0e3a21d4383c45d168a17d437fccbb167515460a88b4c810f154404346cd86ce0df2363c3e719c119a610b86870d490e7662f839a84e715140e140cf84e616ca05ac1fb0a59027625784b70825000e024841f013a1c1c025805700c61bfc1e38a5d0a821b3465b8231057e0ec4067804b0d8a1b1c62f866902e202d45b7800307391bfe04e841f0dfe05c45b9886f82a233ea37fc049019e3224383409d80c6107c383886f078e0124067804b07560ec436386d1162e1bfc0f3841d17622e945d983e50bca2eb45d7809d08212c5e59f8c9c8dff1bfc5ca486f90de2eac2f58bcd167e32ba437cc5d167e17d44374a5f896a12fc2074a5d8756104222cc45909f61b9a383c41f00c61c1c58b8bb5072e2c8452e8a5f07922f2c0ae8ce3178217945df8bc305ff104467f828f851e0de417f45558aaa021e04381fc9643107c03183c503ce2eac6748cae962f107c58b8d0b0bd2338c5e04b17883e17d42f48171162e33a46718b74962f31746758b6c8e0f018c3838b99078a2e72383c41f0bea17a45ca8ce3174117c662b83e7177914d62fa8b94883f2cdc29a80490be2018c067870700960ec436286c718be1b4420f84fb171a0f1c5c3839d005a2d6c6788b208e0f075403185350be21c1c5ce83c7172e05c45db805517361b1462f8a6116962d72383cd070a6b018c3838b89078a2e140b885348e0f018c3838b17078a339a383cc8d116e2c5c0ea85e90bde2e846438b9e8be3012406785f100960ec436386d11a061c1c65345f18be2018c5c48bb9078a0f0c5c28b8702a22d5a2f8c8b702a217c46838ca68be322dc0ae8ce7116e05445ab8b6903aa2e5a2d5c5eb0be22d145a185ab168d1b9e3738874970b2e145c64d0b8bea2e9a684c3e50735329e6538cae99c30e6c5decce108392ee65c483c517192ed65dc83c517692ee65de83c317712d5e02480cf0bea012427d841f0d9e317c5308b5702ae21ba5abc17116ad341e0248b9b0d8e1b440678d038092107c27d8048970b17d45c24b6980c60f0c2f485ef16d22f02680c02d019e020c1f3809699e301545a54cef852a112a672c4ed194132ae268844c976b0f1c5da4b69977e2f0c2d584108a6b2da45c685e90bde2e446438b8e80c7018c02b85351955332e03e802f01d532d608380f898af00ac62b45ab8b5632d2031c063166f2cdc0ea8b3880c7018c0b88bb6995701f401780eb00fd14d629a815d1956332a66ac98902f623ea665cb3b03ce2ce2655c53500c6057464ec17116da079c5b54b558b1e070a29ac535026e018c0248b55166a33545a04b55993a018c29a80570092104437385410386163c0b88b5516e5327629a813700c6012464e8b35166e2d0459e80511995327629a806319392ede5db8b68993b) (q (ReplayFast.packedGroup 6 0x2dcc0d78a6696e70e3c55f82070f560f9c56549c1895a12fc1c7840103be145c1c789c104161eac1f581af14b527060d78a048f3f05a40b5879f0f3a00924dfc209140926f628b81ae815713641a580aa8acf0a4c0d645618ac2159c29649bb8a6214bc22546b3832a1aca2a9c55309810c160fc8250843315942af852c842708641828212936f13c467e8416936b06144cdc17b1081053605e83bd0821037e0a680df029a22d460c4999862226224bac33104ae25d24c5c69112a1094e2798634849f094c18c824e931302fc2c7825092ef09544bac1ef042925ce320871b8b1a1c6a4a9c5d91ab1237605881728e370dc431b446d89aa34a2156c4e919c105360a6846d11ba1c6c1a1834706220c3418782ad12ee262c4de85b912a6068c174897512e609545fa8b89172925de1bc8c2892eb26f44c589270102191462289bf0e1a13a44ba867918562dcc6398d5691bb053423682ad11ba0bdc4bb8bc91a9631224bbc46d029a0ab446e82f712ee15445e4899a92ef08c4236814d055a23744b882f7054a2f246738d7912a525c61b586451ac524ae326850a91bb053423682ad1a3e237247dc2651a1923761568c290c8a192c4df84e90aa225d2462c6970d191c6e68f82ad91ba35cc156830f061a0cb41a18cd5191a1c6c62e82f501022314271817b11f6249c3868643185624ac1b28d5a918b0bd44db89250c863114495870d06ca13a44da471b99aa16e42fc835d05ae099464e892b0e3626dc49281a3099e0a0c34686910d461c4c0f7839911d615642c686430b491c6e13282d70b72315447d42ad9ae623742a88d41055a02041c082cf05ee0d441b4871b137626644b8898909d230ba38dcd3519a90ab62a882ad05ba3172156c5510e360da41bb8c5d0aa223146bd89c112ee0cfc0f78255036e35d43528bd9055a06fc0308b7a9af7172c6ba88ea9af3172c16e8d7584aa06dc5fb8bd9137315140e0471b8aa20dec62482cf19aa0cdc69a89b9137626642dc84e904ca068c141871b177134d662e817b1aea0cdc1ae82651a621a343488c2b0e2634d44e08d77898e1ab26bac5b9125135062a8836b19a20dec62489b7133626f4167898b067e131c6a04c55834631526b9c3471ae60dac31f83809ae7237465383470aa219240408bc107020bdc1a88cd5125623ac62e8d6b866e13a46b54d718e3e1c3c6b7cc890c111b960f782590dc935b621680f89ab7188c2e385c91ab526d661586230b8e17241658127136935ae0f786aa9ad30d1c3258b569acf12542834d65868e31826b1c34305ee0dfa6b0c05d037d357e04a82149abb33342084d5b9246356609382ca9aaf0d9427486249aab1a441414d5386d618fc1bf4951866e068c174828691bb25440bd88dc925724ac0bd89ba9aa30da46244cb38a3a32ca355c5fb0b96099435586229a9f06ec17d4c1f84020a025b4c4d50c96319a461c6450df511b62368b69118511b623684d1183e11b26a6c3f116bd335e3228cd6984b16e46124c73816231ca6a5c36912e5352629981ac88db11b40ba81811249351e0db86a4918b17ec2fc89c08d4b0d7418586a5032a1a2c4624d45832a0c2a6a1c1b7047509ee13d816e9a8309940d185b90d5a315662a82829a7f34bc629816e974b13445d24d3d86120a0a69dc0bf04a134e613282d7050534de0d685370a66187a69ac4e1176d34ce26c861a9a63068c1414d2f8ab6132c1cc461d89961872696c3d507f534ae1848201050534a63238c6699c30dd43578c2b19c1345e1ee8d16986706ec61945698ba6175c2b1c5690ac614b2693c07101dd34962728ce08aa30d9c2a84d2383ea348605f824a850b16e41424d1f8c9a30a268ec4e117711df61a6877c8a0b134c2824d19813e346268dc1f5017e16641b882509a3302640124d178172022a68ac4b107fd344e33c81729a2313a45dc4d0f86ea30ec305428584ca0cec1424d0d86ba139c08d85cd02e60ad433dc1950cf51df626a877c9a17070437685930821341e2a081c09a0716341b8824d00ba0942678c4e9176d22b626a88ac829b053460c84d119e133ee2c7824c99e3053460c88ad01bd33ae0dd80bb04951df6323877c99c317243114c19983224540c38924829b0d140a68bd119a2329a462c2b102e208ea0a6c8c5029a338445a89ba99cf2f244df4ce182f624aa142c2850d221c4c3044cdf868a2f025cdc42708ed23165cd84e906ca05341a288c516ae0e040408369059e0bdc62e8cd5185e23ae4b8817b11d523165cd8cdf1736053446282f505ee317464e8c8c99bf1924653c9b702f6249a462cc8d118a0d141bd836718ba32762748bb90e3e1c3c47d8925188a262247dc17b098e1ab447d48c5868a0dec1b38c5d118a32364dc817b125131764cc817b120d23161a2837b062e13a41b28bb90b961c7c390870f032a231462e892516be32260868c878b6a0a7262ec4c7021a0a742da860906060b7462cc1b7056530be13285cb036e0acc0ca8721177130a624a850a984713546334b9b916a05324bac927137a266c4c58c4f177125a6093848f08f2129e2538c92918b2e2c1a288eb12ea2d7c62285b512d22306624810d062e0a7245fc10d053922d626888ad892a324a337c05d004905360a6866f11851e06345869c8cdf0534337846c8efb15b4630466f868a19341c08367115a) (ReplayFast.packedGroup 6 0xa44161819b0d6e1b0406d85f10d71199e04b82910586066c35b8027083e1b040b4816b0722009401980310d72315c35e866703be288c6808a368d7300cc35c46c1812e0a44013841f0586066c25f8169096a05ac502803307372704012402785860a440cd809702d205ac013839b0722009401985ab83be0122013c2c30522066c25f8169096a05ac01380330b55009e04b82c30522009c25f84ad03361adc1fe832506260c6c113839b0d86094450286b9017e214235cc1df14b516ae012820787221032013c1ff08e6009c103447380661eaa013c19b0d6e16ac0b4816b08e61ae41c88025004e281406d86c6840f285c10380488b5716ac50846b9897e12d425684bb142a081c64f429185222dcc04b46b782d205ac1c78035004916ae1038a5a852316ac0b5816918fe12fc25683fd0586025c0028291140d198e3b081750f1d0a460b58169033200cc0128c7f0a66198c53a8033095a12ec35b838303620a4422946b783a22ab2331c0db07ce1cec3c287fd00ee05d43ac465b833200cc01245ab94f6075404b45778ed605d43a6447387560e6a22dcac11462107c53a43ff929a05ec46d43cf98d615d2041c08319910b0e04b81e9012e0b0c4f589d9167a27c21cdc4bf096a1032161c09702d205ac63f80d583be277a04bc0d5012e17d454641438e9605e43ab409781aa282c0b4816b012e050c2f48aa9058629141cd83cf19c6055c5378a3b02da0ffc01283910f12116c54a43ff83320ffa1e7c0d50286037c50580970bd22aa4161847d02d205ac4f28161079e009428c851a879f0e3c1c883ce8737282c04b80d50bd22aa4161847d096a12ec23b83b501bd0b0e09b816902a20b0c4f281350052034c22b8473152a011c32d806a828703541cd8a6f1976050a04bc0d502d2025c09682c30285025e06a816902d6025c2d5838f0aee00940cd8a6e8b5711f425684bb089a05a425684bb19de04422bbc16902d631fc1ffc1cf14a5025e06a8a0b012e29bc1cdc1cf03b2294c01989e4812f025c67181438bd22aa204bc143152a11f425a84bb13ca025c65d847907a61bca0a1c027148a11f425a84bb0756116c031804f08ee1b143658c5f0cca0e6c4f281431962225403583cf07420244463439b806a00c45488a61147503565058a9d0736035454a83ff13ca00d40198a9114a6078c0e78a8d14de2a640ae8ce318ae28fc55486b9148a052402786b687ff009c0f281eb03b2011c5298a8d14de00f465d8a3b15520ffc09b8155148a034c2d586b687ff011c01380d3147e291435b813b0b5503561cd802714160ffc4f281e501aa294c01e8a3a87ff0ffc1cd8a9d000a12fc1928313096a0c6c256803500660f141138a5303c6073c5468a6f02ba151c03f81c319a6262420983fd0aed03560b4816b03ca07ac0ec8a53151a29bc63f8ce90ace2a44522813b1532315c06a866287ff0014299852f07fd159e023804500862a545378ce914890ffe5298aa503c607940e78a8d13ca29bc67183fe8a3707ac0f28a8d15c6294a1cdc16902d60e6c01281990336108652981cf14dd0ffe2f28aa887372a6450584bf095a0e3c54883fd07ce1e1462b86bd0da20f9c06c817b08410e5e0bc87ee83c305a40b58cbe829f146c2bc40058f520ffc0028a91006a279404bc03f00830794529400587fe282c55087a907d601041068a53007a28ec01989e5004e0e6c35e86c10cce19940a780d300d6001404b414f807a28ec019814513c901061ff87a906260c941168041006600f44f2814f03d62a320a7c14f0a6e159a0a7c3971919010625684bf072e10041ff8a0b15420fac3d4802706260c941168a53137a2794020814f13ca294c0f08a8c829f0fac44f8137029e291402180d30cc60e6a44fc3eb113e07344a78a6f18de291408b814312aa122454e49bd91be00c40b68a3a90a3036c1f3885087ff0ffc1898325045a1ea450e8abf03d227dc0198031147a26f425684bf0802286c56583e718e5287601f8035137e299a1ffc313064a08b43d48a1d03d232a410584bf095a28e41ff89f107d2036c64e4a399952315425684bf006a1004018803304160fac6398a3712b2072451c854116a932a64ec8033140932760778850991b12b425d845298ab077c62a803f006a277a62ac9eb0066296a51fc2bf1951287650e8a3f03be07a44ef4a3f943a28fc502c1df140928fe25684bf0f5200d42008313064a08b450e89bd006a077c52d83eb0b46256250ec7a906260c9411684bf02d212b40b58c7f007a100462a8ac1143a28fc1f5820b18e705b446f4c5582d605a463f87a90066009c62a81e913b1315662a83eb17eb2fd466d4c5583d227aa5fac6f90d7e0e6a4dfc1dd13ed26f64de89bf143526f6103820b14cd1ea61898325045a12fc25689bd1542282c5fa83ff14a608343d483e915312fd61898325045a1eaa55ec4b513830e4420747ab82d205ac3d549bd937a0c4c192822d138212fc25683ff157a281e0ea8a06957b05a40b5820b0f522af41f48c7f14f6072402447ab835e066428b80248f5305a40b587a90f56009255ecabd07d20f945084abd942e0fac55e4b7383be075452749bd86260c9411689c102d205ac54189bd004a06645b949bd86260c9411689c1150626f45b9c1c914cd270625f8169095a05ac0cd8025071e145c20089c11436)))) (q (q (ReplayFast.packedGroup 6 0x2a365868be1039a2e8a541caef039e2bea53fc649010129ee32480aa94eb171c6454a6f8b96301a533c64f010129960ef8af894b717244cf4a4f960e07545864a4984d60b1a523c02f00f127a652281e713d129164f381eb151d290e0db82dd17b128fe1da84f108191d662788758947b06dc4d04a398e4a13fa51bc3631a4928ce29e8cb30bb928c6128824b0a8228be02b8cb68867015c2194a2b822a0ad2513c58b0b4d288e18f8298943b13c41b785d9142d286e6838a1a936f01844db4a1b8dda35842084a178b1618e2199c3330662238a50ac317091916562ca8c8e942315bc11547598eb211da505c3b50795281e179826b09192816620838493bb13641a589dc94030dbc08ec58b023927de31d813093e313d42ae49eb8ad62d3a4f2c56f0451278631d80aa93bf0d2c2b584db13bb170430f49db807611324ecc3b5082127060cf8784937f129468a411d89ea18da061c11d0899030606180c0937b12440b249b59ac2342a4bacc5316bd2556086829892a70c2411d494f85b62432394c4d70e51231e1cf8402913f046c46648518206009240bc8af022e267a3fec29b053a00f40d747a99026205c29647898996133c497478584da00922ebc10d0e15174e2eb85d28847108c232476189ae0fea3acc4b708190f5e126875904a107f61eb83d903f91d561cf83cc816b311c05a832a86ab0d543aa475980ba32da2b4c58b09ea0dbc2b486388eab0d4c4b645e184de0caa28ac5150a221782103c393040d1cee0db8be08e73015c0df4729873e0fea385c39f092e1142379c2890655174e2e9852c8d8f1a1c4ba45818b02161c29646c589e2104a068c0d118e11b0e19b8d2a81a705f406946c186de254a212c38d084913fe27484fe88eb0d7c23a432189da0c8235cc4d319e51ade1a38d528cdf0cfc6974665866a30f22f8c70b0bca17ac2f48c0a80cb01943794567807e2ea228dcd3d041d140e33683f5044d13fe1b28622891b0d2c08685c1053911d62728bbc88e7195c098432189a6140a183c64918c50ae61268251010a19ba15bc3710b1a18ca09dc2b9060e0ada06ac4d707aa178a069c17503022122066c03b015903260bc89a880eb028c2b9406b80321ca2020c17b111d0016002802980d6034c02081e1004e0194035804103c2009c069805d005101060f48040805301ac25f84b50052105a035c075019a27940f080d48053034c2a0832116e207a41908a45152a159c0f28a53076214cc0f086cb004e03245058665001200a4035851b027628ea190c1eb03d22a320f0c0390641074601e8450825f04bc0ec81e5149d04be4f081cf13bd025e093816280eb01d4097809700a607445238171145d074604b812f00ae014c0f08171144e074451543218a66088c0d74097804e00bc239816902d6025c2f88024812f0c6c03a831306f612fc25a83910d860c8404b4143828610860bc81870f1d050e3bd817b0fe504be18d807506260dec0b4816b00aa009c01784730842066c59f86b7004a0e4409781530d8104be1c8805502d212d425d812f00fa050c23a848d09fd196e03b80de89ff06040bf87f286431ae420741e1948607445224075864213fc32d80df033605a40b5807700ea07840128cb705ea025c361c17703061dea32dc4ff0d860e4432d84208d8713fc0b4816b0d8631fc21046c386420574360c3c901bd0e6e1cd8a648d73038c0134473844611ca190c321001200bc013439b839e29fa190c4ff064201e401380e3084212fc0b484b502d6066c1cd45f18336108227fc4bf096a13fa210cb7308410c8625f84b50a6606bc11183208b572a640ea8a7a864313fc01340db864a0c4c0b580a9001600e41144005897e12d4190840f000a286c2d5803b071e036c53385f115060724550466782ea05ec45245f182d205ac0cd8065004916ae06d84ad097e0fec0028a1b0be216ac4fb45f1864a0c4c0b5802f045202b22d5c0db14ce077455043219542036c533800514360c9418982290642038c4df4321897e12b40b5800b014e00ec1fd40db800a286c25f8169095a05ac01c80db15060c8463f83fb181a2a842f880e30b5517c60028a1b02d600e425f81690642066455e802486430c8425f84b5081e2a8402989f701b6074c54145ab83a627da190c05913ee17c406dc4bf096a0c840028a1b0072066425f8169096a05ac0128391081e001450d816b007212fc0b48199004a0e4425a841f0819001604680051466199c06d85ab13ed199e541805d004d036e0028a33011a036a32dc16902d6196a002c4bf011a199c4fb84b50162103c02c80048ccf02c425f808d096a17c464c80268be32a0c2d5c1d31541036e02980048107036c041445b899e0d0430542c38236173c524429182ea1d5206ec0650d85036e0bc81871091034e0ec81e914dd033601380cd13b601744f081d513c903364f28027019a01840ea89e0819b05c44ee40c9804e033450580d3019227940298a2a819b037406b80cd13b2014c50040978e5e05e439c4083936a21aa013c2c30522009c04b808303ce2ac465d838315a217945664083804e16ac04b40278cce0a440138541038608c404b86c101b615ec161819b0d6e06d42f88ab908b6012c04145f182d605a4148819b0be2009404b8027083e1b0406d84bf095a0b0c35b83fd07ce03ac39d45f1812e) (q (ReplayFast.packedGroup 6 0x30e061844d07ea03a20d2c643171a01742d980ec80bb2e3405c80bd09ea162c10385ff0de6168c2ac800500ba0f5426b80d5081a13041df83f7085614840a7c0a1004901765c6858b0b46156400286f3053202fc02e80b9017a13d4103863b0c860104086848b0542038c038815d188606940a742a18532162c3218b8d017e18ec05e80b900ba1bcc2d18559000a0104245810d09ea081c2ff80ef07ea07840a78349013e087c41883170c560a842de843b08622b942a48187136a158a0a7c14f077e10341ed84b7095215e42e18452834b0d2440981a51446089a0d2c5ff0332069421b862b0a91204e27a85ff080a0efc1dc854310260a7262cc26d1969289608384528de7190c14c849700810a6614c80de87ef135c06a8c7515ca0efc1d3842b07ed14c628c85270af110d61368a24829f14440a742998b162e3405f805d017202f427a82070c7610d420683db096e12fc1ea83d100ee038c03985a30a621bcc14c85210a9200942ea8c2f84da041c00a80f8886b2e3432184350b6701dc02042998c860d2437982fd086e089c18f8b59020e0a6221bc1990b6616f42b14435880a2e3405c80bd09ea162c10385ff07a60e7c1d18c2f0ab2001421b843501de07840568349043e0a8418b88308b67156400285ff033206942b183170c5616ca617c58b0b4511160bd818708fe246221ac445086a2b925c6c64313352bc62ea8af096130c5c186815d0531030e061844e9267131c26484c512652c062de85b290a30c5c2d9405d80ba21421dcc43b07711bce1a486f2936b05ec3bb485189ea26d4139836f0c711e160c3817b122d0876661840c8083061c020421b8a5600e405680250692086c6854041830201020d2c349043a06943c246f38bfe0dbc6238568806300c4428807c851b0a343794af395e6073c0f28b0095e72bcc0ec8b8c95f70c7c18882a0949329245ec81eb15f529260ec81d7161128f6136810301f1016e02d805d1491266e0c28187133514c62d183c90a6215e2418cc470f0b1e141954813862e18e234ec35b18b1164e27b818d0302061c4184417896e105a2c8c4df08c1117e273811b02e50f3e1ea80a319090ab61ac82ac8733264449e8c2f026225fc27a8b5106c20dac31a85c70af60e644d08a3d05a6099462c869d0d1608f4670895e847b095411e4399985e04c44bf84f516a216442c9836b0c6a361417a8b570d6e0d144e885b9099e0ba44098d5312be09540f7845f079e27145de809507310f3e1ea8c33175e0f3c3b0446588ca1ab2617cc2f132108f60f7823c9a470da46914d8d85f60202617cd8d13a624f44d08d4109d20b4c63f89d1068e2f04617897e9b230b4c6174d8f994a100a565c17302262b2a6c6cd8705ea02022cbc175114106f60de8597049d304e5c48c129b1721240ba88349b1323fc0ba88a89b0f24f46c2c17511a1360e46a8175128136061328d3c97f30bb45fc489f83462eba40bc89f102d34ae29b85c480d734ac035852c913f045444f4a3d947a25fa6bfc177126d35f61b58ce0818b00cc03c406b80d6007c0624d7b822605ca59ec17712811a6e1af85cf167a1a6c62c4061837e1ce4030815e9af3347c30e4d75830605dc48d46b58d6a11d261dcc3b0a0135ce0bb88f081fb046c07e467b84ca0b4c27483630b9e046c62c867b02e535761698363185d356e18b8abe9ab3031c3034d5583b22f826a9c1a312bd30ce5c48d49194a159c5c28c329a972e246a4861880cf0ef403343ed8a860fb26a0c35d06ca269269ec1ef066e1962515c4cb0d590b5613282d5145534d638780af04fb1a0c32c827d04212ef64e88bbd12bd34be1a6832a8ae714cc2b94d2b803a005c0624acb8612098c565823a976b0d6c5da45b18b6210b413b4d298ada31c430c4d1f98a23442664cd1f1992261a68fc2e505ae265a68ac265050519ae252866a9a17180413a832a9a03006c00680a899fb13646304cbf8ada192465f4b3d89ca2cf2677c02f0151339e13882ca99c30d141c04cdb8b9a04ea185cd550615334e27389ce8b6f16dc2874cc985b6261265fc4d91ac904060da80b1049503f61af85cf116611d2003c0fd0202001a1e7c52f079d322e27a81270bb2322a658c70d188932a66228c511a49117e2b3845f175d327e09384f1191532762c785a49933109c2e38478992b00c40884c8d8a22171263fc4cf18e730046884711807e1c421bec36906f931c61168229166b00e459a4c6f807200dc14c4a5b98de296c4d24c6f8b9617344e74c558b82043462a89dc98d70da41834c5f853a00f414d4c5583c20a7a629c01f0022029a61ec3b7079930ce26b8401096e114a605cabd00660a625dec55b1389119624f8464975335741274b55873e31a2583c19d03360932060c0c1160d2d1e2798638967f19ec1584abd85322af40d746fd8dfa085a59ec5cf0c4d1aee30186ba960f093c18281bb0049178630085e095a300dc01c829e952b2a541284acd89b615ac6794acb836a0b1a560c199033e0a6a55fcabd168e0a6255ec2990a6e0a721ccc33f042a1bf41cc47fd853614cc3fe41fd83fa0caa55cc4d90ad6187a54cc36b15312ac60f7820e955b0dac3218d62955332540048c9a86ff19241bf4aa18a5e167a54ec4b90956113254cc64302392a0e54181d903ca2e0a54ac597196e092a548c1231865) (ReplayFast.packedGroup 6 0x168c1fa83e5005626cc1e2844b00f600b450c85370bde287a225c57b064e0c7412880dd12f608dc29843f58af60c9c18e83f500f6094406e81d514ed0fd62ac8327062a08b450983e9041625620d7c0c503c206bc29b857b0ab212ac25c8a930b460f944d983c5089506be062857b0ab20e440f086030c0206642968a930b460f941db89b2805b00e40cc83f5006606bc0ff84b3072206642558603097a0ca41f68059018a0f942a586f90d7e315c6848a21005a17a44218a03078a056211ac231046a03744f1441d83d22a5a1fac8310de5031601c8ac7018a00e456383910c0612f419484b30956066429b83ed0dea1b120f3c6030bfa0fd2062cacf0bca17bc569846b159100e601c80c5159e2a6c0f481e703aa27cc5598a7d19c618ba062ca9b03d2079c4f98383156501ee0718c208073288c4e0803907ce01ea01cca2313820eac4f5803918ae1af436880d9083901ee1d584bd0966103c01cc3ab083e282401c80c514e207a40f389e300f629ca062c039075607640ea81d713ce2a3c03dc05301c601ec0624a09941a075450445318a6228b24f4c4bd096627a22b9c6030bfa15ca511c3ab081927ae25e8b1a93832a4c0f381e903aa2abc4f68a7700ae32ec4e0407b80f605741e4404b80960ec24f4c41f081d27064188ac492531c14206486b83d229c201ec03d15c5210e2f28adb052f0a5c54e41e1897a12ac1fe81e107f520d60c783491b15164e0c68593106a21ac0c58848906317ac2f28aaf0dea2b0a3fec5e513f91eae4f181d513cd1e2630186010722288a235c6010bfe150c23585da8deb18042fe82931a551bce30184bd065212cc2558ac515760e441f646c595a617ac55946ab933635d44358179109118ae02086f50c2705fc0ba891a8aab155455a45ab895612e42d545e1878a037a2efc6030c0206641c785390a5916ae29b844a8af317d42f48ab68aab17ac56e453183aa28a2233c34708cd146e2698c668a230f5463e43eb85262cd21e7c56f079d00ae1f5802b17e90b8617083748937354c4c8448780ae070a115c0a30455119e325861a88bf13442438c2c887b0d1c325838088770bdc624808106d6193a21cc26b05e622fa21bc3470c9227aa21acc2b09fd1026264843b0c5610242b5884a8813132421d84c31a5a0e7c421440786e218ca202cc33034601221fcc2e505590f6e1b28d2485730d940b942898b92119a111c6c5082107060e081bf0a222d0a068c04b01a1087e1ae845e843b131c3c4421b864a00142ac83130459069e58382b8819b0cdc28d40c386be1aaa043c087019a0102043c0c3019a29141a182f106ee03bc07680bf017a02e46b080870146027c10d84fb043a0e8c2d58d19043e069c4f4421f8b46087c1448831097230ba10dc08701860bc452280ed017e358407783770686033402e84f7043a027c05c80bd0446102406f83d1079a0e3c68c8489002a10bc62c41a7834e086c2c042238b461564111821f000a2bcc2f082890322126c21b856307670e3c1c883cc8513178427882071062158c1dd840c843b05ec0c08746810f030c1788a4501da02fc6b080b9017a03bc1bb8343019a021c2d18555043a0a245a580390f560cac05684ab1a590876097821c810f15640438005043b20bc0c0817b110e095444440c3818610d402e84f7043a194a1d1c17b03021d2a10eca4515fe02fc37940c38186033452280ed087a0102074c4f10439030e52280ef01da02e406189dd0ad6183c56880ac8187030c02e8928818729141a18aff0172168c2ac800501d203bc1bd8317063a31bc55e87fd01860fe421c8ae481d303a4136c3d101bd041e19f860881d3168c2ac800515fe033402e84f7020e03a420283910ca6177c1a5860f0c262b942f18ac1085210bc24d8c3d043103a608385a3148a2bfc05c80bd019a017427b8653069615ac30787fd18ee0e8c24d84f1084e081c074810f1381041e2d18559000a291457f80b9017a033427b83430c92041c202840706860dec136831d076509b61a180ef1ab60dea083c3a3020e09b424d4107881a31dc08383a3093613c421380d507b614c42bc80250b86043c0744b018c3a236a4dac18713692bfe0768a4495fb004c00480ac819b13dc02e8afd0ca6277c27b805d15fa194c5248a4501de03b4042810d0b8210d40668450834b040c0d249e993d22a0a57ec2f7186a292624b80de948b0d2452282f7133529164cd8813170e0434030829e895f13c423b4417895e105a511c5470a591b1636283be81d303a422949e9809207240ee8afe87ef06641fb443d970e10f414f492989ee194a1d1c3d1079a110421f838f0746270414e482f95060a344f381d914e110c62188a44881b12cc25e840c90270d0c53546f3970e358414f462b898e132442645b3898e1324494426d89e2081a083c00d04da041c55e434989ee0d222a4c42b18b110ee26484c5108909be1378b00886f0edc2a444358ada2772218c1e913d10a7e14f8a4887ef067411443f58a6615e21a4c18f01a605ec41742a18b96242a14fc1e903aa079c57e4299836e2f9a0d2c42b086903a6336829e818731bc056405d8b1613d45c6805d0822030c07485a301da03ac02c82a303c2332c0ac8b090c7103a61e280ec8187162c27a8b8d00ba104c25f84a9096e104432185ff034a168c061810d0081))) (q (ReplayFast.packedGroup 6 0x91e1b3824686470bc464142bd8c7e2d42123c2f10dcd078e45b81df03c6091a121c0bf049d01ee121807a82870c9c0a1407998a21872008c011032e008c03c82a58c9a1bea14bc64d184501e60cb802300f21432123c1cf17b1089617a8b8a832f037c2108197074507861a1852e838f2e8c0d7c1d51725007e31f8c62802300440f0801f038e13440d741c7895a335c03c419780ee0eca03cc3a90932037a00cc34517a100461c883930032004420784ed003f103401140118022147c292859b017e10c200cc51f0a4a166c0088019017e0a5c3a1401987220e4c1c78d05081e0ff427680a3004606143a140118a3e14942cd81e1072200640088393071e007c276840f017e037c24c80790799050e0158228803f008c28f85250b36007c20c80bf01be0e8c027c07701d9007e00f80230a4a147c2cd81e10af6193c0278c1d0286091c5f281d517f9013e1c88c170462147c1c985290bb6177422b84f108de0a94112840f16fe1b2c124804f0cfe065c5f2414395aa2b5c0e3847d0a2e0e4c29485e50bd6306c60485c507720a2c26e8c3f057a13f200fc5250a3e0c8c276859b003e303c0a1401f8a4a147c19184ed0876166c20584b50bfa007c1a680ed0caa0a4c67f8b8a803f0c8c21d840b0022007c05680ea88770c8c276843a864717f428f85250b360e441c9840f017e0c8c62084d508750af637786f118561c3c6ab82bd105910ee21080228863149428b8393071e314c1fe840309b615d20f0c1e101bd10663a18419101110860bd81850e5d10360bd879484a30dc412843ed80ba04721cac63b1401081e31d834d0ada33f20e3c4c7098a202a011c4210fe6008c3c741b3869a15b430c41b18346097c5ca4023804610c20adc63f0731008e103840d0722008c008838f036204440ab815b079620020d8c1b3087610343ea81c70a3e145c00c80110362070c1ca83ed16ca2d8c0e48b6087db145c2948cbf0b8906ce103843b081a06ca1cac38f072a16d42dc83ed103d06ce28b801103661ebc3e087d5038e147c01180190386068c12a8b8316ba06dc08882f50fc5081e103881f14fe10c2103c207081a1f5426786ad0e261a443868c2b0b7210fc3d783450aa20dec3f1836b1a22209221fc40d0faa071c4a842518b1a094221dc43b081a1f540e3843f103e16e462287130d22337c4a887ae887f10ec1b4840d060e0e6221dc517002210340d887d50672071c21d881f099e16e462287130e2e1a4432e895102de1ebc04685ae8877145c292851f0a5219243d4440d8a6212cc13c8207081a10fc21d4531821a081a0e3c1c7040d14be17886cc876f0d0c1db41c7838e050a259c38f072a17041f6c4d908a5071e0e383ed087e10c2227c2dd036e2f8a21fc44f0102190c21f44ab8b9211ae62784fe887f207c28b80110a5210fc2a88b33068a1f542e281b10f5e16e4233c2e9113d10fe412851f003214a43f185dd196e172c16e843f17c635440db87c0889f207c28f851700320044294815d05ee0bd43ea85c50fc632dc0d885b90896068c3d7834519a220942ee85cb18060774589444b973e2e3c0e98af4838f10c41f6851f0a2e00640088529068e19246358b570f821f8c0e3841d19a202040d888250bba05740db85cb17be2e440ee8b04887f207c28b85290faa17142dc82d7182110c629485170a3e14943d4441d85ee02021f6c14307da1e3c07d85170a520e3c20682790839103640087d505ee103220ec5c508a10fb607d83ec881b0fd40bb873e87eb01dc0b343ed871e0e541f2c4d908990ede13582f105390ea61d4875702ea1dea1d4c17f02f21d2a1c1c4d319250c8e00c8011181a009a15ec80d0c3a1ed214bc1770f290a4e1b4862c846b162c2ee42078746198a0f3c34519a107861c8838f07910766276820683af0d0c1c041af8bfe13bc62040c5830201fe0bd889880f70af467b40698a5e183c64b403f8752113201cc1df007100f6040837b068e193a01cc1e317e100b626a8466805700ac3888b4b007e0c54191802d00720f1c21f84410cda0a740ae807d00fe014c05180ea807300ac2ef80390a8601a201cc0390af2155401cc02d005614e425584b9070600f2016c02d00f610740158711005a066429c8789007100b6015871108620a4c03d802d13dd01ee1d5860300560e3c300853912521eac01580390e2101a629e840c80bf0edc1e8403d807a113a01cc069064e0ca418e843103d220ba015c1990072017c3c48537199a00ac03481e9154e10c4160865080bf00ac0ec886a805700ac01cc039152e017c4f4840c80bf075453c402b833200ac02f89f90a661e243d5405f8bc20e440f0860103320a5c02f85ef0bd22b84573857303ce150c2b1405f8722180c25e8329096612ac0cc8ad915b614cc2f283ed15b900ae015805f00660c74191807b199a03140acc059078a0a8c03e8cad02ba0b2a062c19900f616ac3c4407b80660e443018601033201ec29f852d0a6e031454481590bde2a020acc059095612e41e2815908a5031602c81d503ae2a9c54785ef0dd62a7a03dca8503aa2a8a02fc02b0722180c300819913f614fc2968537005b27f42f285ef13fe11ac4fa402b8056279c062802b13da0f942bd855903c20c9c18e82350b4625ec225824d0862017c65d86f50ffa27fa015c0c50af615640f08033035e) (q (ReplayFast.packedGroup 6 0x29e27480d7003a0da41b38351014e1e743db87b9066e09940d182d305061a346158bb70f71029e05385fb003a0d9c1a88111039a2da407041cd96d21f62088c111039a1f42088c4e9003a0d9c1a881111b2206643d1812f834609545d14111803a0ddc2aa40e18f6236043f340a7803a0d9c38f80a70fb21f2468e87d1052e1f5a053c01d06ce0d4405380e102221d4c0ba877282231c7c67840e1803a0d9c070871f09d200741a88bb681c31f9c3258c28814f1c7c27480a702f634743b940a78f5a029c3ef40d78b6a00741b4836706d60d44070802d01ae1ecc3d087a30f3a1eb42708d9081af0384295801d06d60d9c29085dd0b6a0c34699836b06ce0da42da802d01ae19241bb88290fca13840cc87d70b960cdc16b80c317ee08045d840d790421f7c3de80d70fa1038600e836906ce0dac2a580e1022215641b58367044216e43ed84e917721c7c387845b0edd04462b0836b06ce0da4088831d063604bc070820903ba157a110c5b90f91082632683210d7234b4276842f07dd07762dc81cd82f61dba088c4d709a2157c088882b0fb21f9c3e284e1014f0cdc05341118a5614842ee8110825f14ac29085dd01c20446088855b044216e43ed85cb0f9104462dc87ce81c320ac3ec87e70f8a035e19b84e9014f07bc061401d803a01ae0cd8199004e295c0e78a70804f066c1d4401d80d6003c00e8017033a067c1a3832b004e02b42b4819b033204bc00283470ab22d3c31f8437002e009c25f84b50a4e14840cd819d01c6092c2cd841280d71464295806b01ae15540e6834306f2029c2e2811101c215642d4876316ce1f5c07f879081c315642d48560814f07341a1855506f2035c0ee806b0ab216a428c852b0b8a0664053856101c1029e007801d0cb6029a0e6c55501ae01ac2ac8519001e067400b852b033e007419584bb095a12fc01380ad07f6082408885c5039a057466e41cd8a3214ac2e28559097e005c01384ad001e007405683fb039a044429f819b001e005c0cc807d078e2dcc1cd814714750826007801705ee0e7c03e41dd8aaa077417b857683bb155406b85190336003c0ce80170a56067c0ee832b004e15a42e280e304961e7c2a58aa5150e08cc51a4111801e00840ab811083bb0de428c819b0a5606642e2854b180a2fb40e48bd481c30384106820b173d038659182091659035e03580d703ba0d0c070819b0332152c546820915f2074c5c941dd81ae0e020e6c021001e04440cc8aa5148229a410484a881af06740cf81cd065606640cd812e80d70014623806b01ae07361bc855481af0d0c0cd81990102035c17a844b0f4207340ef8a8c839b1f24290819b033a14ac0cc81cd04aa1f5c3db824d0b1a07a43ed85dd03b9112e04082f501c2152c0d185210336067429581990b721f9c0e682550ac21f14126858d03d2177441581dd8b962bda0e6c19b03322a32070c5190a5617140cd8199089607745ee81cd1615035e1a185190a56171406b876f0ed615cc07040d78336066406b857583be2a0a06bc3430a3214ac2e28021001e04440cd81990b02112c29f80ff01ad03860cd81990346112a035c005188e0d0c035855506f203842ba85790f6214640cd800f004214ac2e285b90f4e01dc08884a916c607545b24557833606642ab8b9e8b03066c0cc8b5d03aa2d6a2bcc1a3038f066c0cc81c68aeb0d0c06b80770f99035e1a180d681c30384398455783aa2e3a070c7350a3214ac0cc85c50346155c5ea40d78ede05d43a8406b801e007406380a701ae15e4007801d018e029c29385190aea01ac06c819b17b606640e7804880d7031c29385210a32066c0ce852b16320384126806a81c3167459740d7801e007406380a701ae03840cd81d5164d15e659580d917f515ce2dc87968ad3003c00b801d014e009a2b1c19d033e0d141fb8029065515863eb85b9104d157e3e885b91035155e3a285b90e690e5e4da83970f1507760ee81c9160515560cd819903c515362a6817903061caa2a6c77702ee1cda2a5c7a10b721ec229fc7510b721d92254c7a10e9a03fc3b544a58abe12a431b84a509623184188855689530c3418c8c610952155a29cc58d0c7114de2e08a5c834f22042e58864828700ac1938143044e16740d340a980260024054453389e20ed4651453182360b5c2e6835d1871117e086845e87f30cbc1fc452f84ae14021c2c3850c6914b62ea85d1081514a61da84ae8a4b13bc322836b0c69147e2ac89dc855713cc31842a785560a9c5ef42a996fa0aa45bb43b1883619841d84011810a00dc00843858a7a31842a683848a2f100c2b3804889a7134c2844123823e048c09c401180222d32018c0110061030600880c089fb00442c040b5802202d226ec0110ba512ce0088568834f00440d3446f8022158a21fc01118d908660088218887700442b0443180223462210c01116b110660088704881f0044640440d802218321c2c0110709102e008852c804b0044012404b98ca012a139c273059606fa1dccc5109fd0ece0cb859711c50ea60ea802b03be29421d1c02f00f90e4e1b58b4687230d0404a8d3e83b307641ff821382f2238a0a7c1a3042504e6008809b029d02960528ae902722baa064c785019224ba0ecc17b030e236a0cbc17b0302221a011c2f316410046008819703b2008a1c7c34102dd) (ReplayFast.packedGroup 6 0x127423788c30f361344649849502ea1da21fdc38d07120fea237c46f19ca1dfa252c72109fd127e276846888df127c672846f094a12a43fd84ad1005129627285fb071a0e2c26784a4895b192c28d446f977612a44028383177611ba254cbbb099a12a4268846f192512a62fd838d07161394252c6a70e3e0f6a24fc44b093b33943f544138bf60e341c584e50db2104a237c49502ea1d6a236c5fb071a0e241c584e50b921ba2234c4d50c96141a217c38d071210ba231c3d50bc6109c0b5816908c604941de8b9a88c7071c01283a708990fee1fd8b3688c313a4251444b82f214340bf84950e9110fe2fd838d071613945e184748877139469286db082510c613582f30d8110be1fd86d708c510a63268ce088270e341c485c908d1103e1da8cc7147d0fde1fb8c5b0e420f6a206c3430e11102e27a8a1687f70e2c1c686a687ef127c24e85c908c10ea62638c011a390ae60718a46801f003c15c4017801e005a03ac00f00e9029e00780a68023003c0084123801e048a1cbc00f0a5904e600781388063003c0184297801e13f2110c00f09b9067e007819e8433003c25941d5801e11ba0e3c00f087d066e00782188333003c21d412d801e10c2070c00f081d01ae007840c804f003c2054025804a003e2aa806b025a066c0cc81e301c201ac3fa806b001e0bcc0138397038d009e3ee8521033614ac3fc85dd0b96009c0ea81cf17bd07560ef8027833606645d081d51721003e0cc819b00d608840e383fb001e1fd412a87bb16e6009c3e581a30a3214ac17c836d188e18442ab83f7075101ae03582968443038411087f70a3214ac2e283f7033606645cf81cf17b90a5e0e38377052d0886070841304421fd2209c0e1038e192432389b50fdd100e39484b716a903360d180cc872f19041cb43fb84be003a11fc363047d0fde2dc87ca87df02c468643b983460a1a18dc31b096a18da1d4c7f708da0e5a1cdc33f0c3a156c60a43918b1627c21c2cbcd07b50c8e24c8c9283a32d2c0e841c3833200940fc8421162e070a190c2711ad90c76276851085fb10a428842d5898e16e41f886ac857b0bd40c842b982d210c410d42af8e22100a01cc03900910a26272828881830db40604291891614da146c4cd072109f631d84a484130dc429c420186ce0c8a0eec4e9057107360158a5683930cdc13e419f8bfa2812060cb0701810676015828c828706146ba413f86ba0b5206bc49707a5029e06a8a5f02d605a41de8139004a0e9c09f407589e614b431a402986ce0c1a00bc34706d6005a010c427091214a200bc63f070a0af2007c017001e0824014400f81ae005c0cd819d00ea003c186834519f6067a007c3f70ab2003c0cf80a7025a03843bb87f70ff2116c0ee83b8801f003c01081c917820da40a1820083931db40e481750e9d07261fb8559000a0abc3e3876d0f8a15440e487b918fe1eda03ac0d7002e0a4403a854d039a1db40bb87328523066c0ce830d068a067c12580bf0a99067e07087ba80530d34014819e81af005c06b8291072d08261a682088553028c5084291802e0a4406b850b092a04b2148c0d7033a0664096839705221df432080e10ff21ddc3fb84e905521c7c387845b188a156461387ca85530d8c3118a371772171c3f687dd09e225a2148c0e10fe9067e0ce819f05220aa206bc34507ee156400281c7033606740cf8199004e035c19542af833a067c2ff836b06550aa62fe8d2e802f005c3d281790ed501d62938519033a0664113807507ed0a9e13280fc85230a440e3c19b038e077c0e78be085231554153829103360664541815d044232f41cb4291844204b6148817902590a461488776854f0aa42aa8221055e0db415342af8442195417e81d509aa06640cd81df03d22bb40ae8c928553088431e8396854f1fd412d87c28443066c0cc822101ae17f414bc563002d08863c885270a421464295817b18461ea2104c56d07ed029e0cd819d014d08061b4856283bb066c0cf85c70b9617243ee87ed024e0db416640a786e2029a0e6c36900d6158a0e4c2f7039100a601483f68393067c0cc895481c305e4070812d82fe1d1a088c4ef12e5038645a81870f15029e2c6824c803b1634127401781c2029c00e836906ce0dac1868521002e0084295819f0332177408887b30f8e09540e4812d05ee25520e4c19b03ba0bdc1008766822314ac00e836b06ce14842ee80e1014e0da400b802102220bdc09681cd033606642e582090e9e04545ba81c916f108260cd8255036e1d3408a8b78839b172c0e64201836e04545bb41cd83362f7c5be81b7022a1d3a088c52b003a0dac1b385210bba038408881cc83bb077410082a916f5080615782a717b107765fb82a716f907362e582dd17ed044600e852b06d60d9c29085dd01c2066c0cc85cb05ba2f8c0e48bb081c300741b387a306ce0da43dc825501c2066c0cc80d7174503861b383690f7209540e7819b03322f8406bc37703c5029e00e836906ce1464295819901ae029c30285c501c21e8c3e487b904aa068c5cf40e1803a0da41b581110fb603843d941118a3214ac05386050b8a00741b583670a42177406b8369033204443ce87b70346172c5e941118a3214ac30285c5033606dc2e58bea814f00741b4836706d6029c3ed87b30fd203863e3819b033209540db81a31705))))) (q (q (q (ReplayFast.packedGroup 6 0x152e05f89d88a7f02fc2c78ba888db13cc236453d8b1e0c1429cc0eb01da00bc056453786d214b60fa8988845301041148a99018908f61ad81b7047908a60c0822902f6224a207c98b0e2508a6062822907d706040bd8888845b05ec445422983020104207864901020c1c18c81b309ee0ecc18383670c9205ec44681bf0a5906ce3248347036615b411683eb045114b612a873a895b13c41da8a3f13b231dc256440f8302103c296452f82f62272207c40f008114b60bd84e3113a22345dc85cb0e420654448802102260b74237440f970e103a256c4b7016235ec256440f898a05ec27183611136222c44e86ad0e1a30ac20788908a5706144274529868e3342293c2cf027511365a58b850899148e1b185fb1b01144614b85a68977068c10744a3868212ea206c48909450bf631d8510804f18ec01342b986ce103210dc60105f9014e02982b8833b2e2c0fa836904360d140ce4521869a15b430f45199602247a28ac3310a5d055619a81548a2304cc2e8802681b7001406d821a83cb07945d145038cda140c11444fd893a13f206dc55901b510860e38166833b067411343e5884e0f9218fc31f01f21082231c4f108c50c860948320839f2f840e78ba289770cec48044b9897612e2287c4c7098a232a0dfc6ed1ac2341c0df89b9136d12e625c85b106550aae25e8a3f01bd009e13e8397004e161415544fd892214a2148c4d9052113861da8758895313cc25444dd898e132448f44c3825604a4012427784ee147465b44b5884e12ba256cae508f5008e0938022893b049424e4477824a11dc02c8160881f12242074225830a13dc355817b044a079c425422582f6061427b86ab106a213c2568d51044a20f441f83a9109a31ac42544ad82f6061427b88350d5612b442684b5107a0bdc53f884a896b05ec0c2883b109e13dc355883509c605ec1a28d5d0aa220fa256c17b030a20ec42784ad107a13dc355883505ee10241a28551189220fc18b8d1d0b961c7c390870f032a35bc18184b385ba1a72256c17b030a213c27b88350d560d142a884a5875220fa1c9cd0713720e4a24ec121004912662748d5c890706146ac44518b8e0ada110c221056d03d600d80f5162105f6228852318e10446088817700310446088817d0906127424c8922893b24ac49c4483890600640bb89188907060c00c4111803204446bf446d8c861c6a230c37107d90a86150893a802f005c2db4007802e001a225c0170a1d10fe00b86d282fb05f400c8177112910ee322851a82fb05f400c441384ca1a720d6c0fb12a104460c28019803221a40bc88468033104c21f8bd116a6149403580190c8a0d0c29e887910a6020442f843b05ea145463c85b9034606b443b8b9f0222095442c443f90f6104c423843f0c9610f4040836706d213a40ba886310b220cc17b8d5d10bd10fe423887b10f2133c1a0843b087e217c1a18b8718920bdc43183171ae2344221fc41318fe218c17a8bc910ed10ee42381751065007e1b5801e882721d40bd8846871b02c414942d9836e0b6412d8bd88717191409841d183562e240e840a789e6109c26c85fd0c2e31842df830d062601d42a98636802f005c0bd80a6863713640708616814f112c252844b002e0c6c267881d0906208c256875f082613a405387bf09860a443e983471aba15443f040a78896005c18d84cf103a133440385fd0826029c24e431b889610ec3f0838b071a120c41184e90bf60c6a21dc017089612b43af841308c21c3424582f5012e04343e98c45103a0d1c5ab86491029104e24e843b0896203c256875f0906208c236841308fa044c3ff807702ca0bd421f87e08877112c40784831046005c267881d096610ec3f044b388960d1c25685510ebd12b60ba8016893b112c24e873c88770d7c08d843a88c3112c241846110450c6e2e586a91471067e2ff863706360c340cf84c10a9e318213ec57f04f9118e24584628953176410444838896120c252c7f102f2005a24ec177002d120e2258a991029118e26b8462802f005c24e438989ea0e22230c38d071617ec2304017830a1cb4241801708fa11fc3bf878707a301dc1da83d08947109c29983d516aa00446484483802e120c3a4440f8c4618942e3857b081d10be24880de87f704fc0ca84a4871318d431c858b0cad055630e82571875005e225878d0966112c3c68017098e1e642628783086e1e4a053c0bf014d005e225878d002e13842fd838d07160d9435487250302188c3a485c702aa1e1c6888c9f0ee9005e0aa87870f3613cc25a8779002e12a43cc40178f3605543c384f3096a1de400b844b0f1a138c1c6838b0bf21aa438b8181030a1ab43a4872d0ee2122c08682f707ea1dfa00bc44b0f1a130c26380170f3105561c4815508da1e6a0aac4b50ef20dac1c4844b0f1a137c256838d07160554089811b0eea0bd435b87990bf20fec25185c70e1a1b9c356877082ab12d43bc838908961e3426f84ad085e17e43cc863f0d6e2b7c0aa8a4c896b112c0c3878c8713112c3c683890967061c3bc438988961e341c68389096a12cc2c844b588961e342638799068e12b436e86a1096a1e6c1b5863f1ac62d5c3b885310ee912d61c483f68967112c3c684c70f32130c2e4879b09ea005a256c74903021272254c4d9002d1276225878c88df06dc09d444b8896) (ReplayFast.packedGroup 6 0x18ec2aa8026800b0be40ad813f123626a404a899706ba332426c81370bfa15646a4800514b22c7c33481ed004e0d8c2e58bb10322122c2138305016e022459d84c102e211c45b64027804e09441f789aa8267038448d89a9012a02744cb826519920cdc4b781ef05f2068c0db8255055a1a92070c15b027e032407080fd8ad618ec13e831b0b0a167a070c09d02f203f2053c1331281027605384d9027e056c04e896f06da083c2b58acd0246041417e80bb0376093c12585830b120c440708ab8872b159c6c7420f813a029c107896e860b2bf405681c713b509c605b8304841f0db40ad80bf0a7902760bc809c819304dc00b80c8814f056c1ca809d026605e412a815b027e10fc0f7833703462b34046820f014e1a02082c271020a1c7221fc9a904aa02540f78337014e1a0425d40a798560f6c27f80a7135504ce0bc89b0813b04fc48d815b013a04cc478409d9236056c1ca809c880309540f78095067a08542a1868087fb2f844dc8c06836324344a0849911e103f6664813f121a250407e82f903610d8e4d88017139104fe1d9836302b618ac21b83470c9214a46c48119066e360c2fd835f1782172c1fe81ef027d0d8e0ad862b086e0464200815b005218aa0adc5091342056c4e9843f135a147c6c385cb1aa225fc4af825506c613fa2a1c6890d2e155a1b1c9a113a6172c4bf83630e421c8c0ca868b0aad147e4c8815b13a6257c24d8509134209941af85cb05d20cdc40884e909fe030c38f872103e607c4347819505020ad4159804d000e24f2284c43f135a361c1a3855089b705d449e413f84ca351409f415b887e26b431f80ab087e056c4d644ad994a1c1c072444b85ee0d1c50a837a82cf01dc0b3443589b633ca200c17512190ff60ba88f0874f260c0db89a486eb12040dc43558ace352420040238b8e008a199c4e919a50cbe05c80bd004a04e41d383fc85a313d405f82d085fb04e467942d18b321572166ccc50599088603b89bc842713642da8520837317245e58a36814f171c64f4017842615f400b822102f224340dc83530662172c05341b993ee25020d8c707036103f62e5826506b20cbc27484ff01fa1c7c3908727126e1a3c0ca865f03720dd408985a1046f03ec2c04221823215f400b813382f204cc25640a7814e13fa099c13311c60ccc1ab8279044224dc12f81a3046e1abc61584ff09b2109c245844d0bd22e72110c25f07f104ce1108940802f005c28440a78cea08da00bc57d014e04cc0bc88e3121a005c168894f0b96145421a86ae85a326544b18941012a269416d81ef04ae0cc428a86b10d06147c10a413383b2029c2be801702f204ca156ca0f194a29620cfc1c702c104ce4a082e50a2a1ac4291890c814f05e408c857d002e02742568118813b238c4a08257065e0b9428a82ad0d5e24dc615812709e229d427f402784fa18ec01340758c7613d4099809d0cd610442a1819e804f029c0138075072e16ec42842678c76162c17e8aa10aca186200bc509002e27840e0c17911fd005e1ca8355066618ec13c817903b2243412b81ef05a2099428086af0d4606dc0d18a8b038229b2003c0070896005c13382828b03122c0b0457f81fa0c0c1ac86b48afb10fc4d64549918a14c20b3c49702cd14260bc88f089ab01b401244cb82f224fa033c0bd00cd12b650388fe887f05e449e4109866208da081c10302120092053c48b084e029a0fbc1f71a2d10964a6809512350f8e2dc833b07090f8608d888c8313062441b426989aa192c284424181f62fa208cc11909da328406f407980f23492078c55901e108c62ad82310c3908de12f82ed06e908c63638714842f22e40bc8898836722f40bc889c8233046441a414d84ca19ec11b869a823318ac46881b3042e079c46a88c9099612b42bf88af05ba132c688871f0e1e1ab445487230d161c840ca85cb06ca13a42fc875d046206dc23784b30b22044c0b8811b02320c2418182690482182c2bd857d087e15240df8425029a1a9c09683e107c62c9a2bfc5371149155e16e81b708de12cc0b88952895b079c46a8b8711520cec2dc86ad070a1c344668679185613fc6ab85c70af60d94274800f8556053400784ad01bd085e464862b11a2228419f855b0afe22a42dc85570cde1c4c38a86910d0e0ba40d186c3042e025444b457f86862e1c6688581115d155e2dc866f0e261a4419f8557061215a61748d30856f0d9c321858d0ad20ada2abc66f0e2a1a1c19f855b0aad06ce31588d111a619241838081063206cc46988a10c56234463588a504aa18ac46888a10afe18ac468801f11aa0c1c1b388af0b9631ac45281ef09d217ec324835111920cdc29182650e3e1a8c31386810af6169444b85591abd16860618265183d166e08d846e8b2f19045134591915e233440b8cda8b0335e446a457f94f622a2110c63b044115e63c0823c8aef173416a422184fa163411085650b4115ce12a8ab08ad32f04040831105820932060c58f018114461a384d91aca186c2b285bb0a21158e31f80aa87db0dbc1f6440b86de102a2a9c0bd0aa5158651b88e88abf298c25486568aaf068c10840a789b226ec0534555862231821dcc2eb066e0ee2114c0c504520d222a9c06f01d9053e130814e8a9f16242d3454d816e02ec01242298452152e05f858f01da03ac2a5814d0745)) (q (ReplayFast.packedGroup 6 0x8a137c08b079602ec055c1391a4e0092011c0ab030e05ec490836509ee076402f891f067e18ac13c86530046019c03c83850f0a16d42eb80de804713dc0ec818702f6017c48f833f0c56008c38f870f0c16156464e891c804734441ed84ff120a008c48c40ab8686017c13c84f7015601fc1a48bc1170e14fc32740ab8686017c27b82f70156073e6248551062e09e40338457021a066e0708009157902ae17b81cf0101017e02f80ab030e05ec4f0891c813b05a4215809c815709e435b863f05ee303c03f405f851213dc315899b0156277450382910caa064413780df033601dc24b805e85130a2413c807f18d60312144c2f709ee123453d82c683fb12fc0fe40b786960bdc05b41cf9026194a05bc64906f9026e27b846108e5022e0fc80b707b2026c045406f80de03b407780bb027106be0e78289035d06a62158a24821f043c0d48afa8513077c0e741e583ca07a453241e583ca2c32119ca4f03d2355205ac5c3051602d20ccc54f033216a203fc067072a115c0c082a1008205ec44e847f07b61724390872518b619f403f8b87002a064444683e1043e0a245c08b7d016208cc1d58087082210cc5bc432f8302010453d807e854301041a18cd1018904ce26384c91135035626b83d5065d02762ff84f50829019e1ca809d00ce035409981e7170e06441d082f7010205ec150890b010e1ce4227413387422ab45c3817b11c224ec099890a874306040bd889481ab019c0bd893880cf02741a1839501aa0f7c11482f70742019c1ef822905ee2ab40bd8185044a0ed4295810d012e213441c8d79107d0ed6112818502f60f7c1148aad0686192441c884f16ae04cc41f43a187be08a417b84f707420ed453341339a3a172c09943a187be0f941144067883a2ccc624831707420694043807100da019a1d0c3df074208a21dac3df052208a206ac09d072a0ed40d2817b07d62ab406a8935083a2ccc6248909063234442e5818502f62114043807100da009468b8133025a237a1f5c2f709ee0f941488a6687cb0dac62443cb81da03ac0368138876b008411443a18916043418d432980e21352008c01102c902760c383290741019e033809c8653061c194818502f62104114848b07a22452194c18706520e821d3c1ef04aa350a194c3a509ee18ac06ac4f101aa0ca4231430589220c121d2c18702f624721d0c17b12310c161da80770a660f2c05e80b906090e56157817b11cd0c161d08024855f0fac157830505ee04341b1c16701bd0d56245831b981630d2182c17b030a20ea163c31700790abe0c3817b11d10ab64f0827a8557147464642a987aa1ca214bc1b707f909062e489388437135c394839f118e12dc120845283fb12f40fe402181be103401040d581aa086c155427b869609ea10dc58707aa086c14b8199074a1d8213ec13901d509ee2e080ab15721952139c0a30ade0abc15442518916108211ec4cf0bf20cdc04a81bb0c3a1c3438b86a30cba09ea107c26506b634f422e42038b7217dc38087030daa1c3c23241e38246041409c41bb8ab6025437e861c812f122c04b41b18c8616342038371010233441888d03197609320c5cca506a9056e3278398827f01246a48516826b0cec2fc8d34814f046c59f821e80e7047c6734009801a002409a406f80e601bc012409d83ee009202bc273058d005e4d6825b12fd00160028057197e136c00b40578c26005e00280170ada136429085bf00ae0a5c2d1405789b216ec2904017800a005c2be81190896015a033c1a500ce01b409640678132069424e81bf00ce04b202bc005069a15f408c8551013a07d41b480bf05262a5402b80ec813b00141a6857d0232154404e897f134212644c8409d814e001409f809d197e26c209fc57d003e274a097c07701dd029e1b980a706e615f404ec2070009005e0518571086900160ad800513be00140ad8a7b013a253400b818b11c5005e04e8957000a056c08c80c9002e2532064c64908390276002809d14f6056a04ec09d0156001204ec0c9027e25bc04e89970c5604bc4d885cb06ba13a431187250cfa1c840ca815b000a0a444ee89ab0b3a046c10f80b1049e03ac0da852718a904fe064809d132e04bc4d885cb09fe04ce391868b0e4206541ae82550aad04be00289e102b501d62c58074813b184c04e811881c3302c0af40c9819218aa04eca07000902262c78242804f30c411e4005827e056c0028949004e19241a38081060e2f0400f8551059e0d444a38963129606dc27482650b960acc0ca87210c4e15ec2d3402783b2001609f815b09b2001447f80270c920d1c21b83071782007c6b28551131a0d444b589950ab226142e58400804f00140e08986800b136409f815b000a19241a38081086e0c1c5e0801f1aca154469b861b059e0d440d885b5004e022413283370b9635ac4bc84cd012a068c68a868d0d2a1a5c32e8531056a05bc4be811301f6122c0b083e500ee01c462140898c9204bc4b64027866e26944c183a704ca07bc0d1825514aa1a92002c09d1992056c070899706ba0994002856b01fa26c427485cb0c461c840ca82b3036a0be41ca81e2800b0274070899704ca04fc48d8cc9066e136409b815b1352025409982f903460014013836309d2172c04481910916109c2268bad172a080c061408997623294598402789b2) (q (ReplayFast.packedGroup 6 0x1fe03f822c806f007c02e8041086e00dc3218081059e027c23f80a708a20b52053c05d003e010401b84370c8609e4139809f09ae0204167836b08fe0b542e386330c6a1614258801f031606bc24381e4806f0174053852f08fe172401b40a78082007c21b805d013f05ec44d401f80ba031400f8a990081007e00f805d0189007e02e8229074205ec02e8181003e035c020889b113a224c1b283e300f2222c0cb853700fd026e0018cb8803f0174062805d04520e8402e822900820c1c1b38015003e05ec3248181032606441f08b8080ab0154076404180ba010204cc16302ca01b40e3400d801a0c12043c58b0432168a006c00d037501760bd8009039e037c03b80ef010e081c0f3809f013204bc0dd81871232247c02e809b0559017602e8a268137026c03a8904810f037c00481cf00ee03bc04f8099025e06ec0fb80a3009e02c404388ed126a24b41b08d250e4a19f43c2821f020a2422043c0df0012073c03b80ef013e026409781bb0aa607dc02780b1030e029c1ca819f020a0644043890311fa11fc2e4849711ee286c14c419f9242246451b87250cfa0774089819e810f021c20e40a7898a073c06f80770012013c05881f701de027c04c812f0376061c27181b9020a084c47a893b122606dc0534213842623bc6ae890a84270d9469283e30e4206542988cbf122106e649088e9123211fc1f182e9123e084c0dc419f892e067a053c26505a6029a0fbc1f50b1e02fc4c4836d1751073e004828b020a243c0e78345128617e40fb836b189224042518265013616e46bb89390e1a1c4c3488d3906ba068435181ed0972089c04f809909fa249a0fbc94309ee193c4a2808107520bdc48041cf80120a2c00f810509c6243c4a281cf11e6112c6ae8900839f007c4a28105121e347439081950b960d745c58d51059e240413282b3036a348a0ddc42d09f904be0978553025906b613281ce814f0d74053418589ae0bf20b3c33f037500ee01d860682230d6c1d3409d89ae0272087c5c3021d04161a2855081eb138c19940d78a1e0462056c39512d501fe13c807e812f02640fb406f869a34a2009c16901e90026009800904cd00de17482d4802705ec009806f020a00240568a99098e18140c28037109e0b440b385b907c61c4c17a81110d2206b404b40ad801202b4082801300231924288400981be125c0098077009e03bc00882f501ae0022082c03b0026037c24b806f00ee0f4465c8901127223cc23f8105121e0bd415042d18d5a20f2150c1d105410b1e03a80d507950abe05f84ac8543068c1748baa852301dc24b839f07a5078e0f18a6a84cf06140bd88388447068c1748bb2815b06140bd884c807706140bd884a806f06140bd883c802301dc00883f4801301dc02780ef010a02b401b803b02c2282c00441e3862202fc5df41c983de0954108411d866e068c69c410784be0b8207ec2e90505004e0bd801281af02e405e80d5038e0e7c24b842b18d1004e4cd80d70516061c07e8917098a138c03788f911b60cdc00980b109ee047448f85190bf216e43868679017e23a41b081ef0d4605cc1328113120a0dbc50e8389088a171c06f810700ee0b3c24b8164823b061c06b828b11b601bc47c80130c7602fc08e88e9061a0dbc1338905020a0a8206bc1871242061c46d8013017e23a40f784e300de23e419b80c3120a0d942fd80fd122e02c40d1825505d208fc2bd80d709f6037c0f182a11a4a06e438f81c90d060fa42b941e38922049c27040d780de061c47c88db034601242b3870701ae037a07ec18700260a2c0f188db017e23a40f7806f11f20cdc157825505d213ec07e891f0bf20b5410885c7081624120f1c1871242236c03788f909ee0abc61981a309f213ec0f1891f0ca61ab45e7870f058d078e0c3806f11f2236c19b8013017e23a40f789210bf609541088905051602f40f18acc842309941698d46820b046c14840e784de01d608f81048027266c1088187074a01bc27b81d9055a0cdc0bd801311d20e443c280750a321c540d1868701cd0846111818700de13dc0ec82ad0f0a0cdc009817b11d224841b081ef0bf6068c073868118561a8c27f82650b8e241464f82108027088c00983a4844701bc27b81d9055a0abc61981a305a203b424580028027013c044858f0a72104400983dd0a8e088a168c4fb168203b41e58003024232ba108c5610541039e12a81ef0ae6084404683e901ce1c1c02442c78e3e0f6c21782a0855f0ab427b840503b10ab60c3817b11f10a860bd818712310a461ad826509be0b5c23f85cd041e0ad42508b44851307bc11e427b84ae0fe20e7c2d30d35026e23f809a82cf1294426409b85ae15da037c02300de0cbc0c0813280df008c0378185081101be01184c500de24cc225878480df008c0378187021a026c17b856302ce16ca04dc023099213dc26e82ad123901be04d8023030e01bc1a182f7039d01be27b806e8137008c6a882d109ee061c037c27b09b9019e086816680bf022c037402382f606040c38289111e0a240c3817b00460e94148818702f60a2402f891f09ee076413c809b055e019c23f81b705ba046c2e6813b020e1a642da870f01be14642eb878485230fb4482409b8512017c04d8022820f0fc4083428b830e2472144c02304f20d0c144807f1782190c062428987ca) (ReplayFast.packedGroup 6 0xab2096c17705ca068c156412582ee0fd206ac8b309fd02f60bb82e48147055c660409d868a279204cc1ef0615025e2dc83b880cf027406a8390806300c404c8067010e07dc13a406780ce028c0188151012e03b407780bf017a04b4081815f023e286c1d388eb05b23172033c15100cd048610c81790749028e03b8031183102660a880970132054404b8125093a01c41284031812e00c40518125093a04840dc40a3812e00c40a8809880630d140a8837b06d60c5c53581050146025c02e8191143600140be82dd089e2fdc5f18267081a09ec0ec822d03a613341a08c7f161e0e14056807700da00c4643417d87d60fa40e0842f043a0d041f1838519120fc20a8c0a302fa007c0e381d5020a0bdc54c82bd14360174002815107d60fc41f4842f043a0f8a0a8c00502a20f841e9837d18fe0f420a8c00501ea10fc08d815104ce10340c581d882a30b3c0db846f16f21a7c0a8867d11ba03b20eac1c702fa021c17982cf000a037c0ea81e902f207020f4c1e902f20f820f4c5cd02f2046c202826708de0cd412d86b30a01075611383ed07b20d6c08d84e70b9a11bc34f867d02e602c402741c783ee007e0be81c704ea00140f48cf9010e041400f8d0703a909d60028d1b0c9e007c06682e107b2067c1ba84ab041d07a60e381e9046b07d405f829304960db417c41e9994e0b3c0be81c7010e041402780b107aa084c47d801683ab193c27a8458838f001417b8657038e114411941c785ee0bcc0be8097199a071c19481510e7228bc51e80bf0a82105a0e3c0050cae286c68d805d03222c540f48c0682fb05f409281510242061a0bec17d012e122c0b081d5077a071a0eac48b096905f627880a3012e001403b806d00e20ca466c815d034a10b46b68321063e12bc23c830f04ea0eec281817d03aa08d42d1409989160262051c0a301de0f3c228c077194d11361da81790809112e19a8d0e8393298437083fc802f24040ba81c88013002400b40058012001208cc009023110960048424876300241d841a78012069a025c00900951116004849a887f00246a0443580122ef2219c0091991034600480d0885f00244cf44218012206220dc00910c91056004885a882700244a3440d80122602205c00910f9102600489d0880f00244e34405801224fa200c00910e50ff6004848487f300244b643f5801224321f8c00913090fbe004899c87db00244cb43eb8012268a1f4c00913490f96004895a87c3002449b43dd8012270a1ecc00913550f5600489ca87a700244e643d18012273a1dac009135d0ea600489a8874f00244d343a5801226b21d0c00912910e66004898c872f00244304395801222a21bec009131d0dd6004898686af00244c9434f801226521a6c00911990d2e00488d48693002446843338012225a197c00911a50c660048854860f00244a543058012258217ec00912ad0bae004895e85cb002447142e18012246a16ac00912810b4600489248563002449742ad801223fa150c00910910a66004841a8517002443f427b801225e2133c00911e108b6004897c845300244bf4227801225ba112c00913890866004893c842700244d0420f801226c2103c00913a507f600489c883f700244ea41e5801222020ecc0091305073e0048962839322ac00488b513210706004890d0382124c48341c180120704649890c83830024268890c8377077c4384085810a038c677419f8012067c4d78495117605d448f419f801214344d7419d8baa16520cbc0091679064e0048d72831731fc05640878012033448d8181010e25344b78005135e17e44d589870316265c664819c83170024066896f12360604043894d03de0d8400289af130e08f416389a8810f002400289af130e26ac04389970a62313434c40878012021c4d641818012033448d8987000a26ac4b783610301029e0f780a6830300244d88ca9135d031608d86790d2e0312066c0090326060445a8197031603340bc8009000a24fc1ab893d0b1a097c33285590b45033600482e5000a03340bc8009127e243447885f9033b173408d820e819b00241b7835703fe00141a7817900120b94002833103fe24fc47885f90b72055412b81ef0a2a24bc33286af0d62156435186830d1e098c0fe8c85011a03320cbc8b503020024002818b05ca05e449f8941032e0f8c153821d01ce24320cbc009128209ec4784193916a065a0c0c193030200240cb81791276165c49c4181801206040ce88b5099506760ce819302f2067a0dcc071030d067e00488b5127a238c4a0800904e60874356870d0d2e14c4043890c833b002445a81c08327060445a818b0012064c0cbc179126d064e1ac8d250e3e1c3c0ec8179001224fc49e86ad04e608720c5c0090381061e09680ee83030024456800482f716d42f8416589e60dc4104824d03f60e5a0b1c009129a068c4c3415b80120bb41748986820300240ad40c5843e040415840238012008a02ec00914b5008e0d1894a803f0e64004c00906920314011801f0741002602e8225001104ce324806f819201ba04dc0bf013504be1758374803f008400f40d78cae298a053cc45176a1c32037cce1063201ba04fc57901130b4c209407f866e0722020c1ef0cb100de04480bf0b1e104402780648047060400f805d006e010421b813300fe08b401180a30339)))) (q (q (ReplayFast.packedGroup 6 0xda402a807117922e2c039843d00722e1c0198bbb012601f42dc809712c9024e1558cce80fb01f423381c680fb0ba45d781a312ce2594255895c80e300e45c382c1046a0bd4167805500e60da421e80390b8e01f40e3809300e22592049c5b91a9a11f4285864d02ea228a03ec09300e602942dc82f5059e01545c3811900e203cc03e8116814b01541b4843d014a01c40ba8942814b0bd402a8369087a01c446b409380aa00e405f84ed19720e0c1518ca280fb03fc1464073970e005c02a8bc900e300e41608055170e0da4214864d006606ba02ac07d00aa00e42e38b8700e20ab41a784ff0e3e1c3c03980cf020a024c08c407380aa2e1c15680390b8e01f41a784ff0e3e1c3c22d855916be16d433984cf0682086c66a407180e601f402a80390b8e01c416a8c450e1a30ac06880e7069501c65c380a500e609cc02a833b00e200e42e384ff0e3e1c84347870f075a03940e081a30b720a1c05785f701f6156423e840305a1039601c85c709fe1c7c3878c4500a901ce03e80550072171c03982b108d607f2039c055145602941b4852d00e5034627f817505a901ce3868c2b00fa00e42e3807309fe073a039c07d00aa00e42e38b870e261a443868c2b067616e427f82d500e6068c1848166819f0e8430e8398814b01f45c38005020101f603e808100fa00e466f8b87058208cc38381ae80fb00e4314807d0582090a03ec0390c52078a038c2cf1716015401c85c7170e01c417483a100fa0d3c27f871f0e1e1874073839880fb0da4167837b0622020401c86291a7501c65c382e905de0e5202ac07d170e00141ab8055068a0c140d184050072033c0ba832f000a0b14160835705d22db40b8807516761534038810b0149033e02a831106d2348203ec055068a00142028b8706ae00e45c28707014a01f414f40a5858a0b040af832f05ce029202ac005080a154402a407d85ea01560ba832e8073015401c800500fa0bd4197809b82ea101204bc1a301350156672803905ea02fc07580ed074602ec02a80d080fb02fc03e4093988a039203ec039025205641b6852d007204a40ac80f701260aec06884cf06820bd45c3807d012e03ac04681390856066407c80cf01f616d44ba816e812f025c22d85590b5101f65c38039095a04a40ac80f701260aec06882f506f201f40a6409782320d0426787170cba0284389869101ca0ecc0b68096814304ac0b7407d8126133c1a0836d01d603b404680a1027201f40b4842b073e1aec07c80fb02de19dc38c845b16be15642da80cf0a7610642d140f785ea2e1c15f8293095a03dc076800302ea0ecc0d1839482b30bd40ba8348825703fc0724129970e00e416782f502521494095864d022f24044a288991776045c49c412b825214945c38cdf038e04ac157894512022e940ac4117822e074a0acc1a304822f5a019c1ab194a00cc077412982520864095c36d13320e02094c219007204ac17a8333022e04a2095c03906f2334417a82cf170e0ccc15682d503a604a62a583e081ef0db415f812b0252092c14981f904fa14e2068c03905ea2e1c6a780bb012500e601c81e28117022c326864513ad022e0fd8643081101ce02582b70ad2073a025c44501f900e60bd81ad06da2e1c535830f06260c541a282c90596092401c808b009601cc06840e582ea0ab2068c4ad01da03ac01784c300060ecc0d182ad02ea0e52039c12300e60ca4072404b81d604e407b831c807305ec0d68a6b068a0db418782c9049203b4075802f170e0db425682cb007205ac0258bb100062cec5ca812701a201f45d385e9078a2f12025cb8706da0b2c25680ed02d600e4075802f018e077c5a48bf3009605645f7416b82d6000c0ed82ef17e6054c08c416b824e05aa0d6c36d19d505ee12281c481270db4166408f811e100404a82a0811f024c04782b08123024404981c682d70bbc08c40f3926203cc0a6c175023103ce45a822480d701ac45a821880d705fc44c402d800a1022015c84b081600ac44184d102f500ae079801903d220dc20585ad005635a401688670b6a01ac42b8549023901ae2d6840b00d622142fd81e9106e35a4433816b01e60064015833919be2174169867b029a084411c81ac82f7133c0b580f3003207a441b840b00560f8c44284ef1acd05ae07980190b5a00ac20586450c962214255888281e707a441b840b0b5a00ac27580f3091e220c0b585070c8a221463f8c4510ce1c340938c2b193213fa0b5c4d1081503ce275848f08d100ae1f9884b00560784205801702ea117c41b402b81e621b40f0802b0e3e1c3c101840b005a220c00b8191109605d45af883705ee12540bd40f390da078400b8343087207da015c203110a005c1a183651a4a344427f801910ce171c13582f1076e091c1008c5f053603cc09584c3005605ac0e182b883c321b41018885002e078412884ff0b8e172c4338247024e07da128c40b03c22e9438f870f0b6a102c3258275110507862da8203110a102c00c81e10c960f6c13d888283c316d400b81e104a2080c43388851a2209ee38f870f04eb2d7c42542518b82220a101c01707e621b4205897103ef20dc0f4c1751095075e0eb8d8c83ab0c14002831883a713942e484810405071e0e38887116a0b920e3c17f11b623940e0c2a505c906e62688322831705dc202417d82ee) (q (ReplayFast.packedGroup 6 0xd0c08682f7062e0c6a049c0071892063a048c17507ea0ab402583fb05a9022e2e784e90236292c211831c811303b40034085893e0012036c06d0e810206002808080030a641d886cf00020e7201dc03b0819020e1e680de81031aac5c3807f8c0a002a03ec019025901be5b8806f0a8e15142a080e880e303b4355406f99d221bc136403b807600f654c80088077099c333803b03b2099c622870d185634441fc836705ea154418784ab09fe020c116403b84ce05e4113401f818e02f441a801980de00c4003803b02fa0ba400c83450012079c3248551032e00f4092804b09fe13a42dc833b0e3e35743478193003e3452037c03102ee001a01dc3450aa200c40038d510326097401d812480c304940034019803200ae01880068033120c1a28b5703ce2f040cb819304ba04942e58296800f0184003806108360d7441a86ab054217e41a0806f05ba020417b839718fe16e40f2836b00e2105466f8319034600ac035846d003101c663f81e50bf201fc6be831880df0a841a084cf00c2106c41a86ab0012190c0f281a718e634441cb871f0e420d0c17b88130e1e065420a86090b6a043414e8263096501863558367106a0bd4150806f063200ac038828b00fa0c3c1a183970b7201841b382f50c8631140f2870d095630ac00c84ff0107049c5b7407d8d5601ce2a8883480e30d1c1bf406f8d56041441a406183fe0e5c1748c13044501562de80b4809b10941d44027866a0cfc1ff400b8012009c003803d0016046421b818c801700f40038009009a002c0998143000d002e0a180bd00aa00b4063800b0c920d1c6a58261025a2c7202ac0c9028501360048007007a10dc0a1404b87ea172c16a402d818e00b201ec18b000d00ee17b8813021a0184521401f83ea0da41a281a118f6027468080a901b62a5404281bb065609dc2ba40078076113401d828b07d6009c197800900620c1401e8357066e099416b800707a6068c02586990d061a3c140840502da15cc00f404b8a620faa003c03b004e0cbc1f5828b007a002400387210d0a012c688808a80970fac02585c70b9607ec1b5825280970d5c1f58031060a068c16b8265066e012c34c868f023a0a042da80fb0916109c66e8407009a0254202404d80620c142b9840d036213fc0fd404b809a0faa003c03b004e0cbc1f5828b007a0d5c0048031060a068c2108691032a0474245840503a2001c025804d8112007a025c5e7179d001e13282d703460cdc140835d011613a42e580c305660ad40f881f3009a001a01ec031060a354420e8c49081a022c18b835109d2172c311871f0e461c94339868b0cfa012c1e981a5007a0f2c05881108097312418b82f7068600c410f80b101d6043455f403d880e0bdc1a18305080a0cf404a84cd02de03ec1aa403b804e00240028aab007619240378005086e2aac18c803d016e0bdc005808f000a106c20a81b70d6e069c16e8b2513722cc201ec005063210dc1a3864908360e5c19b808f034613646b2861b0ab216d469c86930d0e25dc635841480770014041402d8122023c17e4027826e20d4002809a803f14fc206400980e200ec02a821300e6005c132802d04320d04004803d0bf2007c025837106ba09340f686a31961007e0138229003e01541098073002e00b410c83410bf2029a039c02705ee0482004c0090b32012a035c265061604740f680c50d1900260358009002e2ca46598207005a001402a82130c9e28cc2e285cb18490026013806b040e001402a821305ee193c519800914dd01ae114857b004e0154109806b0b8e18a4039801705ee002414b407384f2009c02a821305f2027c6be82ea80d701ac02a82130452009c0028657005a0bdc00b85b9067609941ad85f9059e05441758445013101ae27a863506d601aa00fc01f05d501ae114803d00aa084c004873a807b048402a806b009606d4109839307aa046c01e406b80aa009c025806b04260d740da8005059e01f42e3809305ee005c13282b30d321c3c039409380960014239407380e600b203ec4f3033a2dc466683710c6a323c23d865706f2091417b84b880d706d41ea806b007b00b401382cf00aa084c2e6803d02760e9434c82f70e1e01ce00b8c45043101ae02a811b0425012e103802d004e0154109812105ee005c63f8218807b05e403540278242009c02a821306d61adc20482190682312c624801704ca31142dc87130d22012a013c03b024200b401383d500aa084c103835f0bf611d438f86730e1e00f41148d511716005c251821905d60994267845b16be1964102816f04fe0a9a01ec07d00aa084c103802707aa11d438f870f024200b41af85fb03de0cfc10c8b5f0cb2148c2da8263002e0d0c45f40278242009c11483690079009e0398027016600aa013c0730162081c049802d00620bac19f81ef000a009c2bd86ff01e610d430e87150d0e085404a8218804f00c417580550426009c6ab409380620954175407d80620baa039c0550426081c241802b00620bac088868b0e46344202ac03b005a0864039812106ce312c175805504520d840ba834900fa005c14480f30522329a03ecb87024101ce09082f500e30d240ba821880cb01940fa807080cb14342498bbb197201cc02c8065178e090a039c07103f202fc37b853880e300e41b480bf146232e201cc0550716) (ReplayFast.packedGroup 6 0x7e0078029055a005c1fa801f05e618aa00fc029055a020400f800f05c2095c32b8bf8803f003c17082ed001e007c1704029805a002400b83f5001e00ec13384a900521aaa01dc02d0012003c170803b06660b8c01e801f800a007c202403d801e164c01dc00f05c200b400b83f5014e09e400782e11916027a016c2790022010c00782e105aa0d64198802d0e32197c083402d801e18ac0088005080a005c1fa861d01ce0ac2008c011000d00a613c800f05c2027c00ec17f0665005e00b800f080a0014003818305c1005e00b801d07c1007e0aa80670561007600782e105b6046c2e6800906a6097c084857f0d5e0b5433c86890d2e087c04e813b0162099c0da801c802f008400782e105b60d4c158821d0ab6097c22540118286003e01e800f07ea0b7400783f5003e099415680290022005c19980190916025a008c00f07ea004413382d509d22ee43908195009611ba014c00f07ea0b542748bb90e420654025801104ce166c1f0401f801e007c03f8404803f0b5427485fb001e0fd4008826706b6012c5dc871f0e42065415a8017066600640e3803500810046008803b05a9004600783f5005a0ab400f802900221c3434b853107c211b4004403b8052003c1fa801f1a3e0042016c343003e00a4008870d1856003c1fa8d1105aa33440044029803e0da400783f506020c0c196833b006a0dec1568019059e0ccc04980171a3600b416a401f801e002a008c011038e2e2c16780190666003c1fa801f03ce0b54025835f002e344427487210e4a065433e813b02e606d41c6401f8022071c66f86050c9e006468d8834802300241b480110666312415685b9001e0fd416b835d0bf20da40d1811d00d61a341f08c2b08da344416a4011826e0da40078011003e190c0eb401f801e0242008c00f07ea0b7c08a80d306d20d0c4098cd105aa012c30e8d1105621c8439284d7032a19f409d81dd036a02c4125824f064a0c9c2c4805501be017c1cf81a8801f003c002834700e5003e2028009002200e40078045038d003e0f382d500320ccc008803904ce2e1c2748361055a09cc2dc821d025e1ab41f0870d0cf230ac27f8d570b8e15ec0074011800e00440ff801e8023071c003802904ce0964059801080530d9c04982ad038e00ec014802107c100ee00382b1011e18742ad87150d0e053a008c1c700220f8401d8021056100ee13386e5008a001a008ca9905aa0d9427481c70bf60d9c0148267007607bc240833300220bd420280351a4a1c7c39187250cb21a2c33e8aca80532a6416a836506ce00e40498029055a101419d85b91a4a1c7c38780468077071c1338049170e00ea024c1c704ce07bc54c82d506ca13a41b3809300520ab420283e31a4a087411f83f70e3e15ec1d581350ab201f2022cb870087099c01dc2ad03fe00cc01d4017822a0fd200ac01700862a6400a4017802e0114002832f02320ccc1a683db0e3e1c3c22d85590552037a023c0f1015d011641a80178232146c32680158232002400a80430876085a00ac189001213b410b800902321884282847d008e005c5c388b11776011446781910e42316c00a82c30115011e004821704d2235c44c8c450e1a30ac022c21700122eec03288cf146e229a021c043036500ee12a803a80870d2c276811909a6193446c403b83460002016c04b01a9004e1a785b903f5000e01d80ac800300b40018aef00022e740a58012805b000c5778001008601145b58b83005a01bc5ca402d80062bbc0228b83008e2e642a3804316d600045ce85f30bda2e7c5ff8ba08027000c0008b9d0bea17a45ca8ba1010601ec0298b988007000c0008b9d0112004c0008b9d0bde11245cf400380022e7429a800316d6037c00983c317320124000802d00de04645c183df00a20ec2001c0df00260f0c5cc807b00022e740018062802700045ce80a90bde2e7c5d185e9174217d45ca807b172e08bc5b580b516ba0a54034802d00b2073414780a308aa02141bb82fb192e00e42898141192a04641158012816b04f40e440a981be00041e44089828e2d7203dc001173a17a45d0848101be01ec08c839f07be2e5c1c386bd0da20a64024408399da2a0a03dc001173a115c2f785f5173e2e54223802d1505014e0008b9d07fa1b7c0a483ae80071b2437183fc8003037c24980df00022e641e28aef009207345298a8303d62e540018b3901960222001cccd058203741b6841f00f600242d385a306f218541c48652800302a45cb80490756020c05a800300022c74017805301c61aac00c8c9a80030f9c00040b58912037a054ca4901be0f1c57783c10eaa110408c814516b901f667a8411155226fa03bc33d1abd01361ec8d25041d00fe013861d0ab61c5438c86870cbe0424113804d12ed00d61a0833f038d00b601a81b9005900d603b802d02ba055c253807d006a00fa03ec15d005a129c0ab8caa807f134401f4077805a05741c1402d805a0bd406f80770d5500b601680618cb6001a016c143018e0184167801905ee00b413083a100160cec2dc807d0e261a440ef8d1480fb00641d08c45038d00b617b80190e0e031c03e802d005e326c17f402d80321c1c58e80d9027e00b203ec2f700f9029e1b986aa814b16340b2401f803e050a04fc373019902761b085568137097c12d8412813300c41ff40979892))) (q (ReplayFast.packedGroup 5 0x1600c814c800700345c38005005a005c00680070072000c1b0801f001e00740138035006e07542038095099a053401680170672001c17a802b07a600bc38f867302de03ec1b1403782ea046417a802b006e0a2425583dc806f12ac1f2402b805a00ac003403586c200b400b81fb039e0a240fe4027801e00340108027001a0d9c016800700720bd4036837b061e00d405c8075015500d6075812300ad00ae01d80de804f05d400a401d805a005c00680070072000c00f83a103de003c1ab84cf006a00cc12a8001003a009c338870d08b6083401080a1058e0052013c01f001e00b400b800d000e00e400183a103de095400e8005069e0d846158d2500420df200ec3a1005a005c1ab8399019e156c38a868700ed0036315801f00220ffc002800d001e00ac0168017033e133c1078365000e009c04680ed016202ec00e870d0e2e19e4615865d03ba01341c78113046d00ae0168060804f00b42218006801b007c00883ff000a083c1b2802d002e067c0138007001e133c00683d9030201341c2807905e61c7c2da83a90e1e10e403a801d061a016c1e5400d802200b400380df005600341d4402b803e00441ff822703de00b400b819f02ce00dc0b140059532001200fc01f00562e1c315401f805600b40038273003d00ee0938220806f00b400380df024e0bcc110401b8c56002400d802d000e14fc0df865b005a005c3298232803700b400b8653000e00c402e8191180e002401680070a7e006a006c53301720032015c02d005500be1ed81fa805b05dc0074029839e068c1a7401f829a003a00dc09b044e09541ff400580221aac00f801b0c56003c0028a1d010d001600283b506ea311438986910b720d041b7858d02b609c403a832900520ffc0b182830612059c13783a8805307d46818186803f001400d862b01ae195c09880868037002400d862b086200da00ec005076a116c30e8559075201d40c2401b8c56006c018802c803718ac11383a906c200141da8031007e0ffa00bc005000d00460bc800f801e071c0088031003d003e00786ab003e007405f804f002e0fd40de8029055a0bcc1358a9103fe003c0758071005e006c29c83290246069451e83bf186d006e00b83f500360304004401d80520ab400b83f5003e07fc133801d056200b6036802d003602e41e5402d820600b408f8123065203ba016c2f304d603841868056803b003c01482ad0102007416a82e104ae07bc1ac84050c3a0554118839b0e1a023434480eb0162072c11d401f801e18aa00ec00f05c200740078029055a005c1fa86ab003e099c040855f006e003c01482ad0d56007c133808108e5) (q (ReplayFast.packedGroup 4 0x582002c02d000e00c40088001005a001c55683a900060fb400583ff0c3a1c3433c800507b2087c058804f01bd0016000802d000e2ab400883ff00060fb41ae83a9021a002c27981a5084e122c23b803f06e21634578827107ae32dc012810f01490006001800b005a001c00d800f000a00040ba843f002607f408c84e90019004e0108003087e003c0ba801b0002002c016800701ea0054006c01918920c5c17b8343021a025c14e80e10b6a044c0a98b5f01da1c340588d128003000c005800f00360244000800d0032073c1838c7f074100360168007023209cc1d94001801e000c005800101f6003462287130d221c3461581ff000a0d0400983e907de12ac010842e801b000c005800f012200141cc834f072a0fc4688871f0e1e2d7c2da870b01bd00060ff800b099e00b4003800d069e0fc4688871f0ce61c3c1c7845b041a082c0198000801b16e42078c44800b0f7c001800f00360014001800b001e133c00687170cba1c34615801f071e03ec00e87130d220d0421f801307e20c1c2dc823d0612008c07e4013805a005c688834f002600a469c401f812a073c6888306803b000c00783df003605341a182f71892025c18b848b033500361ef800f0006006c0058c4516be18742da800d0766033c1a182f711810036001800f0036) (ReplayFast.packedGroup 2 0x800301bd00060028c930001001626880008007124c000c00900062a6400040038c56003c01680070006019c000400380022a6400280030016133c0168007000200441f683a908660dd41ae8265050a311407d870d0d2e14c41ec84f30916003408982b50b8e082411382890131003601680070cb6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21585 : (runProg 6 (evenMask 217) (s21585,get4 s21585 0) p21585).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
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
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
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
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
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
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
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
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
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
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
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
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6291 := (m.poolC false [10, 63] [60] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6359 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6399 := (m.poolC false [17, 63] [60] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6447 := (m.poolC false [18, 63] [60] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h15 h16 h20 h52 h60 h64 h78 h79 h80 h84 h88 h103 h104 h106 h124
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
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
  have u116 := (R u52 Z2628 52)
  have u51 := (R u60 (R u52 (R u20 Z2637 20) 52) 60)
  have u50 := (R u60 (R u52 (R u20 Z2643 20) 52) 60)
  have u56 := (R u60 (R u52 (R u20 Z2646 20) 52) 60)
  have u36 := (R u60 (R u52 (R u20 Z2648 20) 52) 60)
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have good : Claims4 f s21585 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4572 u36 36),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1096,Z6030,Z1096,Z1096⟩,⟨Z1975,(R Z7680 u88 88),Z1975,Z1975⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R Z193 u84 84),Z4897,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨Z1328,Z6424,Z1328,Z1328⟩,(R u60 Z2252 60),Z3527⟩,⟨⟨Z476,(R (R Z5123 u56 56) u78 78),Z476,Z476⟩,⟨(R u29 Z1468 29),Z6811,(R u29 Z1468 29),(R u29 Z1468 29)⟩,Z2473,Z3858⟩,⟨⟨(R u16 (R u15 Z784 15) 16),Z5579,(R u16 (R u15 Z784 15) 16),(R u16 (R u15 Z784 15) 16)⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z7397 u64 64),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,(R u103 Z2816 103),(R (R Z4152 u36 36) u78 78)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4706,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1138,Z6096,Z1138,Z1138⟩,⟨(R (R Z2056 u36 36) u56 56),Z7830,(R (R Z2056 u36 36) u56 56),(R (R Z2056 u36 36) u56 56)⟩,Z3211⟩,⟨⟨Z286,Z4961,Z286,Z286⟩,⟨Z1358,(R Z6474 u88 88),Z1358,Z1358⟩,(R u45 Z2307 45),Z3579⟩,⟨⟨Z542,(R Z5147 u78 78),Z542,Z542⟩,⟨(R u93 Z1494 93),(R Z6951 u104 104),(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R u113 Z2514 113),Z3883⟩,⟨⟨Z883,(R Z5698 u56 56),Z883,Z883⟩,⟨Z1751,(R Z7510 u88 88),Z1751,Z1751⟩,(R (R Z2888 u88 88) u116 116),Z4318⟩⟩,⟨⟨⟨Z87,(R Z4757 u78 78),Z87,Z87⟩,⟨Z1174,Z6222,Z1174,Z1174⟩,(R u106 Z2177 106),Z3298⟩,⟨⟨(R u103 Z342 103),(R Z5016 u36 36),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1395,Z6554,Z1395,Z1395⟩,(R u109 Z2328 109),Z3641⟩,⟨⟨(R u16 Z572 16),(R Z5186 u78 78),(R u16 Z572 16),(R u16 Z572 16)⟩,⟨(R u29 Z1510 29),Z7088,(R u29 Z1510 29),(R u29 Z1510 29)⟩,(R u113 Z2614 113),(R Z4034 u56 56)⟩,⟨⟨(R Z984 u84 84),(R Z5788 u36 36),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1846,Z7537,Z1846,Z1846⟩,(R u106 Z2991 106),Z4404⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4833,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u20 Z1213 20),(R Z6370 u104 104),(R u20 Z1213 20),(R u20 Z1213 20)⟩,Z2210,Z3351⟩,⟨⟨(R u16 Z373 16),(R Z5096 u78 78),(R u16 Z373 16),(R u16 Z373 16)⟩,⟨(R u20 Z1424 20),Z6680,(R u20 Z1424 20),(R u20 Z1424 20)⟩,(R u45 Z2385 45),Z3726⟩,⟨⟨(R Z613 u80 80),Z5501,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u29 (R u15 Z1567 15) 29),Z7212,(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,Z2763,Z4104⟩,⟨⟨(R u20 Z1003 20),Z5978,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1927,(R (R Z7577 u64 64) u88 88),Z1927,Z1927⟩,(R Z3049 u124 124),Z4495⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4608 u56 56),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1108,Z6052,Z1108,Z1108⟩,⟨(R u103 Z2022 103),(R (R Z7711 u64 64) u104 104),(R u103 Z2022 103),(R u103 Z2022 103)⟩,(R Z3181 u64 64)⟩,⟨⟨(R u65 Z227 65),(R Z4907 u78 78),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1335,Z6440,Z1335,Z1335⟩,(R u106 Z2270 106),Z3536⟩,⟨⟨Z499,(R Z5129 u78 78),Z499,Z499⟩,⟨(R u29 Z1477 29),(R Z6818 u88 88),(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R (R Z2485 u80 80) u104 104),Z3866⟩,⟨⟨(R u16 Z788 16),(R Z5612 u36 36),(R u16 Z788 16),(R u16 Z788 16)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z7492,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,Z2820,(R Z4168 u78 78)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4718 u56 56),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1143 u88 88),Z6120,(R Z1143 u88 88),(R Z1143 u88 88)⟩,(R u109 (R u106 Z2115 106) 109),Z3242⟩,⟨⟨(R Z295 u78 78),Z4986,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1369,(R Z6486 u88 88),Z1369,Z1369⟩,(R u109 Z2315 109),Z3594⟩,⟨⟨Z554,(R (R Z5155 u36 36) u78 78),Z554,Z554⟩,⟨(R u93 Z1498 93),(R (R Z6974 u88 88) u104 104),(R u93 Z1498 93),(R u93 Z1498 93)⟩,(R u113 Z2518 113),Z3974⟩,⟨⟨Z929,Z5720,Z929,Z929⟩,⟨Z1761,(R Z7514 u104 104),Z1761,Z1761⟩,(R (R (R Z2892 u88 88) u104 104) u116 116),Z4334⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4763 u78 78),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1193,Z6286,Z1193,Z1193⟩,(R u106 Z2182 106),Z3305⟩,⟨⟨(R u16 Z355 16),Z5024,(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1408,(R Z6604 u104 104),Z1408,Z1408⟩,(R u45 Z2333 45),Z3647⟩,⟨⟨(R u16 Z582 16),Z5438,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u93 Z1531 93),(R Z7107 u88 88),(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R Z2626 u116 116),(R Z4051 u78 78)⟩,⟨⟨(R u20 Z990 20),Z5810,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R (R Z1865 u104 104) u116 116),(R Z7544 u104 104),(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,(R u60 Z3005 60),Z4422⟩⟩,⟨⟨⟨Z141,Z4853,Z141,Z141⟩,⟨(R u29 Z1267 29),Z6390,(R u29 Z1267 29),(R u29 Z1267 29)⟩,Z2215,Z3385⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R Z5104 u78 78),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R u60 (R u20 Z1428 20) 60),Z6753,(R u60 (R u20 Z1428 20) 60),(R u60 (R u20 Z1428 20) 60)⟩,(R u45 (R u15 Z2398 15) 45),Z3737⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z5511 u36 36),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1581 93),Z7307,(R u93 Z1581 93),(R u93 Z1581 93)⟩,Z2773,Z4119⟩,⟨⟨(R u52 (R u20 Z1008 20) 52),Z5988,(R u52 (R u20 Z1008 20) 52),(R u52 (R u20 Z1008 20) 52)⟩,⟨Z1940,Z7625,Z1940,Z1940⟩,(R u60 (R u52 Z3060 52) 60),Z4510⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4693 u56 56),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1117,Z6062,Z1117,Z1117⟩,⟨(R (R u103 Z2026 103) u104 104),Z7730,(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,Z3197⟩,⟨⟨Z262,(R (R Z4911 u36 36) u78 78),Z262,Z262⟩,⟨Z1347,(R Z6454 u88 88),Z1347,Z1347⟩,Z2277,Z3566⟩,⟨⟨(R Z506 u78 78),(R Z5136 u78 78),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u93 Z1486 93),Z6876,(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u113 Z2506 113),Z3875⟩,⟨⟨(R u16 Z794 16),(R Z5643 u56 56),(R u16 Z794 16),(R u16 Z794 16)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z7499,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u103 Z2827 103),(R (R Z4174 u56 56) u78 78)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4740,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1148,Z6130,Z1148,Z1148⟩,(R u106 Z2165 106),Z3258⟩,⟨⟨Z300,(R Z4998 u56 56),Z300,Z300⟩,⟨Z1381,(R Z6502 u104 104),Z1381,Z1381⟩,(R u109 Z2319 109),Z3615⟩,⟨⟨(R Z561 u79 79),(R (R Z5161 u56 56) u78 78),(R Z561 u79 79),(R Z561 u79 79)⟩,⟨(R u29 Z1502 29),Z6990,(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u113 Z2554 113),Z3990⟩,⟨⟨(R Z933 u84 84),Z5746,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R (R (R Z1788 u36 36) u39 39) u51 51),Z7520,(R (R (R Z1788 u36 36) u39 39) u51 51),(R (R (R Z1788 u36 36) u39 39) u51 51)⟩,(R u113 Z2939 113),Z4362⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4804,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1198 u88 88),Z6352,(R Z1198 u88 88),(R Z1198 u88 88)⟩,(R u106 Z2186 106),(R Z3312 u124 124)⟩,⟨⟨Z363,(R Z5047 u56 56),Z363,Z363⟩,⟨Z1414,(R Z6622 u104 104),Z1414,Z1414⟩,(R u109 (R u106 Z2356 106) 109),Z3691⟩,⟨⟨Z599,(R Z5468 u36 36),Z599,Z599⟩,⟨Z1553,Z7126,Z1553,Z1553⟩,(R u113 Z2714 113),Z4070⟩,⟨⟨(R u20 Z994 20),(R Z5864 u56 56),(R u20 Z994 20),(R u20 Z994 20)⟩,⟨(R (R Z1869 u104 104) u116 116),Z7559,(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,Z3037,Z4450⟩⟩,⟨⟨⟨Z178,(R (R Z4864 u36 36) u56 56),Z178,Z178⟩,⟨(R u93 Z1292 93),(R Z6404 u88 88),(R u93 Z1292 93),(R u93 Z1292 93)⟩,Z2234,Z3451⟩,⟨⟨(R u1 Z408 1),(R Z5110 u78 78),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1440,(R Z6798 u104 104),Z1440,Z1440⟩,(R u109 (R u103 Z2419 103) 109),Z3759⟩,⟨⟨(R u16 (R u15 Z729 15) 16),(R Z5546 u36 36),(R u16 (R u15 Z729 15) 16),(R u16 (R u15 Z729 15) 16)⟩,⟨(R u93 Z1594 93),(R Z7312 u104 104),(R u93 Z1594 93),(R u93 Z1594 93)⟩,Z2780,(R Z4139 u78 78)⟩,⟨⟨(R u29 Z1050 29),(R Z5998 u104 104),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1960,(R (R Z7635 u88 88) u104 104),Z1960,Z1960⟩,(R u60 (R u52 Z3067 52) 60),Z4535⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4701,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1121,Z6076,Z1121,Z1121⟩,⟨Z2045,(R Z7810 u104 104),Z2045,Z2045⟩,Z3206⟩,⟨⟨Z276,(R (R Z4917 u56 56) u78 78),Z276,Z276⟩,⟨Z1354,(R (R Z6462 u88 88) u104 104),Z1354,Z1354⟩,Z2286,Z3574⟩,⟨⟨(R u15 Z524 15),(R Z5142 u78 78),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u93 Z1490 93),(R Z6889 u88 88),(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u113 Z2510 113),Z3879⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5667 u36 36),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R (R Z1733 u36 36) u42 42) u50 50),(R Z7503 u88 88),(R (R (R Z1733 u36 36) u42 42) u50 50),(R (R (R Z1733 u36 36) u42 42) u50 50)⟩,(R u103 Z2833 103),(R Z4183 u78 78)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4753 u78 78),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1164,Z6182,Z1164,Z1164⟩,(R u106 Z2172 106),Z3263⟩,⟨⟨(R u103 Z330 103),(R Z5008 u56 56),(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1385,Z6534,Z1385,Z1385⟩,(R u109 Z2323 109),Z3632⟩,⟨⟨(R u16 Z566 16),(R (R Z5179 u56 56) u78 78),(R u16 Z566 16),(R u16 Z566 16)⟩,⟨(R u29 Z1506 29),(R Z7083 u88 88),(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u113 Z2558 113),Z4008⟩,⟨⟨(R Z962 u51 51),(R Z5781 u36 36),(R Z962 u51 51),(R Z962 u51 51)⟩,⟨(R u103 Z1798 103),Z7524,(R u103 Z1798 103),(R u103 Z1798 103)⟩,(R u60 Z2959 60),Z4374⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4820,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1204,Z6359,Z1204,Z1204⟩,Z2197,Z3327⟩,⟨⟨(R u16 Z368 16),(R Z5053 u56 56),(R u16 Z368 16),(R u16 Z368 16)⟩,⟨(R u20 Z1418 20),Z6636,(R u20 Z1418 20),(R u20 Z1418 20)⟩,(R u109 (R u106 Z2361 106) 109),Z3719⟩,⟨⟨Z606,(R Z5477 u56 56),Z606,Z606⟩,⟨(R u29 Z1557 29),Z7177,(R u29 Z1557 29),(R u29 Z1557 29)⟩,Z2734,Z4088⟩,⟨⟨(R u52 (R u20 Z999 20) 52),Z5954,(R u52 (R u20 Z999 20) 52),(R u52 (R u20 Z999 20) 52)⟩,⟨(R u109 Z1906 109),(R Z7567 u88 88),(R u109 Z1906 109),(R u109 Z1906 109)⟩,Z3044,Z4462⟩⟩,⟨⟨⟨(R Z188 u84 84),Z4892,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1307,Z6416,Z1307,Z1307⟩,Z2238,Z3460⟩,⟨⟨Z455,(R Z5116 u78 78),Z455,Z455⟩,⟨(R (R Z1461 u84 84) u124 124),(R Z6805 u64 64),(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,(R u16 Z2450 16),Z3816⟩,⟨⟨(R u16 (R u15 Z780 15) 16),Z5554,(R u16 (R u15 Z780 15) 16),(R u16 (R u15 Z780 15) 16)⟩,⟨Z1645,Z7330,Z1645,Z1645⟩,Z2785,(R Z4147 u78 78)⟩,⟨⟨(R u93 Z1082 93),Z6012,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1970,(R (R Z7642 u64 64) u88 88),Z1970,Z1970⟩,(R u45 (R u29 Z3115 29) 45),Z4550⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4583 u36 36),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1099,Z6036,Z1099,Z1099⟩,⟨(R Z1976 u104 104),(R Z7685 u88 88),(R Z1976 u104 104),(R Z1976 u104 104)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R u1 Z195 1),(R Z4899 u56 56),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1329,Z6430,Z1329,Z1329⟩,(R u60 Z2261 60),Z3528⟩,⟨⟨Z488,(R Z5126 u78 78),Z488,Z488⟩,⟨(R u29 Z1469 29),Z6815,(R u29 Z1469 29),(R u29 Z1469 29)⟩,(R Z2482 u104 104),Z3859⟩,⟨⟨(R u16 (R u15 Z785 15) 16),Z5580,(R u16 (R u15 Z785 15) 16),(R u16 (R u15 Z785 15) 16)⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z7489 u88 88),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,Z2817,(R Z4155 u78 78)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4707,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1140,Z6114,Z1140,Z1140⟩,⟨Z2083,Z7846,Z2083,Z2083⟩,(R Z3234 u64 64)⟩,⟨⟨Z289,(R Z4962 u56 56),Z289,Z289⟩,⟨Z1359,(R Z6480 u88 88),Z1359,Z1359⟩,(R u45 (R Z2312 u13 13) 45),Z3589⟩,⟨⟨Z546,(R (R Z5151 u36 36) u78 78),Z546,Z546⟩,⟨(R u93 Z1495 93),Z6956,(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R u113 Z2515 113),Z3884⟩,⟨⟨(R u20 Z894 20),Z5700,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R u106 Z1753 106),(R (R Z7511 u64 64) u88 88),(R u106 Z1753 106),(R u106 Z1753 106)⟩,(R (R (R Z2889 u88 88) u104 104) u116 116),Z4322⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4758 u36 36) u78 78),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1186,Z6242,Z1186,Z1186⟩,(R u106 Z2178 106),Z3299⟩,⟨⟨(R u103 Z345 103),(R (R Z5017 u36 36) u56 56),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1396,Z6560,Z1396,Z1396⟩,Z2329,Z3642⟩,⟨⟨Z574,(R (R Z5188 u56 56) u78 78),Z574,Z574⟩,⟨(R u93 Z1527 93),Z7092,(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u113 Z2615 113),(R Z4036 u56 56)⟩,⟨⟨(R Z985 u84 84),Z5802,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1848,(R Z7538 u64 64),Z1848,Z1848⟩,(R u106 Z2992 106),(R Z4406 u56 56)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4843,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1254,(R Z6372 u104 104),Z1254,Z1254⟩,Z2211,Z3352⟩,⟨⟨Z380,(R Z5097 u78 78),Z380,Z380⟩,⟨Z1425,Z6682,Z1425,Z1425⟩,(R u45 (R u15 Z2386 15) 45),Z3729⟩,⟨⟨(R Z614 u80 80),Z5502,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u29 Z1568 29),Z7224,(R u29 Z1568 29),(R u29 Z1568 29)⟩,Z2764,(R Z4106 u56 56)⟩,⟨⟨(R u52 (R u20 Z1004 20) 52),Z5980,(R u52 (R u20 Z1004 20) 52),(R u52 (R u20 Z1004 20) 52)⟩,⟨Z1934,Z7586,Z1934,Z1934⟩,(R Z3050 u124 124),Z4496⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4616,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1111,(R Z6054 u88 88),Z1111,Z1111⟩,⟨(R u103 Z2023 103),Z7715,(R u103 Z2023 103),(R u103 Z2023 103)⟩,(R Z3182 u64 64)⟩,⟨⟨Z244,(R Z4908 u78 78),Z244,Z244⟩,⟨Z1337,(R Z6447 u64 64),Z1337,Z1337⟩,(R u106 Z2272 106),Z3540⟩,⟨⟨(R u106 Z500 106),(R Z5132 u78 78),(R u106 Z500 106),(R u106 Z500 106)⟩,⟨(R u29 (R Z1483 u13 13) 29),(R Z6826 u88 88),(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,(R (R Z2486 u80 80) u104 104),Z3868⟩,⟨⟨(R u16 Z789 16),(R (R Z5613 u36 36) u56 56),(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z7493 u104 104),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u103 Z2821 103),(R Z4170 u78 78)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4730,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1144 u88 88),(R Z6122 u88 88),(R Z1144 u88 88),(R Z1144 u88 88)⟩,(R u109 (R u106 Z2116 106) 109),Z3244⟩,⟨⟨(R Z297 u78 78),(R Z4987 u56 56),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1370,(R Z6488 u88 88),Z1370,Z1370⟩,(R u109 Z2316 109),Z3596⟩,⟨⟨Z558,(R (R Z5156 u36 36) u78 78),Z558,Z558⟩,⟨(R u93 Z1499 93),(R Z6977 u88 88),(R u93 Z1499 93),(R u93 Z1499 93)⟩,(R u113 Z2519 113),(R Z3978 u78 78)⟩,⟨⟨(R Z930 u84 84),Z5738,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1765,Z7515,Z1765,Z1765⟩,(R u113 Z2921 113),Z4336⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4764 u56 56) u78 78),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1195 u88 88),Z6288,(R Z1195 u88 88),(R Z1195 u88 88)⟩,(R u106 Z2183 106),Z3306⟩,⟨⟨Z360,Z5027,Z360,Z360⟩,⟨Z1409,(R Z6610 u104 104),Z1409,Z1409⟩,(R u45 Z2337 45),Z3651⟩,⟨⟨(R u16 Z583 16),Z5449,(R u16 Z583 16),(R u16 Z583 16)⟩,⟨(R u93 Z1533 93),(R (R Z7110 u88 88) u104 104),(R u93 Z1533 93),(R u93 Z1533 93)⟩,(R u49 Z2682 49),(R Z4052 u78 78)⟩,⟨⟨(R u20 Z991 20),(R Z5853 u56 56),(R u20 Z991 20),(R u20 Z991 20)⟩,⟨(R Z1866 u104 104),(R (R Z7545 u64 64) u104 104),(R Z1866 u104 104),(R Z1866 u104 104)⟩,(R u60 Z3006 60),Z4426⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4854,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u93 Z1281 93),Z6394,(R u93 Z1281 93),(R u93 Z1281 93)⟩,Z2223,Z3386⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),(R (R Z5105 u36 36) u78 78),(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨(R u60 Z1429 60),Z6768,(R u60 Z1429 60),(R u60 Z1429 60)⟩,(R u109 Z2409 109),Z3739⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5516,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1583 93),(R Z7308 u88 88),(R u93 Z1583 93),(R u93 Z1583 93)⟩,Z2774,(R Z4130 u78 78)⟩,⟨⟨(R u52 (R u20 Z1009 20) 52),Z5990,(R u52 (R u20 Z1009 20) 52),(R u52 (R u20 Z1009 20) 52)⟩,⟨Z1943,Z7630,Z1943,Z1943⟩,(R u60 (R u52 Z3061 52) 60),(R Z4515 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4694 u56 56),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1118,Z6064,Z1118,Z1118⟩,⟨(R (R u103 Z2027 103) u104 104),(R Z7731 u64 64),(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,Z3198⟩,⟨⟨Z263,(R Z4912 u78 78),Z263,Z263⟩,⟨Z1348,(R Z6456 u88 88),Z1348,Z1348⟩,(R u106 Z2279 106),Z3568⟩,⟨⟨Z512,(R Z5137 u78 78),Z512,Z512⟩,⟨(R u93 Z1487 93),Z6881,(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u113 Z2507 113),Z3876⟩,⟨⟨(R u16 Z795 16),Z5645,(R u16 Z795 16),(R u16 Z795 16)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z7500 u64 64),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u103 Z2830 103),(R (R Z4175 u56 56) u78 78)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4745,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1154,Z6150,Z1154,Z1154⟩,(R u106 Z2166 106),Z3259⟩,⟨⟨(R u15 Z308 15),Z5001,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1382,(R Z6504 u104 104),Z1382,Z1382⟩,(R u109 Z2320 109),Z3616⟩,⟨⟨(R Z563 u79 79),(R Z5163 u78 78),(R Z563 u79 79),(R Z563 u79 79)⟩,⟨(R u29 Z1503 29),Z7029,(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R u113 Z2555 113),Z3994⟩,⟨⟨Z934,(R (R Z5757 u36 36) u56 56),Z934,Z934⟩,⟨(R (R Z1789 u36 36) u51 51),(R Z7521 u64 64),(R (R Z1789 u36 36) u51 51),(R (R Z1789 u36 36) u51 51)⟩,Z2942,Z4366⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4807,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1199 u88 88),(R Z6354 u88 88),(R Z1199 u88 88),(R Z1199 u88 88)⟩,(R u106 Z2187 106),(R Z3313 u124 124)⟩,⟨⟨(R u16 Z364 16),Z5049,(R u16 Z364 16),(R u16 Z364 16)⟩,⟨(R u20 Z1415 20),(R Z6624 u104 104),(R u20 Z1415 20),(R u20 Z1415 20)⟩,(R u109 Z2357 109),Z3703⟩,⟨⟨Z600,(R (R Z5469 u36 36) u56 56),Z600,Z600⟩,⟨(R u29 Z1554 29),Z7155,(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u113 Z2719 113),Z4074⟩,⟨⟨(R u20 Z995 20),(R Z5865 u56 56),(R u20 Z995 20),(R u20 Z995 20)⟩,⟨(R (R Z1870 u104 104) u116 116),Z7564,(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,Z3038,Z4451⟩⟩,⟨⟨⟨Z180,Z4871,Z180,Z180⟩,⟨(R u93 Z1293 93),Z6408,(R u93 Z1293 93),(R u93 Z1293 93)⟩,Z2235,Z3452⟩,⟨⟨(R u65 Z434 65),(R (R Z5111 u56 56) u78 78),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1442,Z6799,Z1442,Z1442⟩,(R u109 Z2420 109),Z3763⟩,⟨⟨(R u15 (R Z750 u13 13) 15),(R (R Z5547 u36 36) u56 56),(R u15 (R Z750 u13 13) 15),(R u15 (R Z750 u13 13) 15)⟩,⟨Z1606,Z7313,Z1606,Z1606⟩,Z2781,(R Z4142 u78 78)⟩,⟨⟨(R u29 Z1051 29),(R Z6000 u104 104),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1967,(R Z7636 u88 88),Z1967,Z1967⟩,(R u60 Z3068 60),Z4536⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4702,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1127,Z6082,Z1127,Z1127⟩,⟨(R (R (R Z2051 u36 36) u39 39) u56 56),(R (R Z7816 u64 64) u104 104),(R (R (R Z2051 u36 36) u39 39) u56 56),(R (R (R Z2051 u36 36) u39 39) u56 56)⟩,Z3207⟩,⟨⟨Z277,(R Z4919 u78 78),Z277,Z277⟩,⟨Z1355,(R (R Z6464 u88 88) u104 104),Z1355,Z1355⟩,(R Z2293 u124 124),Z3575⟩,⟨⟨(R u15 Z531 15),(R Z5143 u78 78),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u93 Z1491 93),(R Z6893 u104 104),(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R u113 Z2511 113),Z3880⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5668 u36 36) u56 56),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1735 u36 36) u50 50),(R (R Z7504 u88 88) u104 104),(R (R Z1735 u36 36) u50 50),(R (R Z1735 u36 36) u50 50)⟩,Z2835,(R Z4187 u78 78)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4754 u78 78),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1169,(R Z6186 u88 88),Z1169,Z1169⟩,(R u106 Z2174 106),Z3292⟩,⟨⟨Z332,Z5010,Z332,Z332⟩,⟨Z1388,Z6536,Z1388,Z1388⟩,(R u109 Z2324 109),Z3633⟩,⟨⟨Z567,(R Z5182 u78 78),Z567,Z567⟩,⟨(R u29 Z1507 29),Z7084,(R u29 Z1507 29),(R u29 Z1507 29)⟩,(R Z2574 u116 116),Z4016⟩,⟨⟨Z979,(R Z5782 u36 36),Z979,Z979⟩,⟨(R u103 Z1808 103),(R Z7531 u104 104),(R u103 Z1808 103),(R u103 Z1808 103)⟩,(R u106 Z2978 106),Z4378⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4821,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u20 Z1206 20),Z6362,(R u20 Z1206 20),(R u20 Z1206 20)⟩,Z2198,Z3333⟩,⟨⟨Z369,(R Z5091 u78 78),Z369,Z369⟩,⟨(R u60 Z1420 60),Z6644,(R u60 Z1420 60),(R u60 Z1420 60)⟩,(R u109 Z2363 109),Z3722⟩,⟨⟨Z607,Z5494,Z607,Z607⟩,⟨(R u29 Z1564 29),Z7202,(R u29 Z1564 29),(R u29 Z1564 29)⟩,Z2754,Z4099⟩,⟨⟨(R u20 Z1000 20),Z5958,(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R Z7570 u88 88) u104 104),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,(R Z3046 u124 124),Z4466⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4893,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1315,(R Z6418 u104 104),Z1315,Z1315⟩,Z2241,Z3463⟩,⟨⟨Z459,(R (R Z5117 u36 36) u78 78),Z459,Z459⟩,⟨(R (R Z1463 u84 84) u124 124),(R Z6806 u88 88),(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,(R u16 Z2453 16),Z3823⟩,⟨⟨(R u16 (R u15 Z781 15) 16),(R Z5555 u56 56),(R u16 (R u15 Z781 15) 16),(R u16 (R u15 Z781 15) 16)⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z7332 u88 88),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,Z2787,(R Z4148 u78 78)⟩,⟨⟨(R u93 Z1083 93),Z6016,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1971 u104 104),(R (R Z7662 u88 88) u104 104),(R Z1971 u104 104),(R Z1971 u104 104)⟩,(R u45 (R u29 Z3121 29) 45),(R Z4555 u36 36)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4599,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1105,Z6046,Z1105,Z1105⟩,⟨(R u103 Z2016 103),(R (R Z7686 u64 64) u88 88),(R u103 Z2016 103),(R u103 Z2016 103)⟩,Z3158⟩,⟨⟨(R u65 Z221 65),(R Z4900 u56 56),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1330,Z6436,Z1330,Z1330⟩,(R (R Z2264 u36 36) u42 42),Z3530⟩,⟨⟨(R u106 Z489 106),(R Z5127 u78 78),(R u106 Z489 106),(R u106 Z489 106)⟩,⟨(R u29 Z1470 29),Z6816,(R u29 Z1470 29),(R u29 Z1470 29)⟩,(R (R Z2483 u80 80) u104 104),Z3860⟩,⟨⟨(R u16 (R u15 Z786 15) 16),Z5593,(R u16 (R u15 Z786 15) 16),(R u16 (R u15 Z786 15) 16)⟩,⟨(R (R Z1658 u80 80) u88 88),Z7490,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,Z2818,(R Z4156 u78 78)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4708,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1141,Z6116,Z1141,Z1141⟩,⟨(R Z2107 u42 42),(R Z7852 u64 64),(R Z2107 u42 42),(R Z2107 u42 42)⟩,(R Z3235 u64 64)⟩,⟨⟨Z292,Z4974,Z292,Z292⟩,⟨Z1360,(R Z6482 u88 88),Z1360,Z1360⟩,(R u109 Z2313 109),Z3591⟩,⟨⟨Z547,(R (R Z5152 u36 36) u78 78),Z547,Z547⟩,⟨(R u93 Z1496 93),Z6960,(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R u113 Z2516 113),Z3885⟩,⟨⟨Z926,Z5701,Z926,Z926⟩,⟨(R u106 Z1755 106),Z7512,(R u106 Z1755 106),(R u106 Z1755 106)⟩,(R (R Z2890 u88 88) u104 104),Z4326⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4759 u78 78),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1187,(R Z6246 u88 88),Z1187,Z1187⟩,(R u106 Z2179 106),Z3300⟩,⟨⟨(R Z347 u79 79),(R Z5020 u36 36),(R Z347 u79 79),(R Z347 u79 79)⟩,⟨Z1406,Z6564,Z1406,Z1406⟩,(R u45 Z2331 45),Z3644⟩,⟨⟨(R u16 Z576 16),(R (R Z5189 u56 56) u78 78),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u93 Z1528 93),Z7093,(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u113 Z2616 113),Z4042⟩,⟨⟨(R Z986 u84 84),(R Z5807 u56 56),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1853,(R Z7539 u104 104),Z1853,Z1853⟩,(R Z2994 u124 124),Z4414⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4844,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u29 Z1255 29),Z6374,(R u29 Z1255 29),(R u29 Z1255 29)⟩,Z2212,Z3359⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R (R Z5098 u56 56) u78 78),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R u60 Z1426 60),Z6684,(R u60 Z1426 60),(R u60 Z1426 60)⟩,(R u45 Z2394 45),Z3733⟩,⟨⟨(R Z616 u80 80),(R Z5504 u56 56),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u29 (R u15 Z1569 15) 29),(R Z7235 u88 88),(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,Z2771,Z4114⟩,⟨⟨(R u52 (R u20 Z1005 20) 52),(R Z5982 u88 88),(R u52 (R u20 Z1005 20) 52),(R u52 (R u20 Z1005 20) 52)⟩,⟨Z1936,(R (R Z7611 u64 64) u104 104),Z1936,Z1936⟩,(R u60 (R u52 Z3054 52) 60),(R Z4498 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4620,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1114,(R Z6056 u88 88),Z1114,Z1114⟩,⟨(R (R u103 Z2024 103) u104 104),Z7716,(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,Z3183⟩,⟨⟨Z247,(R Z4909 u78 78),Z247,Z247⟩,⟨Z1344,(R Z6450 u88 88),Z1344,Z1344⟩,Z2273,Z3563⟩,⟨⟨(R u106 Z501 106),(R Z5133 u78 78),(R u106 Z501 106),(R u106 Z501 106)⟩,⟨(R u93 Z1484 93),(R (R Z6828 u64 64) u88 88),(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R (R Z2487 u80 80) u104 104),Z3873⟩,⟨⟨(R u16 Z791 16),Z5620,(R u16 Z791 16),(R u16 Z791 16)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z7494,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,Z2822,(R Z4171 u78 78)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4732,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1145 u88 88),(R Z6124 u88 88),(R Z1145 u88 88),(R Z1145 u88 88)⟩,(R u109 Z2122 109),Z3245⟩,⟨⟨(R Z298 u78 78),(R Z4992 u36 36),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1376,Z6494,Z1376,Z1376⟩,(R u109 Z2317 109),Z3613⟩,⟨⟨(R Z559 u79 79),(R Z5159 u78 78),(R Z559 u79 79),(R Z559 u79 79)⟩,⟨Z1500,(R Z6979 u88 88),Z1500,Z1500⟩,(R u113 Z2521 113),(R Z3979 u78 78)⟩,⟨⟨(R Z931 u84 84),(R Z5743 u56 56),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R (R (R Z1786 u36 36) u39 39) u51 51),Z7517,(R (R (R Z1786 u36 36) u39 39) u51 51),(R (R (R Z1786 u36 36) u39 39) u51 51)⟩,(R u113 Z2927 113),Z4350⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4766 u78 78),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1196 u88 88),(R Z6291 u64 64),(R Z1196 u88 88),(R Z1196 u88 88)⟩,(R u106 Z2184 106),Z3310⟩,⟨⟨(R u16 Z361 16),Z5042,(R u16 Z361 16),(R u16 Z361 16)⟩,⟨Z1412,(R Z6618 u104 104),Z1412,Z1412⟩,(R u45 Z2338 45),Z3689⟩,⟨⟨Z589,Z5459,Z589,Z589⟩,⟨(R u93 Z1535 93),Z7121,(R u93 Z1535 93),(R u93 Z1535 93)⟩,(R u113 Z2708 113),Z4062⟩,⟨⟨(R u20 Z992 20),Z5855,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R (R Z1867 u104 104) u116 116),Z7550,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,(R u60 Z3009 60),(R Z4430 u36 36)⟩⟩,⟨⟨⟨Z172,(R Z4855 u56 56),Z172,Z172⟩,⟨(R u93 Z1286 93),(R Z6399 u64 64),(R u93 Z1286 93),(R u93 Z1286 93)⟩,Z2224,Z3427⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),(R Z5106 u78 78),(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨(R u60 (R u20 Z1431 20) 60),Z6793,(R u60 (R u20 Z1431 20) 60),(R u60 (R u20 Z1431 20) 60)⟩,(R u109 (R u103 Z2410 103) 109),Z3756⟩,⟨⟨(R u16 Z682 16),Z5527,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u93 Z1590 93),Z7309,(R u93 Z1590 93),(R u93 Z1590 93)⟩,Z2775,(R Z4134 u78 78)⟩,⟨⟨Z1042,Z5992,Z1042,Z1042⟩,⟨Z1956,(R Z7631 u64 64),Z1956,Z1956⟩,(R u60 Z3062 60),Z4530⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4695 u56 56),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1119,Z6066,Z1119,Z1119⟩,⟨(R (R u103 Z2028 103) u104 104),Z7761,(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,Z3199⟩,⟨⟨Z267,(R Z4915 u78 78),Z267,Z267⟩,⟨Z1349,(R Z6458 u88 88),Z1349,Z1349⟩,(R u106 Z2281 106),Z3569⟩,⟨⟨(R u15 Z518 15),(R (R Z5138 u36 36) u78 78),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u93 Z1488 93),(R Z6883 u64 64),(R u93 Z1488 93),(R u93 Z1488 93)⟩,(R u113 Z2508 113),Z3877⟩,⟨⟨(R u16 Z797 16),Z5646,(R u16 Z797 16),(R u16 Z797 16)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z7501 u88 88),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,Z2831,(R (R Z4176 u56 56) u78 78)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4746,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1155,Z6158,Z1155,Z1155⟩,(R u106 Z2170 106),Z3260⟩,⟨⟨(R Z323 u39 39),(R Z5002 u36 36),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1383,Z6508,Z1383,Z1383⟩,(R u109 Z2321 109),Z3619⟩,⟨⟨(R Z564 u79 79),(R Z5164 u78 78),(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R u29 Z1504 29),Z7054,(R u29 Z1504 29),(R u29 Z1504 29)⟩,(R u113 Z2556 113),Z3998⟩,⟨⟨Z936,(R Z5774 u36 36),Z936,Z936⟩,⟨(R u103 Z1796 103),Z7522,(R u103 Z1796 103),(R u103 Z1796 103)⟩,Z2946,Z4368⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4808,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u20 Z1202 20),(R Z6355 u88 88),(R u20 Z1202 20),(R u20 Z1202 20)⟩,(R u106 Z2188 106),(R Z3315 u124 124)⟩,⟨⟨Z366,Z5050,Z366,Z366⟩,⟨Z1416,(R (R Z6626 u64 64) u104 104),Z1416,Z1416⟩,(R u109 Z2358 109),Z3716⟩,⟨⟨Z601,Z5475,Z601,Z601⟩,⟨(R u29 Z1555 29),Z7156,(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u113 Z2720 113),Z4078⟩,⟨⟨(R u52 (R u20 Z996 20) 52),Z5868,(R u52 (R u20 Z996 20) 52),(R u52 (R u20 Z996 20) 52)⟩,⟨(R u109 (R u103 Z1899 103) 109),(R Z7565 u64 64),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,Z3042,Z4452⟩⟩,⟨⟨⟨Z182,Z4889,Z182,Z182⟩,⟨(R u93 Z1299 93),Z6410,(R u93 Z1299 93),(R u93 Z1299 93)⟩,Z2236,Z3456⟩,⟨⟨(R u65 Z440 65),(R Z5114 u78 78),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1445,Z6803,Z1445,Z1445⟩,(R u109 (R u103 Z2422 103) 109),Z3771⟩,⟨⟨(R u16 (R u15 Z778 15) 16),(R Z5549 u36 36),(R u16 (R u15 Z778 15) 16),(R u16 (R u15 Z778 15) 16)⟩,⟨(R Z1628 u64 64),Z7318,(R Z1628 u64 64),(R Z1628 u64 64)⟩,Z2782,(R Z4143 u78 78)⟩,⟨⟨(R u93 Z1070 93),Z6004,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1968,(R Z7640 u88 88),Z1968,Z1968⟩,(R u60 (R u52 Z3072 52) 60),(R Z4538 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4703,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1128,Z6086,Z1128,Z1128⟩,⟨(R (R (R Z2053 u36 36) u39 39) u56 56),(R (R Z7817 u64 64) u104 104),(R (R (R Z2053 u36 36) u39 39) u56 56),(R (R (R Z2053 u36 36) u39 39) u56 56)⟩,Z3208⟩,⟨⟨Z283,(R Z4920 u78 78),Z283,Z283⟩,⟨Z1356,(R Z6466 u88 88),Z1356,Z1356⟩,(R u45 Z2297 45),Z3577⟩,⟨⟨Z536,(R (R Z5144 u56 56) u78 78),Z536,Z536⟩,⟨(R u93 Z1492 93),(R Z6947 u88 88),(R u93 Z1492 93),(R u93 Z1492 93)⟩,(R u113 Z2512 113),Z3881⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5675,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R (R Z1736 u36 36) u42 42) u50 50),(R Z7505 u88 88),(R (R (R Z1736 u36 36) u42 42) u50 50),(R (R (R Z1736 u36 36) u42 42) u50 50)⟩,Z2868,Z4314⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4755 u78 78),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1170,Z6214,Z1170,Z1170⟩,(R u106 Z2175 106),Z3293⟩,⟨⟨(R u103 Z333 103),Z5011,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1391,(R Z6538 u104 104),Z1391,Z1391⟩,(R u109 Z2325 109),Z3635⟩,⟨⟨Z569,(R (R Z5183 u56 56) u78 78),Z569,Z569⟩,⟨(R u29 Z1508 29),Z7086,(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u113 Z2612 113),Z4031⟩,⟨⟨Z980,(R (R Z5784 u36 36) u56 56),Z980,Z980⟩,⟨(R u103 Z1809 103),Z7532,(R u103 Z1809 103),(R u103 Z1809 103)⟩,(R u106 Z2982 106),Z4402⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4822 u56 56),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u20 Z1207 20),Z6366,(R u20 Z1207 20),(R u20 Z1207 20)⟩,Z2199,Z3337⟩,⟨⟨(R u16 Z370 16),(R (R Z5092 u36 36) u78 78),(R u16 Z370 16),(R u16 Z370 16)⟩,⟨(R u60 (R u20 Z1422 20) 60),Z6648,(R u60 (R u20 Z1422 20) 60),(R u60 (R u20 Z1422 20) 60)⟩,Z2382,Z3724⟩,⟨⟨Z611,(R Z5495 u56 56),Z611,Z611⟩,⟨(R u29 (R u15 Z1565 15) 29),(R Z7203 u88 88),(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,(R (R Z2757 u50 50) u56 56),Z4101⟩,⟨⟨(R u20 Z1001 20),Z5966,(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z7575 u88 88),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,(R Z3047 u124 124),Z4470⟩⟩,⟨⟨⟨(R Z191 u84 84),(R Z4894 u56 56),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1316,(R Z6420 u104 104),Z1316,Z1316⟩,Z2242,Z3465⟩,⟨⟨Z465,(R Z5121 u78 78),Z465,Z465⟩,⟨(R (R Z1464 u84 84) u124 124),Z6807,(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,(R Z2456 u64 64),Z3830⟩,⟨⟨(R u16 (R u15 Z782 15) 16),Z5572,(R u16 (R u15 Z782 15) 16),(R u16 (R u15 Z782 15) 16)⟩,⟨(R Z1654 u88 88),(R Z7341 u88 88),(R Z1654 u88 88),(R Z1654 u88 88)⟩,Z2802,(R (R Z4150 u36 36) u78 78)⟩,⟨⟨Z1091,Z6020,Z1091,Z1091⟩,⟨(R Z1972 u104 104),(R (R (R Z7666 u64 64) u88 88) u104 104),(R Z1972 u104 104),(R Z1972 u104 104)⟩,(R u109 (R u93 Z3141 93) 109),(R Z4556 u36 36)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4603,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1107,Z6050,Z1107,Z1107⟩,⟨(R u103 Z2021 103),(R (R Z7687 u64 64) u88 88),(R u103 Z2021 103),(R u103 Z2021 103)⟩,(R Z3180 u64 64)⟩,⟨⟨(R u65 Z226 65),(R Z4906 u78 78),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1333,Z6438,Z1333,Z1333⟩,(R u106 Z2269 106),Z3531⟩,⟨⟨(R u106 Z495 106),(R (R Z5128 u36 36) u78 78),(R u106 Z495 106),(R u106 Z495 106)⟩,⟨(R u29 Z1473 29),(R Z6817 u64 64),(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R Z2484 u80 80),Z3861⟩,⟨⟨(R u16 (R u15 Z787 15) 16),Z5603,(R u16 (R u15 Z787 15) 16),(R u16 (R u15 Z787 15) 16)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z7491,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u103 Z2819 103),(R Z4167 u78 78)⟩⟩,⟨⟨⟨Z35,(R Z4714 u56 56),Z35,Z35⟩,⟨(R Z1142 u88 88),Z6118,(R Z1142 u88 88),(R Z1142 u88 88)⟩,(R u109 (R u106 Z2110 106) 109),Z3237⟩,⟨⟨(R Z294 u78 78),(R Z4975 u56 56),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1368,(R Z6484 u88 88),Z1368,Z1368⟩,(R u109 Z2314 109),Z3593⟩,⟨⟨Z548,(R (R (R Z5153 u36 36) u56 56) u78 78),Z548,Z548⟩,⟨(R u93 Z1497 93),(R Z6963 u104 104),(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R u113 Z2517 113),Z3886⟩,⟨⟨Z927,(R Z5712 u36 36),Z927,Z927⟩,⟨(R u106 Z1756 106),Z7513,(R u106 Z1756 106),(R u106 Z1756 106)⟩,(R (R (R Z2891 u88 88) u104 104) u116 116),(R Z4330 u36 36)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4762 u78 78),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1192,Z6250,Z1192,Z1192⟩,(R u106 Z2180 106),Z3304⟩,⟨⟨Z353,Z5023,Z353,Z353⟩,⟨Z1407,(R Z6572 u104 104),Z1407,Z1407⟩,(R u45 Z2332 45),Z3645⟩,⟨⟨(R u16 Z578 16),Z5426,(R u16 Z578 16),(R u16 Z578 16)⟩,⟨(R u93 Z1530 93),(R Z7094 u64 64),(R u93 Z1530 93),(R u93 Z1530 93)⟩,(R u113 Z2617 113),(R Z4050 u78 78)⟩,⟨⟨Z988,Z5809,Z988,Z988⟩,⟨Z1859,(R Z7543 u104 104),Z1859,Z1859⟩,Z2999,Z4418⟩⟩,⟨⟨⟨Z139,(R Z4845 u56 56),Z139,Z139⟩,⟨(R u29 Z1261 29),Z6382,(R u29 Z1261 29),(R u29 Z1261 29)⟩,Z2214,Z3375⟩,⟨⟨(R (R Z401 u80 80) u104 104),(R Z5102 u78 78),(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨(R u20 Z1427 20),Z6704,(R u20 Z1427 20),(R u20 Z1427 20)⟩,(R u45 (R u15 Z2395 15) 45),Z3735⟩,⟨⟨(R Z617 u80 80),(R Z5505 u56 56),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u93 Z1580 93),(R Z7291 u64 64),(R u93 Z1580 93),(R u93 Z1580 93)⟩,Z2772,Z4118⟩,⟨⟨(R u52 (R u20 Z1007 20) 52),(R Z5984 u88 88),(R u52 (R u20 Z1007 20) 52),(R u52 (R u20 Z1007 20) 52)⟩,⟨Z1937,Z7616,Z1937,Z1937⟩,(R u60 Z3055 60),Z4506⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4675,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1116,Z6059,Z1116,Z1116⟩,⟨(R (R u103 Z2025 103) u104 104),Z7725,(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,Z3195⟩,⟨⟨Z261,(R Z4910 u78 78),Z261,Z261⟩,⟨Z1346,(R Z6452 u88 88),Z1346,Z1346⟩,Z2275,Z3564⟩,⟨⟨(R u106 Z505 106),(R (R Z5134 u56 56) u78 78),(R u106 Z505 106),(R u106 Z505 106)⟩,⟨(R u93 Z1485 93),Z6837,(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R (R (R u49 Z2505 49) u50 50) u51 51),Z3874⟩,⟨⟨(R u16 Z792 16),Z5638,(R u16 Z792 16),(R u16 Z792 16)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z7498,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u103 Z2823 103),(R Z4172 u78 78)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4733 u78 78),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1147 u88 88),Z6126,(R Z1147 u88 88),(R Z1147 u88 88)⟩,(R u106 Z2164 106),Z3246⟩,⟨⟨(R Z299 u78 78),Z4997,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1380,Z6496,Z1380,Z1380⟩,(R u109 Z2318 109),Z3614⟩,⟨⟨(R Z560 u79 79),(R Z5160 u78 78),(R Z560 u79 79),(R Z560 u79 79)⟩,⟨(R u29 Z1501 29),(R (R Z6981 u64 64) u88 88),(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u113 Z2553 113),(R Z3980 u78 78)⟩,⟨⟨(R Z932 u84 84),Z5745,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R (R Z1787 u36 36) u39 39),Z7519,(R (R Z1787 u36 36) u39 39),(R (R Z1787 u36 36) u39 39)⟩,(R u113 Z2933 113),Z4352⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4767 u78 78),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1197 u88 88),Z6350,(R Z1197 u88 88),(R Z1197 u88 88)⟩,(R u106 Z2185 106),(R Z3311 u124 124)⟩,⟨⟨(R u16 Z362 16),(R Z5043 u56 56),(R u16 Z362 16),(R u16 Z362 16)⟩,⟨Z1413,(R Z6620 u104 104),Z1413,Z1413⟩,(R u45 Z2339 45),Z3690⟩,⟨⟨Z594,(R Z5464 u36 36),Z594,Z594⟩,⟨(R Z1552 u78 78),Z7125,(R Z1552 u78 78),(R Z1552 u78 78)⟩,(R u113 Z2713 113),Z4066⟩,⟨⟨(R u52 (R u20 Z993 20) 52),Z5856,(R u52 (R u20 Z993 20) 52),(R u52 (R u20 Z993 20) 52)⟩,⟨(R Z1868 u116 116),(R Z7551 u64 64),(R Z1868 u116 116),(R Z1868 u116 116)⟩,Z3018,Z4434⟩⟩,⟨⟨⟨Z174,(R Z4863 u36 36),Z174,Z174⟩,⟨(R u93 Z1287 93),(R Z6402 u88 88),(R u93 Z1287 93),(R u93 Z1287 93)⟩,Z2225,Z3437⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),(R Z5109 u78 78),(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨(R u60 (R u20 Z1433 20) 60),(R Z6794 u88 88),(R u60 (R u20 Z1433 20) 60),(R u60 (R u20 Z1433 20) 60)⟩,(R u109 Z2411 109),Z3758⟩,⟨⟨(R Z696 u13 13),Z5537,(R Z696 u13 13),(R Z696 u13 13)⟩,⟨(R u93 Z1592 93),Z7310,(R u93 Z1592 93),(R u93 Z1592 93)⟩,Z2776,(R Z4138 u78 78)⟩,⟨⟨(R u29 Z1044 29),Z5996,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1957,(R Z7634 u88 88),Z1957,Z1957⟩,(R u60 (R u52 Z3066 52) 60),Z4534⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4696 u56 56),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1120,(R Z6070 u104 104),Z1120,Z1120⟩,⟨(R u103 Z2029 103),(R (R Z7775 u64 64) u104 104),(R u103 Z2029 103),(R u103 Z2029 103)⟩,Z3205⟩,⟨⟨Z269,(R Z4916 u78 78),Z269,Z269⟩,⟨Z1353,(R Z6460 u88 88),Z1353,Z1353⟩,(R u106 Z2283 106),Z3572⟩,⟨⟨(R u15 Z519 15),(R Z5139 u78 78),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u93 Z1489 93),Z6887,(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u113 Z2509 113),Z3878⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5658,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1712,(R Z7502 u88 88),Z1712,Z1712⟩,(R u103 Z2832 103),(R Z4182 u78 78)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4747 u56 56),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1158,Z6178,Z1158,Z1158⟩,(R u106 Z2171 106),Z3261⟩,⟨⟨Z329,Z5007,Z329,Z329⟩,⟨Z1384,Z6528,Z1384,Z1384⟩,(R u109 Z2322 109),Z3620⟩,⟨⟨Z565,(R Z5178 u78 78),Z565,Z565⟩,⟨(R u29 Z1505 29),Z7082,(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u113 Z2557 113),Z4006⟩,⟨⟨(R u20 Z941 20),(R (R Z5779 u36 36) u56 56),(R u20 Z941 20),(R u20 Z941 20)⟩,⟨(R u103 Z1797 103),(R Z7523 u104 104),(R u103 Z1797 103),(R u103 Z1797 103)⟩,(R u60 Z2950 60),Z4370⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4809 u56 56),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1203,(R Z6356 u88 88),Z1203,Z1203⟩,Z2189,(R Z3316 u124 124)⟩,⟨⟨(R u16 Z367 16),(R Z5052 u56 56),(R u16 Z367 16),(R u16 Z367 16)⟩,⟨(R u60 Z1417 60),(R (R Z6628 u64 64) u104 104),(R u60 Z1417 60),(R u60 Z1417 60)⟩,(R u109 (R u106 Z2360 106) 109),Z3718⟩,⟨⟨Z605,Z5476,Z605,Z605⟩,⟨(R u29 (R u15 Z1556 15) 29),Z7174,(R u29 (R u15 Z1556 15) 29),(R u29 (R u15 Z1556 15) 29)⟩,Z2731,Z4080⟩,⟨⟨(R u52 (R u20 Z998 20) 52),(R Z5871 u56 56),(R u52 (R u20 Z998 20) 52),(R u52 (R u20 Z998 20) 52)⟩,⟨(R u109 Z1905 109),(R Z7566 u64 64),(R u109 Z1905 109),(R u109 Z1905 109)⟩,Z3043,(R Z4454 u56 56)⟩⟩,⟨⟨⟨Z185,(R Z4890 u56 56),Z185,Z185⟩,⟨Z1304,Z6412,Z1304,Z1304⟩,Z2237,Z3458⟩,⟨⟨(R u65 Z447 65),(R Z5115 u78 78),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1451,Z6804,Z1451,Z1451⟩,Z2435,Z3774⟩,⟨⟨(R u16 (R u15 Z779 15) 16),(R Z5550 u36 36),(R u16 (R u15 Z779 15) 16),(R u16 (R u15 Z779 15) 16)⟩,⟨Z1639,(R Z7320 u88 88),Z1639,Z1639⟩,Z2783,(R Z4146 u78 78)⟩,⟨⟨(R u93 Z1076 93),Z6010,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1969,(R Z7641 u88 88),Z1969,Z1969⟩,(R (R u60 Z3075 60) u64 64),Z4546⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4704,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1131,Z6092,Z1131,Z1131⟩,⟨(R (R (R Z2055 u36 36) u39 39) u56 56),Z7825,(R (R (R Z2055 u36 36) u39 39) u56 56),(R (R (R Z2055 u36 36) u39 39) u56 56)⟩,Z3209⟩,⟨⟨Z285,Z4957,Z285,Z285⟩,⟨Z1357,(R Z6468 u88 88),Z1357,Z1357⟩,(R u45 Z2298 45),Z3578⟩,⟨⟨Z541,(R Z5146 u78 78),Z541,Z541⟩,⟨(R u93 Z1493 93),Z6948,(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u113 Z2513 113),Z3882⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5693,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u106 Z1749 106),(R Z7509 u88 88),(R u106 Z1749 106),(R u106 Z1749 106)⟩,(R (R Z2887 u104 104) u116 116),Z4316⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4756 u78 78),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1172,Z6218,Z1172,Z1172⟩,(R u106 Z2176 106),Z3294⟩,⟨⟨(R u103 Z336 103),(R Z5015 u36 36),(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1394,Z6550,Z1394,Z1394⟩,(R u109 Z2326 109),Z3639⟩,⟨⟨(R u16 Z570 16),(R Z5185 u78 78),(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u29 Z1509 29),(R Z7087 u104 104),(R u29 Z1509 29),(R u29 Z1509 29)⟩,(R u113 Z2613 113),Z4032⟩,⟨⟨(R Z983 u84 84),(R (R Z5785 u36 36) u56 56),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1815,Z7536,Z1815,Z1815⟩,(R u106 Z2989 106),Z4403⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4832,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u20 Z1212 20),Z6368,(R u20 Z1212 20),(R u20 Z1212 20)⟩,Z2209,Z3339⟩,⟨⟨(R u16 Z371 16),(R Z5093 u78 78),(R u16 Z371 16),(R u16 Z371 16)⟩,⟨(R u60 Z1423 60),(R Z6651 u64 64),(R u60 Z1423 60),(R u60 Z1423 60)⟩,(R u45 Z2383 45),Z3725⟩,⟨⟨(R Z612 u80 80),(R Z5499 u56 56),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u29 Z1566 29),(R Z7207 u104 104),(R u29 Z1566 29),(R u29 Z1566 29)⟩,Z2762,Z4103⟩,⟨⟨(R u52 (R u20 Z1002 20) 52),Z5974,(R u52 (R u20 Z1002 20) 52),(R u52 (R u20 Z1002 20) 52)⟩,⟨Z1924,(R Z7576 u88 88),Z1924,Z1924⟩,(R Z3048 u124 124),Z4494⟩⟩,⟨⟨⟨(R Z192 u84 84),Z4896,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1323,Z6422,Z1323,Z1323⟩,(R u60 Z2248 60),Z3506⟩,⟨⟨Z471,(R Z5122 u78 78),Z471,Z471⟩,⟨(R (R Z1465 u84 84) u124 124),(R Z6810 u104 104),(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,Z2467,Z3854⟩,⟨⟨(R u16 (R u15 Z783 15) 16),(R Z5577 u56 56),(R u16 (R u15 Z783 15) 16),(R u16 (R u15 Z783 15) 16)⟩,⟨(R Z1655 u80 80),(R (R Z7376 u64 64) u104 104),(R Z1655 u80 80),(R Z1655 u80 80)⟩,Z2815,(R (R Z4151 u36 36) u78 78)⟩,⟨⟨Z1095,Z6024,Z1095,Z1095⟩,⟨(R Z1974 u104 104),(R Z7671 u88 88),(R Z1974 u104 104),(R Z1974 u104 104)⟩,(R u109 (R u93 Z3147 93) 109),(R Z4571 u36 36)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21585 ok21585)
