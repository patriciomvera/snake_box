import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def s34602 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3391763) (lf 8560036930209727168534) (lf 286725)) (node (lf 1417261) (lf 138546787147828) (lf 1417261) (lf 1417261)) (node (lf 8560262142083443769480) (lf 94565516607532) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7986815079) (lf 138000521592844) (lf 7986815079) (lf 7986815079))) (node (node (lf 4899086345) (lf 3293511) (lf 8560226090190170095654) (lf 4899086345)) (node (lf 7717969971) (lf 1135019267223158860) (lf 7717969971) (lf 7717969971)) (node (lf 62128917192777) (lf 9298023799943902789678) (lf 62128917192777) (lf 62128917192777)) (node (lf 110016382146554406048989228) (lf 1130531063778312272) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 172051) (lf 3178869) (lf 129755526299716) (lf 172051)) (node (lf 4362575917) (lf 95661001654288) (lf 4362575917) (lf 4362575917)) (node (lf 135804116066455) (lf 1135043453861691444) (lf 135804116066455) (lf 135804116066455)) (node (lf 13724918087124272316468) (lf 1071957875511640072) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 30239724216359) (lf 139648916504592) (lf 30239724216359) (lf 30239724216359)) (node (lf 13758931077) (lf 1144052852273938448) (lf 13758931077) (lf 13758931077)) (node (lf 794719) (lf 9371909869724328706120) (lf 794719) (lf 794719)) (node (lf 1121531563521933528) (lf 127552744914956) (lf 1121531563521933528) (lf 1121531563521933528)))) (node (node (node (lf 7158066364012550996100) (lf 3326245) (lf 8707908120375079010326) (lf 7158066364012550996100)) (node (lf 130304007577765) (lf 1144014369366499382) (lf 130304007577765) (lf 130304007577765)) (node (lf 100344827939109294114947140) (lf 9150449846254446313516) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16577781959) (lf 101165002874900) (lf 16577781959) (lf 16577781959))) (node (node (lf 13624254603) (lf 3457359) (lf 13154779204) (lf 13624254603)) (node (lf 11437512784544503578662) (lf 1144031966183538774) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1728659) (lf 9371954891426951331886) (lf 1728659) (lf 1728659)) (node (lf 69826572574827) (lf 16846274670) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 14429642887) (lf 3416479) (lf 127557308317776) (lf 14429642887)) (node (lf 8523358271) (lf 7516618768) (lf 8523358271) (lf 8523358271)) (node (lf 8120901705) (lf 7896125297933001785398) (lf 8120901705) (lf 8120901705)) (node (lf 66528440279127) (lf 114358336749576) (lf 66528440279127) (lf 66528440279127))) (node (node (lf 6715398561535624495238) (lf 864785690951942188) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 44535120453701) (lf 1116985074618105896) (lf 44535120453701) (lf 44535120453701)) (node (lf 1585320401457315920) (lf 9150593979034708475980) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 14020088513050675216444) (lf 936845489046421518) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 11074117765) (lf 3457327) (lf 11812503588) (lf 11074117765)) (node (lf 11142328850567594852390) (lf 1135012667535679552) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 8707854109071898132676) (lf 963864885774172204) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 128108608430249) (lf 1130533259983028262) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 112711552835717) (lf 3318163) (lf 1071984266475061352) (lf 112711552835717)) (node (lf 9076626847213796245654) (lf 138551552344176) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14832672917) (lf 918839882200645684) (lf 14832672917) (lf 14832672917)) (node (lf 139654017663206) (lf 7674512142180183867400) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 1237135) (lf 94562496643088) (lf 130857722298476) (lf 1237135)) (node (lf 175926223028284) (lf 1008911876090232848) (lf 175926223028284) (lf 175926223028284)) (node (lf 1007709) (lf 7527172407557188288576) (lf 1007709) (lf 1007709)) (node (lf 136905775308983) (lf 792714907673067532) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 101716705222823) (lf 1135014320024813612) (lf 101716705222823) (lf 101716705222823)) (node (lf 57730333810761) (lf 9371846801737359360040) (lf 57730333810761) (lf 57730333810761)) (node (lf 1892547) (lf 9298276023513268551766) (lf 1892547) (lf 1892547)) (node (lf 1148555360443678910) (lf 7969732111551181389844) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 10134560903) (lf 3408193) (lf 8781695104366632828964) (lf 10134560903)) (node (lf 8781505959783715651726) (lf 1135017065582231619) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1712209) (lf 918829986595897390) (lf 1712209) (lf 1712209)) (node (lf 16040943787) (lf 1507451) (lf 16040943787) (lf 16040943787))) (node (node (lf 44531361898509) (lf 3309929) (lf 15839199340) (lf 44531361898509)) (node (lf 516139) (lf 92366493253648) (lf 516139) (lf 516139)) (node (lf 47834326425623) (lf 112157702848564) (lf 47834326425623) (lf 47834326425623)) (node (lf 7852679219) (lf 828753600028393480) (lf 7852679219) (lf 7852679219))) (node (node (lf 1351717) (lf 112155286855696) (lf 1351717) (lf 1351717)) (node (lf 1614019) (lf 1135019264605519888) (lf 1614019) (lf 1614019)) (node (lf 1126021967398977738) (lf 1008911877164236864) (lf 1126021967398977738) (lf 1126021967398977738)) (node (lf 66528440393817) (lf 11812306956) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 6789194545579406164104) (lf 112155286732835) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 128107668906183) (lf 1134999473396514856) (lf 128107668906183) (lf 128107668906183)) (node (lf 7852564549) (lf 1130494775062216712) (lf 7852564549) (lf 7852564549)) (node (lf 3178761) (lf 8560181044298291658772) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1204357) (lf 3522841) (lf 11812388886) (lf 1204357)) (node (lf 11068316684945203691532) (lf 864791194952532022) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 7181279307) (lf 7379517379178834346028) (lf 7181279307) (lf 7181279307)) (node (lf 7449927751) (lf 1130512367516958732) (lf 7449927751) (lf 7449927751))) (node (node (lf 110512261111943) (lf 3424585) (lf 118758396592166) (lf 110512261111943)) (node (lf 1089971177395601554) (lf 1144026466477916236) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 123709085556937) (lf 9371846805035894243374) (lf 123709085556937) (lf 123709085556937)) (node (lf 130307900154029) (lf 1130537661385048152) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 434197) (lf 3252619) (lf 8560262136579375169606) (lf 434197)) (node (lf 499765) (lf 963865983540641808) (lf 499765) (lf 499765)) (node (lf 9076770979996205891734) (lf 7527136373262611120182) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16980549875) (lf 7969876220142187741192) (lf 16980549875) (lf 16980549875))) (node (node (lf 88858040197222780681601030) (lf 864783498371137576) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 6912925767) (lf 8264916056523206393896) (lf 6912925767) (lf 6912925767)) (node (lf 1040479) (lf 1117002666804641864) (lf 1040479) (lf 1040479)) (node (lf 1121531562716496056) (lf 82472901722126) (lf 1121531562716496056) (lf 1121531562716496056)))) (node (node (node (lf 4630585349) (lf 3260711) (lf 134150485868566) (lf 4630585349)) (node (lf 130304812884133) (lf 918839888039215168) (lf 130304812884133) (lf 130304812884133)) (node (lf 100344827939109294114897932) (lf 7896107278036934131756) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1908841) (lf 1130533258909286422) (lf 1908841) (lf 1908841))) (node (node (lf 1155085) (lf 3424599) (lf 13288996934) (lf 1155085)) (node (lf 101717107957927) (lf 1117015860944044067) (lf 101717107957927) (lf 101717107957927)) (node (lf 14564352197) (lf 9298276001523035996206) (lf 14564352197) (lf 14564352197)) (node (lf 7584211047) (lf 792710509358055432) (lf 7584211047) (lf 7584211047))) (node (node (lf 5972877333) (lf 3539325) (lf 8707908156658962727000) (lf 5972877333)) (node (lf 12953575607) (lf 864791188308672528) (lf 12953575607) (lf 12953575607)) (node (lf 16711885015) (lf 8265105215404137693238) (lf 16711885015) (lf 16711885015)) (node (lf 69826975162455) (lf 8707908112678497615880) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 8486322024707295297670) (lf 918841537910636588) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 48933703852103) (lf 7896026211044618059816) (lf 48933703852103) (lf 48933703852103)) (node (lf 15101305049) (lf 1135019264605814860) (lf 15101305049) (lf 15101305049)) (node (lf 1139548161054703836) (lf 7674737325460087685134) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 13221798021) (lf 3424565) (lf 8560172045895129923620) (lf 13221798021)) (node (lf 91277957943849737030778894) (lf 918844288233209928) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 8707854107422429315212) (lf 1008900882047959084) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 136904835670185) (lf 138001864065092) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 112161729912970) (lf 3473761) (lf 15973351534) (lf 112161729912970)) (node (lf 136902151184567) (lf 1135043456478969976) (lf 136902151184567) (lf 136902151184567)) (node (lf 1098999269854691476) (lf 1116998268757737524) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 1144045712696983726) (lf 6124994647185017716744) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 1827007) (lf 4496719888) (lf 1827007) (lf 1827007)) (node (lf 21475369020) (lf 1144019866924613648) (lf 21475369020) (lf 21475369020)) (node (lf 1007699) (lf 9150485886046581620800) (lf 1007699) (lf 1007699)) (node (lf 140204310323415) (lf 7969660049559096819724) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 128105521160359) (lf 864786796906020910) (lf 128105521160359) (lf 128105521160359)) (node (lf 99135754527527676485877828) (lf 9150503887250951602216) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1925283) (lf 1135030259722092640) (lf 1925283) (lf 1925283)) (node (lf 3162371) (lf 8560036929110215540756) (lf 3162371) (lf 3162371)))) (node (node (node (lf 11208351879) (lf 3522881) (lf 101166882275366) (lf 11208351879)) (node (lf 106114751783085) (lf 963882476215304259) (lf 106114751783085) (lf 106114751783085)) (node (lf 6510223433) (lf 1116988373152989230) (lf 6510223433) (lf 6510223433)) (node (lf 62129722712141) (lf 1130531062973005892) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 10035389073414974177288) (lf 3178861) (lf 7969885260326791331908) (lf 10035389073414974177288)) (node (lf 1548467) (lf 783720896249823248) (lf 1548467) (lf 1548467)) (node (lf 103366625961301253300994070) (lf 1008923970718318644) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16577880275) (lf 9076545756577952743432) (lf 16577880275) (lf 16577880275))) (node (node (lf 88255274378863047984037892) (lf 123156241842192) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1613893) (lf 1117010363385823248) (lf 1613893) (lf 1613893)) (node (lf 794717) (lf 1135012667536048192) (lf 794717) (lf 794717)) (node (lf 1693419988264583256) (lf 8560172032700990390284) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 8560118009301034123400) (lf 117658683621428) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 114912455598217) (lf 7379481350381815316524) (lf 114912455598217) (lf 114912455598217)) (node (lf 16443580645) (lf 1130512367248523272) (lf 16443580645) (lf 16443580645)) (node (lf 3358987) (lf 114359142055956) (lf 3358987) (lf 3358987))))) (node (node (node (node (lf 1204359) (lf 3473693) (lf 8560172038198548529174) (lf 1204359)) (node (lf 11068532865973856010252) (lf 918834384642531382) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 1679437) (lf 819749697698054188) (lf 1679437) (lf 1679437)) (node (lf 6912794663) (lf 1130537656284774412) (lf 6912794663) (lf 6912794663))) (node (node (lf 900812293645844612) (lf 3375437) (lf 107764488994884) (lf 900812293645844612)) (node (lf 11363464594523139899412) (lf 117655261069379) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 15034097868) (lf 9371864819434403758126) (lf 15034097868) (lf 15034097868)) (node (lf 139104127393965) (lf 1130534363923857512) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 3691175955) (lf 3408249) (lf 129755660517446) (lf 3691175955)) (node (lf 1024061) (lf 1135002771930857488) (lf 1024061) (lf 1024061)) (node (lf 53332287348809) (lf 9298023804341949300790) (lf 53332287348809) (lf 53332287348809)) (node (lf 16980549861) (lf 7674737322161552801800) (lf 16980549861) (lf 16980549861))) (node (node (lf 88859811120685952352403462) (lf 1008898686447255592) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 118210990497927) (lf 7895990182247599030312) (lf 118210990497927) (lf 118210990497927)) (node (lf 17114587351) (lf 9372062992111659581512) (lf 17114587351) (lf 17114587351)) (node (lf 1007731) (lf 7305649321597894688782) (lf 1007731) (lf 1007731)))) (node (node (node (lf 2483200005) (lf 3457321) (lf 7305658340891777351716) (lf 2483200005)) (node (lf 8707655931444491223180) (lf 963875879145463872) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 112713566560397) (lf 9371846803936382615596) (lf 112713566560397) (lf 112713566560397)) (node (lf 66528037642281) (lf 16845668388) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 1140957189) (lf 3211609) (lf 1071971072335528016) (lf 1140957189)) (node (lf 101717107859607) (lf 1135030259721961539) (lf 101717107859607) (lf 101717107859607)) (node (lf 14161584277) (lf 918834384642424884) (lf 14161584277) (lf 14161584277)) (node (lf 7584210991) (lf 6051171642093026263048) (lf 7584210991) (lf 7584210991))) (node (node (lf 153937533648916) (lf 3441023) (lf 129756868477016) (lf 153937533648916)) (node (lf 12819292335) (lf 1008906378532012048) (lf 12819292335) (lf 12819292335)) (node (lf 15101272265) (lf 1008906379606097974) (lf 15101272265) (lf 15101272265)) (node (lf 140204444672243) (lf 9003074032256896827400) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 57727112241161) (lf 1008900885470511148) (lf 57727112241161) (lf 57727112241161)) (node (lf 48933166964745) (lf 8265006128515753967656) (lf 48933166964745) (lf 48933166964745)) (node (lf 106994141370981130044981282) (lf 9372081008709192351820) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 9335178535360133824700) (lf 9076734911060837531662) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 4764803079) (lf 3522871) (lf 8560181053094384680996) (lf 4764803079)) (node (lf 97318524477583) (lf 1008916274136809539) (lf 97318524477583) (lf 97318524477583)) (node (lf 5436399631) (lf 1116987273641852972) (lf 5436399631) (lf 5436399631)) (node (lf 9150634525732254580904) (lf 129754184245356) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 25839664226311) (lf 3162467) (lf 936857586492899398) (lf 25839664226311)) (node (lf 136352328261814) (lf 1144050657881211000) (lf 136352328261814) (lf 136352328261814)) (node (lf 1761367) (lf 963880277192015924) (lf 1761367) (lf 1761367)) (node (lf 62129722695761) (lf 82472499068936) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 303139) (lf 105564055535632) (lf 303139) (lf 303139)) (node (lf 12953559217) (lf 109958679560208) (lf 12953559217) (lf 12953559217)) (node (lf 1810635) (lf 918839884616663104) (lf 1810635) (lf 1810635)) (node (lf 9372063017957968363734) (lf 7305649320498383061004) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 128104984289445) (lf 1135014320159031342) (lf 128104984289445) (lf 128104984289445)) (node (lf 99135754527527676485861384) (lf 963862686750916648) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1876069) (lf 9372081019704308629600) (lf 1876069) (lf 1876069)) (node (lf 3293443) (lf 972878684514615316) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13356032135) (lf 3227973) (lf 12349390886) (lf 13356032135)) (node (lf 105564995961004) (lf 1008918479804039244) (lf 105564995961004) (lf 105564995961004)) (node (lf 6510223377) (lf 7896026214343152943150) (lf 6510223377) (lf 6510223377)) (node (lf 62129722662989) (lf 1130538759554515012) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 1543675923) (lf 3285391) (lf 8560226106682844512324) (lf 1543675923)) (node (lf 1564843) (lf 900814488306286608) (lf 1564843) (lf 1564843)) (node (lf 103367511432038389123694614) (lf 1144031961552699444) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2007157) (lf 891809492369981448) (lf 2007157) (lf 2007157))) (node (node (lf 125905692598437) (lf 7516741648) (lf 125905692598437) (lf 125905692598437)) (node (lf 11953940559313576148996) (lf 1117015860944044048) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1843421) (lf 9372081002112122585152) (lf 1843421) (lf 1843421)) (node (lf 136905775554745) (lf 108861046964236) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 3154468875) (lf 123151745310772) (lf 3154468875) (lf 3154468875)) (node (lf 128107668971721) (lf 9150368781461153497132) (lf 128107668971721) (lf 128107668971721)) (node (lf 15906676933) (lf 1130534357481406472) (lf 15906676933) (lf 15906676933)) (node (lf 3244303) (lf 127553281785876) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 1335435) (lf 3195173) (lf 7969930271034297679894) (lf 1335435)) (node (lf 95119232770189) (lf 1116992771199623222) (lf 95119232770189) (lf 95119232770189)) (node (lf 44535388872717) (lf 7527136367765052981292) (lf 44535388872717) (lf 44535388872717)) (node (lf 15638257831) (lf 1130533258372415502) (lf 15638257831) (lf 15638257831))) (node (node (lf 1006739467) (lf 3539277) (lf 127555698294888) (lf 1006739467)) (node (lf 1499191) (lf 1135024764781297750) (lf 1499191) (lf 1499191)) (node (lf 7718232147) (lf 9371909855430677545006) (lf 7718232147) (lf 7718232147)) (node (lf 1135037413930401964) (lf 1130534364192292972) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 12282159251) (lf 3187075) (lf 8560262142076933308496) (lf 12282159251)) (node (lf 138551351550124) (lf 109955995041808) (lf 138551351550124) (lf 138551351550124)) (node (lf 5973401673) (lf 8265042165009354391606) (lf 5973401673) (lf 5973401673)) (node (lf 66528440377431) (lf 7969930263337716285448) (lf 66528440377431) (lf 66528440377431))) (node (node (lf 100616656707719) (lf 783720904101576748) (lf 100616656707719) (lf 100616656707719)) (node (lf 1035937878814244998) (lf 918826688061014056) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 12986944728738600517712) (lf 9150548943038434689100) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 2056435) (lf 9002749776382260445198) (lf 2056435) (lf 2056435)))) (node (node (node (lf 10000343173) (lf 3457325) (lf 101166882258980) (lf 10000343173)) (node (lf 1433647) (lf 105560633008192) (lf 1433647) (lf 1433647)) (node (lf 114912724033677) (lf 9150503889449974857772) (lf 114912724033677) (lf 114912724033677)) (node (lf 108807456308923179341512744) (lf 1130511269750145062) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 3020005381) (lf 3440987) (lf 1044953872617767000) (lf 3020005381)) (node (lf 135801968320663) (lf 136347495825475) (lf 135801968320663) (lf 135801968320663)) (node (lf 16443449541) (lf 1116992771199516724) (lf 16443449541) (lf 16443449541)) (node (lf 8523735087) (lf 8707502788712033533960) (lf 8523735087) (lf 8523735087))) (node (node (lf 156136825323532) (lf 112163272884259) (lf 8781713156148537688168) (lf 156136825323532)) (node (lf 17114325167) (lf 1144014369366392848) (lf 17114325167) (lf 17114325167)) (node (lf 1117015867454570696) (lf 1135007169977909302) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 140204444672215) (lf 135249057988616) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 1333122667058069512) (lf 107213927350316) (lf 1333122667058069512) (lf 1333122667058069512)) (node (lf 44535120437257) (lf 7896107275837910876200) (lf 44535120437257) (lf 44535120437257)) (node (lf 1876163) (lf 9371954913417183887446) (lf 1876163) (lf 1876163)) (node (lf 14093884496544902398014) (lf 8707908115977032499214) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 2617434119) (lf 3473723) (lf 8781623046772594769956) (lf 2617434119)) (node (lf 131403384938639) (lf 109964249923656) (lf 131403384938639) (lf 131403384938639)) (node (lf 12322848423588385046542) (lf 9372062976718496792620) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 109412288176133265261412394) (lf 138001998348358) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 11745222795) (lf 3309923) (lf 13960151120) (lf 11745222795)) (node (lf 499763) (lf 783718697226534928) (lf 499763) (lf 499763)) (node (lf 65426915254343) (lf 1135017065582231604) (lf 65426915254343) (lf 65426915254343)) (node (lf 1657386792662138960) (lf 8707601867903835865096) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 1351843) (lf 109955995164688) (lf 1351843) (lf 1351843)) (node (lf 565315) (lf 963882476215304208) (lf 565315) (lf 565315)) (node (lf 2056415) (lf 963875880890449984) (lf 2056415) (lf 2056415)) (node (lf 9372063017957162926262) (lf 891809492638416908) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 101716705222793) (lf 105564055535668) (lf 101716705222793) (lf 101716705222793)) (node (lf 110514274869385) (lf 1008898683024703528) (lf 110514274869385) (lf 110514274869385)) (node (lf 7047258149) (lf 9372081032898448162936) (lf 7047258149) (lf 7047258149)) (node (lf 3482023) (lf 7305793440084505690132) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1140924421) (lf 3162439) (lf 107763280150566) (lf 1140924421)) (node (lf 3691421747) (lf 1117004868713644108) (lf 3691421747) (lf 3691421747)) (node (lf 44535388905489) (lf 7379562416274619760686) (lf 44535388905489) (lf 44535388905489)) (node (lf 68726792429613) (lf 1130531063107223622) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 14161191059) (lf 3482023) (lf 8707836088069808390212) (lf 14161191059)) (node (lf 2056363) (lf 94565516541968) (lf 2056363) (lf 2056363)) (node (lf 135804116164807) (lf 1144037459110920244) (lf 135804116164807) (lf 135804116164807)) (node (lf 68727597867109) (lf 11812274184) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 8412490009117514285188) (lf 138546786885648) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 112713432342661) (lf 138546787516432) (lf 112713432342661) (lf 112713432342661)) (node (lf 2072797) (lf 9371864833728054919240) (lf 2072797) (lf 2072797)) (node (lf 136905641238745) (lf 8707836057283482812428) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 11611234443) (lf 7516741684) (lf 11611234443) (lf 11611234443)) (node (lf 8560262142083443769540) (lf 900814488306352172) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15369543845) (lf 1130481581190922252) (lf 15369543845) (lf 15369543845)) (node (lf 3457297) (lf 8560027923010472411158) (lf 3457297) (lf 3457297)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3375385) (lf 91269531746326) (lf 77978150488493595035746308)) (node (lf 24741897609229) (lf 139648916504628) (lf 24741897609229) (lf 24741897609229)) (node (lf 8560262142083443753096) (lf 1116987273641361452) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7047274567) (lf 101164466003980) (lf 7047274567) (lf 7047274567))) (node (node (lf 40134926016521) (lf 3342663) (lf 114360350015526) (lf 40134926016521)) (node (lf 12282388627) (lf 1135019264605519939) (lf 12282388627) (lf 12282388627)) (node (lf 53331750363153) (lf 9371810776238875213870) (lf 53331750363153) (lf 53331750363153)) (node (lf 110016824868412175078228012) (lf 16846028880) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 3556941843) (lf 3277173) (lf 7969930297422576746566) (lf 3556941843)) (node (lf 532541) (lf 864786790262095888) (lf 532541) (lf 532541)) (node (lf 9076798002144061571270) (lf 1144050653250650164) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 13724936101522781798452) (lf 12349145096) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 56628540153895) (lf 139646432993296) (lf 56628540153895) (lf 56628540153895)) (node (lf 8412634141899923931268) (lf 774711498374479912) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 8523620447) (lf 1008916275210747976) (lf 8523620447) (lf 8523620447)) (node (lf 1121531563521933496) (lf 129751768203276) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 1089541) (lf 3162407) (lf 127553416003606) (lf 1089541)) (node (lf 103915728511117) (lf 900825489529700416) (lf 103915728511117) (lf 103915728511117)) (node (lf 100344237589254090412032012) (lf 9298023798844391161900) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16577781927) (lf 16845537300) (lf 16577781927) (lf 16577781927))) (node (node (lf 11476787339) (lf 3490127) (lf 936857585956028486) (lf 11476787339)) (node (lf 11437512784544503578646) (lf 123156241973344) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 16309215443) (lf 1116988373153480750) (lf 16309215443) (lf 16309215443)) (node (lf 7584211051) (lf 1130538762775740532) (lf 7584211051) (lf 7584211051))) (node (node (lf 14429905047) (lf 3441021) (lf 129756331606096) (lf 14429905047)) (node (lf 4228309039) (lf 136347495333904) (lf 4228309039) (lf 4228309039)) (node (lf 12691900407449987498056) (lf 8265060179407863906358) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 66528440148023) (lf 8560262102494514708488) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 8486322024707362447522) (lf 900814488306286627) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 48933166964805) (lf 1134999473396023336) (lf 48933166964805) (lf 48933166964805)) (node (lf 1585320401323098192) (lf 9298167931624653324364) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 14020088513050138345532) (lf 11812323342) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 13221601413) (lf 3522863) (lf 891813892295540772) (lf 13221601413)) (node (lf 11142328842320922066958) (lf 1144019869408149568) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 8117504253868195217548) (lf 9150548925446248644652) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 136904835899593) (lf 1130537658029604902) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 94567463469188) (lf 3375457) (lf 15570698344) (lf 94567463469188)) (node (lf 9076653869361651826838) (lf 139648916504688) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16443285653) (lf 963875879145439284) (lf 16443285653) (lf 16443285653)) (node (lf 131407344877742) (lf 8707529810309797806088) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 1564823) (lf 107214061027344) (lf 135255768875116) (lf 1564823)) (node (lf 175926223028284) (lf 105560632983568) (lf 175926223028284) (lf 175926223028284)) (node (lf 778323) (lf 7896107289032050409536) (lf 778323) (lf 778323)) (node (lf 140204310421719) (lf 7231790286609372577804) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 97318121824393) (lf 1144008874291871788) (lf 97318121824393) (lf 97318121824393)) (node (lf 48933703852041) (lf 7896125290236420390952) (lf 48933703852041) (lf 48933703852041)) (node (lf 1892515) (lf 9372062999808240975958) (lf 1892515) (lf 1892515)) (node (lf 1148555360443547838) (lf 8781388850795878055956) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 11208302727) (lf 3440961) (lf 9076843009546522525732) (lf 11208302727)) (node (lf 8781505959783715618958) (lf 1135017070347386952) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 6510223437) (lf 963865983540690990) (lf 6510223437) (lf 6510223437)) (node (lf 9224444023324234301610) (lf 2056376) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 44531361898505) (lf 3342697) (lf 15973417070) (lf 44531361898505)) (node (lf 417835) (lf 1116985074618007568) (lf 417835) (lf 417835)) (node (lf 52232641372183) (lf 1117004865827602484) (lf 52232641372183) (lf 52232641372183)) (node (lf 111830139851395719213236274) (lf 7674593206973476683784) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 29140078370853) (lf 112163272884240) (lf 29140078370853) (lf 29140078370853)) (node (lf 1630403) (lf 1144026463994478608) (lf 1630403) (lf 1630403)) (node (lf 1810525) (lf 9298167925027583557696) (lf 1810525) (lf 1810525)) (node (lf 66528440295513) (lf 936849886958714892) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 8560118009301034123428) (lf 112161125400628) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 119310502125705) (lf 1144006672785473576) (lf 119310502125705) (lf 119310502125705)) (node (lf 7852564517) (lf 138000521560072) (lf 7852564517) (lf 7852564517)) (node (lf 3211529) (lf 108861583835156) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1335429) (lf 3375389) (lf 12349259798) (lf 1335429)) (node (lf 11068532865973856059428) (lf 864791188510081078) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 15772262603) (lf 7527091331768779194412) (lf 15772262603) (lf 15772262603)) (node (lf 7449927719) (lf 972854493581082636) (lf 7449927719) (lf 7449927719))) (node (node (lf 110512261111941) (lf 3457353) (lf 8707908129171172032550) (lf 110512261111941)) (node (lf 29140480991253) (lf 1144026463994478659) (lf 29140480991253) (lf 29140480991253)) (node (lf 123159329734856) (lf 7896125293534955274286) (lf 123159329734856) (lf 123159329734856)) (node (lf 139104127590605) (lf 14496522328) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 3556941829) (lf 3277175) (lf 118760544075846) (lf 3556941829)) (node (lf 8389107765) (lf 1008901980485435408) (lf 8389107765) (lf 8389107765)) (node (lf 9076798002144061472918) (lf 7896071254737473241142) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 139104933028069) (lf 8560172030501967134728) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 88859811120685952419553314) (lf 900812295390167080) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 5839052807) (lf 774711502401011752) (lf 5839052807) (lf 5839052807)) (node (lf 15101321431) (lf 1135017065582559304) (lf 15101321431) (lf 15101321431)) (node (lf 1121530463204868280) (lf 6125057700878335901710) (lf 1121530463204868280) (lf 1121530463204868280)))) (node (node (node (lf 1409392645) (lf 3309863) (lf 135249997512726) (lf 1409392645)) (node (lf 130303739076749) (lf 918839882200670272) (lf 130303739076749) (lf 130303739076749)) (node (lf 114912724082885) (lf 900814490990870572) (lf 114912724082885) (lf 114912724082885)) (node (lf 66528037642343) (lf 1130537656955863062) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1140957195) (lf 3473751) (lf 972891880533196880) (lf 1140957195)) (node (lf 135802102669491) (lf 1117015860944044099) (lf 135802102669491) (lf 135802102669491)) (node (lf 16443449555) (lf 9372062977818008420398) (lf 16443449555) (lf 16443449555)) (node (lf 62129856897071) (lf 7969624018563054534664) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 5972877321) (lf 3359103) (lf 127557845188696) (lf 5972877321)) (node (lf 12953575599) (lf 900819985864507408) (lf 12953575599) (lf 12953575599)) (node (lf 123709622509769) (lf 963870383332311094) (lf 123709622509769) (lf 123709622509769)) (node (lf 69826975162423) (lf 9076842994153359736840) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 1384489) (lf 963864884028997667) (lf 1384489) (lf 1384489)) (node (lf 57729796874311) (lf 8264961092519480180776) (lf 57729796874311) (lf 57729796874311)) (node (lf 15101305041) (lf 1144026463994773580) (lf 15101305041) (lf 15101305041)) (node (lf 1139548161054703804) (lf 108861181181966) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 1105927) (lf 3506485) (lf 8781532974780047196196) (lf 1105927)) (node (lf 97318524510375) (lf 963880277192015907) (lf 97318524510375) (lf 97318524510375)) (node (lf 8707854109071898083468) (lf 9150593961442522431532) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1117020816129425608) (lf 138001998282822) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 918828891447050372) (lf 3490145) (lf 16376004724) (lf 918828891447050372)) (node (lf 136901614297257) (lf 1135043453861691459) (lf 136901614297257) (lf 136901614297257)) (node (lf 1098997070428668052) (lf 1135012667535654964) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 62129856946281) (lf 7674521149379438624776) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 122058542596238) (lf 13086654480) (lf 122058542596238) (lf 122058542596238)) (node (lf 12953575609) (lf 918844280247222288) (lf 12953575609) (lf 12953575609)) (node (lf 12765696389844770111562) (lf 9298059838636526469184) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 140204310323383) (lf 81373255860236) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 128104447402121) (lf 918829992434565166) (lf 128104447402121) (lf 128104447402121)) (node (lf 99135164195684672269221896) (lf 9298077839840896450600) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1990851) (lf 1144037459111051360) (lf 1990851) (lf 1990851)) (node (lf 3187075) (lf 101166882127892) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13355835527) (lf 3547567) (lf 936845490657034278) (lf 13355835527)) (node (lf 106114751783081) (lf 963882483530252364) (lf 106114751783081) (lf 106114751783081)) (node (lf 7583965257) (lf 1135002771930906670) (lf 7583965257) (lf 7583965257)) (node (lf 62129722712109) (lf 1130533261996294212) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 1225023080250851340) (lf 3244397) (lf 8560181070686570725444) (lf 1225023080250851340)) (node (lf 1548459) (lf 94561490010128) (lf 1548459) (lf 1548459)) (node (lf 103367511432038939215151126) (lf 117655261069364) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16577880243) (lf 91268592222216) (lf 16577880243) (lf 16577880243))) (node (node (lf 88255274414891845003001860) (lf 123151745310736) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 11953940561512800755778) (lf 1135024762163740688) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 8389369933) (lf 1144019866925006912) (lf 8389369933) (lf 8389369933)) (node (lf 1693419988264484952) (lf 107761535320076) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 8560118009301034107016) (lf 117653516083252) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 128107668906181) (lf 7527055302971760164908) (lf 128107668906181) (lf 128107668906181)) (node (lf 15638241477) (lf 1130522262853320712) (lf 15638241477) (lf 15638241477)) (node (lf 3244301) (lf 8707836061681529323540) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1335431) (lf 3490077) (lf 107762206408726) (lf 1335431)) (node (lf 97318390292645) (lf 963870381587324982) (lf 97318390292645) (lf 97318390292645)) (node (lf 44535388921925) (lf 9150404810258172526636) (lf 44535388921925) (lf 44535388921925)) (node (lf 16040927463) (lf 16845471756) (lf 16040927463) (lf 16040927463))) (node (node (lf 900812293645844612) (lf 3391821) (lf 108864000622662) (lf 900812293645844612)) (node (lf 11363716799950764785700) (lf 117660831318102) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 15034097864) (lf 963865985285799982) (lf 15034097864) (lf 15034097864)) (node (lf 1135037413930598604) (lf 1130537662458789992) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 5838659603) (lf 3424633) (lf 130855172161606) (lf 5838659603)) (node (lf 12953559213) (lf 1144009971319816208) (lf 12953559213) (lf 12953559213)) (node (lf 66526963769431) (lf 9371810780636921724982) (lf 66526963769431) (lf 66526963769431)) (node (lf 1135043461982863588) (lf 7969885227341442498568) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 100617059377319) (lf 1116985074618228776) (lf 100617059377319) (lf 100617059377319)) (node (lf 127008023044231) (lf 8264925063722461151272) (lf 127008023044231) (lf 127008023044231)) (node (lf 1827031) (lf 9372081006510169096264) (lf 1827031) (lf 1827031)) (node (lf 1007723) (lf 7969732108252646506510) (lf 1007723) (lf 1007723)))) (node (node (node (lf 4630683653) (lf 3309867) (lf 7969741127546529169444) (lf 4630683653)) (node (lf 8707709976289488486540) (lf 1008911876090257472) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 130305886871693) (lf 7896125292435443646508) (lf 130305886871693) (lf 130305886871693)) (node (lf 62129453998121) (lf 96768164323366) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 3020038157) (lf 3277145) (lf 1098992670099800144) (lf 3020038157)) (node (lf 135802102669479) (lf 1144037459110920259) (lf 135802102669479) (lf 135802102669479)) (node (lf 16443400341) (lf 963870381587218484) (lf 16443400341) (lf 16443400341)) (node (lf 8523735147) (lf 6124958618387998687240) (lf 8523735147) (lf 8523735147))) (node (node (lf 153937533648904) (lf 3473791) (lf 130856380121176) (lf 153937533648904)) (node (lf 1564855) (lf 100063074762768) (lf 1564855) (lf 1564855)) (node (lf 16711950553) (lf 9150593966940080570422) (lf 16711950553) (lf 16711950553)) (node (lf 136905775538391) (lf 129751499767816) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 57727112224777) (lf 1008900880973979692) (lf 57727112224777) (lf 57727112224777)) (node (lf 57729259986953) (lf 9150449844055423057960) (lf 57729259986953) (lf 57729259986953)) (node (lf 1892581) (lf 1008923971792142422) (lf 1892581) (lf 1892581)) (node (lf 2089087) (lf 114358739402766) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1543626759) (lf 3359035) (lf 108862657576996) (lf 1543626759)) (node (lf 131403519221927) (lf 1008916280780783688) (lf 131403519221927) (lf 131403519221927)) (node (lf 7449747471) (lf 1135001672419770412) (lf 7449747471) (lf 7449747471)) (node (lf 1117020816129196200) (lf 138004548419692) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 1140973575) (lf 3195235) (lf 972886383511928902) (lf 1140973575)) (node (lf 136351858475176) (lf 1144052854756982908) (lf 136351858475176) (lf 136351858475176)) (node (lf 48934106587207) (lf 1008916274136809524) (lf 48934106587207) (lf 48934106587207)) (node (lf 13577312605488510992464) (lf 792723703497785352) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 319523) (lf 105557613084688) (lf 319523) (lf 319523)) (node (lf 12953526449) (lf 1117002666804314128) (lf 12953526449) (lf 12953526449)) (node (lf 2056413) (lf 9150503900445091135552) (lf 2056413) (lf 2056413)) (node (lf 9372063017957968363702) (lf 8781388846397831544844) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 101716168319113) (lf 1144009973803499566) (lf 101716168319113) (lf 101716168319113)) (node (lf 114912455614661) (lf 9150548923247225389096) (lf 114912455614661) (lf 114912455614661)) (node (lf 7315726437) (lf 1135043453861691504) (lf 7315726437) (lf 7315726437)) (node (lf 3326211) (lf 1044936278552674324) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1122313) (lf 3260741) (lf 7305793449980110340134) (lf 1122313)) (node (lf 105564995961000) (lf 112161125695564) (lf 105564995961000) (lf 105564995961000)) (node (lf 7583965201) (lf 8264961095818015064110) (lf 7583965201) (lf 7583965201)) (node (lf 68727060930637) (lf 13154345028) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 10109185075051545919507) (lf 3375473) (lf 8707800059272789360708) (lf 10109185075051545919507)) (node (lf 2056383) (lf 918828887084204048) (lf 2056383) (lf 2056383)) (node (lf 135804250415315) (lf 123152819290164) (lf 135804250415315) (lf 135804250415315)) (node (lf 68727597867123) (lf 936845488643768328) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 125905692565637) (lf 13087146000) (lf 125905692565637) (lf 125905692565637)) (node (lf 11953940561512599404548) (lf 1135030259721961488) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 15101305037) (lf 918844282663174216) (lf 15101305037) (lf 15101305037)) (node (lf 136905775456473) (lf 7969930265536739541004) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 7181033515) (lf 123158389325876) (lf 7181033515) (lf 7181033515)) (node (lf 119311039013001) (lf 9297942734051098345516) (lf 119311039013001) (lf 119311039013001)) (node (lf 15906676901) (lf 1130537656016338952) (lf 15906676901) (lf 15906676901)) (node (lf 3375377) (lf 130851816718356) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 1597579) (lf 3227941) (lf 114359276273686) (lf 1597579)) (node (lf 130303739125901) (lf 1135007172595253302) (lf 130303739125901) (lf 130303739125901)) (node (lf 59928820162573) (lf 7896071249239915102252) (lf 59928820162573) (lf 59928820162573)) (node (lf 16577847527) (lf 1130537656418992142) (lf 16577847527) (lf 16577847527))) (node (node (lf 5033271307) (lf 3359055) (lf 129754721550444) (lf 5033271307)) (node (lf 30239992635415) (lf 1135024762163740739) (lf 30239992635415) (lf 30239992635415)) (node (lf 5839151123) (lf 1008901981559586862) (lf 5839151123) (lf 5839151123)) (node (lf 9298226494919463764140) (lf 1130537662727225452) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 14429642899) (lf 3219847) (lf 8707836094666878156880) (lf 14429642899)) (node (lf 1564735) (lf 112155286732816) (lf 1564735) (lf 1564735)) (node (lf 8120901719) (lf 900819988549009462) (lf 8120901719) (lf 8120901719)) (node (lf 66528440377399) (lf 8560226073697495678984) (lf 66528440377399) (lf 66528440377399))) (node (node (lf 127005875314855) (lf 94568939159596) (lf 127005875314855) (lf 127005875314855)) (node (lf 8486466154191170060422) (lf 963862685005807656) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 12986944728738600517712) (lf 9298122895628379537484) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 2056427) (lf 9076536752677232869390) (lf 2056427) (lf 2056427)))) (node (node (node (lf 11074084997) (lf 3506477) (lf 972874287541846052) (lf 11074084997)) (node (lf 61026049810471) (lf 1116998271643877440) (lf 61026049810471) (lf 61026049810471)) (node (lf 130306155323533) (lf 9298077842039919706156) (lf 130306155323533) (lf 130306155323533)) (node (lf 108807751456828358694338600) (lf 1130512369261789222) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 5167751181) (lf 3473755) (lf 1062968271127281752) (lf 5167751181)) (node (lf 7010591510958326464662) (lf 136352529055856) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14564237461) (lf 1135007169977434164) (lf 14564237461) (lf 14564237461)) (node (lf 110621361578709332567834670) (lf 792714907404632072) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 156136825651220) (lf 13087146019) (lf 9003074085033454960744) (lf 156136825651220)) (node (lf 2089151) (lf 900825483422728208) (lf 2089151) (lf 2089151)) (node (lf 778333) (lf 1144014369366868022) (lf 778333) (lf 778333)) (node (lf 140204444672183) (lf 6051171644292049518604) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 97318121824421) (lf 1116987276527599660) (lf 97318121824421) (lf 97318121824421)) (node (lf 57730333745221) (lf 900812291967615016) (lf 57730333745221) (lf 57730333745221)) (node (lf 1876131) (lf 1117010363386036310) (lf 1876131) (lf 1876131)) (node (lf 14093884496544365527102) (lf 7674521155976508391444) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 4764917767) (lf 3506491) (lf 9002983975657512042532) (lf 4764917767)) (node (lf 7010555477762724118670) (lf 1117002666804314179) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 12322920488879407054862) (lf 9372080991117006307372) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 16040960235) (lf 138003206307928) (lf 16040960235) (lf 16040960235))) (node (node (lf 11745222791) (lf 3342691) (lf 1108004267937939544) (lf 11745222791)) (node (lf 499755) (lf 92362466721808) (lf 499755) (lf 499755)) (node (lf 48934106488855) (lf 1144024264971190324) (lf 48934106488855) (lf 48934106488855)) (node (lf 1657386792527921232) (lf 9076536749378697986056) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 1368227) (lf 109964249595920) (lf 1368227) (lf 1368227)) (node (lf 581699) (lf 1008918473160097808) (lf 581699) (lf 581699)) (node (lf 1728715) (lf 9150548936441364922432) (lf 1728715) (lf 1728715)) (node (lf 9372058511608756486326) (lf 936845488912203788) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 128105521225897) (lf 105557613084724) (lf 128105521225897) (lf 128105521225897)) (node (lf 119311039013063) (lf 9150593959243499175976) (lf 119311039013063) (lf 119311039013063)) (node (lf 7852630117) (lf 1130480481410842632) (lf 7852630117) (lf 7852630117)) (node (lf 3514795) (lf 7674728321559367811092) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4899020805) (lf 3211591) (lf 7674737338654227218470) (lf 4899020805)) (node (lf 3557187603) (lf 1117004865827602499) (lf 3557187603) (lf 3557187603)) (node (lf 62128917192781) (lf 7527136368864564609070) (lf 62128917192781) (lf 62128917192781)) (node (lf 59930162339885) (lf 1130537660177088582) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 12013723795) (lf 3506545) (lf 118760409858116) (lf 12013723795)) (node (lf 1126004373065187498) (lf 1116987273641295888) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 118211661586583) (lf 136347495825460) (lf 118211661586583) (lf 118211661586583)) (node (lf 68727597867061) (lf 891813890416492552) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1026913085091496068) (lf 138549404860432) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 15369576645) (lf 139646433361936) (lf 15369576645) (lf 15369576645)) (node (lf 16980353229) (lf 963880278936961096) (lf 16980353229) (lf 16980353229)) (node (lf 136905641238713) (lf 8781623033578455236620) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 15772000427) (lf 13087146036) (lf 15772000427) (lf 15772000427)) (node (lf 7969930299079227113608) (lf 918828887084269612) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 9003074085041038983332) (lf 666609718919331852) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3490065) (lf 90170020102166) (lf 3490065) (lf 3490065)))))) (node (node (node (node (node (lf 1106053) (lf 3408153) (lf 101166882144278) (lf 1106053)) (node (lf 59926403964965) (lf 139646432993332) (lf 59926403964965) (lf 59926403964965)) (node (lf 1663051) (lf 1135001672419278892) (lf 1663051) (lf 1663051)) (node (lf 7047274535) (lf 138001058463756) (lf 7047274535) (lf 7047274535))) (node (node (lf 4899282953) (lf 3375433) (lf 8560262118987189125158) (lf 4899282953)) (node (lf 16308953267) (lf 1135019269370642508) (lf 16308953267) (lf 16308953267)) (node (lf 62127843385361) (lf 900815590502498350) (lf 62127843385361) (lf 62127843385361)) (node (lf 139104127639757) (lf 1130531064315183192) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 3556941843) (lf 3309941) (lf 8560226107782356140102) (lf 3556941843)) (node (lf 8389140541) (lf 900815587817930768) (lf 8389140541) (lf 8389140541)) (node (lf 8191327264458147414166) (lf 1144052852273938484) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 139104933028083) (lf 7305793433487435923464) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 30239724199943) (lf 139651063988240) (lf 30239724199943) (lf 30239724199943)) (node (lf 1630279) (lf 7379472340983537303592) (lf 1630279) (lf 1630279)) (node (lf 778327) (lf 9150593976835685220424) (lf 778327) (lf 778327)) (node (lf 1121531563521802424) (lf 130851279847436) (lf 1121531563521802424) (lf 1121531563521802424)))) (node (node (node (lf 872488965) (lf 3211559) (lf 129752439291926) (lf 872488965)) (node (lf 130304007577741) (lf 900825483422752832) (lf 130304007577741) (lf 130304007577741)) (node (lf 100344827885064449117683724) (lf 9371810775139363586092) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 15503777959) (lf 1130511268676403222) (lf 15503777959) (lf 15503777959))) (node (node (lf 13624270987) (lf 3539279) (lf 972886382975057990) (lf 13624270987)) (node (lf 11437512780695877238806) (lf 123152819290179) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 14430134419) (lf 1135002771931398190) (lf 14430134419) (lf 14430134419)) (node (lf 62129856929839) (lf 16846323828) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 963870385950048390) (lf 3473789) (lf 130855843250256) (lf 963870385950048390)) (node (lf 8523341879) (lf 138546787024912) (lf 8523341879) (lf 8523341879)) (node (lf 15101272279) (lf 918834387058524214) (lf 15101272279) (lf 15101272279)) (node (lf 69826975260759) (lf 8707836055084459556872) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 8486285992611741450374) (lf 918828887084204067) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 57729259987013) (lf 1144006672784982056) (lf 57729259987013) (lf 57729259987013)) (node (lf 15101321433) (lf 9371954907919625748556) (lf 15101321433) (lf 15101321433)) (node (lf 114852565098911132447113276) (lf 1071957875914293262) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 11074183301) (lf 3375413) (lf 12349374500) (lf 11074183301)) (node (lf 11142328850567594852366) (lf 1144019866924638272) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 8707800064226900869260) (lf 9298122878036193493036) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 136904835899561) (lf 16845684774) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 112159649513604) (lf 3408225) (lf 1071986465498316908) (lf 112159649513604)) (node (lf 9076653868811560468630) (lf 139646433361987) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1098999269854691524) (lf 1008911876090232884) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 139654017663150) (lf 81372987424776) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 1564815) (lf 3489947664) (lf 135256305746036) (lf 1564815)) (node (lf 175926223028284) (lf 1116998268757737488) (lf 175926223028284) (lf 175926223028284)) (node (lf 778315) (lf 8265042170506912530496) (lf 778315) (lf 778315)) (node (lf 140204310421687) (lf 7305577262904345001996) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 128104984289447) (lf 1144008871808360492) (lf 128104984289447) (lf 128104984289447)) (node (lf 57729796874249) (lf 8265060171711282511912) (lf 57729796874249) (lf 57729796874249)) (node (lf 1990891) (lf 9372081014206750490710) (lf 1990891) (lf 1990891)) (node (lf 1148555359906676926) (lf 828753600833699860) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 13355786375) (lf 3473729) (lf 127554355527716) (lf 13355786375)) (node (lf 8781505959233624260750) (lf 1144024264971190339) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 7583965261) (lf 1008901980485484590) (lf 7583965261) (lf 7583965261)) (node (lf 1941613) (lf 1130512371275055172) (lf 1941613) (lf 1941613))) (node (node (lf 44531361882121) (lf 3359083) (lf 16376070260) (lf 44531361882121)) (node (lf 11585104751533025017898) (lf 1134999473395925008) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 65426780905495) (lf 1135019264605519924) (lf 65426780905495) (lf 65426780905495)) (node (lf 16577896691) (lf 7969741112153366380552) (lf 16577896691) (lf 16577896691))) (node (node (lf 29139809902597) (lf 117658683621392) (lf 29139809902597) (lf 29139809902597)) (node (lf 1663171) (lf 1008923970718318608) (lf 1663171) (lf 1663171)) (node (lf 6510321741) (lf 9371954901322555981888) (lf 6510321741) (lf 6510321741)) (node (lf 66528306077785) (lf 972878683977744396) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 8560081976655523119240) (lf 112155286855732) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 128106595147913) (lf 9372062974519473537064) (lf 128106595147913) (lf 128106595147913)) (node (lf 6778560549) (lf 138001058430984) (lf 6778560549) (lf 6778560549)) (node (lf 3293449) (lf 7969930269934786052116) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1597573) (lf 3391773) (lf 7305793441184017317910) (lf 1597573)) (node (lf 11068532857727317475340) (lf 900819985864613942) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 13758980235) (lf 7896026213243641315372) (lf 13758980235) (lf 13758980235)) (node (lf 7986798663) (lf 1130531059214909452) (lf 7986798663) (lf 7986798663))) (node (node (lf 92368171745412) (lf 3490121) (lf 9076843010646034153510) (lf 92368171745412)) (node (lf 64324987412517) (lf 1144026468625399884) (lf 64324987412517) (lf 64324987412517)) (node (lf 123159329734856) (lf 8265060175009817395246) (lf 123159329734856) (lf 123159329734856)) (node (lf 139104127590573) (lf 16846094424) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 10000416900) (lf 3342711) (lf 9003056051943247773766) (lf 10000416900)) (node (lf 499757) (lf 95665028186128) (lf 499757) (lf 499757)) (node (lf 9076798001593970114710) (lf 864791191529979958) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980582645) (lf 8707745983091911983112) (lf 16980582645) (lf 16980582645))) (node (node (lf 88859811084653856798556166) (lf 918826688060915747) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 98531217821732469624815622) (lf 9150359772062875484200) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 17114603743) (lf 1144024264971518024) (lf 17114603743) (lf 17114603743)) (node (lf 1024123) (lf 828752500919402510) (lf 1024123) (lf 1024123)))) (node (node (node (lf 2483134469) (lf 3326247) (lf 792724804888477732) (lf 2483134469)) (node (lf 6936768500368374268044) (lf 963875879145439267) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 130306155323595) (lf 9150485875051465343020) (lf 130306155323595) (lf 130306155323595)) (node (lf 66528037642341) (lf 16845553686) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 3020005387) (lf 3490135) (lf 1044949474571255888) (lf 3020005387)) (node (lf 105015777091751) (lf 1117015865977405536) (lf 105015777091751) (lf 105015777091751)) (node (lf 14564352149) (lf 9372080992216517935150) (lf 14564352149) (lf 14564352149)) (node (lf 8523751535) (lf 8559919828922833928200) (lf 8523751535) (lf 8523751535))) (node (node (lf 5972860937) (lf 3383707) (lf 8781713147352444665944) (lf 5972860937)) (node (lf 1581247) (lf 918834384642424848) (lf 1581247) (lf 1581247)) (node (lf 136904298930391) (lf 9150548930943806783542) (lf 136904298930391) (lf 136904298930391)) (node (lf 69826975031351) (lf 127552476479496) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 22542605918217) (lf 963864889196724268) (lf 22542605918217) (lf 22542605918217)) (node (lf 44535120453641) (lf 7379562412976084877352) (lf 44535120453641) (lf 44535120453641)) (node (lf 15101272273) (lf 9298276018015710412876) (lf 15101272273) (lf 15101272273)) (node (lf 1139548161054572732) (lf 7969930266636251168782) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 1006706695) (lf 3359031) (lf 107763145932836) (lf 1006706695)) (node (lf 131403519221931) (lf 963880277192015939) (lf 131403519221931) (lf 131403519221931)) (node (lf 7449747531) (lf 9298167914032467279916) (lf 7449747531) (lf 7449747531)) (node (lf 1117020816129425576) (lf 138003206242392) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 112161729912964) (lf 3514795) (lf 16510222454) (lf 112161729912964)) (node (lf 136902151184553) (lf 1135043458626453624) (lf 136902151184553) (lf 136902151184553)) (node (lf 1098999269451923604) (lf 1144019866924613684) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 62129856946257) (lf 8559964864919107715080) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1843393) (lf 100066497314832) (lf 1843393) (lf 1843393)) (node (lf 12953575601) (lf 963880277192015888) (lf 12953575601) (lf 12953575601)) (node (lf 1827037) (lf 9371846814931498893376) (lf 1827037) (lf 1827037)) (node (lf 140204310192311) (lf 792716007184711692) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 101716705222821) (lf 95668451278894) (lf 101716705222821) (lf 101716705222821)) (node (lf 99135754491495030974873608) (lf 9371864816135868874792) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 1990819) (lf 9298276029010826690656) (lf 1990819) (lf 1990819)) (node (lf 3195139) (lf 1062946279015677972) (lf 3195139) (lf 3195139)))) (node (node (node (lf 11208417415) (lf 3178821) (lf 1044931881714122790) (lf 11208417415)) (node (lf 106114751766697) (lf 1008918477656555596) (lf 106114751766697) (lf 106114751766697)) (node (lf 5436416017) (lf 1144009971319865390) (lf 5436416017) (lf 5436416017)) (node (lf 68726792478765) (lf 1130534361507938372) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 1225023080250851336) (lf 3342701) (lf 108864805060676) (lf 1225023080250851336)) (node (lf 2056381) (lf 819749693805658128) (lf 2056381) (lf 2056381)) (node (lf 103367511405016791359471638) (lf 1117010363385823284) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 16309182643) (lf 101166882029576) (lf 16309182643) (lf 16309182643))) (node (node (lf 88255274414894044026257412) (lf 123158389325840) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 11953832472922519257092) (lf 1144031961552699408) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 761933) (lf 9298276011418640646208) (lf 761933) (lf 761933)) (node (lf 1693419988130267224) (lf 7969885229540465754124) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 1400875) (lf 123151745187875) (lf 1400875) (lf 1400875)) (node (lf 119310502109321) (lf 8264925065921484406828) (lf 119310502109321) (lf 119310502109321)) (node (lf 15638241445) (lf 1130531058946473992) (lf 15638241445) (lf 15638241445)) (node (lf 3162383) (lf 118757188632596) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 1597575) (lf 3522845) (lf 7674737329858134196246) (lf 1597575)) (node (lf 97318390292621) (lf 1008906378532118582) (lf 97318390292621) (lf 97318390292621)) (node (lf 59928551710789) (lf 9297978762848117375020) (lf 59928551710789) (lf 59928551710789)) (node (lf 16577798375) (lf 1130511268139532302) (lf 16577798375) (lf 16577798375))) (node (node (lf 109962438189190) (lf 3457357) (lf 114361558761552) (lf 109962438189190)) (node (lf 11363716799950764785684) (lf 1117010363385823299) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 123159329734856) (lf 9150548926545760272430) (lf 123159329734856) (lf 123159329734856)) (node (lf 1135037413930598572) (lf 1130538761970434152) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 5838659591) (lf 3449251) (lf 134153707094086) (lf 5838659591)) (node (lf 16980123837) (lf 100059182432272) (lf 16980123837) (lf 16980123837)) (node (lf 6510288983) (lf 7527172402059630149686) (lf 6510288983) (lf 6510288983)) (node (lf 2023543) (lf 8560181037701221892104) (lf 2023543) (lf 2023543))) (node (node (lf 96218610196615) (lf 1134999476013858856) (lf 96218610196615) (lf 96218610196615)) (node (lf 1035945575462789314) (lf 9150368779262130241576) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 2089183) (lf 8265105227498765598796) (lf 2089183) (lf 2089183)) (node (lf 2072827) (lf 8560027918612425900046) (lf 2072827) (lf 2072827)))) (node (node (node (lf 4630814725) (lf 3375405) (lf 8707610890496253411364) (lf 4630814725)) (node (lf 8707709974640019669132) (lf 105560632983587) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 121510062301381) (lf 8265060173910305767468) (lf 121510062301381) (lf 121510062301381)) (node (lf 108807751488355205487820872) (lf 138000521805862) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 5167521805) (lf 3359067) (lf 1107999869354557520) (lf 5167521805)) (node (lf 135802102669463) (lf 136347495825443) (lf 135802102669463) (lf 135802102669463)) (node (lf 16443482329) (lf 1008906378532012084) (lf 16443482329) (lf 16443482329)) (node (lf 7449960495) (lf 792711608869699592) (lf 7449960495) (lf 7449960495))) (node (node (lf 153937533632520) (lf 3506559) (lf 134154915053656) (lf 153937533632520)) (node (lf 17114325175) (lf 1116992771199516688) (lf 17114325175) (lf 17114325175)) (node (lf 16711885001) (lf 9298167919530025418806) (lf 16711885001) (lf 16711885001)) (node (lf 136905775538359) (lf 130851011411976) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 10920940888539839889416) (lf 1008913530458210348) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 48933703852101) (lf 9298023796645367906344) (lf 48933703852101) (lf 48933703852101)) (node (lf 1925349) (lf 9150593984532266614870) (lf 1925349) (lf 1925349)) (node (lf 14093884496544902529118) (lf 8707836058382994440206) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 2617368583) (lf 3391803) (lf 114360215797796) (lf 2617368583)) (node (lf 131403519221903) (lf 109958679560227) (lf 131403519221903) (lf 131403519221903)) (node (lf 7449665551) (lf 1144008871808729132) (lf 7449665551) (lf 7449665551)) (node (lf 1117020815994978472) (lf 2056368) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 3154255887) (lf 3228003) (lf 13289062470) (lf 3154255887)) (node (lf 136352328261800) (lf 1144052852273938499) (lf 136352328261800) (lf 136352328261800)) (node (lf 48934106587159) (lf 109958679560244) (lf 48934106587159) (lf 48934106587159)) (node (lf 13577312605488510992464) (lf 828752500516749320) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 352291) (lf 109955994902544) (lf 352291) (lf 352291)) (node (lf 869299194305118384) (lf 1135017065582231568) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1827027) (lf 9298077853035035983936) (lf 1827027) (lf 1827027)) (node (lf 9372063017957968232630) (lf 828753600296828940) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 128105521160357) (lf 1144009971319988270) (lf 128105521160357) (lf 128105521160357)) (node (lf 119310502125765) (lf 9298122875837170237480) (lf 119310502125765) (lf 119310502125765)) (node (lf 7852597349) (lf 1144050653250650224) (lf 7852597349) (lf 7852597349)) (node (lf 3350935) (lf 1071957876316946452) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1140924423) (lf 3293509) (lf 7674728331454972461094) (lf 1140924423)) (node (lf 105564995944616) (lf 112157702848579) (lf 105564995944616) (lf 105564995944616)) (node (lf 53331750395977) (lf 9297978763947629002798) (lf 53331750395977) (lf 53331750395977)) (node (lf 68727060930605) (lf 16845930564) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 10134659219) (lf 3408241) (lf 114362363281476) (lf 10134659219)) (node (lf 1466539) (lf 963864884028997648) (lf 1466539) (lf 1466539)) (node (lf 135804250415303) (lf 1117015860944044084) (lf 135804250415303) (lf 135804250415303)) (node (lf 66528306159669) (lf 972874285662797832) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 774711505958748292) (lf 136350381572112) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 13758963909) (lf 1144037459110920208) (lf 13758963909) (lf 13758963909)) (node (lf 16980386013) (lf 9150503904843137646664) (lf 16980386013) (lf 16980386013)) (node (lf 136905775456441) (lf 114358605185036) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 90068884478223274941366282) (lf 7516618787) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 128107132035209) (lf 819749693805723692) (lf 128107132035209) (lf 128107132035209)) (node (lf 16443547845) (lf 1130538755527983112) (lf 16443547845) (lf 16443547845)) (node (lf 3408145) (lf 6125057705276382412822) (lf 3408145) (lf 3408145))))) (node (node (node (node (lf 1335443) (lf 3260709) (lf 8707836062781040951318) (lf 1335443)) (node (lf 103915728511141) (lf 1135014320695902262) (lf 103915728511141) (lf 103915728511141)) (node (lf 59929625468997) (lf 8265006130714777223212) (lf 59929625468997) (lf 59929625468997)) (node (lf 16040911047) (lf 16845488142) (lf 16040911047) (lf 16040911047))) (node (node (lf 9814001136676590682123) (lf 3408207) (lf 1507504) (lf 9814001136676590682123)) (node (lf 65424633258023) (lf 1135024766928781398) (lf 65424633258023) (lf 65424633258023)) (node (lf 1761491) (lf 9150593962542034059310) (lf 1761491) (lf 1761491)) (node (lf 1135037413527748780) (lf 16846258284) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 118209782145171) (lf 3375485) (lf 118761215164496) (lf 118209782145171)) (node (lf 4362592311) (lf 117653515960336) (lf 4362592311) (lf 4362592311)) (node (lf 6510288969) (lf 9298059833138968330294) (lf 6510288969) (lf 6510288969)) (node (lf 69827109511255) (lf 8707800026287440527368) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 100617059360903) (lf 107213926858796) (lf 100617059360903) (lf 100617059360903)) (node (lf 1035945575395639430) (lf 1008898681950601256) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1585320401457348696) (lf 9371909871923351961676) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 2072701) (lf 90169483231246) (lf 2072701) (lf 2072701)))) (node (node (node (lf 13221568645) (lf 3359023) (lf 1044931881579905060) (lf 13221568645)) (node (lf 61026049777679) (lf 1116998268757762112) (lf 61026049777679) (lf 61026049777679)) (node (lf 130306960629957) (lf 9371864818334892130348) (lf 130306960629957) (lf 130306960629957)) (node (lf 136904835915977) (lf 1130522264866586662) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 81000834017446539126980612) (lf 3490139) (lf 14496956504) (lf 81000834017446539126980612)) (node (lf 9076653869361651925158) (lf 138549404860528) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16443449493) (lf 1144014369366392884) (lf 16443449493) (lf 16443449493)) (node (lf 140203773485231) (lf 7231790284410349322248) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 156136825651212) (lf 92369915805712) (lf 134155988795496) (lf 156136825651212)) (node (lf 1581121) (lf 918839882200645648) (lf 1581121) (lf 1581121)) (node (lf 761939) (lf 9298276005921082507318) (lf 761939) (lf 761939)) (node (lf 136905775440087) (lf 792711609138135052) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 101716168335525) (lf 1116987273641484332) (lf 101716168335525) (lf 101716168335525)) (node (lf 48933166948361) (lf 9150485872852442087464) (lf 48933166948361) (lf 48933166948361)) (node (lf 1925351) (lf 1135024762163953750) (lf 1925351) (lf 1925351)) (node (lf 115457101795695841518534718) (lf 8559964871516177481748) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 4765048839) (lf 3350935) (lf 118758262374436) (lf 4765048839)) (node (lf 8781505959783715651750) (lf 1117002671837872200) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 12322920488879407022094) (lf 819750793317351470) (lf 12322920488879407022094) (lf 12322920488879407022094)) (node (lf 15906726091) (lf 138004548485228) (lf 15906726091) (lf 15906726091))) (node (node (lf 95667109314694) (lf 3178857) (lf 14497022040) (lf 95667109314694)) (node (lf 1007677) (lf 918826688060915728) (lf 1007677) (lf 1007677)) (node (lf 65426915254295) (lf 963882476215304244) (lf 65426915254295) (lf 65426915254295)) (node (lf 7986913395) (lf 90169080578056) (lf 7986913395) (lf 7986913395))) (node (node (lf 1400995) (lf 112155286593552) (lf 1400995) (lf 1400995)) (node (lf 614467) (lf 112157702848528) (lf 614467) (lf 614467)) (node (lf 2056403) (lf 9298122889031309770816) (lf 2056403) (lf 2056403)) (node (lf 2039929) (lf 972874285931233292) (lf 2039929) (lf 2039929))) (node (node (lf 128104984289417) (lf 109955995041827) (lf 128104984289417) (lf 128104984289417)) (node (lf 128107132035271) (lf 9298167911833444024360) (lf 128107132035271) (lf 128107132035271)) (node (lf 7315693637) (lf 1130481580922486792) (lf 7315693637) (lf 7315693637)) (node (lf 3547567) (lf 107762072190996) (lf 3547567) (lf 3547567)))) (node (node (node (lf 40134925950981) (lf 3227975) (lf 7969885243834116915238) (lf 40134925950981)) (node (lf 7717953587) (lf 1117004870861127756) (lf 7717953587) (lf 7717953587)) (node (lf 53331750395921) (lf 7896071250339426730030) (lf 53331750395921) (lf 53331750395921)) (node (lf 68726792233005) (lf 1130538759688732742) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 945853788350218387) (lf 3539313) (lf 8707908145663846449220) (lf 945853788350218387)) (node (lf 1548349) (lf 1135001672419213328) (lf 1548349) (lf 1548349)) (node (lf 135804653068487) (lf 138546787516468) (lf 135804653068487) (lf 135804653068487)) (node (lf 66528306044981) (lf 936849886690279432) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 1026915284114751620) (lf 138546787147792) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 13490495621) (lf 1135043453861691408) (lf 13490495621) (lf 13490495621)) (node (lf 1826911) (lf 9150548940839411433544) (lf 1826911) (lf 1826911)) (node (lf 136905641107641) (lf 118756651761676) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 15772016811) (lf 136350381572148) (lf 15772016811) (lf 15772016811)) (node (lf 8560226109437932765320) (lf 963864884029063212) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1892455) (lf 1130494775330652172) (lf 1892455) (lf 1892455)) (node (lf 3522833) (lf 7231871356900223533078) (lf 3522833) (lf 3522833)))))) (node (node (node (node (node (lf 1138821) (lf 3424537) (lf 936845489583292438) (lf 1138821)) (node (lf 59926403915789) (lf 139651063988276) (lf 59926403915789) (lf 59926403915789)) (node (lf 630859) (lf 1144008871808237612) (lf 630859) (lf 630859)) (node (lf 7986864231) (lf 1130511268005314572) (lf 7986864231) (lf 7986864231))) (node (node (lf 79791760605864921497911300) (lf 3408201) (lf 8707836071577133973542) (lf 79791760605864921497911300)) (node (lf 16308920467) (lf 1144026463994478627) (lf 16308920467) (lf 16308920467)) (node (lf 62128917192721) (lf 9298059828740921819182) (lf 62128917192721) (lf 62128917192721)) (node (lf 139104127639725) (lf 1130533263338471512) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 172037) (lf 3342709) (lf 114362497499206) (lf 172037)) (node (lf 4094074925) (lf 918829986595848208) (lf 4094074925) (lf 4094074925)) (node (lf 9076798002144061571222) (lf 7379562420672666271798) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16712114419) (lf 7674728314962298044424) (lf 16712114419) (lf 16712114419))) (node (node (lf 56628540203047) (lf 92369915904040) (lf 56628540203047) (lf 56628540203047)) (node (lf 5839069255) (lf 7895981175048344272936) (lf 5839069255) (lf 5839069255)) (node (lf 8523604055) (lf 9371954905720602493000) (lf 8523604055) (lf 8523604055)) (node (lf 9187586568371679461560) (lf 6051207674188580175886) (lf 9187586568371679461560) (lf 9187586568371679461560)))) (node (node (node (lf 2483101701) (lf 3227943) (lf 130851950936086) (lf 2483101701)) (node (lf 103915460010125) (lf 918839882200645667) (lf 103915460010125) (lf 103915460010125)) (node (lf 100344827939109294114947084) (lf 7527172396562072010796) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 9076870068535266164902) (lf 1130522263792844822) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 909820592747806859) (lf 3359063) (lf 1044943977013116998) (lf 909820592747806859)) (node (lf 11437512784544503480342) (lf 123158389456992) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 16309182611) (lf 1144009971320356910) (lf 16309182611) (lf 16309182611)) (node (lf 69826572574823) (lf 16846340214) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1543675913) (lf 3506557) (lf 135253889826896) (lf 1543675913)) (node (lf 8523341871) (lf 139646432870416) (lf 8523341871) (lf 8523341871)) (node (lf 14564384969) (lf 9298077847537477845046) (lf 14564384969) (lf 14564384969)) (node (lf 69826975260727) (lf 118756383326216) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 8486322021408760414342) (lf 918828887084392492) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 40136939708425) (lf 7379517376979811090472) (lf 40136939708425) (lf 40136939708425)) (node (lf 15101321425) (lf 1117004865827897420) (lf 15101321425) (lf 15101321425)) (node (lf 139104664527037) (lf 12349194254) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 13221666949) (lf 3391797) (lf 7305793448880598712356) (lf 13221666949)) (node (lf 11142328850567594819598) (lf 918844280247222339) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 8707854109071898132620) (lf 9371909854331165917228) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 128108474212521) (lf 16845832368) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 918828891447050372) (lf 3440993) (lf 15839133804) (lf 918828891447050372)) (node (lf 106115288719529) (lf 139651063988336) (lf 106115288719529) (lf 106115288719529)) (node (lf 990910679371776148) (lf 105560632983604) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 139654017630382) (lf 6051207670890045292552) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 1826959) (lf 10939170832) (lf 1826959) (lf 1826959)) (node (lf 21475369022) (lf 1135012667535654928) (lf 21475369022) (lf 21475369022)) (node (lf 680011) (lf 900825486107148352) (lf 680011) (lf 680011)) (node (lf 135805995245751) (lf 7674512144379207122956) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 101716168335497) (lf 107214061076526) (lf 101716168335497) (lf 101716168335497)) (node (lf 57730333745161) (lf 918826690477129768) (lf 57730333745161) (lf 57730333745161)) (node (lf 1925315) (lf 1117015860944175200) (lf 1925315) (lf 1925315)) (node (lf 9408965512754617893054) (lf 7305658332095684329492) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 10134610055) (lf 3506497) (lf 9076870031144286797860) (lf 10134610055)) (node (lf 97318524526761) (lf 1144024269602144328) (lf 97318524526761) (lf 97318524526761)) (node (lf 5436448785) (lf 95665028235310) (lf 5436448785) (lf 5436448785)) (node (lf 68727060930667) (lf 1130522266879852612) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 1224988445433233416) (lf 3539307) (lf 7674737355146901635140) (lf 1224988445433233416)) (node (lf 1564861) (lf 1144006672784883728) (lf 1564861) (lf 1564861)) (node (lf 103367511432038939215151174) (lf 1144026463994478644) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16443662515) (lf 8707610875103090622472) (lf 16443662515) (lf 16443662515))) (node (node (lf 29140078338053) (lf 117653516083216) (lf 29140078338053) (lf 29140078338053)) (node (lf 1728707) (lf 117655261069328) (lf 1728707) (lf 1728707)) (node (lf 8389402717) (lf 1116998268758130752) (lf 8389402717) (lf 8389402717)) (node (lf 1693419988264583272) (lf 12349177868) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 8560118005452542083208) (lf 112163272884276) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 128107132035269) (lf 783720896652492844) (lf 128107132035269) (lf 128107132035269)) (node (lf 15906709733) (lf 1130511267736879112) (lf 15906709733) (lf 15906709733)) (node (lf 3326217) (lf 8781587009179482718228) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1138823) (lf 3440925) (lf 7674728322658879438870) (lf 1138823)) (node (lf 11068532865973856059404) (lf 918834390481076278) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 1053954476615417994) (lf 8264961094718503436332) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 7986798631) (lf 1130533258238197772) (lf 7986798631) (lf 7986798631))) (node (node (lf 109960357789828) (lf 3539273) (lf 127554489745446) (lf 109960357789828)) (node (lf 64324987297813) (lf 1008923970718318659) (lf 64324987297813) (lf 64324987297813)) (node (lf 14027423944) (lf 9298077843139431333934) (lf 14027423944) (lf 14027423944)) (node (lf 130307497500845) (lf 1130533264412213352) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1237015) (lf 3375481) (lf 127556637229126) (lf 1237015)) (node (lf 8389107757) (lf 1116988373152940048) (lf 8389107757) (lf 8389107757)) (node (lf 1777753) (lf 9150449851752004452406) (lf 1777753) (lf 1777753)) (node (lf 16712114405) (lf 107761266884616) (lf 16712114405) (lf 16712114405))) (node (node (lf 88859811120682653817520134) (lf 918841537642201128) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 127008023060679) (lf 783718697629237288) (lf 127008023060679) (lf 127008023060679)) (node (lf 1843423) (lf 9298276015816687157320) (lf 1843423) (lf 1843423)) (node (lf 1040507) (lf 7231862345302922264590) (lf 1040507) (lf 1040507)))) (node (node (node (lf 4630618117) (lf 3408169) (lf 828753601907441700) (lf 4630618117)) (node (lf 8707709976289488486564) (lf 963875884313002048) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 130305886871749) (lf 9298059827641410191404) (lf 130305886871749) (lf 130305886871749)) (node (lf 66528037642313) (lf 138000521789476) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 5167489035) (lf 3539287) (lf 1062963873080770640) (lf 5167489035)) (node (lf 135802505339063) (lf 1135030259721961507) (lf 135802505339063) (lf 135802505339063)) (node (lf 16443400389) (lf 900819985864507444) (lf 16443400389) (lf 16443400389)) (node (lf 69826572574767) (lf 76974940848136) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 153933104447496) (lf 3408255) (lf 9003074076237361938520) (lf 153933104447496)) (node (lf 17114341567) (lf 963870381587218448) (lf 17114341567) (lf 17114341567)) (node (lf 136903762043081) (lf 9298122883533751631926) (lf 136903762043081) (lf 136903762043081)) (node (lf 113038991888536552793096246) (lf 8781713103371979554824) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 57727112241189) (lf 1008900880973791267) (lf 57727112241189) (lf 57727112241189)) (node (lf 57730333745223) (lf 7527136365566029725736) (lf 57730333745223) (lf 57730333745223)) (node (lf 1013431976714764496) (lf 9372062994310682837068) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 1139548160517701820) (lf 8781587005880947834894) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 2617319431) (lf 3424567) (lf 7969885242734605287460) (lf 2617319431)) (node (lf 105015240155303) (lf 963880284506996808) (lf 105015240155303) (lf 105015240155303)) (node (lf 7449747527) (lf 9371954890327439704108) (lf 7449747527) (lf 7449747527)) (node (lf 1049465172316979368) (lf 138004279984232) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 1171471) (lf 3539297) (lf 13154844740) (lf 1171471)) (node (lf 105565532897448) (lf 1144050653250650179) (lf 105565532897448) (lf 105565532897448)) (node (lf 1098999269854576788) (lf 918844280247222324) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 62129856913489) (lf 8707538817509052563464) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1835200) (lf 100060054863888) (lf 1835200) (lf 1835200)) (node (lf 12953559225) (lf 1008916274136809488) (lf 12953559225) (lf 12953559225)) (node (lf 1810643) (lf 7896125303430559924288) (lf 1810643) (lf 1810643)) (node (lf 135805189939383) (lf 82472767504396) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 97318121808009) (lf 1116988373153112110) (lf 97318121808009) (lf 97318121808009)) (node (lf 99135754527527676485877768) (lf 8265105207707556298792) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 8929278100447367282850) (lf 9372063005305799114848) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3219847) (lf 11812372500) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13355901063) (lf 3195205) (lf 11812519974) (lf 13355901063)) (node (lf 97318457409704) (lf 1008918473160097859) (lf 97318457409704) (lf 97318457409704)) (node (lf 7584096337) (lf 7379517380278345973806) (lf 7584096337) (lf 7584096337)) (node (lf 68727060930661) (lf 1130537660042870852) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 1225023080250834952) (lf 3162479) (lf 7969930296323065118788) (lf 1225023080250834952)) (node (lf 1564851) (lf 864785690750451728) (lf 1564851) (lf 1564851)) (node (lf 103367511432038939215052822) (lf 1135024762163740724) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 9224480056519836713138) (lf 882802293115224072) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 95119098552453) (lf 10939662352) (lf 95119098552453) (lf 95119098552453)) (node (lf 97926681079912863791333380) (lf 123152819290128) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1024093) (lf 9372062987713613070400) (lf 1024093) (lf 1024093)) (node (lf 136905775554793) (lf 8560181039900245147660) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 3154485291) (lf 123156241842228) (lf 3154485291) (lf 3154485291)) (node (lf 128106595131529) (lf 783720900679024684) (lf 128106595131529) (lf 128106595131529)) (node (lf 16443613413) (lf 1130533257969762312) (lf 16443613413) (lf 16443613413)) (node (lf 3211535) (lf 8707908119275567382548) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 1204363) (lf 3178789) (lf 108861718052886) (lf 1204363)) (node (lf 130304007577771) (lf 100063074869302) (lf 130304007577771) (lf 130304007577771)) (node (lf 59928820162629) (lf 7379562415175108132908) (lf 59928820162629) (lf 59928820162629)) (node (lf 15638257863) (lf 1130531059349127182) (lf 15638257863) (lf 15638257863))) (node (node (lf 109962438189188) (lf 3490125) (lf 118759605272664) (lf 109962438189188)) (node (lf 11363716799950764670996) (lf 1117010368419266646) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 1728595) (lf 9298122879135705120814) (lf 1728595) (lf 1728595)) (node (lf 1067481769849749676) (lf 16846225512) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 5838921751) (lf 3539321) (lf 135253218738246) (lf 5838921751)) (node (lf 16980091053) (lf 105557411659792) (lf 16980091053) (lf 16980091053)) (node (lf 66526426882121) (lf 7896107283534492270646) (lf 66526426882121) (lf 66526426882121)) (node (lf 69827109511283) (lf 108860778528776) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 127005338443943) (lf 1144006672785104936) (lf 127005338443943) (lf 127005338443943)) (node (lf 963880284776317062) (lf 900812289283096616) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1843297) (lf 963882477960216652) (lf 1843297) (lf 1843297)) (node (lf 2089211) (lf 8781388847497343172622) (lf 2089211) (lf 2089211)))) (node (node (node (lf 9463472261) (lf 3391789) (lf 91270471270436) (lf 9463472261)) (node (lf 8707709976289488437388) (lf 105564055928896) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 130306155323589) (lf 918828889500385324) (lf 130306155323589) (lf 130306155323589)) (node (lf 108807751488355205487820840) (lf 138001058676774) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 42334217707533) (lf 3391835) (lf 13960085584) (lf 42334217707533)) (node (lf 135801968418967) (lf 136350381572208) (lf 135801968418967) (lf 135801968418967)) (node (lf 14832836757) (lf 100063074762804) (lf 14832836757) (lf 14832836757)) (node (lf 8523735143) (lf 8559928836122088685576) (lf 8523735143) (lf 8523735143))) (node (node (lf 156134677839884) (lf 3539327) (lf 135254426697816) (lf 156134677839884)) (node (lf 1564847) (lf 1135007169977434128) (lf 1564847) (lf 1564847)) (node (lf 136904298930377) (lf 9371954895824997842998) (lf 136904298930377) (lf 136904298930377)) (node (lf 140204444672231) (lf 134149546344456) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 1333122667058085896) (lf 94568939651116) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 57729796874309) (lf 7527172394363048755240) (lf 57729796874309) (lf 57729796874309)) (node (lf 1990885) (lf 9298167937122211463254) (lf 1990885) (lf 1990885)) (node (lf 14093884496544902529086) (lf 118756785979406) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 4764852231) (lf 3440955) (lf 8560262117887677497380) (lf 4764852231)) (node (lf 131403384971407) (lf 109958679560259) (lf 131403384971407) (lf 131403384971407)) (node (lf 12322920488879407054918) (lf 9298276000423524368428) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 7449976939) (lf 138001864130628) (lf 7449976939) (lf 7449976939))) (node (node (lf 9961448974183116652550) (lf 3260771) (lf 972891881070067792) (lf 9961448974183116652550)) (node (lf 516157) (lf 1144052856904466556) (lf 516157) (lf 516157)) (node (lf 52232775720983) (lf 1117002666804314164) (lf 52232775720983) (lf 52232775720983)) (node (lf 1657386792662171728) (lf 7969732104954111623176) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 417827) (lf 109962102112272) (lf 417827) (lf 417827)) (node (lf 1597507) (lf 1144024264971190288) (lf 1597507) (lf 1597507)) (node (lf 1827019) (lf 9371864829330008408128) (lf 1827019) (lf 1827019)) (node (lf 9150697582724241866934) (lf 101166882062348) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 128104447385737) (lf 100066497314868) (lf 128104447385737) (lf 128104447385737)) (node (lf 128106595147973) (lf 9371909852132142661672) (lf 128106595147973) (lf 128106595147973)) (node (lf 7047258181) (lf 1144052852273938544) (lf 7047258181) (lf 7047258181)) (node (lf 3449251) (lf 12349243412) (lf 3449251) (lf 3449251)))) (node (node (node (lf 4899020807) (lf 3342661) (lf 8560172046994641551398) (lf 4899020807)) (node (lf 1466419) (lf 112163273179212) (lf 1466419) (lf 1466419)) (node (lf 62127843418185) (lf 9371765740242601426990) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129722466349) (lf 1130522267014070342) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 12013707411) (lf 3457393) (lf 8560262135479863541828) (lf 12013707411)) (node (lf 2056371) (lf 1008900880973791248) (lf 2056371) (lf 2056371)) (node (lf 119311441649815) (lf 1135030259721961524) (lf 119311441649815) (lf 119311441649815)) (node (lf 68727329415221) (lf 1044931879700856840) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 1026915284316102818) (lf 136347495456784) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 125907840344261) (lf 136347495825424) (lf 125907840344261) (lf 125907840344261)) (node (lf 1810637) (lf 9298077857433082495048) (lf 1810637) (lf 1810637)) (node (lf 136905775325369) (lf 8560262104693537964044) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 11745468587) (lf 10939662388) (lf 11745468587) (lf 11745468587)) (node (lf 128107668906121) (lf 864785690750517292) (lf 128107668906121) (lf 128107668906121)) (node (lf 16443547813) (lf 16845438984) (lf 16443547813) (lf 16443547813)) (node (lf 3440913) (lf 7305649325995941199894) (lf 3440913) (lf 3440913))))) (node (node (node (node (lf 1597587) (lf 3309861) (lf 118757322850326) (lf 1597587)) (node (lf 97318390243469) (lf 1144014371850010678) (lf 97318390243469) (lf 97318390243469)) (node (lf 59928551661581) (lf 864785693971841068) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040911015) (lf 138000521658388) (lf 16040911015) (lf 16040911015))) (node (node (lf 9597722763) (lf 3440975) (lf 936856486444400708) (lf 9597722763)) (node (lf 65424633159703) (lf 1144031961552699459) (lf 65424633159703) (lf 65424633159703)) (node (lf 1990867) (lf 9298167915131978907694) (lf 1990867) (lf 1990867)) (node (lf 1957999) (lf 1130538762373087342) (lf 1957999) (lf 1957999))) (node (node (lf 12282159239) (lf 3391869) (lf 8707908152260916215888) (lf 12282159239)) (node (lf 4362592303) (lf 123151745187856) (lf 4362592303) (lf 4362592303)) (node (lf 8120967257) (lf 9371846809433940754486) (lf 8120967257) (lf 8120967257)) (node (lf 69827109511223) (lf 9076734907762302648328) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 127005875364007) (lf 864785697394393132) (lf 127005875364007) (lf 127005875364007)) (node (lf 1646665) (lf 92366493351976) (lf 1646665) (lf 1646665)) (node (lf 1585320401457348688) (lf 1008918474234003532) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 68727329366109) (lf 8560036925811680657422) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 10000375941) (lf 3408175) (lf 1071953479344177188) (lf 10000375941)) (node (lf 11142112669538808283150) (lf 1135012670153392192) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 130305886822541) (lf 8265105209906579554348) (lf 130305886822541) (lf 130305886822541)) (node (lf 136904835915945) (lf 1130531060959739942) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 112711552835723) (lf 3539291) (lf 1062977067220303976) (lf 112711552835723)) (node (lf 9076653869361651925142) (lf 138546787516483) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16443482309) (lf 900825483422728244) (lf 16443482309) (lf 16443482309)) (node (lf 140203773452463) (lf 7305577260705321746440) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1279072875734794252) (lf 94568939094032) (lf 135255500439656) (lf 1279072875734794252)) (node (lf 175926223028284) (lf 963875879145439248) (lf 175926223028284) (lf 175926223028284)) (node (lf 761931) (lf 9372080996614564446262) (lf 761931) (lf 761931)) (node (lf 136905775440055) (lf 7969633027961332547596) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 92919941079177) (lf 1135001675037114412) (lf 92919941079177) (lf 92919941079177)) (node (lf 57729259970569) (lf 9298059825442386935848) (lf 57729259970569) (lf 57729259970569)) (node (lf 1990887) (lf 1144031961552912470) (lf 1990887) (lf 1990887)) (node (lf 1148555360443678942) (lf 82473304375316) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 9597689991) (lf 3375425) (lf 8707908128071660404772) (lf 9597689991)) (node (lf 8781442908838841073806) (lf 1135017068199903304) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 12322920488879004368910) (lf 900815587817979950) (lf 12322920488879004368910) (lf 12322920488879004368910)) (node (lf 16040943819) (lf 138005085356148) (lf 16040943819) (lf 16040943819))) (node (node (lf 9346855575561) (lf 3211625) (lf 15570763880) (lf 9346855575561)) (node (lf 516147) (lf 1008898681950502928) (lf 516147) (lf 516147)) (node (lf 65426781003847) (lf 1008918473160097844) (lf 65426781003847) (lf 65426781003847)) (node (lf 7852679251) (lf 792724803009429512) (lf 7852679251) (lf 7852679251))) (node (node (lf 1466531) (lf 112161125400592) (lf 1466531) (lf 1466531)) (node (lf 680003) (lf 1117004865827602448) (lf 680003) (lf 680003)) (node (lf 2056395) (lf 9371909865326282195008) (lf 2056395) (lf 2056395)) (node (lf 66528440393833) (lf 1062946278478807052) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 128105521160329) (lf 109962102112308) (lf 128105521160329) (lf 128105521160329)) (node (lf 114912455614601) (lf 9371954888128416448552) (lf 114912455614601) (lf 114912455614601)) (node (lf 7315693605) (lf 1130485978969063432) (lf 7315693605) (lf 7315693605)) (node (lf 3383707) (lf 7674737328758622568468) (lf 3383707) (lf 3383707)))) (node (node (node (lf 2751602697) (lf 3260743) (lf 108862791794726) (lf 2751602697)) (node (lf 3691405331) (lf 1135019264605519907) (lf 3691405331) (lf 3691405331)) (node (lf 62127843418129) (lf 9150449847353957941294) (lf 62127843418129) (lf 62127843418129)) (node (lf 110016824881924623630630988) (lf 16845946950) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 1220629) (lf 3391859) (lf 127556503011396) (lf 1220629)) (node (lf 4362575925) (lf 1144008871808172048) (lf 4362575925) (lf 4362575925)) (node (lf 122609976533143) (lf 139646433361972) (lf 122609976533143) (lf 122609976533143)) (node (lf 68727329300533) (lf 972878683709308936) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 1368103) (lf 138551552344080) (lf 1368103) (lf 1368103)) (node (lf 15369609413) (lf 1144050653250650128) (lf 15369609413) (lf 15369609413)) (node (lf 6510338135) (lf 9298122893429356281928) (lf 6510338135) (lf 6510338135)) (node (lf 136904835801273) (lf 8707908114877520871436) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 8633859947400709554314) (lf 138549404860468) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8560262138234951729288) (lf 1008900880973856812) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7449944167) (lf 96766419492876) (lf 7449944167) (lf 7449944167)) (node (lf 3358995) (lf 7305658333195195957270) (lf 3358995) (lf 3358995)))))))
set_option maxRecDepth 524288 in
private def p34602 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xacc0d352c18cb61b0a95fc6130d854af626892bb85320492928c1fd05f521be928886ea57300a495052b782a6183c14f818ea56b054c308818ea423186490852b386b6183426c838ca563076404a52af8dba1cba956d1c110f54aae460882aa553155c22052a78b8a1b22952c63b2547491446e52a186b217841b8450b8ea61af42e745098a12155428551e580e2479294fc49d0a0d4a7637285f50b9d4a6e01f925ea5330a7c48452978c1a13941c647e5807e005c08642ef91821f92161c06101250b0616082ef05854a562f487790ca14a462f4877b0ca124260a99290904f035c41387f192121fc2949c4f707354a463028059031d4a3e37287710ead0e561b18394a51b077c945c3f701294a260358398a37f01c48df528789ea0e52942c3e70bd6192a063c037011a003c063528382b201040ba469d81ea043234cc69d0b6a1a62940c2ed05ce1f1293fc4890ae6112a93ec78d0ad602dc916867d041e49ee492883991f220e293cc6030c7549de0f78244a4eb17e40be44b189621582939c09f018549c63728712a4df17d4389526d855e0aac17d4faf86620aea471c47301aa1ac47d7416990ba238a016c151005a081c0b44759813e031a3aac7550b7e1d62935d0af21621b2c856526982b606a631181a888530cac214526781ba07e404f8234a4cb0a8c931c931109f245442752618ea61d4415c8504a4bf027c06246ef893e1bba92ec15d03f2008292dc2390d85496600985cea4af0d6c02e838c903b2074481c8f1120549560ad861f0b9d494e07b810ca4a3246c3f1524f8d8e2372926c1f704b5458e3c691628dd3173c3cc86e90ac1492e309864c82db05448db816ca4930c7c1a0491392461da43ebc7d712250dbe1ac836ea48f205c922c91910f1490e0a88168a4830184047523f8c26192a91ec3590bae0edc1b7523b8d8607dc17d52398bae0eec31d40cd8b2a0cec3e240c98192001c066522ba456167291bc57706ea110a91ac7970b221d343e15233865e1e5c39887c2a4070c7c90152318e221c242e7522f8f1e1c743da522d861e19f43d1522b868a48a646588cd10cd1ebe3cb832f0b1a1f0c30d83150aea1ebc32d921aa44f1634911442983ee09a41304425884a14fc21452258ad619cc8b152238f2e0cbc3e252218af61eba90fc46f243b1ab4892521b8f2a1eb43d786e50bde173a04bc159007617dc0e9817a812b025c00280948f9f018404a47cd80061f3c3e652198cbe103a1cec06f0739485e2cf87bb242b457c4614807922a201a1cec3630a0218841ce521386721f1a908c15b056207240d3520f8bb205a2906c3350f81482e1ee8652897f12bc25f8560a413056c30c81c50349481e14282faa40b15dc2235203860a0d12900c91911b947fe18091588f8f1e5c3e3439786c60e5a8fec49d0ac123be48c88eea3f713ec2b051f99032237a8fbc5f900920e0a43ac8c110e9206648d8818872f13dc1ed8396a3eb0f748f9c61723d9208607b82fa8fab1f54410424f849e092c17d48b391e222ca8f8c363072d47be8ea83fea3db0d8c1cc51eb8c3a189412e51e586c647928b3c16f004122868b388a0a3d3196c36051e78f2e06a430f86230f8d47963128398a3c7188c0d351e182b606a28efc1f704ce098244dc89b125a230a8eec6eb0ead476e2e28712a3b315dc26351d78c4247561b1839ca3a746ec2cf51d186c618941ce51cf82b618940d451cd8ae6122422151cb86260d528e4c6650dad1fae48487eaa38f24b444d48eb921223aa8e2cdc90d2231228e1c7950f5d470648d886ea37f18940d348a7925a229a8dec80d11891f663ec88a0906f248441b51bb923e2312456c8cd115946e63eb88a8a36f21d4460881ea36b0c4c8c551b38cca1b6a458c86f123622c28d8c849122a203a3e0c7970f8146be437891b11bd456e190832718f123a62d8915b11d146b637d830b0f41464e8c986d6a357212448a8922a353186c8d08752925724ac4968844a34f10b42b051a583ee09728d1c6150c9519560fb868f02e208ba329c6530b6619528d0c5bf0b8a1b028cfc5b30b6a1b028cec22d05f6058413b8292a33745444935199815219948c551978c361d4a8cac6d9232724ac49688f2a3231b5c47bc7d911ed45ce1869172a31f1e3c2c486ad0f69460e1849182a31b05740af82faa31707dc11951598f1e1ab48ac5189881a15828c3c795062e1a443d851858c621b628b5c78d22d5460e3c6856f0df61e828c0c31d22d945fe06787d90ff203aa8bec861101b248440647fba2de0d023edc7db0ff545ee43088479242211a8bcc36506ce15828bbc0ff0de213228bac675041d45ce2b786750f4545c62b7813aa2df247c43047df8fbe229c2754c6f863e0c74637516d84f20a8a8b5c56f0f4145a60ed827291a3205c363c91910451b1636285bd0d8d21a61a087dd8fba21a2421c7dd10851f2e3e588d10b61459e47c8932908323e4420483d925a20f28b2c49d0991458e36b87a322c323d448fc921123d457e496892aa2bb16c446e915b923223428acc3210b121eec8abc34522ab24ac496885ea2a70c0c1a280b310ce04f48a8c7db1025453e059813d01d6453640689210fe9452e8a58c39016a2bea8a5c0b301762d7a8a4c46f069316042cf434786920b5c1a345a3881611022d0c5a30a7616828a3c31d068d) (ReplayFast.packedGroup 6 0x48fc8e088df0c6a1b3c7cb904b8c3a47527a9d35100ca0f8c82a90451ea63f0e22991d50c3a41627a9d0552096019495e806511ce0d6402a815308a641848ea861d1f863d4c019837101324aba825d35107b24154032904aa6bf215c405532f8bae4cba9aec571098d4d6e2b88560a6b341040ec9044a6af0f8c829506188a6475430e9060a55f21b40808002a097114c8ea861d209548fe017923e9f371d743ba8f9b053e4aba9aac14d1a914d469a88f9ca6a7045c1c65351812a410496b905503b21144821534f85ce0b129a6c03d269717ac1c1534988a2414a9a3c6150eea19429a2c1dd01294cfe01e8065011d4cd601992a0a5ef18543b792f6a55b4ab41c65327898e156c221530f91ba18d296bc06523e1453e032914ea55716540a540a7881a029a94ec7d110551de63bc84cca52f46bc93e5049a09241441db9046a4fb175c31c5261a5564a2291fc419247941261d583a1209148be2f88382a45b46843a85225a33e48fa907c92f123e22fa8f3c451089e3e5a8d6c25322eb187c0d251738c4a0e6a8a7c6170735142e30d850a925b188c93041a78382069a490c78d24492466186914e922b00fc99a490b861e49f247fc15b23cd23e6187917491e30d8499f48e7806e4c9a472c05f264d236e1d7930e91b30d8494e48d780ba4b5a46ac35b252d23360a8920e91971e3491647af8f5e489a460c587245d1e963c687a482d705440b5436b86b20daa1b6c35906d90dce1ac83728323054c0c8418982a606221c6c35b071906360a9818c8317054c0c547b78f1e1eda3dec78f0f791ee63c787b88f6b1e3c3da465584ce195245fc78d22e521ae3c691ac8f431e343d047a38f1a1e8a3ddc78f0f750dc61dd837090a321ac428481590d62052404c86b10111ff643587fc90ab233442a48a3919a232a44bc8cd11452236466889690bb233444647d390ba1f4a3f3c85d0fcd1f4646087d091032304440489591f22252445c8f9111520c647c88308ff323e43fc4889922a2222424c91510911b8e49086e29067248441947e992421fa23e4c9210f91224e4908892917724b445d4857925a215a079c92d01e50276496809c909b24b442648bd91e2242a001c91900051b8e47f86e28cb3239c32c48bb91ca19622d8c8db0b6122de46c85b0916b235c2d8485b91aa16c22a5c8bf0a95216645d854a90af22d42a54855917a152a419c8b70a950b9642d82e49003215c17247ff90b20b923f4c85505c907d641981f481e71ffc07947c9900203ca04ec7e90139000e3e480028fa31f4400147d38fa6000a9a1c61d07294ad603092e2a513017495a527586c64a22377c15924e9177e3cc86ee805b177c01652818b1a4a0290cc365243148863ca9220872f01bc1cb41ff82ba07fa3dfc7970f7d1f0e3cb87c28f8b1e5c3e241a582b606920d1c15b0345103e1b2840e82fb05640be417b82b205ea0bbc15902ed05e60ac81788343056c0d046638f36198a3d6c7950f591eae3ca87aa8f531e543d4439b86c60e6a144c15f051105d60ac81748f631e543d8516b862245aa1c1c3610705093e036824e8a031884280521180da484296cc06925b148d619a9234819b1e5c06651cf80e2473a8fbc36123ed461e2bd9186a683015c02e8f8aa67f10e41c1533d85ea0bc415e528f893a140a3e7c1d90f9d478e0e391be846f0ad4947418f8c0a054c8f1818e846308c41758236a6770f648f65339807a0f64049533780ca47b21b8c03306e14cd6086801701854cce03293318c3a47b2997c60123c64a62900c65b0d25208e3018823240249e221fc5f1087d4cb6030808ca57b076443e481390260b94466885a90f3018c0e392c2905b2174416482382a60d6c4118879031e4af41c6532b80724902994c2a905f54c9e0ec808ca64b017c0475323811a4c8600380dca63f493c31c531d807a0fb4161531b8c36196c2e751e3a49e18ea127c15b0572478a0d3c15b034e0694154824ea587056c96152878c424a1a1b8c3590bae0dc298cd17d067d22e61ad88b88983188c159928e89631304258531782a608f40c6531586b20dc2989c153031d4c4606f8086835301b40ad82b903514c3e2ea876524f146fe0ad91bea61b15c42d748b989b60e32454c54b1152245445c51bf856246fa985c06b23a94b0e31192c2a61319742b0530780e247420b4c1690fcd13e627e84f8a60b20b42d8885d11b54a4e0379292895b12b42b0450186c601bc280839aa60715dc26452178b06485a3f6c9190fd94c061cf808ea5ff00e404952fd807a023a429c92d10a60b9297dc35304e94b1630b92c4a5f3093417d52f78dca1d4297ac1ab01294bce2e286c2a5e300e4047439986c6185c1f28398a5df056c8df490d8e5e243441644cf8e820b02265c4cb0a9e133a976c31304594bae3a08508a5d3077c04a487d807202323f8c7f110f94b9e2da86c2a5cb156c2ab8502a5c700dc04652e1806e023a965c3ef25954b7e15a8124887f0d84021843ea5bb0d4c16a52db8cae1a02949c61706c60f8494952d984a2482296bc35b053e4a5c95a92aba556220221fc43f07054b162f592c489f313e42b052d584720372969c03f01894b4639885ce92370f5c327490d90ba2432469c91b11a616c2967c15b034d4b3630b83d7259717ac32852c9813e0372963c65b0d2d4b161eb864aa587)) (q (ReplayFast.packedGroup 6 0x1d040918506a9170d0ca44c84f10c5521e3cd94858cbe1582a41c56927b9520608d8121004151fe2c1878f0ad220caa3ec49d0a1951ee24e8527098d51e61b08365088151de2b29422a8eb160c9e392150b3951ce03f80eea8e3100c1fd861723a951be3ec88aaa8db15a4a2f53c7864a4f1aa35c56928be46f42ce546988e21604a33c56928be51968de859ea8c7168407594618ffa233a108c55b0aae141a106c21105b60832a2fc30d016604f2a2ec4930889516e8788f1b074e4412a2cc3b9076e3cb2a2bd0f51e1e0f1487f505f8cba103a81aced920be06c481a417d8bee05f2a2ac33928a71ce4131c5910f85097e13182f104bd514633291c28583064c160542188ca5082a27c58d289b0ce43e2544b8e3e341aa24c6b90489511e1a09445a2aa1ee2a21c26103820992a20c575238550fe31181a2a87b159c435490b83de242a07ec4a501f950ee18a91c2a87301a40d054378b22488aa1ac5f302f1210e122884308b54a9e2df92a6a86715ac3d14195832a06741694913922645aa0bbc5f302ed50c639d87c2a85f0b8c149542d8d5e1edaa15c19304b949ee33a830f117e02cc93d53c78b064f1aa14c1ef041d509e8af93f4919715ac465527ba4f60842a12c2df0529508e2038426a8430c8435691938b12464aa0fc715058950763e888b6a7e7161c9f9541b86421ee29fac58927e9506645684eaa7cf464c36b854527ce23d29fdc575062e163419a91c30f861f1434393faa82f1abc3dd54158e1a5022a09c557088d50463fd87a0a81f066415d540d868245bc3d1540b8ab6111aa04c317280f15d43d65405911a1082931c2a324c61ee2a01c40708415006318876aa3570c2c8d587a0a7ff17d41c153fd8c3e068a9fdc61b24354fe68af87baa0db06b483653f78fba245a9fac6ad0f754fce38e87b8a7e318c436d53ef893a14129f6c18105414fae203845aa7d311fc4905193a3261eea9f3c893084d1ffe13c81810ffe210412053e58a2616829f1c62107294f864508456a7bf1ae43dd53dd821204ea8d5d1ab05294f6e3dd88a108b54f6624e84c4a7af0bc411753d58b124f229e9c7d712614f4642a8934a79f12ac2b053cd8e5a1ee29e5c11705454f2619293c78e3e1ee29e2d3bd08454f0e8cf93c18c26193a421c84311494efe9d9812ea77b225440848ad915a24d2446c88d124d4eee2fb8176a773103c2b053b7924a4ed644a8426a767203440253a3808a4e8a9d8c04502e94ebe0c9825aa75b17b40bb53ab82ee05d42d9800503494ea603791f0a29f0f948a7491b8bd6246a9d3c61103194e9607b82889f3301a47cc53a381f204329d0c24510821ffa9cfc33b0f854e762c687c2a73701ac9984f8780d23e1a9ccc853108a0a529cbc853106a083a979c5bf25e520ae415839f05de021a9bec04526f94e562f28fc2a7270bec9c8c6e705114e3e2fc804902f54e3603682b1259d4e2e0229362a71321841a141ff8cc207fa988c025009a4c428dfc1bd237d4e1e2158560a70b08f4225538387a623c29c0c5eb07ce23c602188f0a6ff109c44a8858a6fb075496e537b80de47ca9bcc5e506dd4db630b936ca6ef0f9c32753758816198a9b9c6170c9d4dc61cf9340a6df1dfc1f88652a6db0f7493a41a7a6d6069c2d9817aa6d708740ba53698c4a0692990d321011d4d9e26885ad0a714d961b791af0c714d8e2fb817aa6c300d41d2816b23f249e29acc5b323d94d5e01d8092a6a317b40bc534990ee1f540b553418bca490c8db9314a5bb17b40bd52d585e208ca95dc3f301294ad62fc8178a55f087c0bc439980ca0e6294bc03b02e948b603291f2a3cf20640b551e1807602328e8c05f10f945d61ef808ea0cf095406e506184aa4b227e1c0352629112e30281b103191116222855108953e763638f9d2512005c95d4f9d8c22017436392d503193e6612c861f23c13e1e12c9174896f4a5c91f44a7894e1bac07e44ad896e12b245cc05b1171071e7ce905508a23e1c82a8451038d1fb62ce88331189071e9a893570fda3e640e3806326a23f0c04650538a2a2da2821c2850bbd3e667cc9042a09f13743974fc3807a47441fc4f9b8b7a1a4a7ccc7ed00c647427c8c51f1f213e4e30d922c8fdb1fb48204f918a2a36ea7c7c6131f1b179c32647ed9f3a1fb482a84511f0f4d441f290528fdb1fb4228905490ff47041b547eda0aa4d443f6935910fe1d747c383e325ba410a7c3d04f00ca3f0a43fd05520a6019443f4f3b80ca0232473c417247921fe229906123aa1d8c310861d20cd1fb69ac9351073e415447383f707ca0fbc3f68f8b1f263e447c793410c223cec7c384db071a21fc45e8f8d25ba3e6c3bd8f989e77184403092b5265a3cec00480230832049414c836d10da1b1c0c8823923ce184c36192c104e609bc330835104691fb69a888e707ca4154957905508a21fb2063c225018d3d462f486150ede19323f6d35111ce0f941fb93590fda00dc971800f20860d4c0628f51029d411e2c785ae9ea3163c2b985ae8fdb4d4447383e507de411c9ac839f20aa3d4420c802f0132038402a836d10da21c43f687eb01ae02f495ec239040209ba473c8e71f394abe228903091cf239c9a49054a0b315d43d44f978be21a4a7a9c5d30da218d2473d03726a20f64032839f20aa3d4c7ca8f8f0c0a175c7c688e71e76) (ReplayFast.packedGroup 6 0x52c06795b5048a16c40f887d2a81f047ca0755ef867a053aaf6cef92ab241baaf5c587282d57a6087842eabcf020477c55e580fe3be2af1c10f029557863a08123057d577e2908f26abbb457c9ef55db8ad6106c3d1472b8e4e1cac987c7cb261d576604a8f02abaf50fc8e781a100da142276ecedd035e3cb2aeac46d01d9574e03f8f02903b207438048ff8b2a0cec47f55b1ab6234d2ae8c3050f41573e3a687c6ab9b3d8406f8fa2ab974c6409b55c98e3e50b2ae3c23b0f6d571606f8f02ab87556483852138d7e484a6cac47f1b295706449953aab7f1c543e355bd841e199433b92211b4956ee8bc921aab730ce435f825d0c46551a7ccd319255523fe47f8f992a8d56de2ca93fd11fe551aa98cda52a620d1aadac1f30d4a0912178c2f1046956ce18192aaab632f740c08c9eab5f1a7c38a9546ab5b50cc6d053df8b124f7aad5d2ab1b4156a61c385172149569e324878aab4b219419f55a38a9e156c22455a197b250cc5e2559fa2b22f62a09c7a3233653b22a6c54d282556763cd81fb05f555ceab980ecab37544c5f65599aa362fb2acbd51b181d08ee171823b054155de2b783112b2a04ea35ac0db2aed113606a832303de0c3c3c6856f01662464a8d880b102220f442987f9107208fc122827f0502039c10782090c16061435a844d0cf2009c04e941cab2b466c8b5559390722042ac8c0cf085d563e9558d22ab1b4aac646558b86ea51eaac4c06d0349561e06e842eab0b2254a9d55838ad619f4a9e55818cb608ba47fc1a911fe01a421752e78b664b9a7cccf9911fe01b40a5557f822e04c2abec0a929d955ee0f682faaaf311cc076554d87fe5534200557781b20082553c31d06892a8e5518aa70b9d55d62bb83752a3a1312a5cc30f0ade52e4a8d553f8e9654faab9c7db10cd55c612e956704c155be0218402a6a301049a8556d81aa31caab5c06b07fd55a603492c2aacf01a4967556580fe03b2ab1c1811a6555869558bc4aabf01fc5ed555d91a205aaaadc40307f201948ea555980c60682aabc05f085d55560708f60aaa711cca3955518922553e23990b6aa9b0ddc248554ba73e531c06655498d3e551e2ca87beaa8b546c62455438d7e173aaa0d50f0f4554fe3a285ceaa7b02dca9dc467284554e624f84c4a6eb07ec9ba55378a6a545aa9ac31d0ff554ce8b580ff0de2132aa98c861101a4aaaa97c4730dad54b645e88b4aa3f0b8ca8f552b8d7a4dd2a94c73b273d549ea8d9525901a548e4308346aa430cdc13252af80824abaa8fc0d5048954762ad8440a86719cca19551b8ade517aa8cc3770bf5545e1ba84caaa2b192429a878aaa2722fc2b7919b28bd54462e7873f033e0af2a87c9290fba0d1aa86c231046a07dc139550b80fe04ca39fc7350e7e173a0d3c1bd034d485e3c79216aa0b15eca8254bf8c0a52faa47c305291d524e1869492a6c317949b044b7876e12daa0bc327282d536e2ea94daa9b3178ca6c547788c651daa4fc5eb293d4f7618493dca6ef17ac9bb5385809e4e129a0c035268122ee01993148f231e4c45d46598f261962371c7910dc507d60aa81f4832f099c0cb5509861a525a9e6c325279953b618894ec812301940485379806a4de2a5bc1c5296d4e9e02e93a69237185c48d5507877a4ae29b5c1cd26d54a1e1b1928691ab016c46a52b580924ad2a20c31528814d361f7934ca2e701c48b946ef80921bba98dc32f24464c6c3e155058f2a4e1a0cbc3390d7e065c8d255038aca11ec2cf542fa85e0822a4bc56d292d54062b483090a3e16748de94828333066402f81e4a9ff064c7d753cd8b0e4f32a7ec441088a156c05484cd01fe04daa7dc58706421c74a228346a9f3163419a87c2a9ef0c0419f52ab8ada4aaaa7ac5830b3953ce2bf85690b3953c606f812d026d53be2ce92150f714ebe19893aea73f16549cf54ed8ade04f2a75c46101d553a605a8d40a9cf01a493452d18d224882955c0b5027910f639b92d0885f0cec95542a7885e10f42b042a5854e0b7c15246bb8cae1aeaa72c7910f261f2aa71c0f72721112e027844a81230f7c04854e1a3824e52916c3ef2459537e32d94dd8c3a1b02a6dc6010ebe18eaa6cc28f02d5535e00291eca9ab0dd4201531fa63e06328dbc5e5236d4d262f28035269146de01a91b6a6934a841479348a4b7184402e86c724b60632a69c0350bca490a92cc01524b146de1b791b7248552a61f394a8a6a71b1c9229353251153462eb836ea99f0f4ca5451d3a3a61e8aa65c041299553360249434a96f1864a5b54cb8be608ac0bc54c98bce4dcaa63c61b0d8550d61109434a98b17b40e8864ea9872344921536f83b64dba048c0370121530601b80c4a97f174c0d88638a97b15bc18887a2a6d301c49b454bb8ade1e8aa5cc81512521e8aa5bc5e70c9d52d639c8502a94b17c401e83e929494afe32d92bea9672d2c05d8af08e0b1c143d651dba3b61a52a58c04502f952be05d8ae8a58f17c496354ad808e1a72963c437258d52ae028838ca95317c4a5254a78c021d8c31d54a5886e0e0aa51c70d0f5952862de869aa93f0fac3bf8650a93b05b41b7549b95e202d4613549983de1e3c1079397106a457c41e87bd053a0902a4bc0bb027952561b383630a09524e2318565017604f49de9476a92317c42f784c4a91f159ca06548d8b26))) (q (q (ReplayFast.packedGroup 6 0xc949fa41a183420cac1aa82690f0633dc69a8c4d2c9609e418481630212135409b542d9ece4a0c822478383420cac1aa82690f063f1413c92cf02c6135a967d6952dc9135e18584d72a353f165ff8cf31a5302cca8d88110ff2554a3c1ccb51a62303cacb867502c659120d0c14f034259d4afc44d7821213564078849052106863c681a10f0632d4639856f2bee0d3475a810927ba4efc4058811101e043c8af87f9100e04d428796ed0df634cc3c287151f8a10bca2980cf1a52585c07684d70a32135405480b508c2346442b8d23080a48da7e2cd311a6e594ca16478383424b3c7e286fb2dce060483895c3287e068c30c87832abd5b9eb2f96e582123c0c7eb960f90fa00e4008810c9f8b3f14632542f80120a22967d0e503431bc40d092cf03421bc4b078cb5181e34d4acb830b02c602cc408880f10722124a17560f83424eec378960f2dca598462656e58de25b94b07566182c64112b07ccf719e62ffc05986750f4958360f7830f2a360c8c3c68812ab6333dc4f689f1196a31942268bfe834306840a753998bd21c4a41fc3050fff598419f41a1ac7a1bc419681a103da1ffc5ce8b9317ba2eac185827906461e3408493988fff1ffcadb80cd0d3e20fcad89070907f5bb4b0683230302090441f891f22d55836b728c64a9c709e42b7810927ba50e68d882948fff50e467b8c9f1a6a37446e483092ca61e3c3ff5439adce5bb47e2d60f287258320d0c1a10de23f145ce8bdd2dca2eaa7e2d6ef19ee56c40848e371f8a538c17d56ef8de25b9cb0796ed996a45ac2b796eb924e45449ee41a1a8720684036814b002215649c956e98012004404656e798ca31ccb72c10904f215bc8d547ff8d5e1ffab71c70f0b9d1e962b783110f4a53b2b70c233045e01049b156df8032002c06256dd86ce0d8426256dba7ea3122b6cc71f0e5a36d2b6bc0b318395b5619093f4ada70c0410555438d7a550ab68c301041d3d8e24896c91ec55b3e7d68f7301be3c62b66c4912d923d6ab65c49f0ac15b2623984671b3d57167b395c51f4d5b1e04080ecad8b14841e856c38aee11242ad84cc9b0711cc6c14d619ac23072b60d17d29ed5afea898bd8ad2f3d9cb4b8f02a5f31e5c97c80ccad7b0c948c956bb871e1002b5cc7f928e55ade03f8bd8836b05fc0da56b59b424f5469156b3864216241a19155279117162e285bd0ead5a666e396992a36564c47c56b181663d82b57c527093a5ab61ba91d8ad5710142244d8388da360ab54c5ef0d295a9e8ab87baad4b16443e3509ba13640e41038f56ad4717cc34a56a18d3e1ed26b0d5131ac149463cd9250a3271ab42399192ad3f1274293811f8aee0dd42624119823e0464010569d9b9e0c94699569b8c8e124a967cb892c9a2f72130c26104b6187c96756998166312a8fec57723f907fe05980b51869028e05181fead2f4b8c01b800f01855a5603f8b889d6b01fc5d54ea99d523ad406f80e31eb55a4e0679656ad2318a436d568f8af6488434295baabc7033caf1568d821e5642b45d557011d5a261a3885f2d0f457c9ea5685901a517ab41c723279522b645684e6ad0312942b0567f82fe0aeab3ec649011d59ee4038130abc30cccaf04a6d94da29c40105431866a50c2b3cc32701aa1ae42c48467080e210aa07c333281d59dea248dcaaceb01fc5ee5673ab26083ab38c321068906160c38185283959be03f8134acdb0c9c9ef48e9830e23a2ae3c32322be2134ae38852acd714a48b2566980be0232b33c5930295599603f812eacc716148e388a708b6151c275559b993e566c64d5661a2de45aaa24c32701aa5122b2fc07f172559762bb8440acb7121407756598c5e1b6ab2bc5930246052ab2ac6210ea5594e19183271a6d59463118752ac9f454449a564dab2a546a3d2c8150f49566664f95952b31592e0598c4cac9302cc62756478aba154c26356458166204441c820cac8716548bc561f8c26587aafac4672c694f9e0fb8267045d4ece23f83270d5e4f9a836d14d01dd40f69d98134a05b4b8c01b95f49da73b4c81e906d1ded3b4e76981b1036640b29edc58927b5590602f806304b556ee3ca939f019a165430d95baa7af4f5c1aa563f8646572276fcef920de06b48204ed39da606bc76f563d865658ee1348354ac7317042e386c0ac6f20443fc963581aa03aab19c0b5027158c618892aaac5f1abc871562d862245c2b15c59128993bf603f8efca84f0c94a135629874a3c42b13c0810a4204caaabc0612aad582e054960aac4b3be47e781272011504e188856f2825588e0948ec4ab9b045c80447a592521e9279ed5cd1df13ad675a8f3d01ca3e82754ceb51d5203847795621ac260a8ab0fc6150f8d58768a888faac370bd41164edd9dba3baa034c62300d206923e0c64d249618543e056198c2a1d4aadfc69f2b7d585ea76914d01cd4efe18893bf22e15686188956123365682b0ac48501d9584e426880aa4cf4b0493356118a4e4372b07c18120e1583606a8fa6ac174544a76532380be4c8ab04c51b21b9581e34f87c4ac0b1abc36290e2a36718a48d9560380c20492953c61b254e1d4ab00d5b9271a559c21755ff81da1b643fe88fcabfb0af438a87bcabf701b48d655f9ab62570eae18f02abef0cb41aa55f5801e0312af9c39f0c7549a60f581e300c649a2af8c10f0222) (ReplayFast.packedGroup 6 0x20ea8e5d1cb1a65499618a95f69f8b594c6398325194120ee7e2883aa397042413c8813026d20ee18a8cf319f2319465a86af279607bc059830d041e526441d853b22a2517a7e2c0b3061a472c6398279062a042409b880f1092499241ac0d1016620d47e28cf9064e31927e2c2e1061a0c547e283271936042409b88111072083c3328677244232327e2c30d253a372a41ac2c701660c3418a832d1f8a33cc67c8c650d5e1e3c0f793cb041e4e5c41a883b04ee457c41e91510482517c0bf853b2bf94f2e33286772442337a94ec109026e204441c95bc9f8b0c54059830d021204dc4078fc510920b8c932d1db0de20a528edc5790f59472e059830d03de5c1c7e2c8111072083c7d2c6651c4315e4a1d428b85160822701c05d253a4e9a698c6f12cd53136b3d880e91f31baca17420582ce10ba068c0d1029d059e12a82708217128424f828881a33f1408588f91a6a0814b258c4d19ee0c2413c81091b9a04dc40788490522059c14a86f50dfa202c426883d22be372419680d12b3609ac8e540d195622abc0f783232c7e37442ca80cd273e1a7c38a824504820a8c06881872be123e6163964b19ee135e0848f67122a3f5a102d64b040a34d41668cf709ae327c13596f889af0c8c62681ef19ee09e41848109026e202c4298e03122a3882102d64b059a31346988c9f1b9207bca948dd119ee0c2419686af040a202cb834205864e1e3c8af883d10a6090413b817f2bc23e9415e410b9f8a042c47c84d7040a34c4a8d88151252566c0f7969923065c3a61fc26b187d23e60858fc5040a34c447c417d807605f2698c32d1a61472e7b089151f9d23e67e2810b09ae546c4088839101620f405995292b3607bc47c96769f9b143c09844d7840a135c5ff8c4b1ebf5bfcb7a4c3f83264cf461f82c089af0cb426b8bed1a6309ac1aa82e905d653fc61fc141275d135ea948c4f064e3f32085cfc5021634c426b8c0f17da0c8c1968bff04f25bd4405915f109a3d7c9cf94530e2a4f2c61f44d789ae34c608595b10216472c639959703de02cc408883911f234c28e5c27902165834acd4fcd97fe5bd4405915f2db53d7e62783252db5042e102810a95530c9439692652799042e135909c820b041408587d2889b1a7c38a87b4840b0b1c10295b1040a0b341638f5f09ae033434f951b101e2124405883d061e113437d8109052a0b8c16f827918e655b4122444d9a662aa4555844d19393d7e16682c709ae5664b2981ef061e1e34a8d880b102a214c4948279230634ca36ac5ef23b5081613582cd058e081426bcc0f17fe312c18496f5021209e437d9438840b0814066939f0d3e1c54b87951b102a24a42b7886b2a36204447b88390ff2202c42680b3061e34cc6e382790cea11cc26b820f0daa03bc0b082e10c5201cc150817f03c908161028cf919ea32d4a8d968710150816187951b101e21241028dcf9a6e373c7adc2790df6387e0848294840b546c40a8929101e21244088895101621348af80b3061e1e348c18d332d3a09e4429810909ae0a541028e1f0de2560cb5a85772396164c24e85611f9a3d7c153842d098a3d6c293846d1b093f3648a84331f99472e6da96d92795387e70089151c3d3f16afc8bdc848f15bc5ce93dd101620548af8929239609a45c98bd910d62f6ca948bdf064e4fd20dac1b5048e33dcb3a8c4d2c963724184810902c604dc40887f9106220e4a3981b90da20832123c1b5048e3f12a16c17721c1091ea1692ce836b091c0d08329062658ea073c1f70cca462c11780a902c2039c07780cf0da206d412d56e78652595c2148ce90d3e2302b02c2850e0e177a125c24b26794a2e0b18f019ec24a0c8204db78366426248bccf92306373a123c1a1048e33dc6e4967502123c04a949235273e37346db87150c62146c09a8809122e1daa780ccf7021259d464f8dc91ba21abc36280d51e013e9638a8db70b0e1ef2123c1a10ade3e94a949235273e1d149459399048e557c0848f032aae5b9a9ccd6b71b8e36cc08493dd0a3640f2945ccf319ea33a403f86310a363c0c86f928b21b93e969cc8fa52c0955e62b796fb1b8d3e962b793dd27323e9440887f900fe0354abc56e79e0621f47eb51d180fe3f5608493be9f4b372cb5b81090d8a035435c8f019f4a3f548e88f00ac0b33ccb028cf8a7335b9c63242478df618c4872939921bd090e12382e104855c3e5ff951319e55c362f4864d0b7e1c4ab85c5ed04615c2641d91512e0f042409b570584ee0af2a16c163016650b2b81c66508895c06b56855b246d5bfe40a89292305566664e86fb2b31472e19491caadfb15bc64e96fbadd6460ab7cc1091eae24547e541a18342053aa45d48b23011c3e38787072a855bde05988111072082417184d6834306841a8909cadeb15bc9ee56f3a2e24114147916aade31c3c3c55199862215bc406891f23315bbe13c892f1262211c42787d7052a0a8c0948768adcb00e408656bfa7ba203c40a884912520a443d181610cca08bab22d631233650caaa9c3110ade202c48e9199a9da46643d141a183422f74aa9814f06560d5413495f9ad7e2e22aa9d55304e64272aa9c1a117562e4c1918bdd0ade2e7413c830b065a04249ee880b101e457c4268849052a1bec5ed955317be4e7ca29871527962f3aaa9c32327bd06860d0814e8f07)) (q (ReplayFast.packedGroup 6 0x24ac65a8cdf19e615b405a847f155233a42c99427112215e424e8561080a109c332918b27ce02847e2492b81a207c42268313065607dc3ca82fb181e4f7c13b8267292e0c2469195ab2e0e563c38f80a9064a04249ee822d0a7605843dc892b0521348e06881f1089a0c4c19581f70f2a0bec60793df04ee099ca4b880b22be0c4c6e38d22aaa719940b093e69b8f0c942c487830f721c7c6e34d23901e212440888950612348c05a8109052205849f386652b2d4f562bc91c2981f0c4c133929c889b0c4c19582672bfa113467b8cdf0622554cb18915f102a24a4a5d866523164f9ca4b816f19ea497c9ea96e719691136afe831304ce07dc5c4880b2bf2457c2268c0f064a09e42c487b90e3e57c46e6444d8b1211325c4c30925562e246d155fdabfa33dcb1d95f919e958ee13383132aa6457c2c493d5089a32d2afec31304ce57f4b1b80a923161994b1d95f9253a5af4607563b86122e246e4563786125c1ab06c27902120a42226c32b04ce064c1638c3f089a4692afec3090626099cafc929d181e0c94133831306560d5494e88151252202c8af82012bfa1994a5d93f5238957f62bb832506261954195826703ee462c9f380c102b206f48d2825b0d3e051c0a0963923421ad428584a1290e1b0430e850d2db21eda607cc0f1a6557e61899498abe3042411d55eb8c9214d4a6a55dd84f208eaae7c2ff2ce1571e38e87689f330c0c7cc4d31a2e245ac07f8d30ab434c649ee557b82b2056c0f141f183e2053a904d2090f11528e196944985a60d523f2c7e525a5373e164835483e307c45c98dcf17ba03445ec8b9d06120c4c9688bc52ac202d423f9636a35715e4a514dcf83e22e74a248bab04f20c245ef8b932b4246ac5ed8dcf230546ae13c856f0f1e0c2408493dd2356202c55486f12b8e2f3c38a85930a5212742bb8781098a246c281544983e2464e2b78b9d048e0b244dad6fb17b5091e12380d083e30cb4068831304da525c0f8919304da33d467c8cb50e3e319467986af13693286203846708b507c606891a903e2080418494492af6328469b8da504f2042406a92ab0ada02d420384671022203c3fc8895109203a4211829101024d02ae4c6f10f5555ee36296c909223684892544981a24f7e18992d0a54f05bc0608230a35303448c9c3131b6b09b494e4da18d721ab464d42499b8e3684ad580b508fe202c408915f0ff257ac07596931b6907c6068831304da0cb40f88cf718ca33e41248cb5292e33d4188856f27aa24bc499880d123e2104a7687a30152199411981ed289109260f88c6519f233dc4f789f3049203427e2c16f018909261368313058e0c9c188856f065a035435c93df125e24cc406891f108253b43d180a90cca08cc11881ed05ea07e40b78249023259fa6e7cdcf12392aa608b8aa8989702a401f8137021a202c07b957b10a52e26084917084770c242b796be83e303441368313253a0cb41aa82cd17121e3c1848fc50d8a464c0f88c0f189624bc49882790e3e1fa4427823b2191464e64e8dc70d5e43225c4c1091711373e3c7871f2b8d312eb7e8c9e981f3d7c69a4b89861237446e791b122e126d686492a7219907c61848fc503e255e4b7e856f0df621acb7689232b9221246e741f19ba2327c69a963f1b9103468c980d103e22e240a789b1136a0c54066939f0d7e1af42bc921a9713053c8c980d103e22e24ae7831504d652646078c4f18961c7c62486ad219a46a486455cf84d60c5494e4e0386b6380aadec47308ad56c621e942f8af650baacdc4911ee9464e8c9814eab3333148ac8cf2ab2f348cac6c56d2a75464e06881f123260324059958d04d65b32ac6c0b3061a2f645e295610ada561633b95851021464e18a832b0f2a4634b4791932b1a2e7467c826b064a4a7465a558d81660c3418a92210cca0b84b84820eab071ab4a975193862a02cc186857b0f5a1bc48c98bdf19f209ac94e8d3704f20424ab6d439026d464e18a92210cca55b48c98cf2aadb02cc1869707062a15ec3d686f124421994059830d1022203c41c8849041e0b8c70f5499865609aca4bc2cd06a9514618a87aca85f1a2c38587a8a72f0cd4ae7529d86520b1c1aa52658dea1bf42d851918c2e173a646c6b108b52fb6003869c935f1c343d4483b800a03720f8c1f1029d20d6199965683e320d45ff830901a20c540f88795065a4634b478c35255620443fc8bed03fe4a74624483581a20c540f88795065a4634b4781ff019a1a7c41a83071076326cac68c8d102219dc23f91909077034418a81f10f2a0cb48c6968f03de0c540ff883b106b33cc63293cb19be0c3426bd4292b26525a0f8c0d1106a2e245f68c4f064e1e3c5ff8309136626bc62484d724ca0b341638c4b181e042413c95c90e3e24bc49896ef101a1fa442786f50dfa04dc0f881f305420a8c05881110309135e1a98c4f17da31245ff8309062a04249cb8c0f04f2135c0ff857b0f5a1bc414a884522be58fc3868c4aa72f0cb418a8c490d5e0c9c3ca918d09ae07fc2bd92210f5a577437881ff0d0a2ffc0848309136a2114918819b21c60a5430d970489af135c5ff529d88fe58d241dc109061a04dc40888390af2514410748019092200241ac0d1062a0c340598835173a2e4c5ec81ef021204dc4088839041e199433b9221178920d606888351f8a) (q (ReplayFast.packedGroup 6 0xd4c7804c1d84ea3074b6b928a9a6b4eec0bb87aa99d306d404e4cd3862a327e1948dce98e70c548d54c4b835602725edc23d20dd2f3e168909c976323dca974bab85fe0a525c9c34710be457cb6a4b898d8a368486448ff850623fa557c4171ae51ba631086e893db148409a49b583de0c1c3f449238d72328247fc2cb29fd23b641b87e9051a082a474c1dd2139212e18b92d0902754949ee4801954e5224152479382de2ec2382c3170e091bb618b82fa8d570b2c15e429d892642da068c57708920344223429b845a196c11fc5f30d2508ee355862b0db1086e052840e83430cec3cb918d0342470a06ec017002203720f8c82d11d9027604e814e81a30dd4249409d83e20344189809d03ee09a410d92d104762e745e283090ada02d49558811112a54ec33295f8847709a40fb832f06261e5c607918d05360bea10dc0d1013a09a40fb81f1065e0c4c3cb82fb04362f748c994a317562e742ca832f28a648cc5e78289022e042407b80fb1f7d086e19783130f2e09a42ca844d181e07dc17d823b19ee33ccabc8cdf0216195410d91b10182494c11f423b83ee0bec13b830904762e24b648811101e205444a8849125255b46d18109080e15b405a82912aa6109a11dc23b2c6e02a447491ca84770c2417d8277101e2124084823b0522472c0b08f5a8537348c0fb95b9019a4e7c35e86eb0b9e0a2432a8171002e0024062822c813b02740f880d103db15e4189832f0f2e4634a1d81a18d0e56ea04ec09d17ba15bc3c68b9d06122e4c0f8832f01a20c4c3cb829b17560c8c0d0829d17b61bec8c1891d1246249c42491512afa07b214ec279065e514c9cf8bcf0e2a4f7408b962083430d4c0d0429b83e202745ee856f173a54a44da409d83e203448d4809c847f15dc2b08431099907b6191827910a607b48ce40f38cca08c204ec09d01e63194acb8cdf2b1e20443fc95f481e702745c488110ff203cc64f8da3043302d4afa40f3862609b4226856f0f1a204c13686ec813b23fc189826d0b2a1134197879701e633dc4f689f118ca33d465a878d06220c8c10c821b03da0274ac79171015602c407f8101047e0a7437886f30df21e4c33294bb19e62474491883d10a641bc403829b030a04cc06f95b48f2709b411896c302de0dd4669968b2bcd0a76189826d089a33d411f832306221e348b5891d1246214c3eb906f053a1da211fc5770a361484674958b19a5027618885950f2e202c4078815100e24a4a5d916b0cca176c378809d19d2146c08b8549026603fc04096c306ea334a04ec32306221e34429827f050220f44f889ed013a02ac05880d5048a1e4c11f421b99ee0c4411982fb0cca1a3c8d894bb124e45442bb810b22e20a9c07f84cc843332d4189826d089a33d41918cf7062216543cb80a92b1e202c4078815100e1f5c494821b03da0864a5d916b0bb60274674851b0e46045c3b581330c5201cc0f2409d8aee0c8c188878d10a609fc140883d13e227b424e856101aa1014b0b8245047e027403c87938cae061210dc3110f1a0c4c2ca832f0f2e0bec13b916b0de215dc08585610862133407f8c4a81e723fc189826d0b2a1134197879704020c2410d8c73155e2ac464f8dcd1a6a04241918279239607b440081610462471442582950dea1bf4079880b27ba14fc29d80d50d6211cc42145498a3655fa079c32310a615243c98dff1c6602ac0588185022203ca425c309108a212c42991510a824f72400c1090612135414885411001472e69a8279046608b417d868f02c205bc26a85632362042c1539253099946c637387129ca316549cf86eb263534ce8d893dc98e71e342b7879706260cbc474881383da3d7c1848c9d1a664f741918279102523a62b7822d05f6058413b84d586120424172c4d527b9086e184841111fe165419783130f2e08040549637101e20548a88849125231cc5578ab1193e373469a8109064609e4148829502c2178c37a8f5b03da086c17287931c66394447486829eb715dc17d822f0866042c2b04c7381521e3463986ed03da460c8e546ed865e0c4c3cb81090dd931ce1848c9d1eb631ca8e5c3091a660c8c8e5557986225912ab6c309230656b4abc53e7807e04325d8c0c104591bb617d827704751136197949683e307c40a742478dda129414441f1848e07c40688bdf04ce0c4c195844d0f2a33e418481f705f609dc0848bb11b4a15b405a92ab1022203c44a8849052205849f395618cca54ea5d8c3090d22461c11986f1015255b2226ccf91ba20c4c13381f70212303caee8d36848f07c42268247173a0c24ab0959f176155865ce830901a207dc134963b2ac209a408495fcac770c5c34896e1230d57f63ca8337062e07dc17d827706122044407889510920a5414886f102c2461c117822d178a1994054958cabf35b843d54247889a2f741238b9d0ade0c245d883212b41091e2268bdd0ade2e740f889b501a20c4c134856f173a0c240fb810927ba203c40a8849125252ec332822f02c2091c5d582790521091e1648246850b0a1415e55f184ce064c19891a4ab570c84b535597816a337aac7d4ed19ed4f7eb3e81e0889b11340a74fc59e423fa4093901a850f1e6414382fa9b8f170c2e486c09a47172c00f82889257005c00480c4889b07c406883130656099c0fb844d0f2a0bec13b93df181e) (ReplayFast.packedGroup 6 0xc8418f831d18ed4e6678483b71e454cf628f851518854c6e186813ca0a70c348295319a63204f297ccef3035a41aa968d19b11954b3e037839aa517003c00280c2a4f718942e752678a3a30c2925c51f0a3a36428e8c51d0a2a2d328e5c1b3035a4202780cee51e123c0479151c58ab615442644d299a5224d28d8d3f9118546762d09193a4520d1a7adc1591eb542661909216a0a70c44611503b8a3a147c5a95033810204ca817c3bf21dd3f2e2b489189f1f0d9c2e585c10ea6140a7b1c30302793b9677290f7074e44227adc15d045d3c061d28f129dcb0ecc1df90e89dc30c14b384ed78e3e1cb46ad4ed59aae02d45a44eb58b0653ba728c1a90a0538ce0ac815b03cd372e0ac8dca9bff16cca504dd18a3e414a25ac4b5279d373e406813c9b97056c0f04db9901a54226d2d10322320ecc78c4da3866a1d141424da180ca4d5a6c1d53f0f8d359686f8d65035e06cc7704d659daa06c48174d639ac635940d781b31dc9359676b81b12065358e82b8f23035a42126b0d0691dda06c484c4d378b2e053a69ac5670aca3552694c8a30b3d33e6182941099ef3d74103903a99eb0c8c9f64ce99146168266fc51f0ed5331684b8eed025a3f2a65ac301060a2bf264ec51d0102120c1e54c9baae60d1a632c7072dc5313e23b965898975b04a844c1d86422ffe8ab93f2935f15e44d744d7817619dc26b40fb81f6052a5cec163208103ce188880d123e53b4a5d80a901e5248e2b693dc85530bec154825a922f17dc3894913858e0a2247dc2cb03264cf49d740fb81f60bea47cc1ef274120ee36890b68f830ceca9494530249095e15a82d081f70adc07d41ed863a522a07bd36302f617cc3d540e7806e497a04ec09d029d028e003883a813b03dc0f680e7065e028c1898355013a06ac9cf80cd29460aac12b959d298d10f62f687c081ef07b4073832f01460c4c1aa809d03561e5c1649453273e03348c687370eee1dd447d88f9298e07dcb0082fb04b6348c37580fb01b610f407b96e923aa553403f84931b063b0478c81291d9523e62da959d11f205ea47dc1ed01460c4c073832f06aa4e7c3ba87370f2e4634a2982c9013a06ac47d81f7045e08b4b0082fb04b6348c3758e5100121a3c92f48fb81ce0334189832f035656dc76995572dd2580c933842e83db053c1a981ec83ff1bec48941ed829e039c04e81ab014607b467441b58d1a1c2c3d540a38146053a07dc0fb0dd5028e0da831501ce1e5c197918d2d1e03240ff809d0356028c47d91ab294523ee1a98f62814703349cf832f11f60d5412b80a291f71654066939f04de095497c82b702951bae3758288836b57bc0da8d611ac506d604e88fb036a2ffc6948cf6836b02740d581b500fe37fa12bc79705560ad417d8257085d23f640696f481471e5c15582b505f6028c21748fb813a06ac6e48cf31892368c71983112ded20be2c480d5124508662bc84c483034f4c3b540e781ce33e410c8d6505fe0604417884b2a6120be67c8d651ba21f6e2b78812843306040738dcb18962f7c67c83090432212c6d2847f255602d4b5c88108433039c6258cf91ba233a42b782192dd6245a10ccdd10ade33e4184832d17be0b2469b810923a24f7413c810f022e203c26a8db9109205842c9849d0a520a540a585070a0a1bc47ad87752ad201ac769887d012a0f64265418181ce33e46258bdf189e058c6e59649030209d4780418197be313c67c816324f63744b2483151a6a368482240e7843233cc6258b9d183a039c4258cdf030233141908f988303212c66f959708fe464c67a807f01de1ff447e8fa527e1039e10c8cf719e6312c60e83112b3233dc5ce8313065a01fc0c0826923321fd441788f501ce560a0c0cb9d00fe319435787db196a06047ad95ec8fb7319467482c919ea11cc5ce807f230a23ec3ed80d501d92e260d8906e843308640a74249816a41b49554219983a2e2410c8c4b10960c4c8c9824904d25542124c09d065a326c16982490c620d4c8618dff2cbe1abc6e790c899370cb404e8c9b21be18c4aaf8c9d0492558cae14c9b9936597c35790e31b9f3e3c92585e90f55326e781809507ea5b2486c4249993a0c241244b89843230741898c4b013a2e240fb832b04d233a472a918d05f6326ca518283055241bc8d2825b233e036406d96392aa2492c01090c3018206c4116803b1df1326e1348e5503ee0c4c19582fb19d2327caa88c9b2cea3ad48cc892f0f05326e6e78ef901fe025429a810b2d592e266258ce906a62e2210ccc4b2d6e30748d8884b1b3e1e54189830902124aac2b6880f100e04d4097850f021e08640fb832b04d246741aa939905a60bec2c9849d0556141a10cc219193546c662596b70212373c67451a9835e3c6a8cecc1d23270c4c8d542198612367c95588110ff208628b8c593253d3d6e1a981b4983b307419e8f5b17fe0c04acc4f5b9896307419e827505fe45646248e3301663c02719cbd902c631226e6d3bb02ee4a0c37793b12d85368eaa28dc8983b312c60e8cc52e1e33dc5ff80b3062a33cc9e58da31b9a0d4c7b080c90876553a6e6cbff01662e7403f96969b4748840648f82983b312c04e8c1d1896368c6e696951bff04246e7c3531df2583c7e74dcd98964b3c6d1c09d02c6368c18a8d3520820d4c8224da3813a058c67480b31b43))))) (q (q (q (ReplayFast.packedGroup 6 0x1dcc86e876f21ca031c781950710da491410a813907ba192486a8873044641c4095824f201521ce78180512a0e21b436384db2016093c838861110e641145258aaf808a05ea525cf03116704b47eb4873835a4d0495e818c818f08543b787750ee6437486790e50272185484e80c721b2060e1fa8182818f031c268914f21aa136c805914f21aa1446228849582823e9a063c1dd0bc2125486a80c706d621b4922822320e2093c031900b10fa04a47eb40c78822105c20c90e1018e3d9a24ac3e52689088e3089256842b1dd4867877321ba18541cf8bd883070774327413fa1ea0e8c88340918ee61dd486e80910bd61dd409f413997ba024604886450bce190c09c89af177d04e604881390c8a190c3ba909d04ea06d42884091812217ac2f385ed0ba21dd443987730ede1dd432185ed0bce17ac09c809111660c142e88715042a060c86790e521c2411419083590dee19cc333815106824de442f886d22be1f2c35387b6842b433c87090450ce619d48db4183842a024430a876f0eea190c2f685e70bd619142e8909d219e4394870904506b21bdc339866702a24de443687cb149641c40c1822309a21252525d56725de50fc7d390d504a611548714223835a1844781914f21a9085604887730ede1dd432185ed0bce17ac3228139116616ec2dc87150e821cec1998aaf1496427487290e11cc641143398675051e35e46188fd727b215dc22484c5007e085411182730aaa03e435a80fa94971c543b787750ba2190c2f685e70bd602443b9813911661d0439d8aaf060a0c845c38a4b149a0d0486790e521c2411442f86f70ce6199c8af93790f6e21b435387ca970f1dcc3b787750c8617b42f385eb02720244459871509152abe66d848b19a122ce65f90e521c24114339828f1a823f5c9ec8577098a112407c93e690e7433c87090450ce619d401a949c892b12543a0873b1b01125668b87391a3d122e1908587288a3b820b2c06325fd02463b9876f0bd64f64321816519aa1dd42f3864521ba433c1da83a3077a438486c90d5170e3c0c0488ce10aee11220b2c7730ede1dd432185ed0bce17ac3228139135e122c5ee8bbb1a8e43949ec90dd06161c5486790e10f3e2abc8228165254221cc45984951dfa346c39d8d8d0642161ca2344958e2a1d7424a85230b0634a4a0d4efd863a0c2c6e4c34110be213408b918097bb1dcc3ba85eb0c86433c30a90dd17b30e8c1de8f03266e43525c3c41f1e06436486a80911ecd122e32285eb0c861dd43b787731b162f84042848b012a3bfa245c51d0a3237245ee8dbc82731dcc3ba813921b911d62b884c482731dd432185eb0c8a04e43b785e708ea122c3d5851196aa01fcaec44758a2204e42f586430eea1dbc3b98b8708e92abe230965d076a2aba23ac47521b912566c687391af511d623a813f1af614540a68bd888eb127426285710aee2f6424a84751dfa147488e4efd9dfa2d429ecc55b0aa21312913c5550b5d11d69138b5108ea2d72913c48308fa35ca5ecc09d16dd2e1e3228643012914462f3877521c21dcc30a87750b6a2f643b786430bda179c2f58645027214445c34b858aee1312288c0950a2204fc04a86752ba62bc2288c095091614449138b85090e4f5e24990d8970b55348e84511970a09a428886c32ba62c14b178b56a44f02745a74bd9970e04e432285eb0c861dd45ec8095091619ccae98b4a82db05b41b94bd98bce1dd48704b918e824bba5c3c7750ee6437209cc14d02712e1618993d68a230c4c197922706aa09a4361448b812a04fe78183bd219d04e631487730ede1dd432185ed0bce17ac322813909162f6486e90e10cea553c288831327ae159c134945d015215dc26584c501fe15542ad849d2cba11845c2857f0b3e0c448de813e970b2e44188813f102223dc36c869f0d5e488c5eb4511970a14442bb93d9170d553e04e8ade97b31dcc3b787750c86179c2f586450272122c5dd8bd921ba1444aa68bd08917122caa78bbb17b21474aa78bbb2aa62f6423a9550aa9f553caa9cbb7178a14745e38bb7178a1204aa8c4952239122e2458bbb176e553e33990e0891702542458add01023c9c28c8bdd1785122e24590fb2aa219cc23b848f21e5122e24583bd076a553c33995518a3215c4262849d17a1553e04a848f1e39122e04a8f2709160204570448b8ce611dc247911a82731dbc2f387ab0c8a17ac32187750ee62efc09c848b2a9e2b9404a80811dfd553e3d5851917aa2f762b893d889171eac5df8bdd0a3a1eac5e58bbf17c2122c23b90d682731914321876f0bce1eac5df8be10bd61dcc0a68bdd0902553c2bb84cb098a03fc2ad849d08922f54054857f0ad204e48de859aa55315cc95485aeaa9f14445ea954d8aee4f623d5c3150f5545962b8852522c955162b78599237645aaa9dc8c5101a247ca7694bd01525c0a984d4910d261e6c9844aa984f22aa2a98c46f0d5a4524a95c6d711ee2322a77c9af273e1a14ad854d98a3e1682a5dc1930d55528619e8d36a917185c1ca53e5a3264f92a44c68b0e221ec2a41c2ff068550462bf85130b394fe61938eb4987f0b1c61f53ed8ada58ca829c30320a506d618b81b4a7a707f4a9553cf806253629e5c3092905208e02e88229f3b019c7ce51d38ace474a98cc303263146c62c191b10b394b3e27b92cea743) (ReplayFast.packedGroup 6 0x85475346238f321e5c31182b30ea5085674693110aa615742668777042a1de495e87990f2e2abc9d885d10b6617cc16987510566134495d88d51cd237b47478e3f0052088c43d8e4f2382087c1b7841f1c1923566fb8e4503624ad23c3ca4b0c71000600082151d2e3a347508e7511de39543c38e9d0f2e467c2eb8779257a24ec9578e13083e534443691c1248a237c46a92791c5a295454995fb1c892a4e0d8932d1bed29563cd8799001a00ec92a8a4b9bee06c4722493ba57a008c0178179043e384a477c8ef03491e1e7d38e5480031e1c00086cb0d771aec72a4001800216cc3c38e8d11de183410a8779257a0694525863511be47045578ea51cea4c7c7114787842a3a5a000c0010f0d23be9888e628f0f4af40ac87990f36173c006817a8d773e9c74e4001842a17cc0008e9d0d963a5a000c2150bee06942f985d10c1a1de40008e8f0c6a237492288d508aa38a40a08e18800308542fb81a50ba218341ad8779257a195c0008e691cde18d436e88df11ba234c922815311aa115471c8e251c2a4e34ac482511c8d000610a87870bee06943bc80010a52149c6c441a59d2e1d7c75240018bee17443c382150ef24af474b86570c1a0d6c3cb863511ba491447788d508aa00043e586dd1c56386c033893b0e4a363435d8be307e608e46f981a50362390a49dcd7b29560fcc6f940018c1a18d446f91c100022ad452a94d10a6e104424847878c1a1c5410a838506b61de495e85590aba3a1473385030bae24ec2f985f71d0e3a2436586570dba1d7c31a88df11ba234c9228153156a235471e8787271a389a49dc5d70ef21e6c3cc879702b2173c49d8e871f4e393249dc6cb0cae24ec5638a930e3a1c949874215842a0fc4694c5530aba131495e8c77a716591a5ecce7525723a9210ace55042a123a224c6b10d72363210ad2bd0abe154c7d3821508912e1e95e855f0aa6110ca6584408ef34d6463b8e610ef22e1c95e937d27160e7c5ec84bb0c2a1e143294779970e0e7c95e8653170e4d6463b92bd0aa615749c787791a512e1e6ef935918ee4af49c78b869bbf31dc9ac92bd2a9a37a41d28ddeaa9b31dc95e83bf07664e3c7325359873e4af404a4e0382a6380a9abc75f122e3a9227ac75d0f321e5c733935709ea39c29abc75d0ebe245c73746818cae1b2c3404c7798ee39d4982d2bd271d377e9c78de698ef0d8c3cd82f90abe1e642ac82f30aa61e5c17b815906b253142eb83bf26b249ec37485cf0bfa18749ab804b00de01ac03283931bbe0b141328ddd1bc237d46f8829f047a054c6388c7703221acc3929304a6af53141df839f1bee4af49ab5359a98a0eec1df839f057717dc2f985b30bae0d6417982f724ea4d64025806f00e201946ef8de11bd637bc6f98ddd0c0a51146f88657047a541c6fa937705763bf2a83c1530dba0a7c2d8882d0321537695e8092a98b3a5ca4ec1590bda4642a22c79b0f2e537277ec7990f2e188477e48e78052239a93dc79b0f320d8c93d53e78f321e5c3118750a6ef1e643cb877709e94d463cc87972ca94c7e1d29334922f1e643ca891689eb188427a87509cfb1d9491c4e7b9cf61d7c73e53118f321e543be8916a57b398c0e68e54a56b1e643cb87510ea6134414c9256a4c31c747535257a4c2088a8c8c79b0f320d8c8c847598082087c3ac4c8999121ab4642522d883e0dba7d3c79b0f2a0884b514efd89ea1d6a73cc5d30d9618da73bc6ad1d41398673f8d839cea0e9c6fb4d299a5237ac73b83a71ccd34a66948de707623992694c3a3077a37a268dc903105113de27b93a897bb1e6c3cb861d0d912f663cd879902b20d842fc85ce970f39e473483a71bd9292e2eb85d51cdd24560e9809491f317d48b248e988f619cc8e948a991522de433e8b5c915319dc33a8b6090ef184c30f81e490e7181431d47e18c0a4c7a3b9c6af242d1dbe187867523a514461988d8283a30cbc3e1416d8bca05b20e2c1c503a23c5a27ec4fd27c5125614c9288849f093c24a910b075a447224ac3b10786441a127cf271e420ea478b413f827e441c87683b52215074687683bd221507160e28f27074e43ea0e2c3a307623c3a09fc13f21f60e8488e413f870a0ea409f40c782721dd430a877321ba031c0e281d11e0648b486a83a921b2060c84e41d1873e0ec486a85010edd07163ba80c7038a3c0c1f788e9012907163b9877521ba1dbc0638775038a43541eb8500838b1dd40e281d120e107163ba824f038a42720e8c0c70eea18540e887e30fc2206436384951ece4e0486c8451089e3e9c871806720c2427224ac775213a031c3ba8615092a06ac9bb851121b112569d3823902823e9c228845521b2438c1f392bf298a4384016904483a3144486c81d109291f9e10f92b483a34e049bb8f6703564c42063c775213a1dd43b990dd018e3c0c0e8876f8256402a10ac21f26a107463ba887321b2433c3b990dd0ede43940638f032a0e21dc3ea87e710da1b1c10a813903a20e741fd428d915213c20e8c6150a02435432780510052178473081ab03a20714043904520e2038c9a0816b25124e9c183828d089e0c8c47c48738eea433c3b990dd0ede43940638f032a0e21dc3ea87e70052085409c861510e6193ca6281ab038a41149a093cf20e208047eb804f010e04ac805891502825712439c775219e)) (q (ReplayFast.packedGroup 6 0xdbc437804c89eb0fd432942ad855a4ca225bc5b30b7a1a5a026c04d01c60f14043449583824b0a20dc5d90c710db618786750ace1e8a1b5c5dd12750aee26393ff099109464629148847f136c716417586221feca5e402f87de0252000d30506d600bc0388625293a000403982bb08c247948ea8527080500be0ba8e49057600bc3bc800106d652740ba8e4f0da2239c8e088df297e38d20bac36b293a05d474b421584aa2f720bac02f00020aec2308b870ef24af43cd87970da2174c0ba8e390c0a06c402794bf06da237411c86c72626085420d8e07255e1d642d98e15270a1b24736421585320daca4e800100e60aec2308b870ef24af43cb8bb7179a100c2878efd09ea39c45e4872d0a5e2f0a0bac779000200bc15d86d111ce470446f94bf1c8900be15d92bd005e085473584191c1e0104729821f02e9085601782bb08c22e1c95e94cb092a12dc15d8461170e0852017c2bb08c22e1c0178e6b042b1254724402f86d6527415d8461170e1aec000802900e60daca4e82bb08c209442018b87257a1e5c2eb923d10da470436388df005e2f3411f85d7005e0dac0008779042a3904302804f10e64c4c14c871f1dfa450a10ac5d7005e0dac3bc815924f617dc74d94db22864ddc72e402f86d6000415d8461170e1de495e82150362125472e8e41005e4ddc03891ad1d36450c74c86010ebe1b3c31a425186d6527400082bb08c22e1c3bc92bd176e085424a8e8f03624794720421586d6527400081591c9e394c0d885f324f638d2000c001042a527473f421586d60aec2308b87042a09446f784951bc50946694806500764af412846bb9d1e12547274215a57a085433fc03b1e7509461f18092842b08541b182bb0ef24af43cd879902b237b46f88de70ba6187420b85cf0bee37cc128867f1ea621fc46f467f9bda18143008de11bea01c48d692c31c8d09463af87651bea37ac9bb8de4842b0aec3bc92bd0cae1b3410a8ded1bce174c2ff84171bc61aec6ed923f10da21c48e088eb11be19fc7a984531bba1ba46f0825126d11ba66f3835902a61f2c6f286f3005e37ca35dc2bb08c22e1c3ac84531bb90856032821485770daca62836b05765114750436d8362013c3f042bb9d060aec7238e830d76235415d87171bee0db48e086bb0ba61de472b8029127653443938e0486db17fc36585d30ef2056446f8635297e38dc93d85f71cbe1d948f283db1cb50aee46a87170bfe1aec36585d30ef24af415d88df11ba47043638e5506da1ba46f3893b0f0e376a374d1c10d76174c3bc92bd0dd24e1471c893b0f0e37f2374c6bb238200bc3bc86e90ba6390c47288ef8472112a017d2bd271600ba472ce6f1c3624ec03592c91c211ba68e086f117b10aee35d85d30ef218d43ae891706c61aec3bc879b0abe15642a9815911ca23bc3b28ea70dd24ddc3118e3d297e0aec27a48ef9be63a8ca5f86231c8523963ae935691ab1c5c2ff86bb0d96174c00087791cca392c6f48e5911aa470446f94bf0c6a38ec3ae8623122e39ea46ac779257a24ec7048787843e4a0a393c411043e032238bc0011cfe00ec03283df29b90db695e85590aba18949778071237e0acc8f691d507b6141a15dcdeb07b60aea1b5c0011cfd094e95091af1cf900be98896468003292c3cd87970e2e000430986c0800339d40178419257a23bc0008e75005e105c72940019cea00bc20b841900022e1c24a8e0f0eb2114470c402f8e2e00bc727879704a60954362425388a2385a017c001170e0e143bc92bd06d635cc1fe803b2cd20dac38b802f257a1e5c8cf92af08a2094c6fc436b80022e1c11f86d11d3900be38b802f0f360be417987970d821b1430f825a805f4af47c38e35005e4af40d8836d1bc5094e3cb879b0e2e094c73a8451247e470446f836a84a7094c30f86c886d7398c73a85d70c061de470e836b0f0d1c5e2278ea0847f1e6c3ca823e896f106470044958f361e542f982210d350db602f91e086d700ec472402f9cea00045c3835b0ef24af43cd87990f2a1e5c0ac802f00660dac2ee836d0bda292c20b8bb71796263c4c68bcd06de173c43685fd0c7a184c30a8bc9178e1b343338e9f0e2e1f2a1b6c02f01fe154c2ae836d0bee13321b6c36b0bba00bc0198001170e0d6c3bc92bd0f361e643ca879702b20db474084171796263c4c68bcd06de2f1c33385cf10da1b342fe86c71d221f2c92a861b1c7e3a54393928886db0dac0008b87257a292c20b86d1178d0dae01780ff00022e1c2a9855d099a17dc3cd87950d263a72017c001170e1de495e85530f2e1574711938b098a292c1b5802f08322edc4c78bcd06da14d4293853110da47045e48bc3178a1b1c46f871d11aa295424a860308de12da52ac79b0f321e540ac85ed0b9e1854349914291ab1de45f18a55092b1e5c74a93e70eaa125471f436b94964af4711938b0aba154c2628001170e1de446a8a93156a105c1b591c111be3a5c5f1c6030da249f255ad2bd155e17cc9d88e0f043e394a549c5d70bc23a4a46ac04514aa17b495e88d529964abc7294a558bda1de495e879b0f321e5c0ac8417176e263c5e685350a4e173c5e48bc30c2a4982525c0011d0524ee017922c91df532c70948d5a57a383ca1a8e008003000428792bd18ee000428785530aba131210ac03b257a0232000ce630002) (q (ReplayFast.packedGroup 6 0x514c00f80150f82074438a814b017a287454e813f019e1a7c2bf8515022e166cb3188c297c70c14a194bdd8ad22a825ecd46527b924ee237893a93a302f44e84bc9817a25fa5e3c3b31e0d2f166dc88c4970f0c5c8e14acd88c6167a55ac0bd15992ab619d945295471a7c22d4aa18b362a5e8de93ca952715dc52a4a8d8aee13321b2c00d06ca0d8400d80c314fb15dc2214a4988c6292253bc16314db09e426a4a6b821204c2533c465080e4eda52ac7972c85294e09a880710c60d0a525c86129ed27ce232942292db02744b649e7a7ee1db24dcc32105fe2ffa4d4d17d02751c5e1828aa6819702f454285c70b7200341b0801b01961a6c4e080bb2a123dac7c1880d082e1c5a4c7d509131b46f42d0495b9942471c405493b88e225ca49cc47d0b3d245e08781270296033c07448f5a42a1662472c47f123117862ba87950bc100ce01988e5006615d482348e78aea0d5e2c685ae806700cc1ab858d26190d5e3cb835691ab09a48da487fab8223d2019c8d510fe071447385c70b821b040198a8515ae119490e48d5838a245a43fc1c510fe296446a8ac090ff071447385c70b821b0443f893911aa2b5a49cc8d512fe11cc90e48e78b8e170436085b911ce1a4c2448a5914ce1ab4750835691cf0d5c2e385c10d82239c2448a591cee299a473c5c70b821b04473891780662b02473ce7715ae2a343398e9c91cb1e541ab487f817a298a438c87114ee19f44dc48718ce619d44d4448d865649320e2c48d03891fee67489268fd73b941d883c7077a43aa3acc5910ac11ba61d183af1e150866386821882db00d40b6421986c20d9c10c41c586c20d8c0e245a587763c521abc36506ce18e209fcac1090e25fa05ec033017a0d5c1b1836506ce04fc31a85a50b520e8473f8560827f04fc1ab83631d1a0e8c73f413f86c60d941b08367027e18e62d585a70ac10d5e1b183610c72118409f83610b4a16a473a9178817b00cc1b18361017a0d5c287813e86af00cc1b1875906ae0ee41d0848d1e2d0d5e3ac80bd06ae1ba23d2c3bf2c511ba605e83110b8e17042dc85cb0dd21e9440a892928662a8a3d2c0bd0dd20c44529435786c21684462880d123e0d5ca7694bd0152199422296f513cd1d6605e836121ea0d8c1b090ed00660e7c1b083ad0eb23c3a05ec7a501791f863f0962c8f4b00cc246c39f0eb102f605e803306c6007c0068361021a3b147f183a71fb902f605e810913e50dae9689508817b11841b0848d06d602f2226c31304da113205ec5a10a1e02f2246c033073e12323acc015001a023a38bc8c50b4118d62d685a50b523a0c8bc45e18b1e45e2019c635006614c43ac4033806618d44f987170bc214d47af895a8e2f00cc4b6801f002a00341b0801b0aee1c5c5369631102a24a48b586f111cd1c5e01986350a6a256c2b7898d124e45449ee89f28bc30d841b387a4817b0d841b391d90f0e2952019c8e50ade0d2405e803306c20dae462880d123e58b4a76916b297a03fc05486f10e2d02f648b80bd118a0d5e406891f29da107ca5e40bd91ca15bc1a4409b90fe2a82019c8e50ade00cc49d859f0afa2a4a019c939122e239431a856f0f1a0d5c1b088c3118a231c8e388a7101a247c40387d72c5a53b48b594bd00660dac2f08a4b0ff621b44388a7d0a1e149c47587eb0de629ac080857f152e263c05e80990136116422d88570d02137c3b54a97ac5a0404a76893906ae02ac0018075022a04ca549c36306ce16842cf850f0afe160c53594b5151929c605a93c494ab15dcb6e4a4b8a6a1fea49dd4d914f9245e1b088e50c72433c0a78353214118e648b85ab0c71245e1b090f491ab122446a48e58c6a24ec47289170a6a292c23086e89497239448b895b062214c4525892722a2294e955896c949715bc4c6c86b13e5256e2988aac922f2394287856f12b61de4462891692b723942b7898d118a256a524c47112c52636238898c931f02b433680030f9604541c5872109dd26362308361101a53b4054891f297a1994222896292b7143c48b493b8a622392374ca710aee1ba248bc5810b3923961b0879d0b72007c00685cb11ca1c4c473c10d09952396230836106c60fe41fd8015001a192404648d58ae61ba243fd49506c6048c7c7486f8a3e145454b477986221c9e406891f2bb653b231ac77914a61c9c2b7836306ce18d443785a10b3e15f42bf8583149e299c28187390a3e2972437c72706c223143fdc80d123e54ccb1646358ef2294c393846108c618d452447a58f4a13123f0d19b29791d661b083670ae21d643d2c787098d1de6393836106ce1de45248573098a47643c3c6f101fe55da3bcc95b0e4e0c449558815125245ac378875986c20d9c23a47278622003400d850f0e4e29243ac895b018a02d4955880d102a231449494f3297a294c1b08f6b082e16b47ba47598a1e1c9c5248759062215bc527852514a61674462880d2556256a3acc585149e14943ac47278e4e1de42d687588ef31ba42b987598b02294a393c75908c216b43938a528eb315bc1b086e90ae6294ca9d859c8e4f0d842d09545118a1bc4406891f2c5a53b4a5e80ff01521c5e33296c28dd30d941b094790886199435dc0a9282518e61b08e750b4e45e231ac36506c20d9c2bb84c52cba110c378866501521e922fbc0372add01361e285d70052) (ReplayFast.packedGroup 6 0x69473c8f971d3912f60008e310bb2104421b8e9d040e1a02221c4bb1c4511060008e310f321e549e78ea50efa49ba20bc9851d1a01344e38ea7000238c425c84bb1d4a388ca6d91f9279d0e5e026898509763a32026c9851d1a271c7538e631cea27ec55a8df7009a281c74b8417072e38b220bc1271c46000471885e5097a3a947e191af29b508568e08fc2809b39547418ab51bee27ec73a87950886384c0268215176e105c74e82250d31085674189fb156a37dc2218e13009a00047188e75138e3a9c3cd855f0aa61e54208844126f20894a6491c11d2e237ca6d96a91d49013655a8df713f600047188e750bca00d44e38ea71cc607040ed8e451d2e183c34d8411009a4d9470e86cf042a3a8234dc9c71d4e398c0e08e450c1e076c74b89fb1cea2614746879b0f2a2b0420b8e9d044a37fc34d92cf0bde38b40d2932e9583000471885e5006a1e548db8d7726ca080433a86991d39110e7418e750abe154c05480e50832110c5a54ab5956a398a4fdce751cc627ec74b83bf157737dc55ad2b11ca927ee73a89851d1a398c4fd8df7077228767418a07a6de39524fdc617130a3a3473185530aba01940ef92ff252a13324c2c9c71d4e156417982f70aba143c4c28e7513f638b428384dd22e63914162829f1a2e0eec1de8e97229e37da4fdc985138e3a9c4fd937b1d2d27ee0008e311cea18043b183bb2472538446f49d1807a49024c2c9c713a2189430b8a071d4e3a5c3b18e450a1e156417982f70aba38b428382c509ba0a7c6968129130a1e024e8c50f138e3a9c0008e310ab215744e88e970bb227eca5388dd0d8e281c7168507253245cc7224a07940e37dc09694ad1c45281e03792fc93f7271c75389d11d2e1d8c300850f1cc615642ae83c7078237dc74180652662529493a839b1d423a7470e85071cf2478c46e8e450d8e08f402a818c93a31e6c3cc85eb24b247b24e3c621138e4cdc6fb49c78a0238b4731937702563a324c2c4c31c4525ce3cc87972c3125b6006815b0f361e641d783a31d2e39d430c85eb0b9d258e0008e3107520ebc1d18e831d2e39d49c094a51c2600b474e49438c361e643cb91970eb613441c683af018e3a5a49dce63001a06ac0008e310f361e642a9855d1caa02546fb81b3035a3a5c72292d902b61864a5b8e1d0b9e4a442f5893b26de131249dce751d3a157c2a98e830882038c1dc841716950d2623883489227127429284c48c6b0034119822f013e459a2f0c32f2d49170632986150122193a2dcd04920a908660068da32a8500ce0a885e5006a5072006c00d12da00cc31a85b9001a25b42f08473043116e6006891312d90d86243919c817b53d4914801e801b165c006814e813716343df401f860659c200dc3350f89005628f86ad2265003600a800d0036026c4c2401b829a25b400680bd12c6159400d8973003e00542c1859f1186457c8e39417128610a406786ad27d502f60068ad7003d003600a800d01371654911401b829a24ec4b6400d801a006c5688c7306c1006e006801f013602f44258ab5003609a42e040bd803e02f44258ac08137003404d8abb017a31cc560409b829a25b400a8491243d006e0a6896d090e15a41b089c113a100362dc800d013605344b68569029a25b42c0893b0b3e230c8af918f0a3e006a437c66528ed16e600a80cc801b003400a87152a8e05344b6809b090e5364461915f06c6271c50383678b06505a1b1c51f0195026e0a6896d158e1f044fd400d8e2a1d7400f814d12da0054134842903ee551c49d800d003e07dc00a832b062605344b695f10136348c3ca82fa801b033c0a6896d003e0c4c2dc8363001a0d9c0a381410a1a05ec437822d0152518a4e0c3270ee526767d18bdb2191252e19582692349170600f8313193e00542e0832b03ee5264ab849398b0624e204dcab50ad20d8428f9475017a287200fc14d12da15a400f88c5101a4f2c4a5814d12da15a400f88c5101a517c9e5899c803f05344b689c1003e118400a859f0b4215f42879223013527060a6896d017a2f24a3489c0950b3b740d681b3211d2926b4288c48b8f144ca354365862a525a00fc3650b8e16e434b8a491c42171c2dc8697003e448a524c14d149225b2531c3270d7203549ed4a5585f2298a4c6c3ab078a3c124bfd2f920a9244e05e85e112fd21c619093188f83160ca8045a9864a485a065c98d2795006e5038581154100562d4896d1276006cb1c80150a1e16a44b68a550aee29542bc80ca8b5358e42d480148b9716042cd4219817a2b0200fc8711582270433b8a848037005431a96390b8e1704361821900360034062814f03ee0ce43cb85c70b72007c00685cb062609a4119822d05f61a4c3e0891302f52b5e4258bc88b5316a452a4a9daa561682549cdcf1189298e000822e831721cc927818a94bb43d488383a522412966a2c9456949f5194a844015802a08665499638813700cc4b685830afe086404d44d7861a135a00ac033092200521b0c0bd15ad071600082f905da09a41174015806625b42e085b906c60d84b1c8015038a0fec1fc864d03be24ec86c47c1862a0d520e2c03312da58e43cb81c514b211bc3e080bd14c615e48bc47c1806625b400a81c514ba164452785132239123633b9492827f09a424640159a6e31cc19d8a550ac634dca9485952446)))) (q (q (ReplayFast.packedGroup 6 0x1f0a420c4a50236141a411c7490e86085240dc51529e51f3e8aa801e8f5f580c00492408efb0c14a0646e785f61b9c3d6473f89ca0f3a39dc3031352007a395c80d123e34c238dc4c9295a1312387c3210e0b0bfc2b795a08dab15d42c585af135e1c348b2891327de011ca6746b5901a247cb1691770f411a6e2c685750f86088c3e24681804e06b402794c3262518ee23289208c475494a2f4609862e1c140da91c30d0e0852111c61b2386196c11145d98e7653e22e7c1092a4a04da2afc06b23e1156632d861d0429154e2c5928e8a231974050840e801b0034a77450b801a144225ec00d18c90466006811888970034aa14449801a1c3a221c00d0d691106006953e88370034a884417801a1cfa1cbc00d29010bde00693fa85e7003428542ef801a4972161c00d24a90ac60069230847f00343d74223801a486a10ac00d0b9d00860068020837747b42de840e834b0c7c42095a4831f019499d418d83764e3a07ac0f5031a2fec3398c00831b19f433a8ce081eb3394602867719f902462c0950080cf000471a8e2f035a378a028c4491911013649d80511d2e013473f8e630ab2157403380910eea1dfc0c685031d1a08541d883a31bee39d40ef803d0585024603380511d2e013473f8e63012203d474683b11bee05960ef865281eb03d40288e971cc6013473f806702ca17ac2ac87970aba4d1c753818f1c5a14342728bd682cb39d41d083a31d06281c746409180ce014474b804d1cfe398c2ac855d012218544b98165056a141407a82228123019c0288e97009a39fc73185590aba0244281850d01ea06940c7d31d1bee0eb450e40919d4e024403380511d2e013473f8e63031e38b410a8e8d047e077c6fb8d83024e110a11fce63009a39fc0288e9700ce0244753818f042a3a3417982f717a61c7c5d482c50c32088ea4f81a4842b38b475382f305ee0ec44b68df71c8a0b140ef829f1751063e048806700a23a5c0268e7f1cc6484472280f517a61c7c94488251032063c74683b112c637da0c7c06700a23a5c0268e7f1cc6063c0d2d28d1b05063e0008e31097212ec75293cf1c4505963cc87970c2a1d42048c04d1cfe0e1c033c0511d2e013473f8e630f2e0244268818d00ce39140e493e7178249845de40679cc6014474b806702c906363ba877f1d4e13647464165801a014474b81651d42184c04884d1009a39fc0008e310f361e643cb898b1782173c2e885eb1cea0854412928905321cb43ad8ea682cb1e5c07a8bc10d5a2eea07ac0511d2e019c731409180a23a5c0268e7f1cc603d40488ea10c120594441882d031e391402e818d1caa076c3cb86b91781063e2ac855d2422143428287770c450596111838d1c8a016c9088e2c8123003407a80511d2e013473f8e63000238c43cd87990ab21574309806713164a442e78ea50ba217ac73a93491c46085443d82231c8a48440b2850d0122188a07ac0511d2e398c5dc806783b63952028c04d1cfe0d6c73180011c6205442ac87970aba17640288e8d075e063c75080671d4e140c26c87631b0235f41cb8bb905961ab4359872b1a2d019e73180011c62019c0d781b31c8a21e46fb4067831e3a840268e7f00a23a341d78e630f2e019c3118e45256a16cc07a875505320ad411f925681eb013473f818f1d42014474683af000238c472a86031cc615642ae84d10a0a088c3e781a5004e37da033c3af0c06000471885d90eba1dc431d8ea511be237440c9245279e22e422a8e231c5a387407a82b500ce208c0928e4509a221e4a558df6831f013473f80511d1a0ebc3018e63000238c43cc85590f2e15740c78e450c3e0ac449682b310f21dc43ad8df71d4a13440d994ab2546236a158c00d0f36013473f80511d1a063c722861f02b60ebc31485590aba3a9c28184d90ec635f46328780831f0ebc0008e310bb206bc02e818f1d4e529c95192b2831f01740008e31035e0ebc30185d90c364ad43ae8873031e237414c9245128501460288ab51bed014673180510eee188c7228397009a39fc30180011c62009c1d992b50b66186c750844f1d0606949b394aa834b0004718879b0f2a21ec440881911c2233420d82010d961a5474e4051872e013473f8e630ab215747538ab51bee0ecc0288e2d0a1a139446b8bb908823912028c04d1cfe2ad46fb83b3000238c40138ea7072e180c2ec862906b605443ca8797056239140289279034a12f414c84172512495c74e8825105a1c7438c88190b62364c33688cc80a30ecc02880011c62009c30188dd11c21b1c92282ef089652ac04384d101aa3e7470e44bd809a39fc1d980011c62009c30185d90f2e12f42af87230aa652ac92392428abf495c38e8d1e8aa7080431481a50eba0ecc0008e310c0617641ad81510f2a1c8c38d94ab10f6234c33686d51d3912f63ca87971b261c7c68e4417800238c43cd87952d52080425c93411ce90ac60008e310bb2013473f8e630f2e0ac420b84418382395220bc3b30c062f045d3872d0e3e4a94a5543979cc6000471881b31575013649d8e63130a3a3402683971d2e185c94984bb293e38b471181df024e37da1cbc04d1cc6105c1cb8e83078a37dc032803d0126076472a43979cc62614746804d072e388c220881911be206c47589c71d4e51147508553087212f470945538c0218a43cd87950972) (ReplayFast.packedGroup 6 0x122421b80b3144647b43178f6f1eee0e8c7b4431b840a05140a68795231a0c6c2f2884b066e09c22f2c6650b9216ec34b8a2904ce27243958a08840b0514245814d147628dc56085c30b7619344c482750c62212c51480b51f01057e325808f1c650516560848b0f2a270c1028145062e271a0a2c33d00160574009815f0e560bec6e38337028a272c47195c50912023a102c33d09161e540ae815f040a0bec19982d0840b0d1c42f915f1386163c19e848b02b605740af82e7062e0b4416a82050bca371c3df8271288616240a0941f0f71270e2c78ac1067a122c3ca831b0642463418b834710be457c3df89c7040b0b4416a82050bc91efe4e189fb13ad08163df80cd056a08124e3c01d001604347eb89c71ecd27363178f8091c7290c181834510be457c4e68ac311c6274a521ca3711c62722507d5252b6528262b680b51f32282451b49cb866e0ccc4e549c78166271a501c3030b9d27fe3ca8a4293970c0c1a2885f10c2457c40695b3139629cc53c8a0f2c7e2a224fec3030ada04ea4fbc80d118a206a4f7c12322e127a61a187ff10c21bc44068a032c59278e3788a028f6f122c3db85bb001600742e68713021a45924efc01f10be457c2c4941a8f6f1edc24585bb001600742e689fd1ebe1c4c08689f713d2251c28d85711ebe55e41a389e310ca219c44588a313de277c239862f070e02041e749fd8f6e122c2b7881313f925eea8788be8f6f1edc24589ff0b761734389800b003a0434084897b0a62545a4bdca5f0016004c4bd808f01023b123dbc9ff150215b49ee848b13fe2b24540800b003a203c403810d0f6e04244bd96df016a27b47a4853114bd2736b6a966d13992ffe2b3834897b7163c98647a1860a54d43d04bc98a3e51d25e0c51b0e461da25decf27203e049c7f64ab7a78e26024d8c9b10016251c00e810d02123f3a54cc58b0a4a16ba501c0ff22c926fe11e906a936f160c3dd49b1861617944d6c48b029d266e059813693331da49fb83468f6f2b2428d8a988e571e5c19d918c8bcb1cac2f2830b05a11cae395830b13b2267c005801d0032030c08680b302123d2a395c5e50e561edc4df899b05fe0ccc4cc831f067e217c8af815b02be26c44e194fb135a048c1628715283614ec50e49b1802600649cf82b52b0d1ede395833302b605740af93af04ba050434f82c50e2a1edc3a689bf135a26dc239851b27ca42dc85e85ad136126fe005801901865ac23dbc9bf068e217c8af87b7064227ec50145cb88e2172a4fdc30113f51ede18087b7140627ee05985ce937f270c190834722aa1eda4d4c567068e219c45183488e5727f4005801d0032030c4d4810d02123d022f2c72b137e372cabd800b0026023c2f283f512ea27ec55b45e59b9655ec0ad800b0026056404783f707de0f948489093207241a484b85e50c22017428d92ad1f8527ee2399094937f372c005801326011a561a193f70ed50c2e1968e5502ba057c185831505f50d3e1f483f309950c2e185815d02be0d3c17d430b8d2a0c2c4db49bb8f761b342cf430b937e15bc4cd815913f626ec24589b1061609424fdc5bb0b9a1d744fd871321c91a5634a8bbd1ec205641039040977b002c00c80c2977705648204bb7876e4d9234ac5c90b761a548634ad382ba057c18982fa95771a4418b8f5a94870cb418a918c943f0b34ad34a1bada20b841a047bf8b92170c3e18bb70f7d275e4eb89f694134ecc52149d7adaa280a185c91f101a0c2cb79448b829a122a395c15b0016004c0ac93df2af5122e2458a0913b22aec4ff83050ae22eec4eb831d0e564e22504c48b1576002c00e8a0905fe2eec0868aad0ae259ac3788a1b15a6538c50f4a1b8ae259ac37882ff0e1e286c0848279052a211c517c861003d2826245849d0ae22aec51f830b0a5a002c00e8bbb021a2824264810904f21bc4a1c962c930f1cb48b6448b9576122c4ff8a3f15320c0c5178ad32a524e7c4c38a1a945f28bc00f4abd811e0792517c32110be457c9fa8abc930f1c5418e8dc88917122c00e800b021a04243ed85330ae2163c51789510b5e28dcabc8fed145214642448a2289170074005810d002600644a389d913d2261c09289d7022e122c501842f019a419c804448b8e5a122a4c3c56f02b6057c199952914060c842458715058a1aac087898700fe0d1c7cc931910c6278c0548807124204cc28c89de9777056c0af833302461d041624bb786721b0a5d3c5710a6616ba56bcad7174e3f7c1dc8fd8974f0e9c1d68fda95af3afc75e83a11d812aee299801d0016043455d4ad182123f5a563c4890b5d2aee55d85750b1e16bc4d7870d086e132a560c00b0032030c42596de957717242dd91ab135e0c5c34b4ab58e1a59aa549ce632319287618495a0940f140c2828715021e498a0c5c605031527b604089ec93df0dd4a3d84cb13d214c44f78567282127ee4cd86fb137d271e084899a935302cc4dd498b888248324c2c46527d525ce30b930a92db11a42378b50915322a45798af90ce62bf24b1c2d71525256e07694610b3d250e3748f04927708542ac861307f103160078005018924b6626962c924315c41ba91cd0a62156c26348e192b64aaa46bc38708b9234e24185a081d3101c23387f9112a1f64074842308b201cc1b4838507fd220ea3080ec90f714542ce48738446)) (q (ReplayFast.packedGroup 6 0x22460a689a1148229142c4878d06b20d7c1ae856f10ae22444ca8a2b08ce26ea4cac56f06be0d743c6885710161044188856f29da04ec05480ff1329271e2c4835b06ba1ab4ade49bb816a108a4d0c4210b1e15d429885ae884311842448421029a0d6c1ae8a45145628e43c785890d5a115c44e856d12bd10862448461029a26841ac835d148228ac51c856b0ce6108444c88152c6126861ac835d0aea05145158a390676068422589a10ada0bf433b84211132205495549b186b20d74ad9856d14e126b6945947093530d6c1ae895312e2262c4cfd6d50d5a4f824cac921145526462b98ac69317262c53a847312c1262e233846512e126269e893f4930319cca5e49758b264fba125c19305960cc447d824b04c91a0614f868092df0d440a5496991b246f42e449398ad624e24b2d3dd2c2645b24afc35d06be20ca4abc2ff0212572a4a8c31123a524f62bb957722d603fc493960b264d24ee2ba87b0836f099c9d740538c6201fc9f886d9026603b40dc81b70eda1dac32b86a700a6178ca8342c1865209aca7f82c103260bd438a96a104b92416193847111c71ae490b48d98aca24e245cc56d1231194619783150af61942452c04525b921ce0fb82649047219c451885f22be0c842c185671376523a245c67309150a3e2439466830718540c1813909e905ae147816a903b1b743b0904e82d720740b547b78bf20734557469b839e478206dc5ef0cba024a005c00b01b5194600588728c6b002c45246098016271a2e1c00b1315156600585588b77002c411450b801624ea111c00b044512f600586088897002c34d4449801618d210cc00b04310036005800c8887002c28544418016464220dc00b097904660058118882f002c2254397801611221a8c00b08850bde005844085e7002c20d42b18016105a11fc00b072d085600582f682bb002c179415b801623620acc00b05610516005823e8127002c10a40218016008200ec059256d004e02493628017004c005801d021900660d582ce802705140d5801902b6002c00981591f9e41044cf909d1dbe00c40ae875d0ef61dd486590cd051e178c36e8701120a21d4049839f07de4a84850415d828a056c00c81591dbe42744cf906f208206ac2e185bb0026007432892cb073e0fdc1f290a1217a42a49ca805d0c2221b492288b9071a4acc80484d125be43320a2c15d003205144d883131caa238c1a595f682bb053c00c815902ba05144d88351062e08b455d96de8617162c8ea4145927a0c2c4c481450f6e26444d489948617056400c830b06260574117866513fe265435d8950828b051449e4951803205740ac92ed0615253681a894d211606b4794494d836606bc77349478e1a5a7a49fd45714b244841df8f208ea741c482281ad1e05173686f9071035e4112245c56b0ef9057e5428edd206e06c4832401982be00621a8c14d09160d4200cc14f091600640a683518f6e28fc51d8f5f13b1057e1a9834d06a22a4a0a4c4870edd030e4038863068d00660a28019069a25440618975068e217c8af815f12d225d42e185cd0666050c0a4833b13021d4c1818c1d12ca0c6e24e85250a0d057e199833b156e2532061c019069a26b200cc15f06a626b40a2815f06a625444b7834710ce228c5dd814512ea057c1a9895112de0d1c430880d0636076c3ca918d028a002c00e8019062e24fc06189472a12257c08681091242255c3178ff082bf05144b7831b001600645d28351062e254449f80c3068e2184433880d114654244af89ad1776170c2dd800b00260074086892102bd2eee4b4856922912e963ca918c86372eec18d8795174a09ca18dc79506352eee1a8831704e92e9619b918c97230cdc3764ad3893a14a494f8b910a092b269558db0958715ec3d841818e3a4fcc28d818091ff18cc04183d081b7036c06c8021023223fa0f1c1e90076078a07ec28301f92b060389330956b17e45574a998b660e0a544c1392de12a0624e948c94f317a42f387a8886b10d421584a90ac104960048005024929ce187954094bf2e945ef8bd713ef27dc9e54a55952e4522395c72b2b751efe23887be8dd30ec437447a5876e1e92521c571153128de2bc8ab4945300e499645538a4a154a420c5931081288e189963c922715c44894a09807e1a7227ac1dd09e914462bd9488886710cc28849d785da29524e9c15b24f52736344937493970f7c99948ed860e23b20c2c153030927262bb94fc85530cc4154441b8662106a0f6c2ff03d9069e00081a683430c5c0d049c78b22208c3e148a5862a0cbc439c873244521a6197945290870c7c29d853f08b6210c45282db10d11bb63ca86ec93870ce417d499f82b62eec83781af2185238e569830a8ffb09e45d547bf81aa3f2a0a2c14513fe053a2e4c30925550c6e1a6918c840b15d42d74145829a05145608a37063608142398f74840b05140a6831b158208147b0431b816602d44cf884b145108162308145029a28dc24585750b92170c2dd82050636192c2448a29080e02d42b687bf2386199434b842704ce22644e487fd2be91efe2b680b505fa0c5c955899f1022179633b93b486370514245814d147628dc56085750636470c18b899f01663e0c33b8a2909122734511431b8b5a0514245814d14762b042f283170635179651b85c90b8616ec0098697133e) (q (ReplayFast.packedGroup 6 0x117c31a8a3288bf065c4f88303032e2164547851b0212117c422885f13fd117e2c2835f06b60d748e388a709d2043c21784e7019e1c54aa4845e90b3065c1468ab10b220fb40a74739aa8e12742ca88ab085d0a360cb8859146627c419d85950f861f1438a869f051a29ec54787391555262618f8f9890b3065c4c48aab10d22a3c066939f0d3e1c54146c56f0f1a0d7c1ad835d0b0a216414687d9021e564422f428d8ade1e341af835b06ba0a324c4c19713121bec4f84989ab2a065c2b78983a7ba27c24bbc5872b5525c62c9823f0295259e17c81fb03f24ee24acc70d135e46cc3c047fda2f61ff24a9c67514e510861ba8420929f149c8b848af8b76164424e833b047e551c0a588aba2e21434293939a910f0c749154885953621a452048518b021fb2404c197029d18d62ca863488430d641af835d1ce61fb21f6c5790c690fae2ca8650879b0f341ea83d907ae3c8a1e6c3cd1e260fac78a43cd87da0fbc88441979012065c0a68a450b1a0f345188421144a0cec428895290bb042456b4809829a20240cb8a3d079a065c5188587084228943c7835f06ba28e442e8a410ade20cc443851912a612144c5485d8b1e14cc2b883cd032e28c42108a25235616bc173895308c22212404c19708420d7c1ad88090b0e1c740a68a250a2e139c8dc8931231e28e2404c3cd032e053451843cd8a4a065c0a6885d148a15c41ab83cd0842123a1e6c14d032e21745228a390ae622bc2108a250b160d6424e895301022ab419d8a3d0c5e148440483cd1156272c06648af829a065c2108a2508d628e242ec197029a28e40cb814d12a605340cb8589138e1ab442e87d9141624cc09187b50e2a45c2456c40b012522ae6f593871e112266b16856f26bd217619289d890130d641ad910921d217ac38dd61f0c95030e0619032832f108438d89591012065c38d8421068e217c45391c710c2163c42e8899148e0d7c1ad835d08e622ac532833b115a293428d858509ce56bc22b48ad884201342b9849d0ac2102c4478a6111ce541430487110989223e48f880d2c5a278c8b5485d8a1e065c38d842106be0d6c2928a4d115a29949cf8715068e217c453858509cd20262108a570e37065c290858f032e1d74447885d1012149438d862f115d1c6e4478971158a1c6c548488f88d611b44b84809911e20244b8488f832e1d74317894e90bb223c4b8801f10ba262a4a7c35906b644ac88592c521f522be2d688ae9013020421088088637162c18d48af86b20d6c88390f5258a4482447c46b1155214623688ae8e37161419d88848dab15c424e86d50e1a1c6a404c35906b626a21e6c35906b626220cbc8510842065c4ac897708d622ac4c185d9129e163c1af835b06ba0cec55687c5273a259c34f87150b0a045c22b946f09e1065e4288473032e29642c78421079a296c50c8acf066622bc91a8a94879b163c21083cd06762ab42ec8a13115e28321e6c58f084229945108333115e2a7c2968a80832f296418e8299084211cc19e835906b6223c52d8acf010220241818a95067e21943fc888b01de03b41e680b3019e035431989bd085e273c4c98121032e099c8f682d12125223e18e842108e60d6c1ae888f14ca0c0c556833f149a033442f85850d3e471c22b488f863a163c239889906b20d6c0408809111e2ab4545857306060cfc43287f9111603bc07683cd0166033c06a8633093a27144ea8997066e07dc13391df04b6467c8d094870585223e1ad835d153e0c0c066833f0d3e217c43091c7101a115c29d93dd13d520260408519022e262c0998809111d22be2c28884915716241ad835d133d214655c853312e2108452b846d12e222ac562889914ea15cc2108a570b12163c2d78851142e0ccc4428a81152122161af835b06ba14644c58885238e229c22c95e309d12146190842114ae0d7c1ad88af1522146408b84e90e5a2142457c89914ea15cc24e88af157e15bc4ca48af8f2a469c4d74851915e21448b689f89157226453a85730842295c1af835b06ae11849cf8aad0e2a2a4428c858509ce262c44588aa93133c64881933f21dd22662108899131128ae1ca91f10b6600141c149bb8706244a4d8c56d143926a679390fb267e442a4d3c62124e9262652b898912e1262e1ac835b01020f2a4c4c4791361219e232845690bb217443349498f1e0d7c1ae858913112266515856d11312506a9295089133204c4a448918672112a210c891113210842308971091226c453a4899912212242308421067a0d641ae898b12c2269c4c1889912fa0c142b589ba91330d642ba81a1128202ec33b856d084a226440a8f62934f16244d449a18e2a28424c5c9a10aea1084448848908c20d641ad89b1131606844d380c901663dc41e98f6a9423045c0f649a188422964448848906be0d745388a8315161e34182856f14762ab42ec8a691422161418e89a0947728ec4f28a7baa1e460a538c421112211844d84a59864227624c5c303131626c4545915914e928fe0ed81d9080522b619088ac947729ec55c8a2b88fe26c24ffd425067d22b61af835b0b0e1c7445693f293b34fd445089c6937719cca029432927b096416246bb86ea24f4378957527b2199435d92369343215c42f8342932b0c84182873b13c61ffa448c53117b510860a68953084222442c685312619) (ReplayFast.packedGroup 6 0x202445582a913061cdc15484710b022ffc44c88c518824cf4406957912a25514a76962d137a199437880a901fe262c29c96c28e6f0aa42ca87970ace0cb4a9481d12466033439b86bd082e11c409c88e9062607dc134844d05f64e9414496e9138a57942c08ba92af225443328996938b2f44675807f02123aea474c59503a248cc0668417027211c44e285810ace0524474859e938b11c42b38c410b02546c0598811101a1fe446294730b360e5c5e8850f059a1e2a455c80910fa0aa4455898384d2260a455c8ab17fe23a6462880d11d126f6a8d96311865260e1899199120b23145ff480990fa20244824961880a260a404c961101126ce6dd8f5f19d5202615485670b0211c45ff88c3118a471c406891f12924f2ca769631297a202435880a919ba199406a80d1080a116a4d4d1bb29b1267ea76962d22d652f44cac0a901fe1bc433296c301a214e61ba85392389258615480cd0b2a074439b952924661e5c4b095132af226524cbcbc3173609e426a841b06fe05842fd4995865a531c96086610cbe262c1898993ab3a03ec06e828893170aa46198bff118a2034a768983815203424b0c59503a21c54a94878d192634ac1888323129233ac4058279109a214c67a81ef17a21134620490590fa0aa44b089051b863d7c678490588e224124bec51f28d525864b082a892d7121c23e8d9692c32584230848708fa120c6cb8d7b0a6a1aea4b0c567123233c44afca9717fd24662c1859f118a20344a489c1123125269e58cea920b160c2b3859f118a20344828919a796318a482c567120923a69e58bfc91572264a8985831b7d21f615488ab1b7a121c4748919055236f4243859503a248cc066873705ba1af420b81390b0233bc2b48aa10a1e14746bf841b06f6287c1ff84cb2aae21f2474c2a9115623a46de8487123337041b18cee91d3325ca948d2f064616540e88715055236f4243856919de4f2c13c89651016043c426842f19ea033c5ea8919089a31123b9c487064e15a43b948ab855211c46e285830ad22f64677489f8ad2241244cc14928ce5934a5c836b28d6118424186f10cca365c28795751af522168cc88c490d72f4c4358b9a901332544358c628fdb22fc8b794f686b70c5c22542a9855214ec1ad8809167d15f617095932da10d6e0a682a90b022d92154c2a916ca163c1ad8575029a2cfc3f68b6d06761f0c3e281a10c362c740848b67068e219447b88850d7a15f43328858910b186c13894c725823f3ca4384b30f511fb61548b65029a2cfc1818b670d5a56aa2efc32122ae505a1adcb6b05522d941ad8b3f0bbe2db43f68b691ebe2c723f6c56f0bb22cbc18e8a1d1639177e3878b1c86b70d6c154c7ed0bbe2dac1548b6d10a315e40d042a98fda177c5b5884b16b20c5c3ca856916ce540c461915f282e2c240fb91c70d5a208c3c18985167e2cbc0678a2304d20aa2422c0a90cca48122efc3110bbe2d644748b66904711bc35690988fdb1fb459f85691013204c58e47ed95ea1fb45b5880910460fac5b648238fda2dac18a92210cca2d9c2b4953090132bd43f68b6b0ad22d64a84880d118a16746398dd08fdb0dac5ac85df963a15a49e5880d118a167c2ce84610a1e1aec8e8457d8b1a513c34f86d708c211ac2d7853116990c3e33a830f08de474a22fd3c922aa2a9a210c8231dc10d7e5e2950286bb07dc11a435b829a2d9216ec62108bd065e404835b05ba1e340cb85690b02257c4628acd06b60b7418881970ad20d741af878d0b02215449387a30cca10842a5881529da02a42ef80ff0a1e45ac37891c512be23142cf8461240a2ffc4b04421832e15a41af835d06b60b743c6885086b7065c2b4835f06ba0d6c210889907da15f43f64421908a065c6398acf0b0221140cb950114090d6e422819718e60d6428f8ace86b316541f642dd867a21140cb8ad505ba147c28a888485bb065c2c081970ad21674462880d06be0d743f682dd1192222c1ac835b12fa4aac64e8a8308422982442c8851595088e11185590a0518262c882e70f8a521c304489d8b2212742bc87950f52470c38882e70c1252143e248998af20d64a288e7309723a2a422c1970b0615a41af835d28fe23143c787ed0a3e21148a48ab8908b065c2b4835f06ba1e3c2c187ed0a3a211440a93dd28fe231440d850f113a0c9444f81970ad2211440a82d7027a02a409d80ff1132160c1af835d28fe23142cf84610f1e1fb42878855124e31ccb808a012bb6279244fca4d1502283244ec1970ad2211440a93dd129227e244cc1970ad2211440a889927ba276a44cc19706be0d74a3f8a2e90b315e40ac87a8908b065c2b4835f06ba1e3c2c1854a88bf47541ce806b085d0a3639e87330125065e0cb845f14660a34559801f032e217c8af8aa5032e0a34559845f2daa28ca31ac0ff146d177e1af835d1131117e0cb828d156625ac22f856f0ada2ac45378c7315562a944f883090212271c4ec86ad113a227c3ec82df108e201c499829513da23043788a512d3e2a3a22fc19706ba0d7c1468ab30f1e117c42b880b032e260a22fc197051a1624559428d832e0a34558845f155631cc51991ab062e26cc006952914de285418e8c4a88bf117c0cb828d156215e43789451029d13a62bc87ad0f520ba4345868505ee170c2ef841688bf065c1468ab10af2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x53c06182a905b6262c6cb840708ce02d4ad9856d10221fe444a9635084e324c332899710e236fa4cbc5750b1a51343d486bf0d7a05624c5c2db0552262c5078b931b39262e16d898b0606030c0a78575055233742e781a1032d262e4ea82da91230c5c8d5487f88fe18bc2908c4f010226f420f83d085b70b6c1548d591a9e11fc0a780c31122357c356887f183619dca84961d0dad21fe6ac82a90186053c6a782db1122357c356856d016a11fc2ba83172386199443f86d69307125c9bf48918ada02d42ba889103420bf460d958525550b6e63e82a91a9e35640a780c31306357c357858901aa59e416d88e0930715d40d084d7183524e60598956920f33b49e38cb2920723642d0851f1b310a2e41b82ff063e07bc14589b491d703349cf942f10d506d60da88b5819a4e7c435c731082d216e05b8677041d210e3589276905f1a3434380928fff160406a879f8d6226123becd5f1dae342a3b3d1a105111ace2ed86b28e0358c48de89388dc31c540f641838f0a1e2c0c185c08d6f1994ad146b390b64b6a150c185054111563e888b6843b159c2cf91bb1195084e241946683eb084c10e82fa832f02d40598c3281a7121c6ca40c381a636f40698737055207d40cb898b1aba1154067830322b23714217810f08e6030c6e0834710c22194431880d11ee201c3eb96271afe14c41ba84890d66551c34f86bf0db218a4aad46b386ea1c5447486290db61d9c33286f11391030e08780d3131635741548737032e0d5c2ec939f1afe4f8c0928081018e5a2c0618f17075e3cb222ac30322b237142c78473289a1a7c22a8dc1105e35fc2448fb304aa42da22ac3571afe020464d41f581a6325c0fa831f032e1cdc1548dbd01aa11cc358884306060d144308865101a1fe47b1813b139e35fc05480ff124107d6069898b1ab9065e06982a9131635745078d9a82db19dc7c140d38e6e23ac0b681970dbe0aa40699527082226ac6238321003e217c430915f123e52f48b585db0b124fd43dd941b0d661adc96d86dd10b5034e1549527188211cc06985d918860d1c4308865101a247c44594bd29da58b48b589830cca02a407f86f118521e7cb6140d3988226ac19b858f04720c143c68c0d063a1c5c42f886110ca218c406891f0ff2201c2b78813297a53b43ff962d0cde199c05580b11306040461489cf019e034c0a587d30fa2043c48381f52c4e214c370870082db1cdc36f819711d605b42b7881319d60c148ac8cf083731c0448188b482e71e64903416d83ee0aa40b9877d063a11540b695f1036e1a7c067856f102626cc676882f130633420b6c41104020d1c4308865123e20c4445856f102626cc4358ced130611cc03f8631037233440b696c488ab34ac696834708e621943fc888b11ee260c68b80810c5e14844e783cf08aa1b623bec173055215bc182834510ca222c430880d0efa33e433286f1143a3d8cb1689b308e633b405480ff13065b0c668879f86d2020431796c482e717640b9831d0ade204c659417386724e74398858d289a105c34781390d7a186c16e87150bb20d5c182834513ca431c0b9879f072e432a0b9c30505520d14430868f0bb20d5c20880f302e605c4b4595e5132e2ea24f2c2390552099c12a80950296043c4fc856f13c927e619e807f059e3c0a4f2c861101a217c4268bb917523d8cb168081054a02ac05881011c063c5a475c6df055215bc409834710c22034ad98cdc90b723ac42d40038006205a4e7c0812ba9065e0cb86df0e6e273c2b7881318c5273e4f2856f2406217c432915f0ff227e44c182a908e6273a4fcd66d1b7d273e4e782a893cb260c9018861101a15bc7b180a9063e1df4332857313ca111c4f8c40b2a95279615492030ade21943fc89e493d70bdc9cf49e588c2273e18f8a1d19a20354b6341978dbe273c39b4053832e014a019c1970065278e0cb950693b7065c9324105832e04120c2c197030927660cb94e48fa7065c3e94003832e000a42dc19710b522de0cb88b68b63065c2d848b5832e22d23e5c1970f951f460cb87d08f9b065c3e649cf8552273c4ea8d991ebe33724eaca0f0551273e2b789cf19160c7c50e8cdc939f56cc40688612406273c7708c98939f176438b8c708dbf262c36f49cb8a42271e317876a938b0204b0a498b829a1cda417c48513151cbe19b814a86af15cc1ab46df9ab20aa439b8473145a1b7c05494ed2826202c40888150cde199c8af87f911ee24a48b5872f1abe1ab44e2918e8e5f0aa4a7688110ff255e46a7882f0ae61cbc1abc48906ad1cbe15489bd1a851b7e39b8d59138e357c154882f08e655e46a7875d0d5a15cc188856f145a458c332866f0cce273c22384051396065c2c4856f0f1a58b4abb880b22be471c42b8783231e183436f952d0e5d273e2d689cb0d5a58b4abb880b10221bc48af88f7231e1b6438a86290f01271e15495791a9e260c4e343578a6e0d5a4e3c2a908e60aa46a18081138e272e0848cc2938f58b440887f901da033caf493be938b065c4de86dd01de1b6403f860122ba536a4dec0812cb5260e24489829317020431795fe930714c435d48e987f21884aad48ab8b5a3c9a450c5ad21f52266191916c8c1b1adc3da860d08ad1cde39b814e90fb0c7c50e482f9ab63d7c66147378e6e02741544809905e2284b36473790fa) (ReplayFast.packedGroup 6 0x29a400b8121014610b42cb8493150504862c9814b1e7a048451049b38d62375210fc21f141634dc17c8a690b260cb499188a5829628a4b57443da46a1784520843d0ea5088652088a50ea5087e5058d3705f229a41308593065a005c4d9847113ca0d4c0a08a65043e4da403485270a11087e520875324160f9c1f88221043e2812532ca89286e299428f961095131b141318797081647f22e7c5cf201526ce196859302960d4c09089b301825712505cd3708e2165c24989e586a6436217cca691a6e0c4c136832d002e279417c80a3085b0434b5742f98b26052c09089b30f264a9c060808b05f210b48fe49e59a6e165c534832d002e164c249847114160504051810d009a3fa480d91fd081a008402f89e4941729a469b826d0b2e124c19680170b26052c09089b30182282a542cca30d723752526c0cb1a05269e41a94a28e8f25d44d38a4c85571d1c3a782aa94d329a42cb8491150711c485b4a8186261b141979448947b07ecac04329865205ca505ca0b1f45098e36294c704c508be13481f7062608ba0cac13f032a26ca0cec19d027d0aae1558a3c8eb31e5c3ac4a759ea21422539c5e72e1529c61c786150a1129be2c8939694cb2f9444f8b9494b3029482f498b8df655da331c49d1316198c0474a319b6217246824a15a45e130c3d8498b807a00e4263466380c201949f7452f8af220bc3d8866302b104763a3809281fb047407e428d82e228c2130cd37062621a44c581f704d20cac5119499193e00262c9824700121ddc13081410a5d00261898269193e5264004422f91aa28541174009862607dc19582470b2609a44348a59028214bc282873d2ae2467ca6f828d045e00240bd4a3786260b3413695f6931714a44c54017802e002406e8970939b07e4207498b9a6e0c4c4c595f71a6e0c4c4c58c9f10d2165c16695d714ca1b142488493139a5a7c20d89bd0ef628da532c471131642da4ebc7990d12275a52dc73d0272193a520d0df1e0606c4838498b94ca290469b832d10d20c4c3628a5b0c7a262c20dd69f139a106a4c5c597131529a62cb8a41131712444c548b39e0622cc86e4a659a6e09b404a8a41065a164c189849d14b617048b88a61a6f6140a52dc49d291a164c3c4878b0e7a2a2420d879b03f60a3406e80fa849f093c0284a5984d220d4130422da3c208b252bc5b31f3529469b98508949b05048b84767818a4b82161c05f264109861958313085204fc13091a1233e49441614261865607dc130842900221d9a523cfe51e32049c80c4a45ac824b8a520c3531a6d15760b98688848f157412382fa947b5674049428d851a1bacace4a3b84f2387a51cc3c707763c1a51bc38f0c4d28ce2a7951c946307ec0494a2f863a3e62516c46f16411e1eb4f87872d5d289624e8529291911a62348b18944303044d94a1b8a5245c44dec5290e7a26f250cc1f71721285e05a8d52942b010492f4a1386fa0ffa4d9c9b3017e00824e1c46f08c62d723a1c79703ee270a144c7430f2e284c144959d0b75284e2d985b70b6a0a2491d421b8cbe086a344c68f0d12024a4d9c9b30041283629489749417555485b4a05ab461412500c8830b4127fe1c7864107f101463628051224927e617786ec93db516c3d28bc721cd27960938f208c8718f4321809293ab0b4486e496f866e25ba4e7d0dd201604ac78144a38946141a4e4c1bb0ac110b621682171d5126f624e841b051a26d61bf8b8493670bbc05349978a1e45c24c5c47121b114be28685070a5e24668f2939b234908d60fd8234894b005c25293b8920f01948ba45e1a7fa50fc2f0490385de0bea069c98b0552165c061884b01a6003418a8997123208e41348907253a240a483c98b132e030c4258597120e0aa248cc2a9132e262c48c49aba4da47724cbc8510185262e061894998e6003248cc919090e36fc67587c11b75240e4c58903118a2324463880d0ff220c447b88070fae265c1b189490a3e014c5cd4997a79633b2483c0d31316240c461890722be36649e38d20923315a448c898b9b860d8c678496b8b42147c6e14907918623148af880d0b92241c678487186964e4a2e7c1271fad034e069896b1b650d961368364860f1ab49ed42db864226c2006c00d060e0b6c06182a91096310418080b30b9e33aa006c30705520b6c0a780c3001a265c181898b10e20c0c8ac80b30606173c678498b860645643488dc319e20d1c4318807060604242e789ed0152262c6c049978552030c0a782db060e00342ba85330e1a26bc4258303208e199443884370166132c07f81371022203441c8861143521c68ac8c46895712241ba853107f5003615480c3029e11cc18382db001a4e7c066861b0d3e0b742ba81a1068e12ac43286bd095f23dc8e488588957053c30d858f018615d413894c7258242a484e94870b8a1ea416a84c1095e12ac14c81ab20de428485e83a324ad0c1e16d80c3055221c41838d591abe1ab42398d5b1096306c059830d1986042409b880b1022203c8af88f710924fd48c786d905be1d7c14a498b86ea49fa183cd5905b60aa4061814f1096306c0598cc3060e15d4084813710221fe44de8d430a6e122482348719ab20b6c0a780c3055211cc661833b1096306c18680b30b1a042409b8811101e1fe440380eb137a033c6a1814b0912043c7e688e685b7)) (q (ReplayFast.packedGroup 6 0x4f74a848c04914b315c1af8dd291474f74a848c0691035a04010487f836657b2438c58311ea1ed23fdd4ed2a12316a0d1d509017659ca0b9c1a3001205cc5f59469160d05ce2b481728f27121c3fd836c8e7b4f745fd47278b06540458d465596be3d7c58d4173834634dc2cb841b092205cc32a88691b561b1435891248cab34dc0d186550b26106c0b985910f7e164c0048c3b07da30f232ac1a30836002426885cd0f7e03542c0859f119223dc3fc88c5123e230c8e38c371872269435889c50db208ec4a8916b12b6117431694ab0cce1bcc44088b68b9b0a741878b5c8b232d841f68b6289af4f7463041a388c616442b28d3709ae17340d180b704c2329433b8655195221a4a988cac8cab5364462889328ed09862b282608347173426b80090b2234dc58881a310d221c22e6c4d7001216445748bef2af22fca26bc5911a6e1cf42e6865510d21b7c48584d71bad1b7e434800918aa55e462d46559a6e16442e6865512161c9c28f84d71ba519562e680090dbe314c62b94d90a3e23243fc888b11ee21fc61780c9016a195236fc6df2af2147c62846df8dbe16822e6c73d00121e4c43485cc8f2700243c9887109ae2de2438c8cb124e228ca6c836a8f27002457e8af915f65364462891f13011cf600485650b0627042cf88c5123e1cf4a33870118a51cf65bc88cb15f11c9e2b286eb9492168236fc6df1189068e0d18b108dbf2034b18436b95f60dac5be46c98b9e3c0a340d0b1137e3e8233ec0cb18d62604633463d86a61d4a313d50915f1164623180090b2234dc2b280c90c7a160c2cf88c5112619f43138fa528ed19f62b281728cab149c7be463d8c3e3d841a98f6680a32bfc028898e8c4f02d4a57461f816a02ec57f45e1a8d22fc22e6caff09ae2dea2c8cd370b220fb2294c0471429143624288fe85a7159456642ad80b20b4a02dc05b0559142e52d86528a0f11c44b6443d861228ea20dc47113850c3e2c0830e87cb1e7436f42ab864a0aaa069c00901a50d361ec933e836f07dc0db434b864a281a195c5d7176d0be632d850a85a7183c4f142ad8c224d4a155c117130d094e1dd8252853b00245794289860656aa143c3110e4e2312131c51f2361068e5748b0703462c4a130c21d119619f42a293b6849f020450042479a6a35546b88c230443160c52741a38b0608720cac6dd037105ce19388e282bb0c0492440f7863a0c7c63a4015a0a604f2004cd37002a09a4189832b06aa07dc07b884b001248d494e8c9f055a05cc17c894b0282164c8cf849d0556068a004cd37002a09a4189832b06aa03dc00482d3032a050432a81f70f26091c425859306a20a1c0ae81a38e261434b4f8918824300144b840f79a6e00542cb82690242189a004c26906260cac1aa81f710d2526400440dd8a4e4a7a034ca3d0d91014628f8b7e8077185c281401581ba00549b481211a6e0c4c01d80f7246a014429381a3028201a48b841a3802a20d407b40518b2e194c04a805081ef048469b80dd26d2165caeb95590bc2068c293861900a325b4249805100db441c79083b3224100ee9b485292bae4bac64f8741059201b490440158b2e03740908d370626093c01d8015109612444e182210512269c99180a301ee25fa110c32f0441005601d8d37062657dc12781210076037469b834b04421b14144829d0a4e0984991899d161a2c3c00a8b1284c3149c24e863d2d5a5a7c9c5970d02bd08862c8923515021f1201dc597024234dc1a9803b1096187a01dcd3706a60d3412780dd04c200ec2938653012a290201dc24f1a6e0d34130812106a603741108095264600ec24e85cd09ea0fbc1f290d913865ab45c28a2914e9088606e8d37087a0882130c12101ba2b8456c8ae305122b9423786b10a3e1e5c2c887c5153a098c339865f0a0d00ee34d803b001e25c2127c24f1a6e21a43628121053a098420d863d8b2e189e24889c3216d093e09080dd1a6e21a436283530b2e14a4110809504c2106c30f42218242037414485970ea6290411085ed049e5abc30fc49113864362127c59712da124c3278617049d141e8fe8adc84c30e3c31e826085132b8456c8ae70ad211bc4e040dd9a6e0c4c136929d0512028c06e832d028228dc28385270c4d141e4ba917100d64d443758902853b165c4b6829c851334dc14486c504da0c4cafb85070c4e4a740908593065a052c00b849d0a4e1cf4340884b0c3d1cf68e78e5085130c4c136929d0b220cbc3e187c5002e0a22340c99d161e2c047af8b108c4f04842cb8d3712da124c13690b68c3f0c4c136929d0f2a15e42b0943b0f5a19744e688708a0f28dc69b42618e7a189a116c60f0d01048669b8261024229a4116831304d2288c283861f055a22944a542ad83ee067c4eb82ac914b0c4c0fb8507065248d4425919f0e265a7a30fc5971a6e0984090822d05f2141c0a0859314460cac13481f706262464249847128fa3a0c936450785a6288a17cca23065610a409f861f271a599a116ca691a6e0484511826903ee09841898655253a1e4c0ca831303ee0cac12382690b2605041a8828702ba14342838527123105760ae894b2c5659420cac31304d207dc3c98655065610a409f81950c3e06f41438a3d0125087e0fb964103ee2914116412185f229a469b81212646025419685931149048669b821f065a) (q (ReplayFast.packedGroup 6 0x14f475a436186c22c6a05ec591017a065c2b4846311862314467915f101a1f740b995cf06424fd46704591817a065c0288d971a9e15a441144d78166083a05ec4d7017a31cc2b481970b22118c461915f118a203411085998e3a463a2c8c5691036166446244d780a2065c05e859118e6366205ec56900a2065c0618463119e1f74462851509ae02f4210c3471aa902f640680bd084205ca05ec0bd1aa1135e0cb80510186118c462880d09ae4f7467244d7832e118c46288c322be16641b3891f032e16641b6880d0e7a0c4c26b82692331166640693dd19c108be9e68117045d16462c1950119b915969ee8ce68a8b0424626447d8de210f223dc11712c9118e2bf887a832f52840cb436baa7a307a0cbcd37032e16541f6819708c6165423d85450aca145423e857f06d6166a2a2c05107da030a23dc47b1a6d133e08b889888f7065c1ac846301a614540cb859508fa165c23d8491099e074451187772239133e189819708f61d0c13b84630aca034c28a847d0afe166c462880d1186133c42692ab2c62172416b8cbb2d063402267c56501a6145423e857f0b36231c40388c90ff2231440685950676303c05a93ed2c62172448b950b1745123608b8723113111ee23180d30a2a15fc2b2847d0b36231440696310aca145423e857f0b36231448f880d1186471c23d87ff0cf911ee9e58cfc88c7065c2b28051055215fc28a859d118a203423193dd162d118e2ca83ed0aca15fc28a859d118a247c40693cb091a2c92214c8c70fae232447b8631230a56fc66f442785fe058cb6982e305210a1e3568870832f34dc0cb828686cb045ca85428780a20a1c1b2861f084e10a440d88c5101a31cc3fd442998e6030a213c47d0aca228c40688c5103625aa1b2c28708fa1594069857f0a2a166c23188c90ff22314406832d00a2165c2148a5f06ca109a214c47d0851118e14380d308c6159428a847d0afe166c462880d1186213452692ab0b920b5c16c96831979118e14380510aca034c28a847d0afe166c46487f90626165c2148db514bd10a603f80b501dd109eb188a30850f159402882a91036231440693dd164d08be3969418832f0a1c2318197045e032421485650b0614542ce88c322be4f34462880d2556519c16b93f3084e31cc60944278a2a15942c1859d1186457c05a9467118a203495582d727e61ee438a8427187e3dd47be92bb1d5e01fc6398b8c885315942c185150b3a231440685150b062f74a848aea850f08bc0cb85150b0615942ce88c5050e11f440687792a122bf2143c1970b06145411782870aca160c28a859d06d7231440688ca850f15942ce88c5101a263c47a422f832e1594117847b08fa206c462880d27ba2c82117c19706d60a1c2c185150aca16644628893101a230c8af80b525560b5c3dd869f085221bc1174287832e0a1c1b584278b0614542b28599118a2034461915f255625a416b93f3084e27046398c68884f31cc67d436b8b0614542b285991186471c8af88c517ba0dac5904287832e109c23d847d050e2de2213c583032e14542b285991186471c8af88c5084e160c2b2870112d20dac67e44278b0614542b28599118a0c4c2678269084d133e2c185150aca16644628bdd099e2de44e08b10899f247c246c9811641109e5ee82f5a3322c9215fc23304620bd40fc816f02320afa0cbc0510b2e0aa423e80d30192065cacd436b8f1e101c356918f08ae137c419435f8de22f02169ced70e3a343a14ecc7f2cda35ba143c2871035091e28d871d27f101460288d3682e74f74660405185a621a40b9800900a2091c5b18dab187a121c2b4951328be02cc6d88811062a1fe4a4c94731799091e169805106be106c2c1829d0ad2091a14ec29d0ede31cc5b0435f80a2002461b946916b90b4e028835f05a600242b4836b090e16048a488c528ce203439e436b8b2617342c842d380121604169435f80a20dac2b4835f0b06121c123c59f118a2034004824686d701443938b5e86bf160c00482d396ba369c4be8c3684c34f7458d4247a8ce1cf2105c163041508869ee8ce2843b15e4a48889c80a3106c028817328aa00242cb80510b26053c1f680c90b2e1244110894b043908862c082d3118a203448f822112322bf2110c9812c622be210ec581043a2292028c0510b02464c16940518836091c2cb80510442053c6398261016e1594a3395090a8a20444068895118a109c2d0867711c509862c19466844301441238597029e31cc004822118b20d8c60342218012088446c88c5101a230c8af92ab05ae4fd2110cc5106c63002028c2470aca0984028848d1685014663980090aca0884028426180122bfc2c1859f118a203447a4247801215941af8247016e0984a3395090a8a160c40885e51bad091e004835f06d6133c12387011849133e0b986df099e2364461915f00121c0462987831829133e46c88c322be160c2c9812305920b0456984ce86bf22a4481835f0b06187c1308b8086bf08741af8b7892072bf44818afe86d7165c00480c912160dac05b959a86d70dac4a5c51f131d242e00480c90b2e242c2488919816a3dd2485c8a900a22bf4481c58312a123fe40688c50691232eb1888ca91eb4f7457541fd843607f420742c1858e0b020d1c30118960b840d1425d8326079a0fec1fd04b9238e28f8dd49197) (ReplayFast.packedGroup 6 0x1944592830f164105f602881a900da16542cb8d370ca2070c39b857f0a2a06fc0be881b0622121c46188c523a615dc35b91c70cca1ac44528493119e02a41ba96aa838751a46018c050a3e15a43c38bf90102220a0d4c06d0b2a52840d48aeb0ad22c5c4a2805103de0c34434943103a219441548b150e2a2c942bf851510360c8c08b878d118623143f488a7101a247c140827f09de4c6ca5e80ad017219b433c828c8353528403685950b2e01440e184d10afe1454123943103a2033438a869f0351091ea358bf68387070c1f58aad1985070e39b886917ee331ca898cca8353165c02886510e6e15fc28a817d0ace118c461946b17ea045c45b406d80da06a406981c3164e15a41238b228387034c2bf80090b2e070c6818cff0a3e121c05e94d91186471c12786911195093e68194d9118a203405e851f0afe165c682954512a258b40e7c99529d9070e193877319f615a428941bf99f625f460041a980da06a4593856916460c9c35c82628353227ca348c0682fb51ac602406d80da05f442580bc82fb034c05e88230ace118c46188c522be203448f81a92c5a45ac07f86f101aa54dc0be88d280db528444d8c7300d905f628e817d0b42230c8af824f03532c9c1b38b2082fb12042418b2080db02f4a50889b00da0b24166826f0f7e05f43fd90c3035e21fa0bec5970ef61dfc85e851d0a2a234cb4f873680db208c46b88d90356159c36280bd2942226c196875d0b2e01b4afb82e902fa07ac21681a90a6a022c3c488ed0e2a49a447a95e10a2a1cda0d4c0630b2e141c24988d323ca023c01e8a5c82fb1bbc0d485350f1605f436441a98d8a238c0df82c280db235c46c8597039e10b40e1806d0a6a1e240d490dd0a2a1cdc3a091cf141901b62cb85070926234c8f2806c885b208c46b88d90356159c36280bd2942226c196875d0b2e079c161808b0a6a1e2438a88ed11ea145439b8017085923d6899911d22564fe43678cfe91db165c1f483df11da14542bb873728f6005c08648eda1f644ac82e936122150b0e2cb85070926420c892823d05863eca0e7c6ef039e238c29a86c98f121e2c1ff94b1073a1b22471c597092624fc46948d98b2e192428393d691af09bc84e446988e211a23dfcadb0f7e2e0a411c8231649234e58c889f19b5226e58b889f19991ade2bb880d123e58b4a76916b297a03fc05486f10cca111c266c55b099913ae08b872309d514e6a7694bd01521ada266c5770a7213322e5c8cf1136172a467c47101aa116a465c0d5114a1ac44b0845a916f11c406a96628efb0b4c3be48ad8e462ce2429c7bf18b1144e2898852910711c406a88830b95229623880d528c5228e38e872d166922661c0837f115d221e0cb8ce490f714742ce41f98d62375a053c1f9014d21bea348bf290a71c7475a47358e6a5812411c89f1a091ffe28e88d28ff741049d6929727561f7e8618b891df11f460d88f8a888b1114902837f11591d5e3c887568f630ba49a7431986320bea3c8c79114720e2a3c8c3b507820f0c785477983b60b523bbcf1b1b4a0ebc7884757a7323c6239ec04707051c9e2b589528e07049434e46df800a0432001c00324851afe26c84e50261166e17f859b06851ad62b693dd1016471c28d858502e65a344c2426184c20d1a354c7cb12021c0a2e1c1170b851a9638a847a80eb042403a8130820b041414b46a39a361c0a345c9110ed519f6b7787b88c3f12743ac45c38212146c2a487230b0a01d60b98075100513a61808aa710be2184431884d108e201c30f4203863a0c0419f820310c10a5614a84e90d0a1a2c38484170b85187e21e91810ec229aa2f2c40b02b1110e22182f70bc9080e08482790405184623588d68a83145c4e34295a7a613a442c87110d7e170a145c80d263604dc2a0828a85231c444da4203908e203409d813705220a542a08207040623b22f2d043082d0a4e342868b05ed041608285b113b609f414945e388ca500a10ec49d0439102635486a313b507ce20486a50cd207cc3c8415582aa055c42944f38f8a1f0c979861b298e1d5c2799486850b0cc40c982cb05620a122e6c5710991172618886b48b3745ec14b45658ada19dc05d9509277a27ca2a2d17f085d115618b868d0bd21ec21c5d0f122320ef478d43619e021fac4a142618c62279a119d17d13f9088637d883e82e715149ee40758a7a1f7a028c173032e014403a8233001901d603a80bd0b2a0e2a03ac19702e602f402885970e6e15a423188c5101a09840a7856908c6231440680750442231c40385150afe27dc65881172a1651ac5cc844d0e7901d62b48463118e1f5c40388c5123e203446188a7109a20f428a857f2a0232c44f08ce5022e542c3918549178252f4a76903302660a942778cdf0202041c2ed86f30156037c03a86110f9a1f4470188df116e0c8cada94be846714542bf89f7196233042b48303110d05ae2f1816a82e708cc05e8595032e01441c595290ad2115428a8463118a20340b993dd06c2338222accdd012236621c5c3ed01790a361c4838b08a908ce69b80bd2a5216542b48051032e030c23188c5123e203419a822127ba3394a7694bd0152199467080f506262c6c243842917320b1c13682bf046603cc3a2874b051902f605e819700a236742b48463118a20342b245918a2a160c192872d045e)))) (q (q (ReplayFast.packedGroup 6 0x32c2c182508583033c20286ad08b5032e00487730352032a141c009017a034c1af918684b31e54348819d866207dc18988d505f6030405f828306a2067401042518ad22a5c2ce424b97ea0b045c1421f8016092a036c06d04b2087c12889f72796034c406890510dd09462b482510b0601b49e5880d118a167428e89f7043e002405e825916220aa43c38b04843f0bd4639821f04b21cdc06985e100da1f04193421f85ea31cc193858304b2087a193c25900da0024653856914a90bd603682f5064e573c1978860864f0964036856927962034462834916050bd612c806d00121cdc6418c990ad24f2c50e8581101a4e84a8088c5024632ac2ce8741132d096612c832700da1ae49e5964f136d096603682f512be01b417a8259067a159c00480bd0b0227dc9e583e5101a1e1c462887b16ad0c3e069830e85eb094469b800900da0db46eb85692796121c4068363118a0bd21b6c2511a6e01b40048c7308e227dc0698a970b42147c429432f901a4f2a187d46918b50bd600482f518e645246eb42f5801245246ea4291a38e3232128c00900da15a49e58b7b101a094212cc06d0ad2002443e8b48843f01b4a808b0e82b325247c840fb964a56cc67240d18836141a048c5950f2e12748fe8291081610342dd824f2a8e4b949ec861d02b1002669b836d01a2002404881b5061d024604880d106da118c2ca81f704d20024189832f0f2e030c2bf82f5089a07440668a230ad203ec3ba8259043e167c3ef88c523322e8a17ac36d0122034400480c30afe118c18982690ad20bd42cf88c51192231c3fc888b100e1f5c028851523320c4c3a18cfd1a0211bc0858cbb0a922f042a080ff0de233641ba8a8c88df07dc13495b9065e303c2ae8ba3015251ca187c3130e8607dc13495b90f2e4e7c4d58a2285eb0024061857f0ad2167c17a88c481a31efc2ca809106da165c068886924660334061856908c6105c2bf877f0b3e11bc462805112a2203433284810a690346048836d0b2e1dfc02884630ad211bc328830f18065364188851f0b0223148e99545101a199437894ed02764f4c05480ff2d8603441c0837f081a22bc266477f81222c843becaeb061e2c92328d469180111bea348c0481231654048865100a102463bf877300a211bc4fb80c30f2602442ccc59918ad024628f80cb090e024229ac37f29da02a429a446f8b2a0fb4237877393ee034a237c77f08de2bec5be830f16ed11be3be876f08de1dca3bec77d16f115760fb83130aba23521b6c36d0f7f0fac02840918122374a3c9d3cb1ebe203440a88c512521ffc3c988bf0f0e30b23c9c7871b110db61b6806d0f2315a447f93ca86db01b43bf879100da27dc069876f27963d7c40a8afb12520db23c8c06d16f21df45be877f90d227dc061477d88de0d8a39fc51f19f5150604096270c5e1cfc2a04773935250f23b7cf5f16ed1cde4fb806c8dd302d460c46e79ac613747638ff903623fd2364c8ad16fd1ade24884930d12546229ac0d128ba14d49ec46799f623eb426c8fa885a70b4c6b787231a2519b608b817285bb0b749cf45478a8e115a308ccc7228e32da294c579099214a426242c3804e0b0a306c7b30ef9090618f82408b971614308422f8b0e08ba169c4d105a5171e287879083eb00040fa42858b6e0a12053c0bf014d0a8619182a08447088c8e1452f862e14ba2d2c5890c1905ae3cc86e6806300c40b5453988c2167c462880d123e14e22ccd46916f914e629c85c88837118435d841a829333540a48cd88a2733dc85d44eb8ffa2a9a241cb1928da2fe2240c397019911a638e828688c711c4516442da8ca04ea214c0cd2a96196c4d743cb8d721ab458643c9a84e2472143c46f050d0d9e6a387831a0d0d8638f876a859312a415342c3809e06b4aae8188857f19cc4f9411f8a6a047a13fcf0106c21fac37485a484df0eb4884426d8a9e502a131c6410c8e024a127c49d0aee1d642058898839f209c0c841a988de2deca348c54832f40241a9900a80db01b40d4819718c106a60368b0118ce121c69b832d035231b42c181cf049e31ac2b3876f0b3e2f9c46288c90626034c406888b0a2a16444a895452c5a53b462e86650de203fc05482c92a6e5b0c62f8369010214341e88b8f0d9609b44388715057d093e0368c67035231b42c18b01090e212ca338be6839f01b4634806d1602319c24394d91186457c28f81a918da160ca358be70b32034a0d4c06d1602319c69b85950ca231ac0e781a92a262f9a0e7c06d1602319c2cb8d370b2a19446358567090e31a428f94d90f2623145f3880d123e0024a5e916b0622073c09d42478eaa44da0fdc19719c1070e2c991fc837f147c601417d8e3a1cb465c40ed8afe33ec2e38c0080db5284036817d01da15a458b805110962c9406985150afe118c46188c51192229c406891f111658b4a76916b297a03fc05486f10cca5b0c1b48375163211a41c383c90796049c04284ef15b61d7c2268b2281db05f40368595067634dc0d480d300a2212c40d88c911ee1fe4462891f101a230c453883d0a2a15fc23881bf19fa3404214856901aa1ac42e580ed04861b645d1854700e605fc314826d09d607a41638cba837f01440048597133d06a61898595286248cc0e8859506761e5caa581fb132505f60368595294205f45758b1700a2) (ReplayFast.packedGroup 6 0x14c42654059aab60e441fc405380be55aa005c2010356064c0db95f104ce014c0f88059073e016c07980f901fa002c11881e514ae48042f783f307d20f7c2db86b7023248042e88a5723d217bc32d82e904720a6408e80c3013e05c40c4925b0316205c436851b1142534c7e0933520b5062684484db1ffa4d047fa417182de062c83e8fc702523ffa0b7c51b2215027e04f816f03c243aa0b7d25b102e21b40b884db02de3ef20b8d0f729a6415a0b7c4db1176404204fcfc9200204a4842400b84ce016407c81b72be2064c029805b03e2002c0b881190f62027c1a8411981b2046207ed5f10326099c029805903e2002c174833114e606a411881d51f5e0af410c81231f2503e60db95f10436099c02981f105da064c02c805b01e60d4424880f90c7103ce0c995f104ce014c02c805b03e2002c18982ed036e086c06c835102321ec407e80f302e2027c07c8147828e4d6c0a740fdabe2014c13381f10326016402d81b701b204643d8861b05d253fc18981df03a608c490091e90be204744748531029d016e0b7808b01e5002e13381b703260b2c32481e30015016602995f104ce06dc02c805b0c2629cc005864a80b7014caf8826703e201640db819300b608a40cc8abc80b7099c029823123ee05c4af881f100b20c4c0fb81b70662016cb20808e80b70bb410d819303d20b2c0a7814701b20d4408c87b124e2027c07c84ad08e9016624781b72be2014c133820102de08c40c992010bce079401c85f10ba217bc32d8a5700464e6c0d582390532050402d80fd03f6413492188170d8e41e40c493a700b240320fdd341262a21b436381fb24b640da0fdc1e1206224247fb41e19fc244349a4905081fb16e49218817103e1b1c43a80fd07420edc1b984191edd03f607e90eb201a242483940fd87564a2483b405ba0aa490c40b86c700b6078494480fd20e9078680a9105121241ea07ed289074a420202dd341201e41d402d90e681e707ec118409f8c36129c07e84170ea1014e0db95f1013e0c4c11382670326039c0f281e110ee014c17e80a9042603cca9142438ede2c82109d5250425014e165805324be00fc02182ed0436090c32582510a62132c8d0871284a3163420b85712d95090e92f803f00860b2c07380a90d3e033c323939b233e123c1219235018653b440591c704a22b5c08485cb198d09466a38cbf1a921ad46a0424b9ebe32fa121cccb10ba352a109d70701f5027e13395f1036e064c0fb809f018a24ac92f94c1089205bc0fdd2010bce07920f8c1f70536462a0e2d1331f2644da0dfc749242506a62f39200833f1e643cd8092818f031c9cf417d825640220a4c14902b30ce49ce414990d6513a09fc2e725a9047619c8a6f0e9a24f2076c7570b8e03b41c583b921ed03b61e2902e81a73bb484a80e51ead034617f84ea813b002404e40cb91461b2205ec6750ce63062036c5850d62035423988430f3e1b5c12191850db256d422e823b0ba61a0c02e81f12625014e004809d16810146ae3890f1222457c42394250f71002606580510f3a00242c180bd00a601b40fd8c0128d6084c0a4850f01a101b6029800900a202f438085831a6e159c065806d090e544c2cf895117f623144648665101a247c3fc888b2c5a53b48b580ff01521bc4b61836906ea120c28e80810a1a0f445c186cb0c5e09ac4e288710b52300c067871511f62fd2029c05100a634da05ecd3700a21e740658b2100a61df2004cd3700a2032c0048b2719fe544c603805381a614540e24051819601b42b48d3702b2160c0288cfd164a221c243828f0b3e301446480d30ff214542c88cbb033e04fc14380cf0e2a559461f8ba280a305642c18d37019631cc05e805100a606fc147873e80a7056469b8c73017a014407685830ad2032c036823928d6167408e8c011806230c46488c7090e2f248af87f9106223dc40387d717ea014c091824a81db160c2b480cb09a203b4147933d08d2300a028cd37062a31cc0ac85830ad2032c03680d304d2014412c86910a2a05f48c5859d1d6a02a44b140bd9a6e31cc2bc879502b2160c2b480cb00da00245908b23017a2f2428f8b150b3a096446191c708d2047424e88350b26158423182c082b334dc2b480cb00da00245938cff1a0a05642438c73017a16843758d03118e301c3eb8259050632f20acc0091a0a02f428e85150a3e336c67889471a050476154946b17f903462bb856906ea14e435d40cb819604740ac81a900a209442c1850f0ad24f2c40688c501a2167a128c7910a1e145428e93cb01862d54407849d2d3e2124378843d291a2cda0d4c11d0196002402881a904a2145406980c30f0e51a493342518196047402881a90012145428e80c30f0e2d5a0d4c009170214541874159823a032c287856900a2147c28a80d3018615dc24e85990f0e1724482903a823b34dc63980cb023a15a40d485830a2a034c02881592796147c407880d109223142cf847120762cd423e969e823b34dc18a87950196143c128858313ee034c028857b02b2144408e415985520564147933c823b127409185930ac24a7c205874f0239094606581a98012492c3b983090a2a01442c0856900120944b5780ff035210b2128c0090552311c1478158838b01b4069826906262214a79419f83ee0c4c194819f0d1206760e2819c8197)) (q (ReplayFast.packedGroup 6 0x59cb584243911e21820b1c4f305ee4e720aec11700e9051e141824316f205345a1815d062e46ac5bb8163028e2dec190834310be457c9f982a906525acc5994163850605341818b4282bb051c5bd828304862de417a814d16860c842ba858f15f20c9c19482a90b0e53ec5bb870d040a26bc8d580f905d2057414287bd0e2a1e143c082cb25f629e49d68ae11896058c5ae903f09124f02142c14716f60f2c141824316f20c9c199814d1686051c5bd8329055253ec5bb80f9021246ac17489af0cca2be41808321067e312c4308b5d106e211ca178685084e0ac4a5d8ae082bb090c5bc80f90212199457c892f126e203441b88470fba189c213815d16ba2b84586942f0d0a0a1416582f286930c84a234329850605345a1814716f6048c18d871513bd0c9e57c828304862de417a814d16860c040a38b7b0b1e2ccc193832905521624197845f16ed0cbe24e870d040a5414489432996660a0c1218b79064e051c5bd858f022e1cb41948b7704d603e45a8851900e90ca6141814d1686051ca7d8b7a864f2ccc57c8283029a2d0c5ae814716f60c9462541478506090c5bc85750b1e0fb40d08b4315f203e40a382031665051e141858f04862de41f682f5067603e43e187150aea06843e288e70bb248d45bb82a90a3601d4087842f02ce0b740a384892b522d420a3c28304862de491a82a905ea163c19d87c30e2a0fb407c85d916ee146c03a810f0b0a10bc2ba81a115f21f143ca8b5d0192086c2b686270176101c0a388151c16125c2a542f58506090c5bc85750f2a163c29985310a4a2ddc154814d16860bd4087811716660ccc0a585ad29f62dec07c87c30f8a0684084939b15f20c4c5ae80c9043615b431380bb028e12b440a8dfb1e8a125c2548f4709c6152c2098f4286271d143a582950526028c939844485eb0a0c2998b770a4a05345a182a90a1e163c17a8b33066653ec5bd87c30e2a0c3e07c807580ea14ec0b942f5850614cc5bb824316f214940a68b43055215d4a7d8b7b03422be427480f88487090c43088fd01f1090e1218b7705ea2d0c141830f16f6176438b8b32861f0bd47708b4284871d7412142fb8a3601d217ac14d05050b4e9b6842f00df140403793312a8d069617182d9034a0912090d27523da0e5405381208587431c41d90c2857318341698d5e85370f2445f426b8a6e122410241b98546181414081b883c3310414d82b903c20b0c60f80f90bb23154190858f0e1e04246298af9040a46ac38682e904d62e2c165940f2b4e30ac28c80811fa24bc477f426b82120784a418a1d10c615b44038c372cde122413542c3829a078215cc1e10572053460f42b99822310407c82b914210b06431914685731c54396939f18a90a6e29981e084d7146461542698e2a095e29289ee83f71994a974177813a09ac12b81d3042609a40f883532cc20d4c04e8269277605dc14d81f1050607ec33a8199062a2b0a14dc26928590a3e077914d026d092623f824884d709ac0a68257813a0a1a104c51b2b8d07ee454944104a207c433b828283d3084c554818883cf0a0c0cc867304a105be174961a81f307ec0b780f59642079c67095b3102222542b680b501f203d467e9561135d079e0f38ceb03f62c8407a8cfd1096300405980f90b1e26bc2998205091210ec66a851901020e1c75592d71ed9079e0fd8b2101ea33f44258c01016603e4181858f0a5a0814230848919aa020407787f5101a18d409b40f983f633ec07c81e719fe53ec2928cea83cf07ec59080f90b5a4e7c2928531250e33ac66a846d01020e1c86890a325623c4207cc1fb19f60c0c590833d01ea33f42ba858f0b5e118407c8cff06760d6c9cf8c010166079c67080c92b6622e46258811019e0b8418f831d0ff220e4217820f041232dc07782570cf60ae41618f5483cf07ec59080f919fe0cec07a8cfd06b63004059939f0e2a163c2ba85af08c2122466a8521010203bc3f987f50122229c4068ceb28be16141c3853d09cd03e60fd858f01ea33f42ba85af16420c84a7d8f9919d6338424480f919a903d60fd814d198e2c8407a8cb7063a079c7cc8ce083cf07ec07a8cb70ade0c74182828f19d6045c19f886110c62034403813b027a03fc054892119aa146481940f581ea07ec2ec8cff03ce07ec0a687cf198d079e07a81fb0bb233fc0a68cc7064215bc8a9828f19d6161c4fa941b0f761ca43928175107e3e6432b86b281eb07ec07a816f829a331a07ac56f06220a3c6758cfb0a361e7419e94fb19fe0cec0b78cb705a2184418e87a1022e1c8c42f8863263205d4378892d10021a5442688070152199407f817f0c525a0c099827700e606c45cf81e903ce07d437796c301e905be0fd8b21051e33aca7d8cff0ade0c44066939f0c361d141a38861101a247c7b1813b2b6652f405480ff19c21994490844519aa4f8c2d6838702dd0a3e0fd814d198e223c430801f0c2248d467f400980122cc2143c00916150a0e0048b6e84b300245a0425180122d6a114c0090a45089e0048d18843300246a2421380122c7a0fdc00919e507c60048af683c7002461a41e1801231220e9c00915bd06a60048b70833300245b9418b8012367a0c4c00916e905c60048d86823b00246c2411980122d3a07ec30d133503e633180812bbd03ce304865d0e55027e05a8d5480b7) (q (ReplayFast.packedGroup 6 0x44fc3b0912a83e31d8c89a411d823a36440f88d49060645646c4411d823a4d540ff8b53023a35d41058d8f0aea0684616830319ae56cc408880d10722184a4182e110b63622105cd7516a6033434f830527d236220ffc11d26aa2d4c0ff856f1b1e212c61689fb19ad07fe4098cd683e3053408e41b58ade35dc2b18ccf034206d44ab41e790c22034ad985751ec606d40f381a11af1079e430880d2b6607865c9821c83270cf4081c533282a05dc0b8810301f22fe48ff8cbe820750542ba89af0e1a14cc0bb82f502e2079c0818c171a8646ac17582fd05ce19942c78b3b040a02cc2308137051e202c408807300fe21343fc8839175a0aac075820d28520664067816118f20b2c12e819304ca1e1409c865b0561040e299817705ea05c4a0a83210206078449c8146820714cc0bb817123560bf439d853b06921c54190834310ca23dc4ac84610205079e07f81090992132c5fc8cbf03ce10dc4a08cce82e307c40ff8d9302e2336c184810918e650544d78d4d186219945ab80b3026e15f44ab41ff82e207fc0a68d4c83ff1f6c66d41f19b2207c40ff8d4d04160c0c10789fd026e35e44258b57016630c2107ccdb041605c42ba83031022203c4068839109221845ab834305c20b7c5d586f10f521eb4332831709ae30c2105c10919b507fe0a6817083e3364c7af8cda83d314cc26541e78a9e489a0e9cee909ba3b220e8c117001906d620d949a829f1eac82c814e83534aac5aa848b028d06760bb83030bb206641918aad019a4e7c061869f0e2a0d1442f883d109a0c8c08b8a110546547c58c410b82160c620bbc177047210a20bbc14502ee31e40da88eb1a8e305c2b28d4082ef239c2ba85d9033a068462f8b0502ee2fa20cec8eb091d06660cc8d07029a089a0ccc1991a3a15bc4098cae82ef042417f80b3026e255c40882e118de05dc41c820f0292199438590588333089c0a68d0716560664604884b141e34520cccb2b0166280c657418991f20e0a0bbc31d0642347a08cc09d0231040e2c78ba681b3023404a806507f1005e089827b0206126c3e44009829e06740d4821300123d7c0cc400986b207440048189066206740d48213002e0a1c0bb86ad03ce0aa42c988350716127416380d90332074c3ca83150af215848e1865d081e1a446e68b9d03e1079e460892f1262247c3eb91830412066437880a3862a476a00bc19d03a200241098331035206242c49417125e247c8c181990af20c5449887d70d5e08e4084832d0f5a1b143788ff304120aa441a8017014604320e8c1890b120cc40ce81a90e3e0c943dc892f126224cc4068847123e1f5c3ec81e90552272c08c81d10de210f410941d1893a1ab42c985892d3e149c128856d1302101c232819908ae15e41c284c9069603fc16c813a833b053c10981d1033a00241988397021209e42b796f509aa202c8af884d03ce0aa408b93bf03fe0aac1528189035a11340e941ff8e2a1cb49cf818883cf21a43c18188833b053c0e8952903120cc42c48c73033207fc4979417050e084c08487e10cca06740f341ff901a5bd410941d183a207fc0cc820b04b205dc669425983a20cc40f882592a5247fc0c4420b83a207fc0cc95290312162419881f1061a31cc2ef825883ff074419881f103fe0a1ca9481890b12483ca0b41ff842607c419881d10cea1e7418681ff031222fc48e892522be20e4b6a93f5231e09641708715041630fc0e941d183e20024109814f066207440c4829b072f31cc0cc41d186621594128886907d60aa406681990ade07441918287072e19b453b850f0a32074c50f811883a30cc42b2825107d606642b7859503a21c54434847b055101ae035904a857f15ac15f888d17c50c3e2b7830e885b043c2a2436393424e7a1aacd3308790cfe17f80b305150cc604e8146858f08e40bb8331058e0cfc1748354867f050416394fe83ff48d4a9480c3013a4e7c0cc81a904261c5428d81fe8653101c233842284df0ca419f826f06c63c4a213d0bf0d9a430220dc201016652ca1f9c3f3137510663059316882702cc37443f39226011c8b243edaaf2352a1e4c3c91a9107ae0f281eb0566539a1f2d009217a04a47e743d19872544c6d643c9a89635321c5cf5f144a06a2148c53f0a760a421b9d0231e5a049c7f8435f8d1e0d7a1b6c36d1d6e3e7c0d68f9486db0db475981af1d610db60d987d086c70cfc1d58f2286bf0ddc93f4351a0aa472c8d48ee2867f0ca413783c107523c52137c3c5078609ba194c7771b4a0f1c1d89104864f4e7c3a9877502bd0bc617382f085070a0c4f687a513190c3e3398a6713010bde3568caa850b1ab43588c90850727b414183b907423c52141cf0b075a43aa11ac3170d0e08d20c5c21d1aa205340c5421d83160a0c1428da9043a369c17ac52d0da90876141821d1b560c8400f885f22be0bd4a0d853b143a03e217ac18b0e2a1c7c18d81231a4908761428da90506062c079c5750a4a127444e821d01e61d62142c2830316223c430801f0e2e36ac91a8d2485070a146d58321050636a4179c70f01f10a0e1418da7028e03e44488939186d0a161418da71b2e062c2ec939f1a4a1c5408b81ed01f10a0e6cb94fb1b56146c9cf8715061e53ec6d580cd03160cec2c6810f022e052c6928283042a36a47af80f88507051c19e8c370192) (ReplayFast.packedGroup 6 0xa94039807f18f205fc5d681490c8a0dfc2fd81e5098a1a24126810a8123005408280911a8215b410c81191a9a32fc081850f0a4a350c33681730332043c10a842f182e351c59d80cf11c9040e00a81050232353410c88e708c2040c08e8cbf0aea4e7c0d080f30e2a05c460b4091802a041410c81191a9a058c473833b273a1c544258c17197e11840bb811d012205c66a18105002a2cec05981191a9a042428d80fd00ea10b44084163802a041410c81191a9a15d42c685250a6632fc6a1811d0b5a170c0cc94f900360a4c3a58163290e216208cc015020a046465f4163895228ca08cc1630de200540828219167604642998525023a350c37d81090e3a352ca038317182e03f4405915f231e351a08cc1630de2041400a8b3b0f1e086408c8d4b0206047408485891a8e1ab4239819d182e0c5c8c3893b0a523504a74866502e1067607e880b1022457c47b87b50ebe1b620b8c56d080e260a08cc163020a005437d811d02e204646a18d470b12041400a8b3b2a261ab42398c172dea0424405880f22be471c40393f5231e456c00a810504320ccc2c786bf08ba033c0a581b7021e59945d6417183320c940b186fb023a15bc08280150232350c396847a82c7041400a81631a96040c10c87b302e214940c983c9197e05c400a8105043214940b18d4b03260664081811d06120d5429d83250cf9064e0918747106905c600a810502c6352c081811d1a8632fc184810900a3146c38e858700a1058e8b5892722a200540828121adea32fa08cc015020a086424e948d111e24bc1b34103802a04140818218820b053408c40f5816a5632036c49d261100560b880f5067a048418f810506060d1442f8865107a471c42688f7032604740b18b55002a003418f86b100da03540d29682802b04140b1801502420c7c181834510c220340d48d772bde16343cb89f123f9058e090831f06060d1443095ef111e03d400a8121063e0c0c1a2886511ee064c08e8861123e22fc8b5880d29da02a4b1680ff297a1994af7819d0de200ac42f878d02aa058c33386650bb61bc437987972d864c0c1c0826d08c208ec9cf80cd2a9616c434f86610b8a1f548c286d924861d9482e90dd217a4dac9364163867615cc2c687972d860dfc21a84470816058a0cec121063e0414181834510c2247c4068193023a460c0d48cce832757bc0c98120820b57bc2ba81a12bde03d400a8105067a09c4299811d02420c7c181834510c61f5c2d6850f273e033438a861b0ed618a496082c2820b57bc090831f002a0cf41818345020a26240ce8271109606d40f3419d833a0cf4af7801501ea048418f8303068a219447b8bcf11ce11842ba858d246a53e400d82150e96003434f82710dae42f433287a9213a08dc80484db268642a2082c0f5033a047400a95ef11ce1184090831f06060d1443288f704762184423885f107a163419e895503ea066400d82150d3e09c45788b190db21b5c85e81ef24ee0a2c05682070c5a19ac3b2824100aa04120facb19033a0474090831f06060d1442f884d2bde0cf4079848d001906760bb95ee824300545828121190e0d1c430880d2dea317a090c0152bde15d40d08be913f6317a07ac1f5063e03d40ce8121023903d60df884b03ea0c7c5a88c2b01ea292a0fac015190903d60df884b18560cfc07a41bf828e283c0c5419dabde05c400a8c85032714cc0ce401582e2064c00a81bf028e549c6c541bf832600540df95130166280c66c41bf92f62d520c9d5ef002a0ce42c687c50f861a7c30d86bd068e2184432880d11ee54240c981bf16962c641018295033106fe0fd88588327051c4fd8cd48243362c1108cd4802b064caf78337002a2bc45ab835b16aa2c640c98b57037e57ba00ac3372bde163c00a817106b604840fa80f519b255e41a38ccf10c2203448f94ed2c5a52f48b580a901fe199437896c327a60dfc22141f582e204840cc81f5023a03d48a38861123e203442f88a72bde0cdc1ad833d041a0034af7888f19b108363918cd913ba53b4b1694bd22d6161408b81010a3602c405586670cde1bcc14684ee83eb0664090833d28aa0334006820d085e0494b45842f021e57bc19b858f0f861c5418e81f706060d1442f884d10020a8c0bf827704b6099c0fa8327172d08360cc814104aa5732090d5ef066e0d6c0908d8b037f1c147af831d023a17640cc4121867a048400695ef066e0d6c0fb8109068e204c501885f10c614fc29d856f238e201c23983630332176408e851b2cde04d45df80df04ce2a8ca154121abde0cdc1ad858f155a06fc08e8a7b102615b46bb8525093a48d409085050a06066408786e082e3064c0b8420b84862a9a00ad5ef032630c461583370b1e11cc00a8c2f0f8a1f0c34f861b0d7a0d1c2578864802b064c6188c2b2af2309c4d183470ade1e7423995ef06060cdc2c7833d10be21848e3880d123e223c00a813b297a45ac00680a9016202ac07f81010cca199c33786f10b0a5b0c1bf8149023a146c379828d04164814202960708ad082e2d682dd2215064e0c98b9301e9064e38781931726362a0c9c19317260c845a88f990439064e4258b93064257bc19e8c2b0b12064c08e968929ee066442f915f27e61ee4134800c8327064caf741ff870208fa0f8c1ff227a07c48a241ff83fe1d7c3b2913683ff))))) (q (q (q (ReplayFast.packedGroup 6 0x41e4127907e804716cc323802324ea19140a885eb00aa3c0c27a909c80ab433c12c90d480471914323802302a206ac02a80811e0505f62d690dc80ab48942f385e90bda17ac2e884f5208205fc12f8fa3218e4284865899d219200d402a817c8047088432380230bd60eac17bc2f704da0aac87643ab89260ab62d68239915622840f1c2592215008e32385b50b664cdcaa5864702a2191427a85ed0bce17440d582392082555cb4592e10046078c40b86c7274e424a0f1d09b2485041e3078106839307248778f0704da439a0e4c1c90556096488141c99e22093c78c41518bd6076c0ef864702a2078c19890ab0c8a427c2f490b307564a4c80385d10bce072485785b3250e49d4a4590b5055a1ce4912415183b60ebc0ef864702a242f21d7c5ad2d350ab68358681055a42c21d6c4f927c50eae77982592145026e04d815925cd0e9e0c58295028d0cc61d385eb0c8e16cc0a3833107564cdc0408f0e87570cc42f58647214207741cb43318c8e093414385eb074e17a42d983ab0662244c1ca43ab8756076c0ee8efa87573bc40ef909287530a1c7994387870e30621d3c647051d08662c6823f068e218c3eb876b0eda1c5437882190f850e9639e84b1070316cc1c0800f23d90e8e2e0820687430e8478190d904ca090c86a92cd21bd0e8678190cf050e436219fc171067d0e7e7fc8ecd035a40021cbc397049a099478743979e2e0a1c876438da6864f8c3e3438b871643e412590fc87170a8c1559128870f040461c43818b6a0dfc207436f87aa12ec0c4839a86cf44ac121911c86cb08fc13b876a82670204099434b848a0d2c136826f22550d8e7908259220d0d6621584b086973c5c883910f0b5a092c885434387c60f846b2433f847e4482197d00909b642a2196c27b027a3c4a18cc27b1e4d0c5675582411d590bde787824f1e2d0b8e796829b1e1d09167938f2d04d23c5a0bec2f71945010e021843924bd05460a8937b02fa3be20f1c1e304fe083477741e39de60aac84f4151a15209b477c405582a2182c02a8657104a20b44ed91e683c301949714185807a0e0c2d99336820f007414f890c8203078c1a38861067a0c5461d81e11816223c00687230a360784605831d062a078c579834710c2247c61d88630fae201c406885f114e213441e833d0ed21be4379962d29da52f44478107020202ac0069683022e0d9417181a5054a029c06f8e03048a195c0c241e1862a0d1c61d88630fae078461e833d246a003428d8318864f18ac390876a86334e7c38a87690df62fea18ac1e1187a078c1a388630fae201c42f88a7067a03349cf8bfb0e2a204c084853b0a7a03cc006851b02421dac2738135021e09bc21785310617059c85e40d981b203b217fc14d00110bae29b899085cb14fc29d8c8c85a705c411f86da82b74d742e6861b02b509261818248855b195c15642bb8ae20aea163cf5d1e9a136c7ac4087873e021a162c39f26290b0e1cf836e84530e7c11442b1873e0e3200ac3cf002901ee03d801485570ef400a42a78c660052151c3bf00290a6e1dd80148107020c00a407d80fa005214ac47900290a4e2368014851f11ac00a428d8a420052145c48500290a1e1dc801485070edc00a407780ee005213fc3c3002909ee28c801484ef145c00a426f87660052136c3b1002909a61d7801484cb0eb400a425d8756005212dc3a9002909661d3801484a30e9400a424f87460052126c3a10029092e1e3801484870f1400a42418782005211fc62f002908ee18482e4829347ac0a442378a4a0cba04fc09f168d07e635c81f8844f0c24b06419d8af2067202ac055083108861ee82d283fb02940fe421d8c7a3b7a10cc2e7280d084e2f5873c841f004436f4145801a0514061420d876a0052103d29f093a29820fdc00d2876030a04ec09d001107d639984a282cb0fd40b241e583ca051a0f7c4c307fd0206040801481a7479406983d307aa00242b8818d0b5d063e0a3926b031e109a0dec4fb09fe0a9a0c7d26b0d9e1b44862418d8c4a01c418540d3a3ca0f549c781bd0c4a063c0c680d303de282466241efa3ca0f549c781bd0c4a063c0c68eed212e04ac80240d3a3ca0f4c9c781bd0c4a063c0c680d283cf184c2ba8a790a62192a0f2c3cb0d622c4a0dac55b09f213ec16241a985ee1abc4d941a58a3604ca0cec7092a7106665238199025204b476541999fca3eec0958ec081db03b4201801482ef15b41aa417188ee00520b1c00123ee10ac8fe4149a60e4c2c12d413d870e0052090c51b14d50476b40896e82334f74084903c810b021400a410b880209bc00a410587fa0a0c00a410384fe0052053c4ef0a8613b2048c5770ade0c44406891f0b9204f4a5e855b1089005600a81051676041400a8d470122352ca898c1707da35040858105002a02446a583110ade04ec07f82190ae6040c6a181191a9a16343cb8525093a131c12780a7014a47f2085c105002a04646a681031a8602446a5881512522ab408e9183197d040e0818105002a02446a5831102164aac40a89291302351a081c015020a3504081811d0122092c6a5410b802a041459d4103802a04140488d4b0242005408282190122352c18881191a9a17640cc8117273e1c5429987311676033430d833b0ae61e5c405880f109a212465f960d087a3f5426781610de2) (ReplayFast.packedGroup 6 0x4ea4515855f2686407421c8fb5225a3de411e809901ad0e2e1218629071605c4879436f80ca00f41b744679f9e02540ee81d91fa511960a6800c88c7090413f8f2a840f0ef41034381a21e090c78b425b84b6447479382652215096e12d827f04da441a12dcf1704b63c820e7c6dd020d035e06b8111039d035e0a987cd0fde035a05cc0b907010b8630982e2817302e413682e081733bc41348ef6815f02bc05c912b054643ea22fd013049a406a0c0c32103010dce0398fc504860dca1b7ca9906dd085e34b8693042e1bb21c0d0b91dea09bc85241998282066215dca2b009a12741de83b10ac20e041c1873d000a0aea10cc3bd0762198a106c20d0431117619f81c987560e6a056c1c9015a072422e8f09049a3c4a22ec1c904ca0a1c8744457a1163ee411e9138884f194c285842714a106463e68825032111261de85510735111e7eb8129201508361068241088d0836224825b041a43aa224c44921e1113614d910e849f0944127912a889709a487f4449849e4412223c21904d20a6c87342bb87620aec00389c885270a3c149814688870cfc8c4443b88760024239818a8877119c232814680db0ef4036403b877a0b8c02b803a885b127420c406d876201b2214c3bd097d109e2f481390f09106e20f818a8433086487790e904ba43da10cc2192206094488c4219849a0a0c884409d843202721b7c36f0139026e04d809c824b049404e417f82fe02720adc15b01390bae175809c83d307a404e42bb857602721a5c34b013910669ae809c882f22ac04e418d831a0272207c5cd013910164c8809c828b051404e4189831202721f9c3f30139100e5d3809c85eb0bd404e40f381e60272135c26b01390d7e1af809c846f08dc04e4205840a027202dc05b013905660ac809c86b70d6c04e4401914202721abc35701390ffe447809c86370c6c04e43fd924202721f6c55301390fae225809c879f244c04e43cb91ce02721e4d16501390f1e954809c878b502404e43c3a4fe02721e0d28101390efe8e6809c877b162c04e43bb8a4a02721dcc53301390ede298809c876b14b404e43b38a5602721d8c57101390ebe2c6809c8757163c04e414d829a02721d3c48901390e6e2d7809c872f16ac04e43658b4e02721b1c57501390cfe2b9809c82eb05d404e433194860272193c09d0ae6184c95f85a30d850c7e5de83132c463b42189c12d02563efa188c065209505c62d6809c82a305440b8800882070ffc081430f806a4dc2185d1ef0736040a180c09d021611841a542ff895602720bec17d01390b8e32980230c95047e24f811e85c3092c85342adad1a326a145c081051603ba14ac821021a011401f816e84af0bf409b4219862e501c8e1882f0dca128a0b8c171074d085612582411de5080e77b90ad04fe42e20d4c1a91509065689a911504d244f20bac0af01722284151912a8173092c15590fe815f0b8c79340ad84fe096c1068f0480af194c01191a280ab0e5c02a4033862250cc49288f7112a24748e3915f0ce61e342b6840708ca1ab42c4830f231e1694b3689852806215c3698457015e094426f805701ae1fc415840098012053459e8033165a02e45b18147015a2d8410a8202817300240a680b9167a0c840198b2d0606163c00f886511ee2c6c50e853b06921c5412b800d13722d7c4d7870d0a66051c5d386650f021184b4840b98012053459e8b610ade1c3c190830312ba00240ba873b107e176c07f86f122ca030c2c38977183a0d2432b8607032900ce58d8009029a2cf40198b6301722d8418e830300122aa450e82a90a760d2417a871f16bd02e6019870f16c500ce19d800900662bcc1ad80b916c100ce0a380331635080e58d803315e502e60568b2d063a1c1458d40ad8012176432a4033806602b43f68b60815b00cc19d8009273a1c5410180ad165a17645af40ada9ee218c3eb8009060225744ab8109015a02e407981450a3601d4089836514a61dac08a87cd0c621f8c043403386760024170831f063a2c1c59685d9028e2d7c14a844b02b24a0491a87150c361d1450188130d3e1af40a28417068e02b429f851b00ea044c43088630fba216410c8999022a20dc3eb86650be214c437a96d3064e196401990fa852b29ec5b0425fa02e137488b42598d5a444a105d12b2916442a0f3c0730c5203b200dc2ff15de006c154800903ce2bf465a820b15fe0c844f4420b801248d41058aec83cf0bfc00d82a915de2bac0048303021203cc57f873b0a7656ac35681468037006c17f8aee82bb1c6c011865280372bac57d851b00362bb4391815c80372bec004851b29f63d7c57f8afd0b1a53e400d81470e2a01d4087842f04b216b429881e706260cfc5794259a9f62bfc004858d00360cf428d94f90e2a01d4087830b085d049603081248473437c867825121a9088609e910883c70bdc87d81e31e4d072eb6a86ad232904962b8808f024a1494331409b8c26194c32793c30272026a0a8c28b052a062a02ac36321e9008e011815106624362011c023001216b402a86470b664cdc32284f50bd64284854824f217905fe17b823880ab054432385eb00aa433c1558f0280ab0544323817d0925008e2f5864700460154249817f23ca0bdc156417f9dd641e4155817e80ab191c24980230bd616cc0e5933700aa05fe2d6908880ab)) (q (ReplayFast.packedGroup 6 0x10140c6821c8093010400083a7067e0e641eb83e1042226b2020c001074e0104024861707c206ea024c1ab03c2010400083a7035604a4076404183560194008800107ae0cfc1d380c1017e0f541bb843100824c1c0af4041877a5aec1c8819f110100460d5938f002100661d585608023000400881ab0b660064a658aaf07f900661e1804102f5004600081ab074e01240088019012606ac1d385f3078601641dc814d05a9016602c847c80330cfc00c4049874e0cfc30b83d70bda024c00cc40b0b46532c53e4011800200441f183b3260e2902008c1ab0cfe0e9c0d580ed01a60ddc1bc8d61255e50d42a68404800306ac00c8da10022000409480ae803300448f281ab012a057a008c00123ca06aca4583990c2e193c2f6801105c6026c76f4011800247cc0028011291606aca64965d04a217a41e740018356246c0d580650092000430e8485003203842fc92af08890066a22842b03864d0a000c049035601948f2833f00ce10dc00081711ac600649f193a903f606b412581d3035e1b9c76d4019a3ca06ac0328d65087210dc215833f077a4bec17883532a1a0ba41768561036a00646b2400180ce10ac0248001038605342af81ab23ca09cc19b807c80cf01240d5833f00ce04fc2fc92af025215341cd413f83560194070d1e502bd019e10a81ab00ca4794a668351087e358c120827f1bda019c198855f27c603841b682a880cf06f49d440498356019402484370252080a024c1ab00ca4794033813f031e020c7798ed30356019419f804926c62ad409483c909064f8c9d4836d03f504fe1bf81ab2706121c024817926c62ad4094813f081e0f242aa855f2752052a243c1ab00ca4794769437fa3ca06ac03285f91da5019e1bf9331000a00449a183bd23ca06ac032806704a247f2242c5f10ab108560d58128840708541014483842a42e2032c065267111f697180ec88f741046db8eec87f7077c16a4133851a04ca056c3fb015911e6063856f2a5234244b28fd5064601cc63d839f82060dec45a41459aaa54a4693831d06062ab40a28aa7022e217c426939f0e2a45b467241698d26224434b40878c0a013caf98169010d085610a8ef5048642aa0d6cd63073e1374795908d035a418a23bc47f016a41b49f64475990235c46aa8809168d0cbe19790bc84bf097c885447180ae0b84aa3446f8c2e0b8a236c0b318b111ae68895791a1111a62b6811888c70ec41cd445f8756101222bc9cf0432115613d8464841704f4105444b816a323a10cc3bb04310aee07682bb02150cb6196800c884f522c0f1429f893a060e01d829e81370ee40d58095084e112c04d818303c64bec1a9916923ca4db40fb9520889706ac04a844b084f0ee40d5817507721dec213844da6f6078a225c3b9015e4ac40c1444186c6388422a8274845308a445882c488530ec40e44315846210a2127c24f22161134876424f849e0c5205dc413001202ec577436d84fe118c12084dd1d9903861a880e106d910a6289801a862b112c87d40e181c2038c18a440d8756100a1f9c363042108161dc8204803b180431b924f00390ed60b89120875b0eac0a543a99e1e090c87f4259827a09621d2d01b0506408a1d1c171220d0e8686c90df04ba43521c9c61323d10e0622f9016853f0eec07683a7077602ba128c40b081a024c1c9802084270eec1de83a280d3184c0344211877a0ecc1cd41bb8d120f1a03ec27510e609ca03bc07700fa0934141910e80ef43d403b912083230ad43aa4129829a05c41db809507720b541d040f182520e0407882651e5904a6890910704de3c82078c25d070101f687a90ed04ba43fa03bc251220d004e0b880131e664444136913080630d64109401380263ccc03b82ab006101de1d49122806305c48984013837600c4094807723ca4404108908b02a6013c1d281ab00fa253485f8013156a1f9c1e48fef1efe0e549d4855f26864f8c2fe90211f72115c8a1829f01e202640c843a5874a13dc81084bb024e3fba1d2d1e521160cfc894827f223e10ac11e9143074a4ea40fd84dd20410e9630783bd0ac213ec810829f003a20a445e8127103a3fbc261913a842344040dd80310252522c0e181f588560cc20e7c3b5077a07d420582110272024a0ddc031025244040c4ca2b077a0e940c48007000a47b40dd85b3097e0fca094ce8f1cd617ac220407b91a24f3a03bc0311e1a3ca42f5861700ee535c1c14077867e37bca4583bd0776070c215839a806301dc7868def00f63c941208f1d00623cc42618ec3075a0cfc215823d2286073c1de856109f604a476743ad8bea0e0c0038005145606ec214403180f63c941208f1d1bde00c48a1838b89fa08f431093e3074a47b40028188847b0cfc21583ac806301ec79282411e3a37bc31486dd00620cfc21591e51dce073c26883bd02c615844a684fb01ae3b3a0e7c1fb27521374767403180f63c943b28def0c5247dc76c91e5129a00c47618a2b077a0e9203dc3bb00f5035e3af81ce80f705c478e855f1d724d0c2298f2e80ef01dc1218171224501de1c5824b010201dc03d82432236035c1de8e8723ca421c11e83a503123fac0038005024e06ec1cb91fb203908f61de84d10496090c88d8e87010a020419f842b0ac213e40a384fb228608fc80e8107024e1b747f584c3225d035e8b990870c0a) (q (ReplayFast.packedGroup 6 0x130c023801304f604ac02c8245077a0e2c94f4013815e01347939135225609bc04280812216051ca6780130d9644cc560848f2686422411e84d101ae44da002c005070a078c18f89cf098625d402c827b014644dc3ba8056800b004401a802f004a00148fa4025804a00d6885948b09a211bc3ae8f270022273c04287750ef644dc89a86dd23ca041c8444025804a078c2378427077a273c3ba929e804b0044012802f82563c5a012d34b085601340e1948a802338b4017901b004a0e9c01a90230022405c30b846f29160ef40e791fc802300bc80d8025074e0044768826d0185004601a9023005e406c01280b7002100d6017901b018600bc80d8025074e0a6c134824b2026405c1a68ed0804b00bc80d803f20460294038901f004a3b441f483df2026405c2eb8603012e3fec01a805d20521d941298229035e1364805900310f240aa02ec02f203602940128ed107d2404c04b8ffb006a00fc81183df202e180c2eb8071203e02347df83712382402c46f805d247208a40d784d109b2400c260902a80bb0094768803f204601c480f802f203602941f4901320160dc4436924507be405c301851b0ec60ac4815805d10f2400a046c0251da200e405c820f011902e60128ed1201607648044097804a3b4405c9029012e402a05cc0251da20294017901b07d21bc402d8071005e406c0128ed1014a0fa437883b127461312012c07100e60c7c01f9023005e406c0398025202e01c4081901f098640a405c8ffb004e06cc46d89cf11be237440c86c7119a0804804819704ea070413888ef200502e6038803f204600bc80d8073004a040c08e900a814b00bc80d80c3007e408c14d82690496404c80b81851da100fe017901b007e0fd42474071805e05c480d403f805e406c24783dd07e240244e78197007e1dd43bc403fa02e40ac28480a3001900be230802f076e10a2017c02f007e404c0389023048609741208ed1202e0dbc80f4071805e00fc8098e2d269a06247688265202d00be01f9013008a01c4052901704ca3b4401780b783be402a052c071008a1184043c331291501c6022803f2026408c121825d1da24cfc80b4045876e117a01fc045007e0da4230828707020e647684045807e01141f09017089e409c21d836908c211447c4900904aa0c9a022c0710876010401f836908c2101405683c7075e25cc0224071887600fc1fb845e807f00fc21d405381da0c441fc403f80e2014c01f407188c20e941b48a7d0aae0edc2024053a046402436790270da2409423083a5044a0324020928b2096418480b84511f1100fe0a38461074a408c1b4843b082201040298ed1020a00a40718f8900d6409c2ff832b260e00fa029c461074a10ec22f8461074a0f8c80b844f08a2409c7c4805f20c24022022c3931f12114c813403f8362400a012ced101a60f6c768901f025a3efc7688171203e092c022902b0c420f4c80983a7007e3d3c0128e2d139e0d941cb80b900a601c4801860504a640a4372808709661582043c0c101b602948128f89083e037c0044071808a40ac0388495201100fe05b80d90c5203b4768901b048600fc02980e120060dd480f8ed104864a6c26189cf1f1240a407187650baa021c0138ffb023b1edc80440e1831a118a06cced120360edc12140b79da202dc069c24b018705c480f40b7874e1f92022c3dd20460f4c80985d707be3b4401483db203e18043b1831f008a3d3c01f80532be6237c8e082c480a706cc0d88ffb2016400c8048071034d01161ed83df07a60f74811901f0ec60c7c7688053016e06cc0d88ffb2016400c8048045034d02de1ed83dd20460d941ef83d320261c5405b9003253e4c1a05bced10052175c300901f0ec657cc46f91c1058623743638819009e021c98980b70532273c0cb900929a60b3c0e68ffa80a7408c80985d70052014c0388f892006037c0d88086817302e41ee902307a6404c1ef8ed100520e9c80f83131c5a001c002803f008a3d3c7fd81b30182030c2b0902b0c02094c2599028818713e48eb40c1a432417c81390250d96106a05cd01f01720d34809829b0732408a05cce2d203e3b44155824b2026408c018831e8147139426c901e80ef01dc04dc171049d024e25084188107300c68191ff199101f60c5846901f101ee09e846480b3003405180c2809301ec9444001842a117c0a682150092000402c80850356084c19640679e3e3c6426c8f1080b308540a68049000206ac0858103086e10e4215805900ce020c18c800d077a070c0b182ed2a19019e10a8147054e053402680010092042c081842b010a3c8c0e1806584f6003202cc1ab04ea02e2020c3a7008101260d5821508be0252020c33f042100461d380948003000400883d508bd00460d580010082012400883bf0aae0164202862503560ee41f1834300ca0b5202cc00100820f0c0d5804900221a2402c806707c60d0c032807c80cf0efc2ab840480b30e9c19f8211260d012630b83d7077e0f0c20586431f19010600080110082012402c8067035609d404983b3260e3b4a049c001074e0124008804100b2019c076843106ee17dc0d5827508f60cfc03e818d260e18949b489d3271a047203ec1ab04ea3b4a033c1ab074e0f641f1803701b101660d581e100020124008805907664c1c6b2806586a63b4a02cc0110002) (ReplayFast.packedGroup 6 0xeec0978b49155a2d14146833b0756051c11f815d225504be0a6812f0772052c0098125809a00be1d5833f0736001409288b306b200ba0a5c3ab077209ac09fc0f1168d04be1d58147029a1ab42c48b29064a0cfc3dd89310fae04bc1d383b7073504be5a2828d025d04c60208004825f2ca40a38b45047e0d82095c293027a151c278412987561cba08ec33307590446199803c80bf017c03083ac810b225c042410785d20a52082c3b9061503c61d386ba806b127401a406d877601b2076c36302d503861dd819281b70edc50940d9876627fa06bc3a72bd500fe0a6803e81a70fe410640c38762187a060c3b314e102e61db96ac816f0d8c5c340af877610b2052c5ef042d028e1d884c481370ee43c0409987721e2204bc3b90f1502561e483cf07760df41e9869d12e9023e03f8476811b1014002408988e61ab47f340878e3a146c89b40858ada101c01584d310a901ee09e801480e30f7423740678022097c26d80a3226d0196156812e80c7019c031807100f6355403296f51aa6202c8af818b025e02148c78d572a522ab40e88d08810b043c38a84dd0636003203dc07100ce0c24097810f0012062c1a3881310c215bc406843b22b2326cac88ac880e3018c184800900fe04ac0088071068e217c43091c7101a58b49ee80fd026e53c45e58c3b0a7e14ec072845b0d3e03340a081430316477c142407180c604ac008800900fe143c6aa8065175e5bd4abb8d5310161bc4324915f0f02062c38a839d231e11e46ab406380ce0024b37813500f201c46aa806500c62ebcb7a95770dfe1bdc6a983b710161bc43248fed109a54543c0818b0fca0b2c38a80bd0cce3df485e81311a1202ac133827902220a8463d407180ce04d4004966f06125494004962d27ba03f409b8bcb1876039406f83b7217a0d1c133885f03160a442254067900a201c40688632c5a108202ec9af0e1a0172032c75d00ce355c03883630212002403291c30f522e1c03d82e70de2306406780fd075a203c08788071092048421e800d106a342203dc109001201c41b18b87183203f440787d710221fe420987a90de2082400694eb0661019e6a9807106c604240048065273e033438a814f170e1bc460c80fd101e212421e8d09246a003428d8075021e019c21740718212262c6aa4067a46a01ac10d83b1001a0ebc3cb8009029e2e1c25a84130192059c16340658cca0424031805d0f4e019419d83ea80cb355c332810900c6017437887a72356354c2f783ab06c61e54184818b00a200341dd849d0e1215841118a590d5a20d416890e280c71f846aa405d8012330408491db062e306407e881111ee01746ab800903161994ac1405d86c600240a780cd03423304332869f1832042407e88111762062a02cc6a10d4e276c2d8827d0dc501565c98b3880970d8c024c4c500b61284b72404783b20b5201ed3a90abe0eb201ac3ab088607fa018c363097a053c8ed92c7078100961d585f102d21e6c32e84b080270ee40098031006a042c106803d011e0184012403f955a019201ac3b9002600c401a8039849e2744002403588c200c400983b9069500c601893a9000900c610c80130772008c1de833f07360134002817509f64e1a011c48f0575004e3bd801300b209ec31483b90415004e9748213006a008c31f819f25d21dec1e783b9077a004c01883c8806b0ee43ba92e903aa0b2c166800d2916008c31f819f03b60eac9cf827b00720204201848f006a0cfc21c842b086e15841188513092e2bfc1178aec807300e421d848f00cd00e619f8417073500d6002937b02fd00be0ba844d000900860458089004100b624e83bb01020a3411f821900763c8a015c40710cd00761db94d4800b00ac012801d000a00b4958802f02e20f92017c039120e026a016c02b004a0074002802d0072241c11c402d804a05c422390dc805700940b88005012a077c22b90dc804b001404a802503be007486c839921aa09348674025800a025401290d903b242da012c01d000a02540128283219e07648504025800a025486f81d92185007600e8005069a025401281d903be42a4861825d216d009600e83310056001401e808f00c64c941a68025003a4bd400881c7005a12e402c90d9022e00bc7f1825d08cd00be86a90e5009241c2016c45521b900ae002803d041e023a012c005122a001404a81d7069a0e8400ec171000a529401e8011012a0d3404781ab001e018c1cb801d04324d2c8fb838303f609ec08b85f52262442c844905d251206544128819005a4f3c7be92d31fd90076002834d02e225d41cb8365000a00f40478063009602540d59325069a05c4a52801103f6007421c804d04f6045c089910b21123df49448153013220943e6835900563fb200ecfb709b63eaa002c00502e200bc00e862901e20cc41ca401d805e18a40028011003a0a8c121802521e9007631480f10c42189430e8f211e6a3bac79c82830d9e3c3c25c8f370baa1d7c10a801c805f00bc01f80351e2d00fe01780871e5900be002802f224200fc25d8fc4806b0cc403d402f805e00d401fc08700a900d61328011000a12ec1dc85cf024e3f8c96681db2c4900be14383a9000a009625d8372800b0014009c25b010e004c012912104fe3cb2012c24b04823c82009c25b010e0d9c7934005800a02bc0268011063e)))) (q (q (ReplayFast.packedGroup 6 0x1ab48c78931126624d48dc87d9010a04ac1db81c480530534013801b002200240a3802900662d1a014c14d003600440048147112215945774027829a00a400d8b49168a009c5a38f5f162d009e00d8851004d00a600d814d1692053400d802916062ab41549529162e006c5948323002200242b686a5273d00a61d5801100522ab41dc833902b222d40fb8139009e05241d884030902123c1bd80490205013e01482670902056445a8139012e54a40a682ce8053053400d802795de00440048565028d006e008801b00da009c004856d27ba2034430815323560bf44d7866511222a9c0d18aff2a522bb2013c06d003622440088009028e1594575401b80362c8c00d802716fe0c8409f402780da00440048851025d006e1d580a70022051c3ae8027076e0eec11f82a90302006c0278b81166e0cd40ae8028809f009c1db8147002200243398be322c20b4a014c1510769006e0138147076e08fc28780110eba00241a3886510c602b447b87d700360b4c3b683170cca5722013c0a7028e1d7419e80550552146c014806721ba44ac023823f0c5618c479382d503820734844905d009e4c4c013882a80db00440a380090ada0d1c4098861123e2f8c592406780aa0aa428d90bc8053019c02a82a90a361d740148f8d02220154b0482a88053015415480670a360eac3ae82e30c520ec40088009028e0e6c745913100e24a141fa86730cee19c433484170802442c00d841d082a00a405b82c512f221b42c283890f96126438c88330d15019e02a82a90a361d7419e85bf0b6616f403686170852019cb0482d502ca098c0ed81d503c623c418a406780aa0aa428d90dd002212dc03686190c26185c30a80550552146c3ae833d2a8e44dc03382d10ef205fc38e8141133a2c4a036c5bd0b660154154851b0eba0cf403689eb13a901b602a82a90a361d7419e806d010e1c547c985bd0b6600440a390dd225607140f286cb02fe1a5c898408780da004402a82a90a36051c3ae833d0012021c89b90dd22562c9c16a862d033642244a0856d136205cc084811905be08b411d406d80aa0aa428d875d0196091a02ac3ab002212740a781570a061d3c02a83ab029e127400881570a061d3c0364157871e185c10c8022829f053c0ab806d814e051c0088b37001219cc036875d067a0b448704157875600440a7806d093a0ec491a816902ae15843cd8e9d0d8205ec750415780221d7419e8009028e055c0b581e502f605fc00d94210e4e2e020bfd5f105a905ee008843b0012051c33986cb03962e020b5c011028e00248a0867302a62e020b4c3ab002200240a38e6321c215843398b810d5a438c0abc65f0d81053e1d8805502460eac008875d00120274097c94100350156053814701e6015206ec3ab093a0eec06e96550a09038611f828d025d02b600889410011029e19e80a7001a03840088147001215b48a38861015a224c05783690bc504fe00889b1001103863ae80110012051c33b801b0cca02dc0088009028e19cc18e89b1164902b6008800901fe08cc8a340a781c20c740a380a7027e1c8c008811703da146c0049683054a0b640ab8281030e492442f886303e61f5c5e080ad0ed504fe008814709160022053c011022e1c8c18e8147001207b424581170e46146c18e8147027e0d0442f8863109a229c3eb9683054a029c5e094010ed60a049d3862d0d4504fe18e82d92d06038642782c0815b18b43544077893a08640c1406f80de0232008c077273e004203bc13f002202b403b80572a5205aa056c13f27c60e740984077827e01dc01cc0390601017e2d985e92ab500861d5833b074e0d5c47482dd2c3e02b4010805f0c9a4b8c1af4011829e04fc070816900ee00440bc828d16fd05e64d7870d05ea10dc265815f011a4cac17b4011827e01dc008801321b9004609f814702d22dfc11f807700220cf489590dd0ef242f206cc375074e1e54b4f80d90bca070a070c169170203c40b4814700ee03845bf823f051a437489586530223076c85e40e180ee05ac07082a9022205d609e827b221505ae009804d00ee00ba0b4c01102a72e4c0a3408d875602320a7c3ab067e01dc1cd413f8756101403bc011027e01dc1dd82a9076e0ee42878005021e0d1c431880714d62c8ca7d8b2680ef0eac1db83bb0f2a0ee416e847100ee12e4164814e827f00440a98169060a0eec1548c1d1ebe2c9c1dd82a9077204fc0a3416987760aa41dc8011028e53ec5c0813f867604fa0a9c3b916fa15bc00888131645052e0878004802305340b4814b169200441548153168a1c742c381470d5a463c498893323721f641db812b800a043c0954169875605340a58b4900220aa40a98b450e3a051c202827702c71ab40e241538756004417583b9055204f413d815282bf004ca4593e30131054e00293a92215004602080e10021052e0089235055200440a6814b028e54a419a8b4502be0e9c1e58153168d057e1d5823f02ba09dc1c6822082a70eac078823f02ba09dc895414b855200440a69529168a0cd40a3813f87561e5c1db823f02ba0e3409e829300ee10d4882412f807644aa008c14d027e0aa40978b49067600445a283b906ae004c01f803d027a434a008cb290eba04fc154811700222c5c168870315a103c61db80f0827f04bc5a4814b074e0ecc1e5813e8297) (ReplayFast.packedGroup 6 0x32a004cc2302da35a2000c14d002200246b3804f003e00946a98029101620448af87f911ee00ac04c801306ea03c46b6819d079600046b7829d17661ab4013402b874e004a014c02922be05340088009004a354c00f8d67009e026400983a706ea03c46b683cb033a0a740008bb300563084664810901f900a60a68011001200946a9801f1ace013c3f988f3005214fc2b78d6d0132004c1d38375079606746b780010d5a04ac5d98c7f004f00ac01386d903ce01fa015c33706ea0e9c3ca869104ce07dc50c8a33020e02e2014c14d002200249ee8cc8804b053400f800d002200246b3856d01be15946b68c2110a235bc012880b12463322012c6ad0f1e101c2c2915f238e215c8c784df0055007e00f83b3029a004400480250f0e0dd46b6819d01b200045d94025893a0ec400f83b3029a00440048d67009e354c0a7840701be15946b68c2101e605746b786ad025631fc19b83b1093a1e5400c8317016e03b4346843302723e1200fc14d002200246b3804f003e127410c8099004700ec011401f802205340048d67003e0134027814d03860264224401f809a00240b88035026100260088009003e010400f83b9009a070c20589bd1436081c01c401f803e123c198401f881a053451282f5012a1bc400f80ff2aee332c6aa81771a21007e1dc80af07d20f4c459877107d900260a6800d07720044004817b235626bc17e8665003601741d3813d02f2057c885401b816a4ef407a40098036013c0a6800d0b0a0ee4008801f002600946aa809f080e15942b68c2319960424491800910222ed444a8649084603a4187809714da32040058180804b0534008801b003e004c66580291ae20e9c1ba800d077204245548d1106661cd40008bb50c92035c47480d300a6022c983808924a61aaa00fc14d003e03c4009401f829a004c06f8cc10212018a00dc14d001a16140098011029a0ee40b4843b0316101c2b6801b1ad222444d780f90cca4f749de8152803715b4043878d01aa202c408881510ae22544948497084645ac1b486f10145004e149808e8023006c008802f029a009400f8013077204941998a250079007e181802901e2375c2c48289003e0d2434f81f910be1c54652915f00622f840008707023d00c61dc80d70116087c69c93cd001a5abc420810c805f013c00d8011077205340b4808d009a004c0478123005d004600d8025010654a4008818b006200fc69c4031831615ac40980f88023020c00d814d08760094018808f05ba03340068011029a0514181939f0e2a033434f95290ade204c048831d196102462b791630cce19bc409878d068a33e442f8865109a055447b86d91962045c0dc88008023031c34f952907720244008817f01ee01cc1cf4091860a18ea041c01b004a06fc5c980831b6215bc4098ce68107037c0438a031a0900c65568a250062020c18191591b6200fc69f4083868e0ffc4304031831603e401882f31a760c744d8403185b6375a012c89101060bd40a6800d019205ec247836307721c344d784b700620094107804923aa04143248275065e050409f4031935e1c340bd83b9069e07a420788b3063e0df401894a9093e026c15a875a810705ec230814d02b2055c047403f863a0042014d529155a0ee41ab808d01021ebc01f8f268037006c0148dd50642020c04880110315024600d80291baa0bcc6e9858906420c0c3489187062e1bc407c95ab0212255c2cd81a9015205841ae4029aa46006c0978dd3029a2034072818b005203c4048817585260262097c33b06b6020e07c8c51014e280a014c1710051006e041801b009e053404c812f00530e9c014412f829a013c04c845d003502661db83bb011d020e00d830322b2013c0418dd9029a03c40268005011e0eec01ac03500ed023e002800d275204f41d181748107053404780271406020a047c84b003500f6006803d02e9006e1819159003636bc0438a031a05006e047801b1b5a15bc4098ce28037023c04c80df025e021c0bf801b1952280c036800b174102668a58183057e159462b408f86760d6c8a58a0319c61594601402988e200a201cc013077200e428080988013023c004408981120022032c065001100b6016800883070f440044133826600220c0c46b001105fe124800882f70eac102409d875602720b5c28b001105a61d582ea81fb03f400440818102002207ac0f500110596194800882bb0eac4b34159875609aa0abc3ab046d054e1b58008829f285c0044149875612920a3d6cf001104fe79e800882730eac111412f93120022095ca6300110446470800881d303a400440efacde0022075c62300110396ad9800881c7571400440e19936002206fd57900110356b188008819752e400440b5a5560022059d513001102c61d59486815702ac00440ad81620022053c0b30011025e06a8008810f02d4004408588fe002203fc0ef001101e6075800880e3037c004406f80f20022036c07f0011019e071800880ab0394004404f88e60022019c30f20b900a60378038804f0024059846d1726308200dc009145e34f2008cf9900130eac0088009029a006c2b6804f06620eec24e83b100522d14013814701c200cc2b28b4715de1e5405b8561162e025452c86f1106a0d54594404f804e0aa42c3801b029a00a45a2871d0f661e3c0088009028e)) (q (ReplayFast.packedGroup 6 0x339c31681090242005c14b81150005009e5018ce680170324010800a803b004400e8008804b0044004801d001200940438028804b0004002802700460024003800d0a36004c0158085016a009400f881100da2254016831704024f5400d866520ba0c3c212402d876e0022015c00900530edc000800f000e003400c8d570e3a146c0b180128017007c7bb8eab08c21b3c085800b00d63dea013c001000e003428d80270192008421d801e803b0e9c00e4027808a0022011c0050046212c186830306122fda00ac00f0029008e1818309198200040078007001a146c21d8303061200640088009000a021c00f80c9018a24ac1db8023226e1d548eb83330206036c085804313f20adc1d640238002003438e8ccc80330004002800700120114006851b10a2008406483b71ef90046000800f001200441f383f1074e001c006851b000a067400c80b70d0e098c16a817c803303240108f7c802b1d5415c9126802300240028363076e0722005c14700ce015479f400980460002003c001001e004c016800f001600541d98027063e009c005800700120014008800f076625d41c7879506c60f7404e82d505a2025424e894f023a0abc15994b1003207f40f54027876625d41ef83308037032411580b680174274003c3b3000a002c00380c1004e07740ed89ce800f001c00583b3000a0fcc1ef8974800f0ecc002879506c6001c24e84490031001e04a801b00120ecc0058005063e003c06783b308760d8c07f81ef071e0274010816700f203343fa8007101a095c9ea401b80160ecc002836302520eb413882e7013a476c1c781ef063d00461f98004801700141f9800b0022006a010c001010e029c08080ba8037006c0a080e28037003c00ac12305a10046007800b07660024002806107d21a6c0a180470246046c0258f67010e029c1c38235016e4e44052400b801200140648225016d00260208001001e00b40094005800a0114000800b001a00441818013068e2184406801b027614ec29f8137015a58b400a80e510c6201c423885f238e00241008a7f246a10ec6938ce500ca034411386fd00da01c4921845b0faa1022005c00100220c0c009834710c2203400d813b026e58b4002801501ca218c403885f238e0024268851b0a9203bc09a807300aa01c40108d271796002c1728c8e80430b7417f401b800a0edc00a800901fe006c1d383752d5e0ff405c809300b628cc05f849f00be0be4010954680370424008834710c2203407d8001001e03fc00283b70022004c1a38861101a218c3eb891f10be0c0c2b794ed0f4657441ff86f1001a016c28d801b00e60154093807100521dac8958715258a0f9c0cc867880530004365875f2cc5006e000801300220d1c43080050ade247cae886f100b60ffc006851b06061e8c00a88630fae201c0d2810f00361b44ac880e0803700043b584e5079900560008011068e218c4038015029604ca00ac0450022004c1a38861101a039448f8303002a15bcae886f10002003c406962d01fe0ec41db83ff00b607241f383e903e20c7c0c888b2802b45646d840118002004c00a8005005235c4015810f002235542b683b70d5a006c0918d11064a1c7c4b28cca805700a400280150056004a008c041074e00040078d71001a1c7402786ad002100ae6b880451aaa11d421d86ad0b12101c09480cf060e0b5c0884029800a00a4061849d07620ecc066939f008202c410d921902b62fb421740298002003428d8015000a4e7c38a8ccb021201d408783b7008a10bc7f6809f25363df200ac0010026037c00a8f5f1981006e000800f001a146c38e81c4802b03c40024011a24a3e4c8934005801e00040098009051e0a34014802d00020204146800f05c6186402b8653000a00943d78061268a4ba40eb8333057a4b840b740098002003c00980150012037c059801101e20a340168029001a11bc17080572a8e09646124009802a004c6118009008a00040078013002a308c053828f047e0a34040816b005a1fdc006888900f5002634c80c9014e02cc0048010802b004c1a38861101a005407e88650ff2029c0b583b7008a032400d846100fe04b47be401b80260d1c43287f9002a029c0b583b701d6158c0e440158002414c1a38861101a02d4080801b002a143c22f828c8037013c0094015802a0edc1ba83a7217a435c51f92fa802b003c0008013068e218c3eb880710ca222c11f8081026600b400a876b09ca0032009c01b037e0114000828d0102004c0c5848f010e05d40154013802601340e181f5001e0eec03b402b82a23dcc3b38f188037000400d8023851a0204009800f009a0ec410c83bb093a0064011829f08560a4c78c4023801e0eec24e802280370edc022818b087615b40438407003600ac4058811238e22540b28369079e1bc40178d0d06aa03e2017c123106a48d44ba80cf1ad60e142c4845880370004022818b080e021c2b6843b146a003428d858501f201f418489230b8605cc037801b10162044686810f238e225408e8165019e1774162845910da0e2427089d910ad00ae49180f880530004147823f076a44aa013c00f1f1a11043264025882e3c8200fcf7d02e23dd2007c75d0001001e384871106c61e5424e80190cba296482f8697029220d4003800f01ba4e440a189f88023062c6aa8c19017a) (q (ReplayFast.packedGroup 3 0xc00483ef076e001c006851b000a0d8c6ab83fb00921c7497b90da8017000c039801302fe002a00bc001000a00241db80110402000c003800d0a36004c000836303923df489583e9003618c401984008023000405680ab010e000c0398007001a146c00280130016289c4288ed50b0e1c74660810905f6046409a8115022614f440188050fa6457c460830900a21bf402c400b8002000c0398007001a146c0028303183a0d1c4318807026a04244288ce6800700040048007001a146c0028013002200640118025183a0d1c4308863101a211c40387d7016a007454383b70016080401380ab015a0f14378876d04c2) (ReplayFast.packedGroup 2 0x53400480450002003c00280210192000c0048007001a146c1db8f65008e3d72002c001000a0c5c0018009000e003428d8013076e0044428800b002e0fd41f7819d0032021400f8015018a24ac07394c1006e40b40db82ef014219040eb81dd00d214ba00cc00f0002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34602 : (runProg 6 (evenMask 217) (s34602,get4 s34602 0) p34602).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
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
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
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
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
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
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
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
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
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
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4329 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4429 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4433 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4613 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6055 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6191 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6403 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6475 := (m.poolC false [23, 53] [60] 0 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h12 h14 h24 h28 h39 h64 h72 h76 h78 h79 h80 h90 h103 h106 h120 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have good : Claims4 f s34602 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3403,Z7326,(R u1 Z6 1)⟩,⟨Z1095,(R Z4463 u90 90),Z1095,Z1095⟩,⟨Z1869,(R (R Z5439 u90 90) u120 120),Z1869,Z1869⟩,⟨(R u49 Z2577 49),(R Z6056 u24 24),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u12 Z159 12),Z3649,Z7606,(R u12 Z159 12)⟩,⟨(R u29 Z1267 29),Z4614,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2047,Z5540,Z2047,Z2047⟩,⟨Z2757,Z6608,Z2757,Z2757⟩⟩,⟨⟨(R u14 (R u12 Z460 12) 14),Z3842,(R (R Z7762 u64 64) u128 128),(R u14 (R u12 Z460 12) 14)⟩,⟨(R u29 Z1502 29),(R (R Z4813 u72 72) u90 90),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2235,(R Z5650 u90 90),Z2235,Z2235⟩,⟨(R Z2970 u42 42),(R Z6835 u28 28),(R Z2970 u42 42),(R Z2970 u42 42)⟩⟩,⟨⟨Z941,(R Z4046 u72 72),Z941,Z941⟩,⟨(R u106 Z1756 106),(R Z4903 u72 72),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u45 (R u39 Z2384 39) 45),Z5778,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,⟨(R Z3099 u128 128),(R (R Z7026 u64 64) u128 128),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3496,Z7383,(R u65 Z34 65)⟩,⟨Z1134,Z4511,Z1134,Z1134⟩,⟨Z1945,Z5461,Z1945,Z1945⟩,⟨(R u113 Z2615 113),(R Z6191 u28 28),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3684,(R (R (R Z7651 u24 24) u64 64) u128 128),(R u65 Z227 65)⟩,⟨(R Z1382 u28 28),Z4692,(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u109 (R u106 Z2116 106) 109),Z5580,(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨Z2789,(R (R Z6700 u64 64) u128 128),Z2789,Z2789⟩⟩,⟨⟨(R u79 Z556 79),Z3875,(R (R Z7807 u64 64) u128 128),(R u79 Z556 79)⟩,⟨(R u29 Z1557 29),(R (R (R Z4834 u72 72) u90 90) u120 120),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u12 Z2262 12),Z5674,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3007,(R (R Z6862 u64 64) u128 128),Z3007,Z3007⟩⟩,⟨⟨Z983,Z4327,Z983,Z983⟩,⟨Z1819,(R Z5349 u90 90),Z1819,Z1819⟩,⟨(R (R Z2460 u16 16) u64 64),Z5808,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨(R Z3181 u64 64),(R Z7110 u24 24),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3540,(R (R (R Z7511 u24 24) u64 64) u128 128),(R u65 Z67 65)⟩,⟨(R Z1170 u24 24),Z4547,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1971,(R Z5495 u120 120),Z1971,Z1971⟩,⟨Z2664,Z6432,Z2664,Z2664⟩⟩,⟨⟨Z292,Z3756,(R Z7674 u24 24),Z292⟩,⟨Z1410,(R Z4716 u120 120),Z1410,Z1410⟩,⟨(R u106 Z2180 106),(R Z5599 u90 90),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R (R Z2834 u103 103) u120 120),Z6756,(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨(R u80 (R u79 Z755 79) 80),(R Z3991 u72 72),(R (R Z7845 u64 64) u128 128),(R u80 (R u79 Z755 79) 80)⟩,⟨(R (R (R Z1628 u24 24) u28 28) u64 64),(R Z4854 u72 72),(R (R (R Z1628 u24 24) u28 28) u64 64),(R (R (R Z1628 u24 24) u28 28) u64 64)⟩,⟨(R u45 Z2300 45),Z5708,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3035,(R Z6905 u24 24),Z3035,Z3035⟩⟩,⟨⟨Z1020,Z4364,Z1020,Z1020⟩,⟨Z1835,Z5381,Z1835,Z1835⟩,⟨(R u113 Z2513 113),Z5860,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R Z3259 u128 128),Z7208,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3615,Z7553,(R u65 Z116 65)⟩,⟨Z1198,Z4583,Z1198,Z1198⟩,⟨Z2030,(R Z5512 u90 90),Z2030,Z2030⟩,⟨(R u113 Z2720 113),(R (R (R Z6531 u28 28) u64 64) u128 128),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z357,Z3799,(R (R (R Z7726 u28 28) u64 64) u128 128),Z357⟩,⟨(R u29 Z1474 29),(R (R Z4795 u72 72) u120 120),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2204,(R (R Z5621 u90 90) u120 120),Z2204,Z2204⟩,⟨(R u49 Z2902 49),(R Z6807 u28 28),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z883,(R Z4015 u72 72),Z883,Z883⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z4874 u72 72),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u109 (R Z2328 u77 77) 109),(R Z5743 u120 120),(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨Z3055,(R (R (R Z6981 u24 24) u64 64) u128 128),Z3055,Z3055⟩⟩,⟨⟨Z1036,(R Z4433 u90 90),Z1036,Z1036⟩,⟨Z1852,(R Z5413 u120 120),Z1852,Z1852⟩,⟨(R u49 Z2530 49),Z5980,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3351,Z7259,Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3439,(R (R (R Z7342 u24 24) u64 64) u128 128),(R u65 Z21 65)⟩,⟨(R Z1116 u24 24),Z4470,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R u45 Z1879 45),Z5444,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u49 Z2587 49),Z6068,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z177,Z3654,(R (R Z7617 u64 64) u128 128),Z177⟩,⟨(R Z1304 u90 90),Z4618,(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2067,Z5550,Z2067,Z2067⟩,⟨Z2770,Z6644,Z2770,Z2770⟩⟩,⟨⟨(R u14 (R u12 Z471 12) 14),Z3854,Z7776,(R u14 (R u12 Z471 12) 14)⟩,⟨(R u29 (R u14 Z1506 14) 29),(R Z4820 u72 72),(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨Z2239,Z5654,Z2239,Z2239⟩,⟨(R u106 Z2978 106),Z6841,(R u106 Z2978 106),(R u106 Z2978 106)⟩⟩,⟨⟨Z957,Z4270,Z957,Z957⟩,⟨(R u39 Z1782 39),Z5322,(R u39 Z1782 39),(R u39 Z1782 39)⟩,⟨(R u45 (R u39 Z2396 39) 45),(R Z5783 u120 120),(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,⟨(R Z3103 u128 128),(R (R Z7067 u64 64) u128 128),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3503,(R (R Z7396 u64 64) u128 128),(R u1 Z39 1)⟩,⟨Z1139,Z4518,Z1139,Z1139⟩,⟨Z1950,Z5467,Z1950,Z1950⟩,⟨Z2628,Z6276,Z2628,Z2628⟩⟩,⟨⟨Z247,Z3719,(R (R (R Z7659 u24 24) u64 64) u128 128),Z247⟩,⟨Z1388,Z4697,Z1388,Z1388⟩,⟨(R u106 Z2164 106),Z5584,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u39 Z2793 39),(R Z6719 u24 24),(R u39 Z2793 39),(R u39 Z2793 39)⟩⟩,⟨⟨(R u12 Z569 12),Z3879,Z7818,(R u12 Z569 12)⟩,⟨(R u93 Z1580 93),(R Z4838 u72 72),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u106 Z2271 106),Z5693,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨Z3016,Z6869,Z3016,Z3016⟩⟩,⟨⟨Z988,Z4336,Z988,Z988⟩,⟨Z1823,Z5357,Z1823,Z1823⟩,⟨(R u80 Z2474 80),(R Z5812 u120 120),(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨(R Z3205 u128 128),Z7137,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3566,Z7525,(R u65 Z71 65)⟩,⟨Z1174,Z4556,Z1174,Z1174⟩,⟨Z1975,(R Z5499 u120 120),Z1975,Z1975⟩,⟨Z2674,(R Z6456 u24 24),Z2674,Z2674⟩⟩,⟨⟨(R (R Z297 u72 72) u78 78),Z3761,(R (R (R Z7684 u24 24) u64 64) u128 128),(R (R Z297 u72 72) u78 78)⟩,⟨Z1446,Z4722,Z1446,Z1446⟩,⟨(R u106 Z2185 106),(R Z5605 u90 90),(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R Z2839 u103 103),Z6766,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u80 (R u79 Z760 79) 80),(R (R Z3999 u72 72) u90 90),(R u80 (R u79 Z760 79) 80),(R u80 (R u79 Z760 79) 80)⟩,⟨(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64),(R Z4858 u72 72),(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64),(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64)⟩,⟨(R u45 Z2307 45),Z5714,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3042,Z6910,Z3042,Z3042⟩⟩,⟨⟨Z1024,Z4378,Z1024,Z1024⟩,⟨Z1839,Z5387,Z1839,Z1839⟩,⟨(R u113 Z2517 113),(R Z5864 u120 120),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3317,Z7221,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3619,(R (R Z7567 u24 24) u28 28),(R u65 Z126 65)⟩,⟨Z1229,Z4599,Z1229,Z1229⟩,⟨(R u39 Z2035 39),(R Z5518 u90 90),(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨Z2737,Z6548,Z2737,Z2737⟩⟩,⟨⟨(R Z375 u16 16),Z3810,Z7734,(R Z375 u16 16)⟩,⟨(R u93 Z1485 93),(R Z4799 u72 72),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2211,(R Z5638 u90 90),Z2211,Z2211⟩,⟨(R u113 Z2933 113),Z6816,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z906,(R Z4030 u72 72),Z906,Z906⟩,⟨Z1712,(R Z4891 u72 72),Z1712,Z1712⟩,⟨(R u45 (R u14 Z2333 14) 45),(R Z5748 u120 120),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨(R (R Z3075 u28 28) u64 64),Z6995,(R (R Z3075 u28 28) u64 64),(R (R Z3075 u28 28) u64 64)⟩⟩,⟨⟨Z1040,(R Z4446 u90 90),Z1040,Z1040⟩,⟨Z1857,Z5421,Z1857,Z1857⟩,⟨(R u113 Z2550 113),Z5996,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3361,(R (R Z7271 u64 64) u128 128),Z3361,Z3361⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3455,Z7356,(R u65 Z25 65)⟩,⟨(R Z1121 u24 24),Z4479,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1924,(R Z5450 u120 120),Z1924,Z1924⟩,⟨(R u49 Z2591 49),Z6092,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z190 u72 72),Z3671,(R (R Z7633 u24 24) u28 28),(R Z190 u72 72)⟩,⟨(R Z1328 u28 28),(R Z4679 u120 120),(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),Z5558,(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,⟨Z2780,Z6660,Z2780,Z2780⟩⟩,⟨⟨(R u12 Z515 12),Z3859,(R (R Z7790 u64 64) u128 128),(R u12 Z515 12)⟩,⟨(R u29 (R u14 Z1510 14) 29),(R Z4824 u72 72),(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨Z2247,Z5661,Z2247,Z2247⟩,⟨(R u106 Z2989 106),Z6848,(R u106 Z2989 106),(R u106 Z2989 106)⟩⟩,⟨⟨Z962,Z4294,Z962,Z962⟩,⟨Z1800,Z5334,Z1800,Z1800⟩,⟨(R u109 Z2420 109),Z5787,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R u45 (R u29 Z3124 29) 45),Z7086,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3512,Z7492,(R u1 Z43 1)⟩,⟨Z1144,Z4531,Z1144,Z1144⟩,⟨Z1957,Z5472,Z1957,Z1957⟩,⟨Z2646,(R (R Z6400 u64 64) u128 128),Z2646,Z2646⟩⟩,⟨⟨(R u14 Z258 14),Z3726,(R Z7663 u24 24),(R u14 Z258 14)⟩,⟨Z1394,Z4703,Z1394,Z1394⟩,⟨(R u106 Z2171 106),(R Z5589 u90 90),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u39 Z2797 39),Z6734,(R u39 Z2797 39),(R u39 Z2797 39)⟩⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u28 28),Z3883,(R (R Z7826 u64 64) u128 128),(R (R (R u12 Z588 12) u16 16) u28 28)⟩,⟨(R u93 Z1590 93),(R Z4844 u72 72),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u106 Z2279 106),(R Z5698 u120 120),(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨Z3026,Z6875,Z3026,Z3026⟩⟩,⟨⟨Z999,Z4350,Z999,Z999⟩,⟨Z1827,Z5368,Z1827,Z1827⟩,⟨(R u49 Z2505 49),Z5816,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3209,Z7150,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3579,Z7533,(R u1 Z92 1)⟩,⟨Z1180,Z4571,Z1180,Z1180⟩,⟨(R u39 Z1984 39),(R Z5503 u120 120),(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨Z2678,(R Z6475 u24 24),Z2678,Z2678⟩⟩,⟨⟨Z306,Z3765,(R Z7697 u28 28),Z306⟩,⟨(R (R Z1462 u76 76) u90 90),Z4728,(R (R Z1462 u76 76) u90 90),(R (R Z1462 u76 76) u90 90)⟩,⟨Z2189,(R Z5611 u90 90),Z2189,Z2189⟩,⟨Z2852,(R (R Z6778 u64 64) u128 128),Z2852,Z2852⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4006 u72 72),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u80 Z1646 80),(R (R Z4864 u72 72) u120 120),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u109 Z2315 109),(R Z5721 u120 120),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3046,Z6950,Z3046,Z3046⟩⟩,⟨⟨Z1028,Z4416,Z1028,Z1028⟩,⟨Z1844,(R Z5404 u120 120),Z1844,Z1844⟩,⟨Z2522,Z5868,Z2522,Z2522⟩,⟨Z3325,(R Z7241 u28 28),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3635,(R (R (R Z7587 u28 28) u64 64) u128 128),(R u65 Z130 65)⟩,⟨(R (R Z1251 u72 72) u120 120),Z4604,(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨(R u39 Z2039 39),Z5526,(R u39 Z2039 39),(R u39 Z2039 39)⟩,⟨Z2746,Z6564,Z2746,Z2746⟩⟩,⟨⟨(R u1 Z408 1),Z3823,Z7742,(R u1 Z408 1)⟩,⟨(R u93 Z1490 93),(R Z4803 u72 72),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2215,(R Z5642 u90 90),Z2215,Z2215⟩,⟨Z2946,(R Z6820 u24 24),Z2946,Z2946⟩⟩,⟨⟨Z922,(R (R Z4035 u72 72) u120 120),Z922,Z922⟩,⟨(R Z1736 u42 42),(R Z4895 u72 72),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u109 (R u106 Z2356 106) 109),Z5752,(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩,⟨Z3082,(R (R Z7008 u64 64) u128 128),Z3082,Z3082⟩⟩,⟨⟨(R u29 Z1056 29),(R Z4451 u90 90),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1861,Z5428,Z1861,Z1861⟩,⟨(R u113 Z2554 113),Z6016,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3385,(R (R Z7282 u64 64) u128 128),Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3489,Z7370,(R u65 Z29 65)⟩,⟨Z1127,Z4503,Z1127,Z1127⟩,⟨Z1937,Z5455,Z1937,Z1937⟩,⟨(R u113 Z2605 113),Z6152,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3679,(R (R Z7637 u24 24) u28 28),(R u1 Z195 1)⟩,⟨Z1360,Z4686,Z1360,Z1360⟩,⟨(R u45 Z2095 45),Z5576,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R Z2784 u120 120),Z6676,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R u79 Z550 79),Z3866,Z7797,(R u79 Z550 79)⟩,⟨(R (R Z1552 u78 78) u90 90),(R (R Z4828 u72 72) u90 90),(R (R Z1552 u78 78) u90 90),(R (R Z1552 u78 78) u90 90)⟩,⟨(R u12 Z2251 12),Z5667,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3002,Z6856,Z3002,Z3002⟩⟩,⟨⟨Z970,Z4314,Z970,Z970⟩,⟨(R Z1814 u103 103),(R Z5343 u90 90),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R Z2456 u64 64),Z5804,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7092,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3531,(R (R Z7501 u24 24) u28 28),(R u65 Z63 65)⟩,⟨Z1148,(R Z4539 u120 120),Z1148,Z1148⟩,⟨Z1963,Z5478,Z1963,Z1963⟩,⟨Z2651,Z6412,Z2651,Z2651⟩⟩,⟨⟨(R u14 Z264 14),Z3737,(R Z7667 u24 24),(R u14 Z264 14)⟩,⟨Z1406,(R Z4711 u120 120),Z1406,Z1406⟩,⟨(R u106 Z2176 106),(R Z5595 u90 90),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u39 Z2807 39),Z6743,(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),Z3938,Z7833,(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R u93 Z1594 93),(R Z4848 u72 72),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R Z2293 u76 76),(R Z5703 u120 120),(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨Z3031,(R (R Z6883 u64 64) u128 128),Z3031,Z3031⟩⟩,⟨⟨(R (R Z1015 u24 24) u28 28),(R Z4356 u120 120),(R (R Z1015 u24 24) u28 28),(R (R Z1015 u24 24) u28 28)⟩,⟨Z1831,Z5376,Z1831,Z1831⟩,⟨(R u113 Z2509 113),Z5856,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R Z3234 u64 64),Z7158,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3594,Z7548,(R u1 Z102 1)⟩,⟨Z1193,(R Z4576 u120 120),Z1193,Z1193⟩,⟨(R u39 Z1999 39),Z5507,(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨Z2705,(R Z6500 u28 28),Z2705,Z2705⟩⟩,⟨⟨(R u79 Z340 79),Z3773,(R (R (R Z7711 u28 28) u64 64) u128 128),(R u79 Z340 79)⟩,⟨(R u29 Z1469 29),(R Z4785 u72 72),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2197,(R Z5615 u90 90),Z2197,Z2197⟩,⟨(R (R Z2865 u24 24) u64 64),Z6801,(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4011 u72 72),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z4870 u72 72),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u109 Z2320 109),(R Z5739 u120 120),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3050,(R Z6973 u24 24),Z3050,Z3050⟩⟩,⟨⟨Z1032,(R Z4426 u90 90),Z1032,Z1032⟩,⟨Z1848,(R Z5408 u120 120),Z1848,Z1848⟩,⟨(R u49 Z2526 49),Z5872,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3335,Z7248,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u12 Z152 12),Z3642,(R (R Z7596 u64 64) u128 128),(R u12 Z152 12)⟩,⟨(R u29 Z1255 29),Z4610,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2043,Z5532,Z2043,Z2043⟩,⟨Z2752,Z6580,Z2752,Z2752⟩⟩,⟨⟨(R u65 Z441 65),Z3830,Z7749,(R u65 Z441 65)⟩,⟨(R u93 Z1497 93),(R (R Z4809 u72 72) u120 120),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2229,(R Z5646 u90 90),Z2229,Z2229⟩,⟨Z2957,(R (R (R Z6828 u24 24) u64 64) u128 128),Z2957,Z2957⟩⟩,⟨⟨Z932,(R Z4041 u72 72),Z932,Z932⟩,⟨Z1751,(R (R Z4899 u72 72) u120 120),Z1751,Z1751⟩,⟨(R u109 (R u106 Z2361 106) 109),Z5760,(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩,⟨Z3092,Z7017,Z3092,Z3092⟩⟩,⟨⟨(R u93 Z1076 93),(R (R Z4455 u90 90) u120 120),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1865,(R Z5433 u90 90),Z1865,Z1865⟩,⟨(R u113 Z2558 113),Z6032,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3395,Z7314,Z3395,Z3395⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3432,(R (R Z7331 u64 64) u128 128),(R u1 Z18 1)⟩,⟨Z1101,(R Z4466 u90 90),Z1101,Z1101⟩,⟨Z1870,(R Z5440 u90 90),Z1870,Z1870⟩,⟨(R u49 Z2578 49),(R Z6059 u28 28),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z160,Z3651,(R (R Z7611 u64 64) u128 128),Z160⟩,⟨(R u93 Z1292 93),Z4615,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2048,Z5541,Z2048,Z2048⟩,⟨Z2759,(R (R Z6628 u64 64) u128 128),Z2759,Z2759⟩⟩,⟨⟨(R u12 Z462 12),Z3847,Z7769,(R u12 Z462 12)⟩,⟨(R u29 (R u14 Z1503 14) 29),(R Z4815 u72 72),(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨Z2236,(R Z5651 u90 90),Z2236,Z2236⟩,⟨(R Z2971 u42 42),(R (R (R Z6838 u28 28) u64 64) u128 128),(R Z2971 u42 42),(R Z2971 u42 42)⟩⟩,⟨⟨Z945,(R Z4047 u72 72),Z945,Z945⟩,⟨Z1761,(R Z5314 u90 90),Z1761,Z1761⟩,⟨(R u45 Z2385 45),(R Z5779 u120 120),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R Z3100 u128 128),(R (R Z7030 u64 64) u128 128),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩⟩,⟨⟨⟨Z35,Z3498,(R (R Z7387 u64 64) u128 128),Z35⟩,⟨Z1135,Z4514,Z1135,Z1135⟩,⟨Z1946,Z5462,Z1946,Z1946⟩,⟨(R u113 Z2616 113),(R (R Z6232 u64 64) u128 128),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3686,(R Z7652 u24 24),(R u65 Z232 65)⟩,⟨(R Z1383 u28 28),(R Z4694 u120 120),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u109 Z2121 109),(R Z5581 u120 120),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u39 Z2790 39),Z6704,(R u39 Z2790 39),(R u39 Z2790 39)⟩⟩,⟨⟨(R u79 Z557 79),Z3876,(R (R Z7811 u64 64) u128 128),(R u79 Z557 79)⟩,⟨(R u29 Z1564 29),(R (R Z4835 u72 72) u90 90),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R Z2263 u42 42),Z5675,(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨Z3009,Z6863,Z3009,Z3009⟩⟩,⟨⟨Z984,Z4329,Z984,Z984⟩,⟨Z1820,(R Z5350 u90 90),Z1820,Z1820⟩,⟨(R (R Z2461 u16 16) u64 64),Z5809,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨(R Z3182 u64 64),(R (R (R Z7117 u24 24) u64 64) u128 128),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3543,(R Z7513 u28 28),(R u65 Z68 65)⟩,⟨(R Z1171 u24 24),Z4550,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1972,Z5496,Z1972,Z1972⟩,⟨Z2668,Z6440,Z2668,Z2668⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z3758,(R (R (R Z7677 u24 24) u64 64) u128 128),(R (R Z294 u72 72) u78 78)⟩,⟨Z1411,(R Z4718 u120 120),Z1411,Z1411⟩,⟨(R u106 Z2182 106),(R Z5602 u90 90),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R (R Z2836 u103 103) u120 120),Z6759,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R u80 (R u79 Z756 79) 80),(R Z3996 u72 72),(R (R Z7848 u64 64) u128 128),(R u80 (R u79 Z756 79) 80)⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R Z4855 u72 72) u120 120),(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u45 Z2302 45),Z5711,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3037,Z6907,Z3037,Z3037⟩⟩,⟨⟨Z1021,Z4366,Z1021,Z1021⟩,⟨Z1836,Z5384,Z1836,Z1836⟩,⟨(R u113 Z2514 113),Z5861,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R Z3260 u128 128),Z7211,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3616,Z7555,(R u65 Z117 65)⟩,⟨Z1199,Z4584,Z1199,Z1199⟩,⟨(R u39 Z2032 39),(R Z5515 u90 90),(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨Z2731,(R (R (R Z6532 u28 28) u64 64) u128 128),Z2731,Z2731⟩⟩,⟨⟨Z360,Z3800,(R (R (R Z7729 u28 28) u64 64) u128 128),Z360⟩,⟨(R u29 Z1477 29),(R Z4796 u72 72),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2207,(R Z5622 u90 90),Z2207,Z2207⟩,⟨Z2916,Z6810,Z2916,Z2916⟩⟩,⟨⟨Z894,(R Z4016 u72 72),Z894,Z894⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z4875 u72 72),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2329,Z5745,Z2329,Z2329⟩,⟨Z3060,(R Z6984 u28 28),Z3060,Z3060⟩⟩,⟨⟨Z1037,(R Z4434 u90 90),Z1037,Z1037⟩,⟨Z1853,(R Z5414 u120 120),Z1853,Z1853⟩,⟨(R u49 Z2531 49),(R Z5984 u24 24),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3352,(R (R Z7264 u64 64) u128 128),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3451,(R (R (R Z7352 u28 28) u64 64) u128 128),(R u65 Z22 65)⟩,⟨(R Z1117 u24 24),Z4471,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u109 Z1905 109),Z5445,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u49 Z2588 49),Z6075,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z183,Z3656,Z7618,Z183⟩,⟨Z1315,Z4619,Z1315,Z1315⟩,⟨(R (R Z2077 u103 103) u120 120),Z5553,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨Z2777,(R (R Z6651 u64 64) u128 128),Z2777,Z2777⟩⟩,⟨⟨(R u14 Z476 14),Z3855,(R (R Z7781 u64 64) u128 128),(R u14 Z476 14)⟩,⟨(R u29 Z1507 29),(R Z4821 u72 72),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2240,Z5657,Z2240,Z2240⟩,⟨Z2983,Z6842,Z2983,Z2983⟩⟩,⟨⟨Z958,Z4274,Z958,Z958⟩,⟨(R u39 Z1783 39),(R Z5323 u120 120),(R u39 Z1783 39),(R u39 Z1783 39)⟩,⟨(R u109 Z2409 109),(R Z5784 u120 120),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R Z3104 u128 128),Z7082,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3505,(R (R Z7397 u64 64) u128 128),(R u1 Z40 1)⟩,⟨Z1140,Z4519,Z1140,Z1140⟩,⟨Z1951,(R Z5469 u120 120),Z1951,Z1951⟩,⟨Z2633,Z6284,Z2633,Z2633⟩⟩,⟨⟨(R u14 Z249 14),Z3721,(R Z7660 u24 24),(R u14 Z249 14)⟩,⟨Z1390,Z4699,Z1390,Z1390⟩,⟨(R u106 Z2165 106),Z5585,(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨Z2794,Z6724,Z2794,Z2794⟩⟩,⟨⟨(R u12 Z574 12),Z3880,(R (R Z7822 u64 64) u128 128),(R u12 Z574 12)⟩,⟨(R u93 Z1581 93),(R Z4839 u72 72),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2273,(R Z5694 u120 120),Z2273,Z2273⟩,⟨Z3017,Z6872,Z3017,Z3017⟩⟩,⟨⟨Z989,Z4345,Z989,Z989⟩,⟨Z1824,Z5358,Z1824,Z1824⟩,⟨(R u80 Z2476 80),(R Z5813 u120 120),(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨(R Z3206 u128 128),(R (R Z7144 u64 64) u128 128),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨Z88,Z3569,Z7527,Z88⟩,⟨Z1175,Z4565,Z1175,Z1175⟩,⟨Z1976,Z5500,Z1976,Z1976⟩,⟨(R Z2675 u120 120),(R Z6460 u24 24),(R Z2675 u120 120),(R Z2675 u120 120)⟩⟩,⟨⟨(R Z298 u78 78),Z3762,(R (R (R Z7686 u24 24) u64 64) u128 128),(R Z298 u78 78)⟩,⟨Z1448,Z4723,Z1448,Z1448⟩,⟨(R u106 Z2186 106),(R Z5606 u90 90),(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨Z2841,Z6771,Z2841,Z2841⟩⟩,⟨⟨(R u79 (R Z776 u77 77) 79),(R (R Z4000 u72 72) u90 90),(R u79 (R Z776 u77 77) 79),(R u79 (R Z776 u77 77) 79)⟩,⟨(R u80 Z1638 80),(R Z4859 u72 72),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u45 (R Z2312 u13 13) 45),Z5715,(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨Z3043,(R (R Z6916 u64 64) u128 128),Z3043,Z3043⟩⟩,⟨⟨Z1025,Z4386,Z1025,Z1025⟩,⟨Z1840,Z5388,Z1840,Z1840⟩,⟨(R u113 Z2518 113),(R Z5865 u120 120),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3318,(R (R Z7227 u24 24) u28 28),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3620,(R Z7570 u24 24),(R u65 Z127 65)⟩,⟨Z1232,Z4600,Z1232,Z1232⟩,⟨(R u39 Z2036 39),(R Z5519 u90 90),(R u39 Z2036 39),(R u39 Z2036 39)⟩,⟨Z2738,Z6552,Z2738,Z2738⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z3813,Z7735,(R (R Z377 u16 16) u24 24)⟩,⟨(R u93 Z1486 93),(R (R Z4800 u72 72) u90 90),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2212,(R (R Z5639 u90 90) u120 120),Z2212,Z2212⟩,⟨(R u113 Z2934 113),(R (R Z6817 u64 64) u128 128),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z907,(R Z4031 u72 72),Z907,Z907⟩,⟨(R Z1733 u42 42),(R Z4892 u72 72),(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u45 Z2337 45),(R Z5749 u120 120),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R (R Z3077 u28 28) u64 64),(R (R Z7000 u64 64) u128 128),(R (R Z3077 u28 28) u64 64),(R (R Z3077 u28 28) u64 64)⟩⟩,⟨⟨Z1041,(R Z4447 u90 90),Z1041,Z1041⟩,⟨Z1858,Z5422,Z1858,Z1858⟩,⟨(R u113 Z2551 113),Z6004,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3375,Z7273,Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3456,(R (R Z7361 u64 64) u128 128),(R u65 Z26 65)⟩,⟨Z1122,Z4491,Z1122,Z1122⟩,⟨Z1925,Z5451,Z1925,Z1925⟩,⟨(R u113 Z2602 113),(R (R Z6100 u64 64) u128 128),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z191 u76 76),Z3672,(R (R Z7634 u24 24) u28 28),(R Z191 u76 76)⟩,⟨(R Z1329 u28 28),(R Z4680 u120 120),(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),(R Z5573 u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,⟨(R Z2781 u120 120),Z6664,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R u12 Z516 12),Z3860,(R (R Z7793 u64 64) u128 128),(R u12 Z516 12)⟩,⟨(R u93 Z1528 93),(R Z4825 u72 72),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2248,Z5662,Z2248,Z2248⟩,⟨(R Z2994 u90 90),Z6849,(R Z2994 u90 90),(R Z2994 u90 90)⟩⟩,⟨⟨Z967,Z4303,Z967,Z967⟩,⟨Z1811,Z5335,Z1811,Z1811⟩,⟨(R u109 (R u79 Z2421 79) 109),Z5788,(R u109 (R u79 Z2421 79) 109),(R u109 (R u79 Z2421 79) 109)⟩,⟨(R u45 (R u29 Z3125 29) 45),Z7088,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3524,Z7494,(R u1 Z44 1)⟩,⟨Z1145,Z4535,Z1145,Z1145⟩,⟨Z1960,Z5475,Z1960,Z1960⟩,⟨Z2647,(R Z6403 u24 24),Z2647,Z2647⟩⟩,⟨⟨(R u14 Z261 14),Z3729,(R Z7664 u24 24),(R u14 Z261 14)⟩,⟨Z1395,Z4707,Z1395,Z1395⟩,⟨(R u106 Z2172 106),(R Z5592 u90 90),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u39 Z2801 39),Z6735,(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u28 28),Z3884,(R (R Z7829 u64 64) u128 128),(R (R (R u12 Z590 12) u16 16) u28 28)⟩,⟨(R u93 (R u79 Z1591 79) 93),(R (R Z4845 u72 72) u120 120),(R u93 (R u79 Z1591 79) 93),(R u93 (R u79 Z1591 79) 93)⟩,⟨(R u106 Z2280 106),Z5699,(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨Z3028,(R (R Z6877 u64 64) u128 128),Z3028,Z3028⟩⟩,⟨⟨Z1005,Z4351,Z1005,Z1005⟩,⟨Z1828,Z5370,Z1828,Z1828⟩,⟨(R u113 Z2506 113),(R Z5853 u120 120),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3211,(R (R Z7151 u64 64) u128 128),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3589,(R (R Z7538 u64 64) u128 128),(R u1 Z99 1)⟩,⟨Z1181,Z4572,Z1181,Z1181⟩,⟨(R u39 Z1987 39),(R Z5504 u120 120),(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R Z2679 u120 120),(R Z6476 u24 24),(R Z2679 u120 120),(R Z2679 u120 120)⟩⟩,⟨⟨(R u39 Z307 39),Z3767,(R Z7698 u28 28),(R u39 Z307 39)⟩,⟨(R (R Z1463 u76 76) u90 90),Z4730,(R (R Z1463 u76 76) u90 90),(R (R Z1463 u76 76) u90 90)⟩,⟨Z2191,(R Z5612 u90 90),Z2191,Z2191⟩,⟨(R Z2861 u64 64),(R Z6794 u24 24),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4007 u72 72),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u80 Z1649 80),(R Z4865 u72 72),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u109 Z2316 109),Z5722,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3047,Z6955,Z3047,Z3047⟩⟩,⟨⟨Z1029,Z4418,Z1029,Z1029⟩,⟨Z1845,Z5405,Z1845,Z1845⟩,⟨(R u49 Z2523 49),(R Z5869 u120 120),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3327,(R Z7242 u28 28),Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z141,Z3637,Z7588,Z141⟩,⟨(R (R Z1252 u72 72) u120 120),(R Z4606 u120 120),(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨(R u39 Z2040 39),Z5527,(R u39 Z2040 39),(R u39 Z2040 39)⟩,⟨Z2748,(R (R Z6567 u64 64) u128 128),Z2748,Z2748⟩⟩,⟨⟨(R Z429 u13 13),Z3826,Z7743,(R Z429 u13 13)⟩,⟨(R u93 Z1492 93),(R Z4804 u72 72),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2218,(R (R Z5643 u90 90) u120 120),Z2218,Z2218⟩,⟨Z2947,(R Z6821 u24 24),Z2947,Z2947⟩⟩,⟨⟨Z928,(R (R Z4036 u72 72) u120 120),Z928,Z928⟩,⟨(R Z1737 u42 42),(R Z4896 u72 72),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u109 Z2357 109),(R Z5757 u120 120),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3086,Z7009,Z3086,Z3086⟩⟩,⟨⟨(R u29 Z1057 29),(R Z4452 u90 90),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1862,Z5429,Z1862,Z1862⟩,⟨(R u113 Z2555 113),Z6020,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3392,(R (R Z7289 u64 64) u128 128),Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3491,(R (R Z7376 u64 64) u128 128),(R u65 Z30 65)⟩,⟨Z1131,Z4506,Z1131,Z1131⟩,⟨Z1940,Z5458,Z1940,Z1940⟩,⟨(R u113 Z2612 113),Z6160,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3680,(R (R Z7638 u24 24) u28 28),(R u1 Z201 1)⟩,⟨Z1374,Z4687,Z1374,Z1374⟩,⟨(R u45 Z2096 45),(R Z5577 u120 120),(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨Z2785,Z6680,Z2785,Z2785⟩⟩,⟨⟨(R u79 Z551 79),Z3868,Z7798,(R u79 Z551 79)⟩,⟨Z1553,(R (R Z4829 u72 72) u90 90),Z1553,Z1553⟩,⟨(R u12 Z2252 12),(R Z5668 u120 120),(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3003,Z6857,Z3003,Z3003⟩⟩,⟨⟨Z971,(R Z4318 u90 90),Z971,Z971⟩,⟨Z1815,(R Z5346 u90 90),Z1815,Z1815⟩,⟨(R Z2457 u16 16),Z5805,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7093,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3533,(R Z7505 u24 24),(R u65 Z64 65)⟩,⟨Z1161,Z4542,Z1161,Z1161⟩,⟨Z1966,Z5479,Z1966,Z1966⟩,⟨Z2652,Z6416,Z2652,Z2652⟩⟩,⟨⟨(R u14 Z267 14),Z3738,(R Z7668 u24 24),(R u14 Z267 14)⟩,⟨Z1407,(R Z4712 u120 120),Z1407,Z1407⟩,⟨(R u106 Z2177 106),(R Z5596 u90 90),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z2809,(R Z6752 u24 24),Z2809,Z2809⟩⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),(R Z3958 u120 120),Z7834,(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R u93 (R u79 Z1595 79) 93),(R Z4849 u72 72),(R u93 (R u79 Z1595 79) 93),(R u93 (R u79 Z1595 79) 93)⟩,⟨(R u45 Z2297 45),(R Z5704 u120 120),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3032,Z6887,Z3032,Z3032⟩⟩,⟨⟨Z1016,Z4358,Z1016,Z1016⟩,⟨Z1832,(R Z5378 u120 120),Z1832,Z1832⟩,⟨(R u113 Z2510 113),(R Z5857 u120 120),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R Z3235 u64 64),Z7180,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3595,Z7549,(R u1 Z103 1)⟩,⟨Z1195,Z4579,Z1195,Z1195⟩,⟨(R u39 Z2001 39),Z5508,(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨(R u113 Z2708 113),(R Z6508 u28 28),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u79 Z343 79),Z3774,(R Z7716 u28 28),(R u79 Z343 79)⟩,⟨(R u29 Z1470 29),(R (R Z4786 u72 72) u90 90),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2198,(R Z5616 u90 90),Z2198,Z2198⟩,⟨(R (R Z2866 u24 24) u64 64),Z6804,(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4012 u72 72),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z4871 u72 72),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u109 Z2322 109),Z5740,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3051,(R Z6974 u24 24),Z3051,Z3051⟩⟩,⟨⟨Z1033,(R Z4427 u90 90),Z1033,Z1033⟩,⟨Z1849,Z5409,Z1849,Z1849⟩,⟨(R u49 Z2527 49),Z5956,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3337,Z7249,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u12 Z156 12),Z3644,Z7597,(R u12 Z156 12)⟩,⟨(R u29 Z1260 29),Z4611,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2044,Z5533,Z2044,Z2044⟩,⟨Z2753,Z6592,Z2753,Z2753⟩⟩,⟨⟨(R u65 Z446 65),Z3831,(R (R Z7753 u64 64) u128 128),(R u65 Z446 65)⟩,⟨(R u93 (R Z1499 u77 77) 93),(R Z4810 u72 72),(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨Z2230,(R (R Z5647 u90 90) u120 120),Z2230,Z2230⟩,⟨Z2959,(R Z6830 u28 28),Z2959,Z2959⟩⟩,⟨⟨(R Z933 u90 90),(R Z4042 u72 72),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨(R u106 Z1752 106),(R (R Z4900 u72 72) u120 120),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u109 Z2363 109),(R Z5775 u120 120),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3093,Z7018,Z3093,Z3093⟩⟩,⟨⟨(R u93 Z1077 93),(R (R Z4456 u90 90) u120 120),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1866,(R Z5434 u90 90),Z1866,Z1866⟩,⟨Z2574,Z6035,Z2574,Z2574⟩,⟨Z3397,(R (R Z7319 u64 64) u128 128),Z3397,Z3397⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3433,(R (R Z7332 u24 24) u28 28),(R u65 Z19 65)⟩,⟨Z1102,(R Z4467 u90 90),Z1102,Z1102⟩,⟨Z1871,(R Z5441 u90 90),Z1871,Z1871⟩,⟨(R u49 Z2579 49),(R Z6060 u28 28),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u12 Z161 12),Z3652,Z7612,(R u12 Z161 12)⟩,⟨(R u93 Z1293 93),Z4616,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2049,(R Z5547 u120 120),Z2049,Z2049⟩,⟨Z2768,Z6632,Z2768,Z2768⟩⟩,⟨⟨(R u14 Z465 14),Z3848,Z7770,(R u14 Z465 14)⟩,⟨(R u29 Z1504 29),(R Z4816 u72 72),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨Z2237,(R Z5652 u90 90),Z2237,Z2237⟩,⟨Z2973,Z6839,Z2973,Z2973⟩⟩,⟨⟨Z953,(R Z4048 u72 72),Z953,Z953⟩,⟨Z1765,Z5317,Z1765,Z1765⟩,⟨(R u45 (R u39 Z2393 39) 45),Z5780,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,⟨(R Z3101 u128 128),(R (R Z7033 u64 64) u128 128),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3500,(R (R Z7391 u64 64) u128 128),(R u1 Z36 1)⟩,⟨Z1137,Z4515,Z1137,Z1137⟩,⟨Z1947,Z5463,Z1947,Z1947⟩,⟨(R u113 Z2617 113),Z6256,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3688,(R Z7653 u24 24),(R u65 Z233 65)⟩,⟨(R Z1384 u28 28),(R Z4695 u120 120),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u109 Z2122 109),(R Z5582 u120 120),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2791,(R (R Z6708 u64 64) u128 128),Z2791,Z2791⟩⟩,⟨⟨(R Z562 u76 76),Z3877,(R (R Z7814 u64 64) u128 128),(R Z562 u76 76)⟩,⟨(R u29 Z1566 29),(R (R Z4836 u72 72) u90 90),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u106 Z2269 106),(R Z5676 u120 120),(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨Z3011,Z6864,Z3011,Z3011⟩⟩,⟨⟨Z985,Z4333,Z985,Z985⟩,⟨Z1821,(R Z5351 u90 90),Z1821,Z1821⟩,⟨(R u80 Z2468 80),Z5810,(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3183,(R Z7124 u28 28),Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3563,(R (R (R Z7521 u28 28) u64 64) u128 128),(R u65 Z69 65)⟩,⟨(R Z1172 u24 24),Z4551,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1973,Z5497,Z1973,Z1973⟩,⟨Z2669,(R (R Z6448 u64 64) u128 128),Z2669,Z2669⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),Z3759,(R Z7678 u24 24),(R (R Z295 u72 72) u78 78)⟩,⟨Z1412,(R Z4719 u120 120),Z1412,Z1412⟩,⟨(R u106 Z2183 106),(R Z5603 u90 90),(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R (R Z2837 u103 103) u120 120),(R (R Z6763 u64 64) u128 128),(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨(R u80 (R u79 Z758 79) 80),(R (R Z3997 u72 72) u90 90),(R (R Z7852 u64 64) u128 128),(R u80 (R u79 Z758 79) 80)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R Z4856 u72 72),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u45 Z2303 45),Z5712,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3038,Z6908,Z3038,Z3038⟩⟩,⟨⟨Z1022,Z4367,Z1022,Z1022⟩,⟨Z1837,Z5385,Z1837,Z1837⟩,⟨(R u113 Z2515 113),Z5862,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R Z3261 u128 128),(R Z7216 u28 28),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3617,(R (R Z7556 u64 64) u128 128),(R u65 Z118 65)⟩,⟨Z1200,Z4587,Z1200,Z1200⟩,⟨(R u39 Z2033 39),(R Z5516 u90 90),(R u39 Z2033 39),(R u39 Z2033 39)⟩,⟨Z2734,Z6536,Z2734,Z2734⟩⟩,⟨⟨Z366,Z3801,(R (R (R Z7731 u28 28) u64 64) u128 128),Z366⟩,⟨(R u29 (R Z1483 u13 13) 29),(R Z4797 u72 72),(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨Z2209,(R Z5623 u90 90),Z2209,Z2209⟩,⟨(R u113 Z2921 113),Z6811,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z897,(R Z4026 u72 72),Z897,Z897⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z4889 u72 72),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u45 Z2331 45),Z5746,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3066,(R Z6985 u28 28),Z3066,Z3066⟩⟩,⟨⟨Z1038,(R Z4435 u90 90),Z1038,Z1038⟩,⟨Z1854,Z5416,Z1854,Z1854⟩,⟨(R u49 Z2532 49),(R Z5988 u28 28),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3357,Z7265,Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3452,Z7353,(R u65 Z23 65)⟩,⟨(R Z1118 u24 24),Z4475,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R u109 Z1906 109),Z5448,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u49 Z2589 49),Z6080,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R (R Z188 u72 72) u76 76),Z3658,Z7621,(R (R Z188 u72 72) u76 76)⟩,⟨Z1316,Z4620,Z1316,Z1316⟩,⟨(R (R Z2078 u72 72) u103 103),Z5554,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨Z2778,(R (R Z6652 u64 64) u128 128),Z2778,Z2778⟩⟩,⟨⟨(R (R (R Z506 u76 76) u78 78) u90 90),Z3857,Z7784,(R (R (R Z506 u76 76) u78 78) u90 90)⟩,⟨(R u29 (R u14 Z1508 14) 29),(R (R Z4822 u72 72) u120 120),(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨Z2241,(R Z5659 u120 120),Z2241,Z2241⟩,⟨(R u106 Z2984 106),Z6843,(R u106 Z2984 106),(R u106 Z2984 106)⟩⟩,⟨⟨Z959,Z4277,Z959,Z959⟩,⟨Z1789,Z5324,Z1789,Z1789⟩,⟨(R u109 Z2411 109),(R Z5785 u120 120),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7084 u28 28),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3506,(R Z7489 u24 24),(R u1 Z41 1)⟩,⟨Z1142,Z4529,Z1142,Z1142⟩,⟨Z1953,Z5470,Z1953,Z1953⟩,⟨Z2639,(R (R Z6292 u64 64) u128 128),Z2639,Z2639⟩⟩,⟨⟨(R u14 Z255 14),Z3722,(R Z7661 u24 24),(R u14 Z255 14)⟩,⟨Z1391,Z4700,Z1391,Z1391⟩,⟨(R u106 Z2166 106),Z5586,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u39 Z2795 39),Z6725,(R u39 Z2795 39),(R u39 Z2795 39)⟩⟩,⟨⟨(R u12 Z580 12),Z3881,Z7823,(R u12 Z580 12)⟩,⟨(R u93 (R u79 Z1582 79) 93),(R Z4840 u72 72),(R u93 (R u79 Z1582 79) 93),(R u93 (R u79 Z1582 79) 93)⟩,⟨Z2274,Z5695,Z2274,Z2274⟩,⟨Z3018,(R (R Z6873 u64 64) u128 128),Z3018,Z3018⟩⟩,⟨⟨Z992,Z4346,Z992,Z992⟩,⟨Z1825,Z5363,Z1825,Z1825⟩,⟨(R u80 Z2479 80),Z5814,(R u80 Z2479 80),(R u80 Z2479 80)⟩,⟨(R Z3207 u128 128),Z7145,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3572,(R (R Z7530 u64 64) u128 128),(R u1 Z89 1)⟩,⟨Z1178,Z4567,Z1178,Z1178⟩,⟨(R u39 Z1980 39),Z5501,(R u39 Z1980 39),(R u39 Z1980 39)⟩,⟨(R Z2676 u120 120),(R Z6468 u24 24),(R Z2676 u120 120),(R Z2676 u120 120)⟩⟩,⟨⟨(R (R Z299 u72 72) u78 78),Z3763,(R (R (R Z7687 u24 24) u64 64) u128 128),(R (R Z299 u72 72) u78 78)⟩,⟨Z1457,Z4724,Z1457,Z1457⟩,⟨(R u106 Z2187 106),(R Z5607 u90 90),(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨Z2843,Z6773,Z2843,Z2843⟩⟩,⟨⟨(R u80 (R u79 Z813 79) 80),(R Z4002 u72 72),(R u80 (R u79 Z813 79) 80),(R u80 (R u79 Z813 79) 80)⟩,⟨(R u80 Z1640 80),(R Z4862 u72 72),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u109 Z2313 109),Z5716,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3044,(R Z6920 u24 24),Z3044,Z3044⟩⟩,⟨⟨Z1026,(R Z4406 u120 120),Z1026,Z1026⟩,⟨Z1841,Z5389,Z1841,Z1841⟩,⟨(R u113 Z2519 113),Z5866,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3319,(R Z7233 u24 24),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3632,(R Z7572 u24 24),(R u65 Z128 65)⟩,⟨Z1238,Z4602,Z1238,Z1238⟩,⟨(R u39 Z2037 39),(R Z5520 u90 90),(R u39 Z2037 39),(R u39 Z2037 39)⟩,⟨Z2743,Z6556,Z2743,Z2743⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z3817,(R (R Z7740 u64 64) u128 128),(R (R Z378 u16 16) u24 24)⟩,⟨(R u93 Z1488 93),(R Z4801 u72 72),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2213,(R Z5640 u90 90),Z2213,Z2213⟩,⟨(R u113 Z2939 113),(R (R Z6818 u24 24) u28 28),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z908,(R Z4032 u72 72),Z908,Z908⟩,⟨(R Z1734 u42 42),(R Z4893 u72 72),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u45 (R u14 Z2338 14) 45),Z5750,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨(R (R Z3078 u28 28) u64 64),Z7002,(R (R Z3078 u28 28) u64 64),(R (R Z3078 u28 28) u64 64)⟩⟩,⟨⟨Z1042,(R Z4449 u90 90),Z1042,Z1042⟩,⟨Z1859,Z5426,Z1859,Z1859⟩,⟨(R u113 Z2552 113),Z6008,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3382,(R (R Z7277 u64 64) u128 128),Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3458,Z7362,(R u65 Z27 65)⟩,⟨Z1124,Z4495,Z1124,Z1124⟩,⟨Z1930,Z5452,Z1930,Z1930⟩,⟨(R u113 Z2603 113),Z6132,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R (R Z192 u72 72) u76 76),Z3675,(R (R Z7635 u24 24) u28 28),(R (R Z192 u72 72) u76 76)⟩,⟨(R Z1330 u28 28),Z4683,(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R (R Z2082 u72 72) u120 120),Z5574,(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,⟨(R Z2782 u120 120),Z6668,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R u12 Z521 12),Z3861,(R (R Z7795 u64 64) u128 128),(R u12 Z521 12)⟩,⟨(R u93 Z1530 93),(R (R Z4826 u72 72) u90 90),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u12 Z2249 12),Z5663,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z2999,Z6850,Z2999,Z2999⟩⟩,⟨⟨Z968,Z4306,Z968,Z968⟩,⟨(R Z1812 u103 103),Z5337,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u109 (R u79 Z2424 79) 109),Z5802,(R u109 (R u79 Z2424 79) 109),(R u109 (R u79 Z2424 79) 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7089,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3527,Z7496,(R u1 Z45 1)⟩,⟨Z1146,(R Z4537 u120 120),Z1146,Z1146⟩,⟨Z1961,Z5476,Z1961,Z1961⟩,⟨Z2649,(R Z6404 u24 24),Z2649,Z2649⟩⟩,⟨⟨(R u14 Z262 14),Z3733,(R Z7665 u24 24),(R u14 Z262 14)⟩,⟨Z1396,(R Z4709 u120 120),Z1396,Z1396⟩,⟨(R u106 Z2174 106),(R Z5593 u90 90),(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u39 Z2803 39),(R Z6736 u24 24),(R u39 Z2803 39),(R u39 Z2803 39)⟩⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u28 28),Z3885,(R (R Z7831 u64 64) u128 128),(R (R (R u12 Z591 12) u16 16) u28 28)⟩,⟨(R u93 Z1592 93),(R Z4846 u72 72),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u106 Z2282 106),Z5700,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨Z3029,(R (R Z6880 u64 64) u128 128),Z3029,Z3029⟩⟩,⟨⟨(R Z1012 u24 24),Z4352,(R Z1012 u24 24),(R Z1012 u24 24)⟩,⟨Z1829,Z5371,Z1829,Z1829⟩,⟨(R u113 Z2507 113),Z5854,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R Z3232 u64 64),Z7153,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3591,(R (R Z7545 u64 64) u128 128),(R u1 Z100 1)⟩,⟨Z1184,(R Z4573 u120 120),Z1184,Z1184⟩,⟨(R u39 Z1996 39),(R Z5505 u120 120),(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R Z2680 u120 120),(R (R (R Z6492 u24 24) u64 64) u128 128),(R Z2680 u120 120),(R Z2680 u120 120)⟩⟩,⟨⟨(R u39 Z310 39),Z3769,(R (R (R Z7704 u28 28) u64 64) u128 128),(R u39 Z310 39)⟩,⟨(R (R Z1465 u76 76) u90 90),Z4731,(R (R Z1465 u76 76) u90 90),(R (R Z1465 u76 76) u90 90)⟩,⟨Z2193,(R (R Z5613 u90 90) u120 120),Z2193,Z2193⟩,⟨(R Z2863 u24 24),(R Z6795 u28 28),(R Z2863 u24 24),(R Z2863 u24 24)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4009 u72 72),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1654 u128 128),(R Z4866 u72 72),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u109 Z2318 109),Z5723,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3048,(R Z6960 u28 28),Z3048,Z3048⟩⟩,⟨⟨Z1030,Z4419,Z1030,Z1030⟩,⟨Z1846,Z5406,Z1846,Z1846⟩,⟨(R u49 Z2524 49),(R Z5870 u120 120),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3328,(R Z7244 u28 28),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u12 Z146 12),Z3639,Z7589,(R u12 Z146 12)⟩,⟨(R (R Z1253 u72 72) u120 120),(R Z4607 u120 120),(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨Z2041,Z5530,Z2041,Z2041⟩,⟨Z2749,(R (R Z6568 u64 64) u128 128),Z2749,Z2749⟩⟩,⟨⟨(R u65 Z434 65),Z3827,(R (R Z7747 u64 64) u128 128),(R u65 Z434 65)⟩,⟨(R u93 Z1493 93),(R Z4807 u72 72),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2223,(R Z5644 u90 90),Z2223,Z2223⟩,⟨Z2950,(R Z6822 u24 24),Z2950,Z2950⟩⟩,⟨⟨(R Z930 u90 90),(R Z4038 u72 72),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨(R u106 Z1749 106),(R Z4897 u72 72),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u109 Z2358 109),Z5758,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3087,(R (R Z7015 u64 64) u128 128),Z3087,Z3087⟩⟩,⟨⟨Z1065,(R (R Z4453 u90 90) u120 120),Z1065,Z1065⟩,⟨Z1863,(R Z5431 u90 90),Z1863,Z1863⟩,⟨(R u113 Z2556 113),Z6024,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3393,Z7307,Z3393,Z3393⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3493,Z7378,(R u65 Z31 65)⟩,⟨Z1132,Z4508,Z1132,Z1132⟩,⟨Z1941,Z5459,Z1941,Z1941⟩,⟨(R u113 Z2613 113),(R (R Z6168 u64 64) u128 128),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z218 u13 13),Z3682,(R (R (R (R Z7642 u24 24) u28 28) u64 64) u128 128),(R Z218 u13 13)⟩,⟨Z1375,Z4688,Z1375,Z1375⟩,⟨(R u109 (R u106 Z2110 106) 109),Z5578,(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨(R Z2786 u120 120),(R (R Z6688 u64 64) u128 128),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z554,Z3873,(R (R Z7802 u64 64) u128 128),Z554⟩,⟨(R u29 Z1554 29),(R (R Z4832 u72 72) u90 90),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u12 Z2260 12),Z5670,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3005,Z6858,Z3005,Z3005⟩⟩,⟨⟨Z979,(R Z4320 u90 90),Z979,Z979⟩,⟨(R Z1817 u103 103),(R Z5347 u90 90),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R (R Z2458 u16 16) u64 64),Z5806,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3158,(R (R Z7094 u64 64) u128 128),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3536,(R Z7506 u24 24),(R u65 Z65 65)⟩,⟨Z1167,Z4543,Z1167,Z1167⟩,⟨Z1967,Z5480,Z1967,Z1967⟩,⟨Z2662,Z6424,Z2662,Z2662⟩⟩,⟨⟨Z270,Z3739,(R (R (R Z7672 u24 24) u64 64) u128 128),Z270⟩,⟨Z1408,(R Z4714 u120 120),Z1408,Z1408⟩,⟨(R u106 Z2178 106),(R Z5597 u90 90),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨Z2828,Z6754,Z2828,Z2828⟩⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),(R Z3986 u72 72),(R (R Z7841 u64 64) u128 128),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨Z1606,(R Z4850 u72 72),Z1606,Z1606⟩,⟨(R u45 Z2298 45),Z5705,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3033,(R Z6889 u24 24),Z3033,Z3033⟩⟩,⟨⟨Z1017,Z4359,Z1017,Z1017⟩,⟨Z1833,Z5379,Z1833,Z1833⟩,⟨(R u113 Z2511 113),(R Z5858 u120 120),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3237,Z7182,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3613,(R (R Z7551 u64 64) u128 128),(R u1 Z104 1)⟩,⟨Z1196,Z4580,Z1196,Z1196⟩,⟨(R u39 Z2002 39),(R Z5509 u90 90),(R u39 Z2002 39),(R u39 Z2002 39)⟩,⟨(R u113 Z2713 113),(R Z6516 u28 28),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3793,(R (R (R Z7717 u28 28) u64 64) u128 128),(R (R Z349 u72 72) u103 103)⟩,⟨(R u29 Z1472 29),(R Z4790 u72 72),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2199,(R Z5619 u90 90),Z2199,Z2199⟩,⟨(R u49 Z2895 49),(R (R Z6805 u64 64) u128 128),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4013 u72 72),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z4872 u72 72) u120 120),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u109 Z2323 109),Z5741,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3052,(R Z6975 u24 24),Z3052,Z3052⟩⟩,⟨⟨Z1034,(R Z4429 u90 90),Z1034,Z1034⟩,⟨Z1850,Z5410,Z1850,Z1850⟩,⟨(R u49 Z2528 49),Z5960,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3339,(R (R Z7256 u64 64) u128 128),Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z157,Z3645,Z7598,Z157⟩,⟨(R u29 Z1261 29),Z4612,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2045,Z5536,Z2045,Z2045⟩,⟨Z2754,Z6596,Z2754,Z2754⟩⟩,⟨⟨(R Z455 u77 77),Z3832,Z7754,(R Z455 u77 77)⟩,⟨Z1500,(R Z4811 u72 72),Z1500,Z1500⟩,⟨Z2232,(R (R Z5648 u90 90) u120 120),Z2232,Z2232⟩,⟨Z2961,(R Z6831 u28 28),Z2961,Z2961⟩⟩,⟨⟨(R Z934 u90 90),(R Z4043 u72 72),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R u106 Z1753 106),(R Z4901 u72 72),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨Z2382,Z5776,Z2382,Z2382⟩,⟨Z3094,(R (R Z7021 u64 64) u128 128),Z3094,Z3094⟩⟩,⟨⟨(R u93 Z1083 93),(R Z4458 u90 90),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1867,(R Z5437 u90 90),Z1867,Z1867⟩,⟨Z2575,Z6052,Z2575,Z2575⟩,⟨Z3399,Z7322,Z3399,Z3399⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3434,(R Z7335 u24 24),(R u65 Z20 65)⟩,⟨Z1114,(R Z4468 u90 90),Z1114,Z1114⟩,⟨(R u45 (R u39 Z1873 39) 45),(R Z5442 u90 90),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u49 Z2586 49),Z6064,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z164,Z3653,Z7613,Z164⟩,⟨(R u93 Z1299 93),Z4617,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2050,Z5549,Z2050,Z2050⟩,⟨Z2769,Z6636,Z2769,Z2769⟩⟩,⟨⟨(R u14 (R u12 Z470 12) 14),Z3849,(R (R Z7775 u64 64) u128 128),(R u14 (R u12 Z470 12) 14)⟩,⟨(R u29 Z1505 29),(R Z4817 u72 72),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2238,Z5653,Z2238,Z2238⟩,⟨(R u106 Z2975 106),Z6840,(R u106 Z2975 106),(R u106 Z2975 106)⟩⟩,⟨⟨Z954,(R Z4262 u90 90),Z954,Z954⟩,⟨(R u39 Z1770 39),Z5321,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u45 Z2394 45),Z5782,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3102,Z7054,Z3102,Z3102⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3501,(R (R Z7394 u64 64) u128 128),(R u1 Z38 1)⟩,⟨Z1138,Z4517,Z1138,Z1138⟩,⟨Z1948,Z5464,Z1948,Z1948⟩,⟨Z2626,Z6268,Z2626,Z2626⟩⟩,⟨⟨(R Z244 u77 77),Z3716,(R Z7654 u24 24),(R Z244 u77 77)⟩,⟨(R Z1385 u28 28),(R Z4696 u120 120),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u109 Z2128 109),(R Z5583 u120 120),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2792,(R (R Z6712 u64 64) u128 128),Z2792,Z2792⟩⟩,⟨⟨(R u12 Z567 12),Z3878,(R (R Z7817 u64 64) u128 128),(R u12 Z567 12)⟩,⟨(R u29 Z1568 29),(R (R Z4837 u72 72) u90 90),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u106 Z2270 106),Z5678,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3012,(R (R Z6868 u64 64) u128 128),Z3012,Z3012⟩⟩,⟨⟨Z986,Z4335,Z986,Z986⟩,⟨Z1822,Z5353,Z1822,Z1822⟩,⟨(R u80 Z2470 80),(R Z5811 u120 120),(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3202,(R (R (R Z7127 u28 28) u64 64) u128 128),Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3564,Z7522,(R u65 Z70 65)⟩,⟨(R Z1173 u24 24),Z4555,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1974,Z5498,Z1974,Z1974⟩,⟨Z2670,(R (R Z6452 u24 24) u28 28),Z2670,Z2670⟩⟩,⟨⟨(R Z296 u72 72),Z3760,(R (R (R Z7681 u24 24) u64 64) u128 128),(R Z296 u72 72)⟩,⟨Z1444,(R Z4720 u120 120),Z1444,Z1444⟩,⟨(R u106 Z2184 106),(R (R Z5604 u90 90) u120 120),(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R (R Z2838 u103 103) u120 120),Z6765,(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨(R u80 (R u79 Z759 79) 80),(R (R Z3998 u72 72) u90 90),(R u80 (R u79 Z759 79) 80),(R u80 (R u79 Z759 79) 80)⟩,⟨(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64),(R Z4857 u72 72),(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64),(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64)⟩,⟨(R u45 Z2306 45),(R Z5713 u120 120),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3041,Z6909,Z3041,Z3041⟩⟩,⟨⟨Z1023,(R Z4372 u90 90),Z1023,Z1023⟩,⟨Z1838,(R Z5386 u120 120),Z1838,Z1838⟩,⟨(R u113 Z2516 113),(R Z5863 u120 120),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3263,Z7218,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3618,Z7562,(R u65 Z125 65)⟩,⟨Z1228,Z4588,Z1228,Z1228⟩,⟨(R u39 Z2034 39),(R (R Z5517 u90 90) u120 120),(R u39 Z2034 39),(R u39 Z2034 39)⟩,⟨Z2736,Z6544,Z2736,Z2736⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z3809,Z7733,(R (R Z374 u16 16) u24 24)⟩,⟨(R u93 Z1484 93),(R Z4798 u72 72),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2210,(R Z5624 u90 90),Z2210,Z2210⟩,⟨(R u113 Z2928 113),Z6813,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z900,(R Z4027 u72 72),Z900,Z900⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z4890 u72 72) u120 120),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u45 Z2332 45),(R Z5747 u120 120),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R (R Z3074 u28 28) u64 64),(R (R (R Z6991 u28 28) u64 64) u128 128),(R (R Z3074 u28 28) u64 64),(R (R Z3074 u28 28) u64 64)⟩⟩,⟨⟨Z1039,(R Z4436 u90 90),Z1039,Z1039⟩,⟨Z1856,(R Z5418 u90 90),Z1856,Z1856⟩,⟨(R u113 Z2549 113),Z5992,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3359,Z7268,Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3454,Z7354,(R u65 Z24 65)⟩,⟨(R Z1119 u24 24),Z4478,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R Z1920 u103 103),Z5449,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u49 Z2590 49),Z6084,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3660,(R (R Z7622 u64 64) u128 128),(R (R Z189 u72 72) u76 76)⟩,⟨Z1327,Z4675,Z1327,Z1327⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),Z5557,(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,⟨Z2779,Z6656,Z2779,Z2779⟩⟩,⟨⟨Z512,Z3858,(R (R Z7786 u64 64) u128 128),Z512⟩,⟨(R u29 Z1509 29),(R Z4823 u72 72),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2242,Z5660,Z2242,Z2242⟩,⟨(R u106 Z2986 106),(R (R Z6847 u64 64) u128 128),(R u106 Z2986 106),(R u106 Z2986 106)⟩⟩,⟨⟨Z960,Z4280,Z960,Z960⟩,⟨Z1799,(R Z5327 u90 90),Z1799,Z1799⟩,⟨(R u109 (R u79 Z2412 79) 109),Z5786,(R u109 (R u79 Z2412 79) 109),(R u109 (R u79 Z2412 79) 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7085,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3509,(R Z7490 u28 28),(R u1 Z42 1)⟩,⟨Z1143,Z4530,Z1143,Z1143⟩,⟨Z1956,Z5471,Z1956,Z1956⟩,⟨Z2645,(R Z6356 u24 24),Z2645,Z2645⟩⟩,⟨⟨(R u14 Z256 14),Z3724,(R Z7662 u24 24),(R u14 Z256 14)⟩,⟨Z1393,Z4701,Z1393,Z1393⟩,⟨(R u106 Z2170 106),(R Z5588 u90 90),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨Z2796,(R (R Z6730 u64 64) u128 128),Z2796,Z2796⟩⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),Z3882,Z7824,(R (R (R u12 Z586 12) u16 16) u28 28)⟩,⟨(R u93 Z1583 93),(R Z4843 u72 72),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2276,Z5696,Z2276,Z2276⟩,⟨Z3023,Z6874,Z3023,Z3023⟩⟩,⟨⟨Z993,Z4349,Z993,Z993⟩,⟨Z1826,Z5364,Z1826,Z1826⟩,⟨(R Z2482 u128 128),Z5815,(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨(R Z3208 u128 128),Z7148,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3575,Z7532,(R u1 Z91 1)⟩,⟨Z1179,Z4568,Z1179,Z1179⟩,⟨(R u39 Z1983 39),Z5502,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R Z2677 u120 120),(R Z6472 u24 24),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z300,Z3764,(R (R (R Z7696 u28 28) u64 64) u128 128),Z300⟩,⟨(R (R Z1460 u76 76) u90 90),Z4727,(R (R Z1460 u76 76) u90 90),(R (R Z1460 u76 76) u90 90)⟩,⟨(R u106 Z2188 106),(R Z5608 u90 90),(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨Z2846,Z6774,Z2846,Z2846⟩⟩,⟨⟨(R u80 (R (R (R Z829 u72 72) u76 76) u78 78) 80),(R Z4003 u72 72),(R u80 (R (R (R Z829 u72 72) u76 76) u78 78) 80),(R u80 (R (R (R Z829 u72 72) u76 76) u78 78) 80)⟩,⟨(R u80 Z1644 80),(R Z4863 u72 72),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u109 Z2314 109),Z5719,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3045,(R (R Z6931 u64 64) u128 128),Z3045,Z3045⟩⟩,⟨⟨Z1027,Z4411,Z1027,Z1027⟩,⟨Z1843,Z5403,Z1843,Z1843⟩,⟨(R u113 Z2521 113),Z5867,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3320,(R (R (R Z7237 u24 24) u64 64) u128 128),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3633,(R (R (R Z7577 u24 24) u64 64) u128 128),(R u65 Z129 65)⟩,⟨(R (R Z1250 u72 72) u120 120),Z4603,(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨(R u39 Z2038 39),Z5522,(R u39 Z2038 39),(R u39 Z2038 39)⟩,⟨Z2745,Z6560,Z2745,Z2745⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z3818,Z7741,(R (R Z379 u16 16) u24 24)⟩,⟨(R u93 Z1489 93),(R Z4802 u72 72),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2214,(R Z5641 u90 90),Z2214,Z2214⟩,⟨Z2942,(R Z6819 u24 24),Z2942,Z2942⟩⟩,⟨⟨Z921,(R (R Z4034 u72 72) u120 120),Z921,Z921⟩,⟨Z1735,(R (R Z4894 u72 72) u120 120),Z1735,Z1735⟩,⟨(R u45 (R u14 Z2339 14) 45),Z5751,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨Z3080,Z7003,Z3080,Z3080⟩⟩,⟨⟨(R u29 Z1044 29),(R Z4450 u90 90),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1860,(R Z5427 u120 120),Z1860,Z1860⟩,⟨(R u113 Z2553 113),Z6012,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3384,Z7278,Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3488,(R (R Z7369 u64 64) u128 128),(R u65 Z28 65)⟩,⟨Z1125,(R Z4499 u120 120),Z1125,Z1125⟩,⟨Z1936,Z5454,Z1936,Z1936⟩,⟨(R u113 Z2604 113),Z6148,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R (R Z193 u72 72) u76 76),Z3677,(R (R Z7636 u24 24) u28 28),(R (R Z193 u72 72) u76 76)⟩,⟨(R Z1333 u28 28),Z4684,(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨Z2083,Z5575,Z2083,Z2083⟩,⟨(R Z2783 u120 120),(R (R Z6672 u64 64) u128 128),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u12 Z522 12),Z3864,(R (R Z7796 u64 64) u128 128),(R u12 Z522 12)⟩,⟨(R u93 Z1535 93),(R (R Z4827 u72 72) u90 90),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨Z2250,Z5666,Z2250,Z2250⟩,⟨Z3000,(R (R Z6855 u64 64) u128 128),Z3000,Z3000⟩⟩,⟨⟨Z969,Z4311,Z969,Z969⟩,⟨(R Z1813 u103 103),(R Z5342 u90 90),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2435,(R Z5803 u120 120),Z2435,Z2435⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7091,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3528,(R (R Z7500 u64 64) u128 128),(R u65 Z62 65)⟩,⟨Z1147,(R Z4538 u120 120),Z1147,Z1147⟩,⟨Z1962,(R Z5477 u120 120),Z1962,Z1962⟩,⟨Z2650,(R Z6408 u28 28),Z2650,Z2650⟩⟩,⟨⟨Z263,Z3735,(R (R (R Z7666 u24 24) u64 64) u128 128),Z263⟩,⟨Z1402,(R Z4710 u120 120),Z1402,Z1402⟩,⟨(R u106 Z2175 106),(R (R Z5594 u90 90) u120 120),(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u39 Z2804 39),Z6742,(R u39 Z2804 39),(R u39 Z2804 39)⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),Z3886,(R (R Z7832 u64 64) u128 128),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R u93 (R u79 Z1593 79) 93),(R Z4847 u72 72),(R u93 (R u79 Z1593 79) 93),(R u93 (R u79 Z1593 79) 93)⟩,⟨Z2285,Z5701,Z2285,Z2285⟩,⟨Z3030,(R (R Z6882 u64 64) u128 128),Z3030,Z3030⟩⟩,⟨⟨(R (R Z1014 u24 24) u28 28),(R Z4354 u120 120),(R (R Z1014 u24 24) u28 28),(R (R Z1014 u24 24) u28 28)⟩,⟨Z1830,Z5373,Z1830,Z1830⟩,⟨(R u113 Z2508 113),Z5855,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R Z3233 u64 64),(R (R Z7157 u64 64) u128 128),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3593,Z7546,(R u1 Z101 1)⟩,⟨Z1190,(R Z4575 u120 120),Z1190,Z1190⟩,⟨(R u39 Z1998 39),Z5506,(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨(R u49 Z2682 49),(R Z6496 u28 28),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z321 u15 15),Z3771,(R Z7705 u28 28),(R Z321 u15 15)⟩,⟨(R u29 Z1468 29),Z4732,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2196,(R Z5614 u90 90),Z2196,Z2196⟩,⟨(R (R Z2864 u24 24) u64 64),Z6799,(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4010 u72 72),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1659,(R Z4867 u72 72),Z1659,Z1659⟩,⟨(R u109 Z2319 109),Z5724,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3049,(R (R Z6971 u24 24) u28 28),Z3049,Z3049⟩⟩,⟨⟨Z1031,(R Z4422 u90 90),Z1031,Z1031⟩,⟨Z1847,Z5407,Z1847,Z1847⟩,⟨(R u49 Z2525 49),(R Z5871 u120 120),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3333,(R (R (R Z7247 u28 28) u64 64) u128 128),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u12 Z150 12),Z3641,Z7591,(R u12 Z150 12)⟩,⟨Z1254,(R Z4608 u120 120),Z1254,Z1254⟩,⟨Z2042,Z5531,Z2042,Z2042⟩,⟨Z2750,Z6576,Z2750,Z2750⟩⟩,⟨⟨(R u65 Z440 65),Z3829,Z7748,(R u65 Z440 65)⟩,⟨(R u93 Z1495 93),(R Z4808 u72 72),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2224,(R Z5645 u90 90),Z2224,Z2224⟩,⟨Z2953,(R Z6823 u24 24),Z2953,Z2953⟩⟩,⟨⟨(R Z931 u90 90),(R Z4039 u72 72),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1750,(R (R Z4898 u72 72) u120 120),Z1750,Z1750⟩,⟨(R u109 (R u106 Z2360 106) 109),Z5759,(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩,⟨Z3088,Z7016,Z3088,Z3088⟩⟩,⟨⟨(R u93 Z1070 93),(R (R Z4454 u90 90) u120 120),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1864,(R Z5432 u90 90),Z1864,Z1864⟩,⟨(R u113 Z2557 113),(R (R Z6028 u64 64) u128 128),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3394,Z7311,Z3394,Z3394⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3495,(R (R Z7382 u64 64) u128 128),(R u65 Z32 65)⟩,⟨Z1133,Z4510,Z1133,Z1133⟩,⟨Z1943,(R Z5460 u120 120),Z1943,Z1943⟩,⟨(R u113 Z2614 113),(R Z6188 u24 24),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3683,(R Z7644 u24 24),(R u65 Z221 65)⟩,⟨Z1380,Z4691,Z1380,Z1380⟩,⟨(R u109 (R u106 Z2115 106) 109),Z5579,(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨Z2787,Z6696,Z2787,Z2787⟩⟩,⟨⟨(R u79 Z555 79),Z3874,Z7803,(R u79 Z555 79)⟩,⟨(R u29 Z1555 29),(R (R Z4833 u72 72) u90 90),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u12 Z2261 12),Z5671,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3006,Z6861,Z3006,Z3006⟩⟩,⟨⟨Z980,Z4326,Z980,Z980⟩,⟨Z1818,(R (R Z5348 u90 90) u120 120),Z1818,Z1818⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z5807 u120 120),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3175,Z7101,Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3538,(R Z7508 u24 24),(R u65 Z66 65)⟩,⟨(R Z1169 u24 24),Z4546,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1969,Z5494,Z1969,Z1969⟩,⟨Z2663,Z6428,Z2663,Z2663⟩⟩,⟨⟨Z283,Z3741,(R Z7673 u24 24),Z283⟩,⟨Z1409,(R Z4715 u120 120),Z1409,Z1409⟩,⟨(R u106 Z2179 106),(R Z5598 u90 90),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨Z2831,Z6755,Z2831,Z2831⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),(R Z3990 u72 72),(R (R Z7842 u64 64) u128 128),(R u14 (R Z696 u13 13) 14)⟩,⟨(R (R (R Z1627 u16 16) u24 24) u28 28),(R Z4853 u72 72),(R (R (R Z1627 u16 16) u24 24) u28 28),(R (R (R Z1627 u16 16) u24 24) u28 28)⟩,⟨(R u45 Z2299 45),Z5707,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3034,Z6894,Z3034,Z3034⟩⟩,⟨⟨Z1018,Z4362,Z1018,Z1018⟩,⟨Z1834,Z5380,Z1834,Z1834⟩,⟨(R u113 Z2512 113),(R Z5859 u120 120),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R Z3258 u128 128),(R (R Z7187 u64 64) u128 128),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3614,Z7552,(R u65 Z115 65)⟩,⟨Z1197,Z4582,Z1197,Z1197⟩,⟨(R u39 Z2003 39),(R Z5511 u90 90),(R u39 Z2003 39),(R u39 Z2003 39)⟩,⟨(R u113 Z2719 113),(R Z6524 u28 28),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z354,Z3794,(R (R (R Z7722 u28 28) u64 64) u128 128),Z354⟩,⟨(R u29 Z1473 29),(R Z4794 u72 72),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2203,(R Z5620 u90 90),Z2203,Z2203⟩,⟨(R u49 Z2901 49),(R Z6806 u24 24),(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4014 u72 72),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z4873 u72 72),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u109 Z2325 109),Z5742,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3054,(R Z6977 u24 24),Z3054,Z3054⟩⟩,⟨⟨Z1035,(R Z4430 u90 90),Z1035,Z1035⟩,⟨Z1851,Z5411,Z1851,Z1851⟩,⟨(R u49 Z2529 49),Z5968,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3341,Z7257,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3647,(R (R Z7604 u64 64) u128 128),(R u12 Z158 12)⟩,⟨(R u29 Z1266 29),Z4613,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2046,Z5539,Z2046,Z2046⟩,⟨Z2755,(R (R Z6600 u64 64) u128 128),Z2755,Z2755⟩⟩,⟨⟨Z459,Z3835,(R (R Z7758 u64 64) u128 128),Z459⟩,⟨(R u29 Z1501 29),(R Z4812 u72 72),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2233,(R (R Z5649 u90 90) u120 120),Z2233,Z2233⟩,⟨Z2964,(R Z6832 u28 28),Z2964,Z2964⟩⟩,⟨⟨Z936,(R Z4044 u72 72),Z936,Z936⟩,⟨(R u106 Z1755 106),(R Z4902 u72 72),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u45 Z2383 45),Z5777,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3098,Z7022,Z3098,Z3098⟩⟩,⟨⟨Z1091,(R Z4462 u90 90),Z1091,Z1091⟩,⟨Z1868,(R Z5438 u90 90),Z1868,Z1868⟩,⟨(R u49 Z2576 49),(R Z6055 u24 24),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3401,Z7323,Z3401,Z3401⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34602 ok34602)
