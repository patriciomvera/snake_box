import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s28893 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3441021) (lf 9445624786226239815748) (lf 57349)) (node (lf 8486285992611741450374) (lf 774706002426953758) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 125357547602052) (lf 1044920335634071572) (lf 125357547602052) (lf 125357547602052)) (node (lf 62129453998121) (lf 675618011847245838) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 79791760605869319544422404) (lf 94568939356204) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 26941189316623) (lf 810742495758942252) (lf 26941189316623) (lf 26941189316623)) (node (lf 5839167571) (lf 882796796832153638) (lf 5839167571) (lf 5839167571)) (node (lf 141303419363561) (lf 107762206408726) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 7748434236364146507923) (lf 810733698323546128) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 846777897163571348) (lf 589878) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 53332287234073) (lf 1130537661385048152) (lf 53332287234073) (lf 53332287234073)) (node (lf 141304358904033) (lf 107764488110136) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 101715094462601) (lf 85772107743256) (lf 101715094462601) (lf 101715094462601)) (node (lf 4362575901) (lf 1130533257969762312) (lf 4362575901) (lf 4362575901)) (node (lf 1153045214564942040) (lf 1062924286098276360) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3359031) (lf 1044953867785797668) (lf 3359031) (lf 3359031)))) (node (node (node (lf 7158066364012550996100) (lf 105564055535632) (lf 8707908156658962727000) (lf 7158066364012550996100)) (node (lf 57727649128485) (lf 10603823134) (lf 57727649128485) (lf 57727649128485)) (node (lf 5973286983) (lf 16845684774) (lf 5973286983) (lf 5973286983)) (node (lf 15906726059) (lf 891790796242845710) (lf 15906726059) (lf 15906726059))) (node (node (lf 11476787339) (lf 12080930868) (lf 11476787339) (lf 11476787339)) (node (lf 1071961176664260774) (lf 1080958476085723180) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 134704738771155) (lf 138001997414448) (lf 134704738771155) (lf 134704738771155)) (node (lf 134706483601589) (lf 1107967979624366102) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 117108257235077) (lf 774711497837576208) (lf 117108257235077) (lf 117108257235077)) (node (lf 1515577) (lf 8265096213702441074752) (lf 1515577) (lf 1515577)) (node (lf 1810635) (lf 9002641686692668473352) (lf 1810635) (lf 1810635)) (node (lf 3211529) (lf 140750642741316) (lf 3211529) (lf 3211529))) (node (node (lf 1286299) (lf 954846689523990552) (lf 1286299) (lf 1286299)) (node (lf 4362592303) (lf 828747552983023628) (lf 4362592303) (lf 4362592303)) (node (lf 1892515) (lf 9002902895471056437256) (lf 1892515) (lf 1892515)) (node (lf 3178821) (lf 8560118003799113007142) (lf 3178821) (lf 3178821)))) (node (node (node (lf 13221601413) (lf 864780748853870616) (lf 13221601413) (lf 13221601413)) (node (lf 1044936279962468488) (lf 95668786282536) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1663051) (lf 16846274670) (lf 1663051) (lf 1663051)) (node (lf 131957302001836) (lf 9932406804) (lf 131957302001836) (lf 131957302001836))) (node (node (lf 94568470126730) (lf 1597512) (lf 94568470126730) (lf 94568470126730)) (node (lf 26941055115281) (lf 963865983540854830) (lf 26941055115281) (lf 26941055115281)) (node (lf 9003002018649834291348) (lf 1130533261190987832) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 139654554599638) (lf 393252) (lf 139654554599638) (lf 139654554599638))) (node (node (lf 47832447049751) (lf 95661135872016) (lf 47832447049751) (lf 47832447049751)) (node (lf 106115288604825) (lf 14227767372) (lf 106115288604825) (lf 106115288604825)) (node (lf 6241820749) (lf 7231799291609604079624) (lf 6241820749) (lf 6241820749)) (node (lf 3375389) (lf 140753058660456) (lf 3375389) (lf 3375389))) (node (node (lf 1302559) (lf 774704902646890524) (lf 1302559) (lf 1302559)) (node (lf 1581121) (lf 1107970729880502284) (lf 1581121) (lf 1581121)) (node (lf 7852564517) (lf 91268860657676) (lf 7852564517) (lf 7852564517)) (node (lf 3277145) (lf 891820483057057840) (lf 3277145) (lf 3277145)))) (node (node (node (lf 11208302727) (lf 864780749256523806) (lf 11208302727) (lf 11208302727)) (node (lf 59926672416805) (lf 954855485617012776) (lf 59926672416805) (lf 59926672416805)) (node (lf 130855441318030) (lf 138001997414436) (lf 130855441318030) (lf 130855441318030)) (node (lf 9372026984762366017710) (lf 891794094777827348) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 26939175854093) (lf 1144037461594194016) (lf 26939175854093) (lf 26939175854093)) (node (lf 1482805) (lf 954862082686779444) (lf 1482805) (lf 1482805)) (node (lf 9076798002144061571270) (lf 1153059506470518852) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 14093884494345342271550) (lf 127554489745446) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 13745439023113) (lf 1080969471201902608) (lf 13745439023113) (lf 13745439023113)) (node (lf 1548459) (lf 10402988040) (lf 1548459) (lf 1548459)) (node (lf 15101321431) (lf 882780298319003656) (lf 15101321431) (lf 15101321431)) (node (lf 3326245) (lf 101158828245028) (lf 3326245) (lf 3326245))) (node (node (lf 1400995) (lf 954848888547278876) (lf 1400995) (lf 1400995)) (node (lf 140750441906360) (lf 1130533258372415502) (lf 140750441906360) (lf 140750441906360)) (node (lf 7449927719) (lf 828739301008605196) (lf 7449927719) (lf 7449927719)) (node (lf 3309933) (lf 8560172056890246201400) (lf 3309933) (lf 3309933))))) (node (node (node (node (lf 1138821) (lf 3359103) (lf 9445705851019532632132) (lf 1138821)) (node (lf 26940786663461) (lf 810734799177547806) (lf 26940786663461) (lf 26940786663461)) (node (lf 12027736550504451858498) (lf 1130538756333289492) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 13282160193960348811304) (lf 101164599672846) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 92919001325701) (lf 1080958479508570156) (lf 92919001325701) (lf 92919001325701)) (node (lf 34637770711055) (lf 9371756731943835041836) (lf 34637770711055) (lf 34637770711055)) (node (lf 16309215443) (lf 1130522264866586662) (lf 16309215443) (lf 16309215443)) (node (lf 140753663541484) (lf 129752439291926) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 46732801155093) (lf 1144000075715018768) (lf 46732801155093) (lf 46732801155093)) (node (lf 1098981675319574676) (lf 14227767350) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 123709622509781) (lf 1099005862830047336) (lf 123709622509781) (lf 123709622509781)) (node (lf 141304291786976) (lf 129754720993336) (lf 141304291786976) (lf 141304291786976))) (node (node (lf 119307280490633) (lf 756688305114120216) (lf 119307280490633) (lf 119307280490633)) (node (lf 499765) (lf 1107970729612066824) (lf 499765) (lf 499765)) (node (lf 843877) (lf 7969822176946659196936) (lf 843877) (lf 843877)) (node (lf 3359035) (lf 1062977062656868388) (lf 3359035) (lf 3359035)))) (node (node (node (lf 2483101701) (lf 131952334995472) (lf 9003074085033454960744) (lf 2483101701)) (node (lf 31339370061833) (lf 131951999451166) (lf 31339370061833) (lf 31339370061833)) (node (lf 48933166964745) (lf 16845832248) (lf 48933166964745) (lf 48933166964745)) (node (lf 7584194637) (lf 1098956382188896270) (lf 7584194637) (lf 7584194637))) (node (node (lf 24740957888523) (lf 1335350) (lf 24740957888523) (lf 24740957888523)) (node (lf 8781505959233624260750) (lf 139649520484396) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 121510599237781) (lf 129752774836272) (lf 121510599237781) (lf 121510599237781)) (node (lf 134706416484532) (lf 1153003976569258006) (lf 134706416484532) (lf 134706416484532))) (node (node (lf 117110136348821) (lf 92363808899088) (lf 117110136348821) (lf 117110136348821)) (node (lf 35737953558569) (lf 123158187999296) (lf 35737953558569) (lf 35737953558569)) (node (lf 1827019) (lf 6124958618387998687240) (lf 1827019) (lf 1827019)) (node (lf 3326217) (lf 130855172161606) (lf 3326217) (lf 3326217))) (node (node (lf 1286173) (lf 10201169944) (lf 1286173) (lf 1286173)) (node (lf 4228309023) (lf 891797947766325260) (lf 4228309023) (lf 4228309023)) (node (lf 1990851) (lf 9445705818034183798792) (lf 1990851) (lf 1990851)) (node (lf 3293509) (lf 7969885243834116915238) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1006706695) (lf 1144003925751349272) (lf 1006706695) (lf 1006706695)) (node (lf 11745468587) (lf 8264952085320225423400) (lf 11745468587) (lf 11745468587)) (node (lf 6241755205) (lf 16846340214) (lf 6241755205) (lf 6241755205)) (node (lf 13503584177088541573166) (lf 107762072190996) (lf 13503584177088541573166) (lf 13503584177088541573166))) (node (node (lf 25840603766799) (lf 1335372) (lf 25840603766799) (lf 25840603766799)) (node (lf 35737416572945) (lf 11677564974) (lf 35737416572945) (lf 35737416572945)) (node (lf 65426915254295) (lf 891820488761327684) (lf 65426915254295) (lf 65426915254295)) (node (lf 2056435) (lf 14496235556) (lf 2056435) (lf 2056435))) (node (node (lf 87421443301511) (lf 954858784151683088) (lf 87421443301511) (lf 87421443301511)) (node (lf 101716906541208) (lf 17046683724) (lf 101716906541208) (lf 101716906541208)) (node (lf 6241755165) (lf 91268592222216) (lf 6241755165) (lf 6241755165)) (node (lf 3490077) (lf 134156391448686) (lf 3490077) (lf 3490077))) (node (node (lf 10551960982613777367054) (lf 9371729701549977747484) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 96718788228421268288241712) (lf 16845488142) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 15638241477) (lf 108861046964236) (lf 15638241477) (lf 15638241477)) (node (lf 3490145) (lf 1098986069003108400) (lf 3490145) (lf 3490145)))) (node (node (node (lf 13355835527) (lf 1008895937332641822) (lf 13355835527) (lf 13355835527)) (node (lf 90673421238059478307651620) (lf 11274911784) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 6510190665) (lf 138004279394340) (lf 6510190665) (lf 6510190665)) (node (lf 62129856946225) (lf 7305739396888977145876) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 3288473615) (lf 17047249022) (lf 3288473615) (lf 3288473615)) (node (lf 64325255864357) (lf 1080962874132234292) (lf 64325255864357) (lf 64325255864357)) (node (lf 9076798002144061472918) (lf 1130531063107223622) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 9445881521099197104318) (lf 135251071254566) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 48929945346057) (lf 116553870278672) (lf 48929945346057) (lf 48929945346057)) (node (lf 1564843) (lf 747682759421771784) (lf 1564843) (lf 1564843)) (node (lf 1827031) (lf 747672308155727880) (lf 1827031) (lf 1827031)) (node (lf 3309863) (lf 129749620228132) (lf 3309863) (lf 3309863))) (node (node (lf 88255274414894044227608610) (lf 117658213859356) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1630403) (lf 1130538755930636302) (lf 1630403) (lf 1630403)) (node (lf 16040927463) (lf 1152998479011119116) (lf 16040927463) (lf 16040927463)) (node (lf 3342703) (lf 7969885253729721565240) (lf 3342703) (lf 3342703))))) (node (node (node (node (lf 1138823) (lf 3506559) (lf 9003074065242245660740) (lf 1138823)) (node (lf 31339370061863) (lf 10603642910) (lf 31339370061863) (lf 31339370061863)) (node (lf 12027736550504384708614) (lf 747682760361295894) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 131957033582820) (lf 129751902421006) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 756688309476966532) (lf 95668450951214) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 91277957943850287122169870) (lf 8855301941074556616748) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1744981) (lf 1071947981182058534) (lf 1744981) (lf 1744981)) (node (lf 16577896691) (lf 747680004066017302) (lf 16577896691) (lf 16577896691))) (node (node (lf 117108257235091) (lf 86865042718736) (lf 117108257235091) (lf 117108257235091)) (node (lf 65424767508519) (lf 17046683702) (lf 65424767508519) (lf 65424767508519)) (node (lf 123159866687700) (lf 1130537662861443182) (lf 123159866687700) (lf 123159866687700)) (node (lf 141303352131776) (lf 140749837434936) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 972861642219094152) (lf 774702703623634968) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 12953559221) (lf 698140415009931276) (lf 12953559221) (lf 12953559221)) (node (lf 1892581) (lf 7969876220142187741192) (lf 1892581) (lf 1892581)) (node (lf 3522875) (lf 1108019656671526948) (lf 3522875) (lf 3522875)))) (node (node (node (lf 4630618117) (lf 1597456) (lf 4630618117) (lf 4630618117)) (node (lf 101716168335497) (lf 7084324435803647606824) (lf 101716168335497) (lf 101716168335497)) (node (lf 4899512329) (lf 16845946950) (lf 4899512329) (lf 4899512329)) (node (lf 110016382146554406048989228) (lf 1044913185855242254) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 42334217805837) (lf 12886237248) (lf 42334217805837) (lf 42334217805837)) (node (lf 62125695688749) (lf 95662343897134) (lf 62125695688749) (lf 62125695688749)) (node (lf 121510330671253) (lf 138005084799024) (lf 121510330671253) (lf 121510330671253)) (node (lf 2023543) (lf 9076626829067826954262) (lf 2023543) (lf 2023543))) (node (node (lf 7822230220957885309074) (lf 810742494416699408) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 35737953542169) (lf 622664) (lf 35737953542169) (lf 35737953542169)) (node (lf 2056403) (lf 81372987424776) (lf 2056403) (lf 2056403)) (node (lf 3211535) (lf 127557845188696) (lf 3211535) (lf 3211535))) (node (node (lf 85837127663780156267462668) (lf 86871887822876) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 8523341855) (lf 1044920335097200652) (lf 8523341855) (lf 8523341855)) (node (lf 7315726437) (lf 9445777875628221857800) (lf 7315726437) (lf 7315726437)) (node (lf 3227975) (lf 9003056034351061729318) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1543626759) (lf 864780749122306076) (lf 1543626759) (lf 1543626759)) (node (lf 15772016811) (lf 1080956277062287400) (lf 15772016811) (lf 15772016811)) (node (lf 59928551661581) (lf 137999849668644) (lf 59928551661581) (lf 59928551661581)) (node (lf 132507192058031) (lf 129752305074196) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 10671480971) (lf 1080980469741125716) (lf 10671480971) (lf 10671480971)) (node (lf 91882494582086001678942224) (lf 123156980039726) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 119311441748119) (lf 1062957274601717828) (lf 119311441748119) (lf 119311441748119)) (node (lf 1711438234930479164) (lf 16375513124) (lf 1711438234930479164) (lf 1711438234930479164))) (node (node (lf 118208171532423) (lf 954862082686615568) (lf 118208171532423) (lf 118208171532423)) (node (lf 499763) (lf 123159664394326) (lf 499763) (lf 499763)) (node (lf 14832803997) (lf 108860778528776) (lf 14832803997) (lf 14832803997)) (node (lf 3440927) (lf 140753998184566) (lf 3440927) (lf 3440927))) (node (node (lf 999903581552459926) (lf 85766739247132) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 11806492703664571351088) (lf 85221681004558) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 1099008067021611204) (lf 134149814779916) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3260771) (lf 1153030364848504880) (lf 3260771) (lf 3260771)))) (node (node (node (lf 1122313) (lf 1080956280485314600) (lf 1122313) (lf 1122313)) (node (lf 130303739125901) (lf 131952670539816) (lf 130303739125901) (lf 130303739125901)) (node (lf 6510190609) (lf 138004682096676) (lf 6510190609) (lf 6510190609)) (node (lf 7584210993) (lf 8560181044298291658772) (lf 7584210993) (lf 7584210993))) (node (node (lf 3288473609) (lf 810731499300257808) (lf 3288473609) (lf 3288473609)) (node (lf 93091568025198314593337364) (lf 116560312827956) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 48934106603593) (lf 1107994370387132486) (lf 48934106603593) (lf 48934106603593)) (node (lf 8658083937) (lf 13288128560) (lf 8658083937) (lf 8658083937))) (node (node (lf 48932092846101) (lf 139646433034256) (lf 48932092846101) (lf 48932092846101)) (node (lf 1466523) (lf 1130504670667014152) (lf 1466523) (lf 1466523)) (node (lf 17114587295) (lf 8707610875103090622472) (lf 17114587295) (lf 17114587295)) (node (lf 3457325) (lf 1044936275599491108) (lf 3457325) (lf 3457325))) (node (node (lf 30239724216359) (lf 6420223629252828135454) (lf 30239724216359) (lf 30239724216359)) (node (lf 46734412161093) (lf 137998641692692) (lf 46734412161093) (lf 46734412161093)) (node (lf 16577847527) (lf 7969885229540465754124) (lf 16577847527) (lf 16577847527)) (node (lf 3252619) (lf 9002983986652628320312) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1204363) (lf 92369915805712) (lf 9076843028238220197958) (lf 1204363)) (node (lf 57728185999399) (lf 954849988058873886) (lf 57728185999399) (lf 57728185999399)) (node (lf 4899528773) (lf 1130537656955863062) (lf 4899528773) (lf 4899528773)) (node (lf 131957033582760) (lf 140747018862606) (lf 131957033582760) (lf 131957033582760))) (node (node (lf 1006739467) (lf 98966985687092) (lf 1006739467) (lf 1006739467)) (node (lf 131404458746023) (lf 1080958476085690412) (lf 131404458746023) (lf 131404458746023)) (node (lf 64327135043605) (lf 138001057775664) (lf 64327135043605) (lf 64327135043605)) (node (lf 9224480056519836713138) (lf 891795194289356822) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 86321931657349) (lf 954849988058529808) (lf 86321931657349) (lf 86321931657349)) (node (lf 93694038668630720082395158) (lf 954868679756578880) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 778333) (lf 630578717843881992) (lf 778333) (lf 778333)) (node (lf 3350935) (lf 129755526299716) (lf 3350935) (lf 3350935))) (node (node (lf 972878684850651272) (lf 864774695634255896) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 12685058205) (lf 747682759690207244) (lf 12685058205) (lf 12685058205)) (node (lf 1876131) (lf 9076680864566774104072) (lf 1876131) (lf 1876131)) (node (lf 3440961) (lf 1062940778772693030) (lf 3440961) (lf 3440961)))) (node (node (node (lf 9463472261) (lf 734172511369134104) (lf 9463472261) (lf 9463472261)) (node (lf 101166412513416) (lf 94569274638376) (lf 101166412513416) (lf 101166412513416)) (node (lf 7047159881) (lf 16846225512) (lf 7047159881) (lf 7047159881)) (node (lf 1080994218402152620) (lf 8707908115977032499214) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 95118293049477) (lf 131952334995528) (lf 95118293049477) (lf 95118293049477)) (node (lf 35737416622097) (lf 8855301942174068244526) (lf 35737416622097) (lf 35737416622097)) (node (lf 8117540287063797563540) (lf 1130512370469748792) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 140204310421719) (lf 8707908120375079010326) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 1237015) (lf 954857684640038928) (lf 1237015) (lf 1237015)) (node (lf 11511056563710483300376) (lf 14362001480) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 9224371956932425629850) (lf 8707529810309797806088) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3375385) (lf 135254426697816) (lf 3375385) (lf 3375385))) (node (node (lf 990878240020267148) (lf 756690504405811228) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12819226783) (lf 1071941932861472780) (lf 12819226783) (lf 12819226783)) (node (lf 7852630117) (lf 78074720927756) (lf 7852630117) (lf 7852630117)) (node (lf 3244369) (lf 1044936275599491120) (lf 3244369) (lf 3244369)))) (node (node (node (lf 4764917767) (lf 1080971123422527516) (lf 4764917767) (lf 4764917767)) (node (lf 26941055131685) (lf 8265006128515753967656) (lf 26941055131685) (lf 26941055131685)) (node (lf 14966907023) (lf 138001057775652) (lf 14966907023) (lf 14966907023)) (node (lf 17114718439) (lf 140747421515796) (lf 17114718439) (lf 17114718439))) (node (node (lf 11745222791) (lf 1080987066810892384) (lf 11745222791) (lf 11745222791)) (node (lf 12148170899) (lf 12080037940) (lf 12148170899) (lf 12148170899)) (node (lf 119311441649815) (lf 1098986071620747332) (lf 119311441649815) (lf 119311441649815)) (node (lf 2089087) (lf 101166210285606) (lf 2089087) (lf 2089087))) (node (node (lf 963853893275631750) (lf 442384) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 417835) (lf 698134917183275016) (lf 417835) (lf 417835)) (node (lf 6510338079) (lf 134149546344456) (lf 6510338079) (lf 6510338079)) (node (lf 3195173) (lf 1044926379994693668) (lf 3195173) (lf 3195173))) (node (node (lf 319523) (lf 105563585773596) (lf 319523) (lf 319523)) (node (lf 1153027620231151800) (lf 972862741193359374) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7047274567) (lf 1044912086343516172) (lf 7047274567) (lf 7047274567)) (node (lf 3228009) (lf 1099008059235991600) (lf 3228009) (lf 3228009)))) (node (node (node (lf 40134926082057) (lf 810742501865848876) (lf 40134926082057) (lf 40134926082057)) (node (lf 1062952877763674252) (lf 8855220876281263800364) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 7584096273) (lf 138005219033124) (lf 7584096273) (lf 7584096273)) (node (lf 7584161841) (lf 9445777882225291624468) (lf 7584161841) (lf 7584161841))) (node (node (lf 12013707411) (lf 711654505045000208) (lf 12013707411) (lf 12013707411)) (node (lf 103916265447573) (lf 105558217064502) (lf 103916265447573) (lf 103916265447573)) (node (lf 48934106505241) (lf 1130531064315183192) (lf 48934106505241) (lf 48934106505241)) (node (lf 8657969249) (lf 15972810800) (lf 8657969249) (lf 8657969249))) (node (node (lf 10330573028832560988168) (lf 15033171984) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 9224227824150015983770) (lf 972862740790706184) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 141302345490649) (lf 882780298319101960) (lf 141302345490649) (lf 141302345490649)) (node (lf 3178801) (lf 972886377069330468) (lf 3178801) (lf 3178801))) (node (node (lf 96218610196615) (lf 6420241643651337650206) (lf 96218610196615) (lf 96218610196615)) (node (lf 97926681115943859833552900) (lf 1130504671472320532) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16577781927) (lf 8707836057283482812428) (lf 16577781927) (lf 16577781927)) (node (lf 3219847) (lf 7969885260326791331908) (lf 3219847) (lf 3219847)))))) (node (node (node (node (node (lf 90117) (lf 3473789) (lf 8560262135479863541828) (lf 90117)) (node (lf 1035920284480454790) (lf 94568603549726) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1026937276495052932) (lf 1130533258775068692) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 13282160193960349040680) (lf 9529753614) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 79791760605869320014209030) (lf 107213927055404) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 61026184060967) (lf 810742496027377708) (lf 61026184060967) (lf 61026184060967)) (node (lf 14430150867) (lf 1130511269750145062) (lf 14430150867) (lf 14430150867)) (node (lf 141303419347177) (lf 108861718052886) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1220629) (lf 85766739034128) (lf 1220629) (lf 1220629)) (node (lf 1098981675520925874) (lf 117653516156982) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 12691792317210438565960) (lf 1130533264412213352) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 141304358904001) (lf 108863999754296) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 119307280507017) (lf 711652308840333336) (lf 119307280507017) (lf 119307280507017)) (node (lf 532541) (lf 1071941932593037320) (lf 532541) (lf 532541)) (node (lf 140752589668572) (lf 1098953083654111240) (lf 140752589668572) (lf 140752589668572)) (node (lf 3424567) (lf 1062968266563715108) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1089541) (lf 13086818320) (lf 9076843038133824847960) (lf 1089541)) (node (lf 31338833158153) (lf 116558836432926) (lf 31338833158153) (lf 31338833158153)) (node (lf 7047028807) (lf 1269808) (lf 7047028807) (lf 7047028807)) (node (lf 9224444023324234301610) (lf 972855590743474190) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 13624270987) (lf 105564055535670) (lf 13624270987) (lf 13624270987)) (node (lf 1071952929991475342) (lf 11543347244) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 119311307530389) (lf 138003205521456) (lf 119311307530389) (lf 119311307530389)) (node (lf 134705544077493) (lf 747680004737122326) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 117110136316053) (lf 783718697226534928) (lf 117110136316053) (lf 117110136316053)) (node (lf 35737953558581) (lf 116561118134336) (lf 35737953558581) (lf 35737953558581)) (node (lf 2056413) (lf 9445363544462503018504) (lf 2056413) (lf 2056413)) (node (lf 3227913) (lf 118760544075846) (lf 3227913) (lf 3227913))) (node (node (lf 1302683) (lf 963853888912949272) (lf 1302683) (lf 1302683)) (node (lf 4362592287) (lf 1130504670935449612) (lf 4362592287) (lf 4362592287)) (node (lf 1990891) (lf 9445624753240890982408) (lf 1990891) (lf 1990891)) (node (lf 3195205) (lf 9445561719338782097446) (lf 3195205) (lf 3195205)))) (node (node (node (lf 13221666949) (lf 954852741401444376) (lf 13221666949) (lf 13221666949)) (node (lf 127555698237576) (lf 7084360464600666636328) (lf 127555698237576) (lf 127555698237576)) (node (lf 1925323) (lf 16375832692) (lf 1925323) (lf 1925323)) (node (lf 1957999) (lf 91269397528596) (lf 1957999) (lf 1957999))) (node (node (lf 774704907278172292) (lf 116559171977292) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 35737416605713) (lf 1080959575597318190) (lf 35737416605713) (lf 35737416605713)) (node (lf 1761367) (lf 1071957876786708536) (lf 1761367) (lf 1761367)) (node (lf 135805928259798) (lf 12348489764) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 84023517546404981246148614) (lf 864786790262095888) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 864792845361676440) (lf 14362001484) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 761941) (lf 7305586267904576503816) (lf 761941) (lf 761941)) (node (lf 3391773) (lf 134156257230956) (lf 3391773) (lf 3391773))) (node (node (lf 10551816850382935736334) (lf 774704902915325980) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 35738356228145) (lf 698140415144149006) (lf 35738356228145) (lf 35738356228145)) (node (lf 6778560549) (lf 9395634188) (lf 6778560549) (lf 6778560549)) (node (lf 3359067) (lf 972885277557686320) (lf 3359067) (lf 3359067)))) (node (node (node (lf 13355786375) (lf 89620801486878) (lf 13355786375) (lf 13355786375)) (node (lf 59926672416781) (lf 963862685005971496) (lf 59926672416781) (lf 59926672416781)) (node (lf 130856783528078) (lf 118757658394660) (lf 130856783528078) (lf 130856783528078)) (node (lf 1974385) (lf 1044916484390125588) (lf 1974385) (lf 1974385))) (node (node (lf 1140973581) (lf 16107462768) (lf 1140973581) (lf 1140973581)) (node (lf 31339638579237) (lf 1080962874132201524) (lf 31339638579237) (lf 31339638579237)) (node (lf 8191327264458147414166) (lf 972886381565771846) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 141304358953151) (lf 129753513033766) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 31337759301653) (lf 12885426192) (lf 31337759301653) (lf 31337759301653)) (node (lf 1548443) (lf 16845438984) (lf 1548443) (lf 1548443)) (node (lf 1843423) (lf 972852292208590856) (lf 1843423) (lf 1843423)) (node (lf 3162407) (lf 108856349163556) (lf 3162407) (lf 3162407))) (node (node (lf 1466531) (lf 10469605404) (lf 1466531) (lf 1466531)) (node (lf 565315) (lf 1071941932995690510) (lf 565315) (lf 565315)) (node (lf 7986798663) (lf 891789696731316236) (lf 7986798663) (lf 7986798663)) (node (lf 3162479) (lf 8781532985775163473976) (lf 3162479) (lf 3162479))))) (node (node (node (node (lf 1204357) (lf 3383707) (lf 9003056050843736145988) (lf 1204357)) (node (lf 31338833174565) (lf 98966650126366) (lf 31338833174565) (lf 31338833174565)) (node (lf 12027664485213765386246) (lf 10403102742) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 13282160193960214593576) (lf 108861181181966) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 756688309476966532) (lf 11544059948) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 61026049777679) (lf 864785690750533676) (lf 61026049777679) (lf 61026049777679)) (node (lf 14430134419) (lf 1044926383417786406) (lf 14430134419) (lf 14430134419)) (node (lf 140753663541480) (lf 134150485868566) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 46732801187861) (lf 756691601501437968) (lf 46732801187861) (lf 46732801187861)) (node (lf 1098981675520925844) (lf 15033172022) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 119311441764505) (lf 1130534364192292972) (lf 119311441764505) (lf 119311441764505)) (node (lf 141304291786944) (lf 130854232637496) (lf 141304291786944) (lf 141304291786944))) (node (node (lf 119309428007061) (lf 92369177608216) (lf 119309428007061) (lf 119309428007061)) (node (lf 4094009373) (lf 1153006725885853704) (lf 4094009373) (lf 4094009373)) (node (lf 876647) (lf 8560117987306438590472) (lf 876647) (lf 876647)) (node (lf 3391803) (lf 1071984262045827108) (lf 3391803) (lf 3391803)))) (node (node (node (lf 4630585349) (lf 131954482479120) (lf 9445831971600308535400) (lf 4630585349)) (node (lf 57728186064937) (lf 139648580960286) (lf 57728186064937) (lf 57728186064937)) (node (lf 57729259986953) (lf 13154607172) (lf 57729259986953) (lf 57729259986953)) (node (lf 7584194605) (lf 1107963581577854990) (lf 7584194605) (lf 7584194605))) (node (node (lf 24740957921293) (lf 139648916504630) (lf 24740957921293) (lf 24740957921293)) (node (lf 26941189365801) (lf 810743595270570030) (lf 26941189365801) (lf 26941189365801)) (node (lf 134704738771141) (lf 138004547862576) (lf 134704738771141) (lf 134704738771141)) (node (lf 1103514964915290292) (lf 7305739397988488773654) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 117110136283269) (lf 92364077334544) (lf 117110136283269) (lf 117110136283269)) (node (lf 35737953558553) (lf 131954281152576) (lf 35737953558553) (lf 35737953558553)) (node (lf 2056415) (lf 639585917098639368) (lf 2056415) (lf 2056415)) (node (lf 3195149) (lf 134153707094086) (lf 3195149) (lf 3195149))) (node (node (lf 10478020865789331144716) (lf 117657945423896) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 8523341879) (lf 1130512367516958732) (lf 8523341879) (lf 8523341879)) (node (lf 1990819) (lf 8707908112678497615880) (lf 1990819) (lf 1990819)) (node (lf 3342661) (lf 9445624769733565399078) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1543577607) (lf 783715955829489692) (lf 1543577607) (lf 1543577607)) (node (lf 11611234443) (lf 98967321215016) (lf 11611234443) (lf 11611234443)) (node (lf 7315497029) (lf 17181139072) (lf 7315497029) (lf 7315497029)) (node (lf 13503584177088541540398) (lf 108861583835156) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 9961448974183116652550) (lf 622659) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 62126769446953) (lf 1144009971320061998) (lf 62126769446953) (lf 62126769446953)) (node (lf 65426780905495) (lf 972885282054144068) (lf 65426780905495) (lf 65426780905495)) (node (lf 2056427) (lf 15570108452) (lf 2056427) (lf 2056427))) (node (node (lf 118208171548823) (lf 1080959575597105168) (lf 118208171548823) (lf 118208171548823)) (node (lf 105565532782744) (lf 117661971955796) (lf 105565532782744) (lf 105565532782744)) (node (lf 761885) (lf 9127198728) (lf 761885) (lf 761885)) (node (lf 3522845) (lf 135255903092846) (lf 3522845) (lf 3522845))) (node (node (lf 105014031999119) (lf 810733699665920028) (lf 105014031999119) (lf 105014031999119)) (node (lf 11806492703664705601592) (lf 85221680906254) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 16443613413) (lf 118756651761676) (lf 16443613413) (lf 16443613413)) (node (lf 3514795) (lf 972886377069330480) (lf 3514795) (lf 3514795)))) (node (node (node (lf 11208417415) (lf 10940039198) (lf 11208417415) (lf 11208417415)) (node (lf 90673421184014633310388236) (lf 1144006672785178664) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 7583932489) (lf 129752774836260) (lf 7583932489) (lf 7583932489)) (node (lf 7584211049) (lf 9002839851673342902292) (lf 7584211049) (lf 7584211049))) (node (node (lf 26939175837705) (lf 702645106632753168) (lf 26939175837705) (lf 26939175837705)) (node (lf 64325255864341) (lf 12080218164) (lf 64325255864341) (lf 64325255864341)) (node (lf 9076798001593970114710) (lf 1130533262130511942) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9408965512754617893054) (lf 140748629475366) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 48932092846103) (lf 117653516124176) (lf 48932092846103) (lf 48932092846103)) (node (lf 1564827) (lf 1130494775062216712) (lf 1564827) (lf 1564827)) (node (lf 14967038111) (lf 7231871349203642138632) (lf 14967038111) (lf 14967038111)) (node (lf 3326247) (lf 134148203610148) (lf 3326247) (lf 3326247))) (node (node (lf 88255274378863047984037892) (lf 131951865233436) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1663171) (lf 698140415546802196) (lf 1663171) (lf 1663171)) (node (lf 16577798375) (lf 7305793435686459179020) (lf 16577798375) (lf 16577798375)) (node (lf 3482023) (lf 9076689898154307928120) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1204359) (lf 3539327) (lf 8560262136579375169606) (lf 1204359)) (node (lf 26940786663433) (lf 1144001175226859550) (lf 26940786663433) (lf 26940786663433)) (node (lf 15503909063) (lf 882790749182656534) (lf 15503909063) (lf 15503909063)) (node (lf 1080992019110461608) (lf 130851414065166) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 92369178402950) (lf 95668450983982) (lf 92369178402950) (lf 92369178402950)) (node (lf 91277957943850287122137102) (lf 105564659515436) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 64327403610181) (lf 1130534359494672422) (lf 64327403610181) (lf 64327403610181)) (node (lf 16577880275) (lf 82466593603606) (lf 16577880275) (lf 16577880275))) (node (node (lf 99516339626131) (lf 864777994168942608) (lf 99516339626131) (lf 99516339626131)) (node (lf 65424767508503) (lf 105558217130048) (lf 65424767508503) (lf 65424767508503)) (node (lf 119311374647448) (lf 1108016360619688046) (lf 119311374647448) (lf 119311374647448)) (node (lf 3187075) (lf 108864805060676) (lf 3187075) (lf 3187075))) (node (node (lf 972878684850667668) (lf 94568200896536) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 12953559213) (lf 10403020812) (lf 12953559213) (lf 12953559213)) (node (lf 1925349) (lf 8560172030501967134728) (lf 1925349) (lf 1925349)) (node (lf 3350935) (lf 828753594659766310) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2483200005) (lf 139646432731152) (lf 2483200005) (lf 2483200005)) (node (lf 128105521160359) (lf 774711499716657192) (lf 128105521160359) (lf 128105521160359)) (node (lf 57730333745221) (lf 14496784472) (lf 57730333745221) (lf 57730333745221)) (node (lf 132507057873069) (lf 1062927584633159694) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 80999653353768227677749252) (lf 13087801408) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 35737416622121) (lf 11677384750) (lf 35737416622121) (lf 35737416622121)) (node (lf 134705007206549) (lf 138005219033136) (lf 134705007206549) (lf 134705007206549)) (node (lf 69826975162455) (lf 7305793441184017317910) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 7822230218758660702340) (lf 864785690750451728) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 31339638497305) (lf 14227767368) (lf 31339638497305) (lf 31339638497305)) (node (lf 1728667) (lf 6789068426640514777096) (lf 1728667) (lf 1728667)) (node (lf 3244303) (lf 129756868477016) (lf 3244303) (lf 3244303))) (node (node (lf 103914386137229) (lf 6346436651858344083484) (lf 103914386137229) (lf 103914386137229)) (node (lf 12953575599) (lf 1130531059214909452) (lf 12953575599) (lf 12953575599)) (node (lf 7852597349) (lf 8781713103371979554824) (lf 7852597349) (lf 7852597349)) (node (lf 3260743) (lf 9445777892120896274470) (lf 3260743) (lf 3260743)))) (node (node (node (lf 2617368583) (lf 107212853280796) (lf 2617368583) (lf 2617368583)) (node (lf 15771984011) (lf 11274731560) (lf 15771984011) (lf 15771984011)) (node (lf 16040681671) (lf 10402267172) (lf 16040681671) (lf 16040681671)) (node (lf 17114734831) (lf 130851816718356) (lf 17114734831) (lf 17114734831))) (node (node (lf 11745222795) (lf 14228414548) (lf 11745222795) (lf 11745222795)) (node (lf 91882494649641645491159056) (lf 131953073193006) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 122610110881991) (lf 1130533261996294212) (lf 122610110881991) (lf 122610110881991)) (node (lf 1711438234930348092) (lf 16509747236) (lf 1711438234930348092) (lf 1711438234930348092))) (node (node (lf 711652314142883974) (lf 12080021520) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 499755) (lf 131955757547606) (lf 499755) (lf 499755)) (node (lf 123160135106716) (lf 118756383326216) (lf 123160135106716) (lf 123160135106716)) (node (lf 3473695) (lf 91262686642212) (lf 3473695) (lf 3473695))) (node (node (lf 999903581552459918) (lf 10469425180) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 141300197744825) (lf 1130504671069667342) (lf 141300197744825) (lf 141300197744825)) (node (lf 1892455) (lf 135249326424076) (lf 1892455) (lf 1892455)) (node (lf 3309923) (lf 1044953867785797680) (lf 3309923) (lf 3309923)))) (node (node (node (lf 22541666230281) (lf 11275624488) (lf 22541666230281) (lf 22541666230281)) (node (lf 103365704237196) (lf 9372026945722454507560) (lf 103365704237196) (lf 103365704237196)) (node (lf 7583932433) (lf 134150821412900) (lf 7583932433) (lf 7583932433)) (node (lf 62129722695729) (lf 9445624759837960749076) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 10035244958226898321416) (lf 83567715745808) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 101716973740181) (lf 123157382692916) (lf 101716973740181) (lf 101716973740181)) (node (lf 48934106603545) (lf 1130538759688732742) (lf 48934106603545) (lf 48934106603545)) (node (lf 8658083905) (lf 14496235568) (lf 8658083905) (lf 8658083905))) (node (node (lf 48932092846089) (lf 622608) (lf 48932092846089) (lf 48932092846089)) (node (lf 2056371) (lf 882790748243132424) (lf 2056371) (lf 2056371)) (node (lf 1843297) (lf 9002758780282980319240) (lf 1843297) (lf 1843297)) (node (lf 3359023) (lf 891820483057057828) (lf 3359023) (lf 3359023))) (node (node (lf 88859811084653856798556166) (lf 7084306415907579953182) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 97926681115943860034904130) (lf 747682760227078164) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 16040911047) (lf 8560181039900245147660) (lf 16040911047) (lf 16040911047)) (node (lf 3342711) (lf 9076770962947600744504) (lf 3342711) (lf 3342711))))) (node (node (node (node (lf 1335435) (lf 94568939094032) (lf 9445777909713082318918) (lf 1335435)) (node (lf 57727112241161) (lf 963857187447832606) (lf 57727112241161) (lf 57727112241161)) (node (lf 48933166964805) (lf 1269796) (lf 48933166964805) (lf 48933166964805)) (node (lf 131957033566376) (lf 747675606019506190) (lf 131957033566376) (lf 131957033566376))) (node (node (lf 9597722763) (lf 864790095440904244) (lf 9597722763) (lf 9597722763)) (node (lf 131403384938639) (lf 11543314476) (lf 131403384938639) (lf 131403384938639)) (node (lf 102762974726248130400632900) (lf 107762541953072) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2007157) (lf 1044917583901655062) (lf 2007157) (lf 2007157))) (node (node (lf 99516339658901) (lf 1080950779503951888) (lf 99516339658901) (lf 99516339658901)) (node (lf 93696104730989123407855638) (lf 1080969471202000960) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12765570287955020955674) (lf 7231754255613330292744) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 3514795) (lf 130855037943876) (lf 3514795) (lf 3514795))) (node (node (lf 1269787) (lf 83567715991576) (lf 1269787) (lf 1269787)) (node (lf 12684992669) (lf 1130494775330652172) (lf 12684992669) (lf 12684992669)) (node (lf 1925351) (lf 9445615746041636225032) (lf 1925351) (lf 1925351)) (node (lf 3506497) (lf 1098969576328527910) (lf 3506497) (lf 3506497)))) (node (node (node (lf 10000343173) (lf 734173610880778264) (lf 10000343173) (lf 10000343173)) (node (lf 127555698237606) (lf 7084333443002902364200) (lf 127555698237606) (lf 127555698237606)) (node (lf 5973286921) (lf 15838961772) (lf 5973286921) (lf 5973286921)) (node (lf 1080994218402152620) (lf 9445777878926756741134) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 774704907278172292) (lf 131954482479176) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 62126769446959) (lf 105564793733166) (lf 62126769446959) (lf 62126769446959)) (node (lf 9003002018649834406036) (lf 972878684984377400) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 140204310323415) (lf 9076843001849941131286) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 30238650343447) (lf 1080958476085461008) (lf 30238650343447) (lf 30238650343447)) (node (lf 106115288703145) (lf 15033172040) (lf 106115288703145) (lf 106115288703145)) (node (lf 1810525) (lf 82472499068936) (lf 1810525) (lf 1810525)) (node (lf 3408153) (lf 140751984918616) (lf 3408153) (lf 3408153))) (node (node (lf 990895282651873428) (lf 7822176177757792567324) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 17114325167) (lf 1130534357749841932) (lf 17114325167) (lf 17114325167)) (node (lf 7315693637) (lf 81373255860236) (lf 7315693637) (lf 7315693637)) (node (lf 3424597) (lf 1062950674377408560) (lf 3424597) (lf 3424597)))) (node (node (node (lf 4765048839) (lf 10940022812) (lf 4765048839) (lf 4765048839)) (node (lf 26941055131661) (lf 8855301938875533361192) (lf 26941055131661) (lf 26941055131661)) (node (lf 16040648847) (lf 107762541953060) (lf 16040648847) (lf 16040648847)) (node (lf 140203773452463) (lf 9002758786880050085908) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 11745353871) (lf 1080987068958376032) (lf 11745353871) (lf 11745353871)) (node (lf 16308936883) (lf 1144013269854765108) (lf 16308936883) (lf 16308936883)) (node (lf 135804250415255) (lf 1130537660042870852) (lf 135804250415255) (lf 135804250415255)) (node (lf 70927023792239) (lf 107763280150566) (lf 70927023792239) (lf 70927023792239))) (node (node (lf 963857191877664902) (lf 105557948629008) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 11584834534455200006170) (lf 1130480481410842632) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 8523604055) (lf 135249057988616) (lf 8523604055) (lf 8523604055)) (node (lf 3227941) (lf 1062940778772611108) (lf 3227941) (lf 3227941))) (node (node (lf 352291) (lf 85767007830044) (lf 352291) (lf 352291)) (node (lf 1153027620231151800) (lf 1130522263255973902) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7047274535) (lf 7231871351402665394188) (lf 7047274535) (lf 7047274535)) (node (lf 3309929) (lf 1108019656671526960) (lf 3309929) (lf 3309929)))) (node (node (node (lf 79790579942186610048679940) (lf 94568939175980) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1062952877763674252) (lf 95669054717996) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1513271053890715720) (lf 140747891277860) (lf 1513271053890715720) (lf 1513271053890715720)) (node (lf 8657969201) (lf 9076897043945958047764) (lf 8657969201) (lf 8657969201))) (node (node (lf 12013723795) (lf 756690501989793808) (lf 12013723795) (lf 12013723795)) (node (lf 134702859493557) (lf 12885426230) (lf 134702859493557) (lf 134702859493557)) (node (lf 53332287332425) (lf 1130533263338471512) (lf 53332287332425) (lf 53332287332425)) (node (lf 8657969217) (lf 16375513136) (lf 8657969217) (lf 8657969217))) (node (node (lf 10330573028832560971784) (lf 16107044880) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 1548349) (lf 1130522262853320712) (lf 1548349) (lf 1548349)) (node (lf 141302345474265) (lf 891787497708060680) (lf 141302345474265) (lf 141302345474265)) (node (lf 3211569) (lf 1044943972181000228) (lf 3211569) (lf 3211569))) (node (node (lf 127005338443943) (lf 6641602572536254922782) (lf 127005338443943) (lf 127005338443943)) (node (lf 125908377182341) (lf 882790749048438804) (lf 125908377182341) (lf 125908377182341)) (node (lf 15503777959) (lf 9002983962463372509196) (lf 15503777959) (lf 15503777959)) (node (lf 3375485) (lf 8560181070686570725444) (lf 3375485) (lf 3375485)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3506557) (lf 8707836088069808390212) (lf 77978150488493595035746308)) (node (lf 1035923583015338118) (lf 7084333437505344225310) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1630279) (lf 1071941933398343700) (lf 1630279) (lf 1630279)) (node (lf 108807456308923179341512744) (lf 91268994875406) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 79791760605869320014209028) (lf 954857689941966892) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 61026184060943) (lf 8855247897879028072492) (lf 61026184060943) (lf 61026184060943)) (node (lf 16309199059) (lf 891803996086911014) (lf 16309199059) (lf 16309199059)) (node (lf 1153054011731837160) (lf 118757322850326) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 29139004497941) (lf 954848888546885648) (lf 29139004497941) (lf 29139004497941)) (node (lf 9002857885867424759956) (lf 622646) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12691760790363645214744) (lf 1071984265065775208) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 141304358772929) (lf 118759604551736) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 119309428007063) (lf 86871619387416) (lf 119309428007063) (lf 119309428007063)) (node (lf 4094074925) (lf 1130534357481406472) (lf 4094074925) (lf 4094074925)) (node (lf 140752589668568) (lf 7231952413996934955016) (lf 140752589668568) (lf 140752589668568)) (node (lf 3178809) (lf 1098997064119549988) (lf 3178809) (lf 3178809)))) (node (node (node (lf 872488965) (lf 13086851088) (lf 9445777919608686968920) (lf 872488965)) (node (lf 57728185999397) (lf 117658348077086) (lf 57728185999397) (lf 57728185999397)) (node (lf 4899528713) (lf 2056240) (lf 4899528713) (lf 4899528713)) (node (lf 1941613) (lf 1044913185855143950) (lf 1941613) (lf 1941613))) (node (node (lf 7453250302387237781643) (lf 107215269134390) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1071961176664260750) (lf 116559775957036) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 117112149942421) (lf 127553751547952) (lf 117112149942421) (lf 117112149942421)) (node (lf 134706416615636) (lf 7305658333195195957270) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 99516339626117) (lf 92362600939536) (lf 99516339626117) (lf 99516339626117)) (node (lf 31339772813353) (lf 117660629778496) (lf 31339772813353) (lf 31339772813353)) (node (lf 1810587) (lf 5534662808028219293704) (lf 1810587) (lf 1810587)) (node (lf 3260681) (lf 127556637229126) (lf 3260681) (lf 3260681))) (node (node (lf 1269907) (lf 1080947480969412632) (lf 1269907) (lf 1269907)) (node (lf 8523358271) (lf 882790748511567884) (lf 8523358271) (lf 8523358271)) (node (lf 1925315) (lf 8560262102494514708488) (lf 1925315) (lf 1925315)) (node (lf 3227973) (lf 7969876236634862157862) (lf 3227973) (lf 3227973)))) (node (node (node (lf 882786900221427845) (lf 1080953530968047640) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 1400875) (lf 810740296735686696) (lf 1400875) (lf 1400875)) (node (lf 1663115) (lf 16846323828) (lf 1663115) (lf 1663115)) (node (lf 69826572574767) (lf 9932505108) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 94568470126724) (lf 131952334995532) (lf 94568470126724) (lf 94568470126724)) (node (lf 62126769446957) (lf 11677532206) (lf 62126769446957) (lf 62126769446957)) (node (lf 65426915254343) (lf 1130534360702631992) (lf 65426915254343) (lf 65426915254343)) (node (lf 139654554501334) (lf 13153894436) (lf 139654554501334) (lf 139654554501334))) (node (node (lf 87421443301523) (lf 95662343831568) (lf 87421443301523) (lf 87421443301523)) (node (lf 105565532881064) (lf 15033172044) (lf 105565532881064) (lf 105565532881064)) (node (lf 6241820701) (lf 9076473698983914684424) (lf 6241820701) (lf 6241820701)) (node (lf 3440925) (lf 135255768875116) (lf 3440925) (lf 3440925))) (node (node (lf 10551960982613777399830) (lf 94568469331996) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 70922862534705) (lf 1130485979371716622) (lf 70922862534705) (lf 70922862534705)) (node (lf 15906709733) (lf 101164465455116) (lf 15906709733) (lf 15906709733)) (node (lf 3318163) (lf 1044942872669356080) (lf 3318163) (lf 3318163)))) (node (node (node (lf 10134610055) (lf 954852741804097566) (lf 10134610055) (lf 10134610055)) (node (lf 59926403915789) (lf 1080956277062434856) (lf 59926403915789) (lf 59926403915789)) (node (lf 130856783495310) (lf 138003205521444) (lf 130856783495310) (lf 130856783495310)) (node (lf 62129856946281) (lf 1098959680723877908) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 26939175854089) (lf 16107724912) (lf 26939175854089) (lf 26939175854089)) (node (lf 64325255864371) (lf 12080185396) (lf 64325255864371) (lf 64325255864371)) (node (lf 9076798002144061571222) (lf 1130522267014070342) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 9445881521099734106334) (lf 130853024677926) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 48929945346069) (lf 1144019866924613648) (lf 48929945346069) (lf 48929945346069)) (node (lf 2056381) (lf 85221278253064) (lf 2056381) (lf 2056381)) (node (lf 17114603743) (lf 1062924286098178056) (lf 17114603743) (lf 17114603743)) (node (lf 3211559) (lf 118753161773092) (lf 3211559) (lf 3211559))) (node (node (lf 29140078370853) (lf 1144000075715411996) (lf 29140078370853) (lf 29140078370853)) (node (lf 581699) (lf 1130534357884059662) (lf 581699) (lf 581699)) (node (lf 7986798631) (lf 972854491231944716) (lf 7986798631) (lf 7986798631)) (node (lf 3244399) (lf 9002893914660080746552) (lf 3244399) (lf 3244399))))) (node (node (node (node (lf 1335429) (lf 3408255) (lf 9076843027138708570180) (lf 1335429)) (node (lf 22542605918217) (lf 86866250874910) (lf 22542605918217) (lf 22542605918217)) (node (lf 12027736542807803314182) (lf 16845553686) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 132506789404841) (lf 118756785979406) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 83572078723204) (lf 95668450803758) (lf 83572078723204) (lf 83572078723204)) (node (lf 91276186993368266130636814) (lf 11543167020) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 16309182611) (lf 1130531060959739942) (lf 16309182611) (lf 16309182611)) (node (lf 140753663525096) (lf 135249997512726) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 86321931657363) (lf 774706000279355408) (lf 86321931657363) (lf 86321931657363)) (node (lf 31339772796967) (lf 16107044918) (lf 31339772796967) (lf 31339772796967)) (node (lf 123709622509721) (lf 1130537662727225452) (lf 123709622509721) (lf 123709622509721)) (node (lf 141304291655872) (lf 134152767569976) (lf 141304291655872) (lf 141304291655872))) (node (node (lf 119309428007049) (lf 6420241640352802766872) (lf 119309428007049) (lf 119309428007049)) (node (lf 499757) (lf 698136016963354636) (lf 499757) (lf 499757)) (node (lf 942183) (lf 9445561702846107680776) (lf 942183) (lf 942183)) (node (lf 3473723) (lf 1099005860212703268) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1409392645) (lf 1335312) (lf 1409392645) (lf 1409392645)) (node (lf 57727649128457) (lf 6420241649148895789096) (lf 57727649128457) (lf 57727649128457)) (node (lf 5973286981) (lf 16845930564) (lf 5973286981) (lf 5973286981)) (node (lf 7315693645) (lf 747675606690611214) (lf 7315693645) (lf 7315693645))) (node (node (lf 42333143965709) (lf 1008911880586788928) (lf 42333143965709) (lf 42333143965709)) (node (lf 35737416622125) (lf 98967723868206) (lf 35737416622125) (lf 35737416622125)) (node (lf 119311307415701) (lf 130852286480432) (lf 119311307415701) (lf 119311307415701)) (node (lf 1103514964915290292) (lf 7969822184643240591382) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 6641530511650192507012) (lf 11274616848) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 31339772715033) (lf 139650862661696) (lf 31339772715033) (lf 31339772715033)) (node (lf 1826971) (lf 8559928836122088685576) (lf 1826971) (lf 1826971)) (node (lf 3244301) (lf 135253218738246) (lf 3244301) (lf 3244301))) (node (node (lf 10478164998020038606868) (lf 139648178307096) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 4228243487) (lf 972862741059141644) (lf 4228243487) (lf 4228243487)) (node (lf 8929278100447367282850) (lf 9003056017858387312648) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3162439) (lf 8560262118987189125158) (lf 3162439) (lf 3162439)))) (node (node (node (lf 2617319431) (lf 810737553593761820) (lf 2617319431) (lf 2617319431)) (node (lf 15772000427) (lf 864783491727278120) (lf 15772000427) (lf 15772000427)) (node (lf 5167947789) (lf 17181925504) (lf 5167947789) (lf 5167947789)) (node (lf 16175194347) (lf 118757188632596) (lf 16175194347) (lf 16175194347))) (node (node (lf 9961448981879765196806) (lf 1597516) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 62125695639569) (lf 116559910174766) (lf 62125695639569) (lf 62125695639569)) (node (lf 103367511432038939215151126) (lf 1130522266879852612) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8658002029) (lf 15838576676) (lf 8658002029) (lf 8658002029))) (node (node (lf 118207768879239) (lf 11677319184) (lf 118207768879239) (lf 118207768879239)) (node (lf 864792845361676440) (lf 131955623329876) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 15101305045) (lf 101164197019656) (lf 15101305045) (lf 15101305045)) (node (lf 3359007) (lf 135256305746036) (lf 3359007) (lf 3359007))) (node (node (lf 855771350710796430) (lf 810733699934355484) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 11806492703664705601584) (lf 747682759824424974) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 15906676933) (lf 127552744914956) (lf 15906676933) (lf 15906676933)) (node (lf 3162467) (lf 1062958370958917680) (lf 3162467) (lf 3162467)))) (node (node (node (lf 13355901063) (lf 1144003926154002462) (lf 13355901063) (lf 13355901063)) (node (lf 90673421238059478307651596) (lf 116559507521576) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 5167980561) (lf 138004547862564) (lf 5167980561) (lf 5167980561)) (node (lf 62129856913457) (lf 7305793440084505690132) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1140957193) (lf 774702701744422928) (lf 1140957193) (lf 1140957193)) (node (lf 64324987297813) (lf 1144013269854945332) (lf 64324987297813) (lf 64324987297813)) (node (lf 1777753) (lf 1071965573368102982) (lf 1777753) (lf 1777753)) (node (lf 2105473) (lf 12348489776) (lf 2105473) (lf 2105473))) (node (node (lf 31337759285257) (lf 123151745351696) (lf 31337759285257) (lf 31337759285257)) (node (lf 2056383) (lf 137997836484616) (lf 2056383) (lf 2056383)) (node (lf 2089183) (lf 7305658325498614562824) (lf 2089183) (lf 2089183)) (node (lf 3375405) (lf 882806686598234148) (lf 3375405) (lf 3375405))) (node (node (lf 88255274414891845003001860) (lf 139648446742556) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1728707) (lf 10403086356) (lf 1728707) (lf 1728707)) (node (lf 15638257863) (lf 7969876222341210996748) (lf 15638257863) (lf 15638257863)) (node (lf 3277173) (lf 9445624779629170049080) (lf 3277173) (lf 3277173))))) (node (node (node (node (lf 1335431) (lf 89620398407696) (lf 9445705852119044259910) (lf 1335431)) (node (lf 57727649128487) (lf 864777994974527518) (lf 57727649128487) (lf 57727649128487)) (node (lf 14430036103) (lf 1071941933532561430) (lf 14430036103) (lf 14430036103)) (node (lf 1080992019110461608) (lf 134149948997646) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 92369178402948) (lf 1008901984982138926) (lf 92369178402948) (lf 92369178402948)) (node (lf 96218744414351) (lf 94563100852268) (lf 96218744414351) (lf 96218744414351)) (node (lf 48933972254741) (lf 1098969578946330662) (lf 48933972254741) (lf 48933972254741)) (node (lf 16577880243) (lf 828744798566645782) (lf 16577880243) (lf 16577880243))) (node (node (lf 117108525670547) (lf 86866250678288) (lf 117108525670547) (lf 117108525670547)) (node (lf 65425170161703) (lf 1008911876090298432) (lf 65425170161703) (lf 65425170161703)) (node (lf 123159866687640) (lf 76974940848136) (lf 123159866687640) (lf 123159866687640)) (node (lf 3227907) (lf 118760409858116) (lf 3227907) (lf 3227907))) (node (node (lf 7969822186296669536392) (lf 810731500642664472) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 12953559197) (lf 85221546688524) (lf 12953559197) (lf 12953559197)) (node (lf 1990885) (lf 8707745983091911983112) (lf 1990885) (lf 1990885)) (node (lf 3375425) (lf 972868784883105830) (lf 3375425) (lf 3375425)))) (node (node (node (lf 4630683653) (lf 139648916504592) (lf 4630683653) (lf 4630683653)) (node (lf 128104447402121) (lf 774711499985092648) (lf 128104447402121) (lf 128104447402121)) (node (lf 48933166948361) (lf 16846094424) (lf 48933166948361) (lf 48933166948361)) (node (lf 132507057823917) (lf 7231952417295469838350) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 81000834017446539126980612) (lf 1144019869408149568) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 26941189333009) (lf 1144009971319881774) (lf 26941189333009) (lf 26941189333009)) (node (lf 134704470204565) (lf 882806692436803640) (lf 134704470204565) (lf 134704470204565)) (node (lf 69826975031351) (lf 8560181045397803286550) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 7822230220957683957892) (lf 94562832187408) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 35737953443865) (lf 1008923970718318664) (lf 35737953443865) (lf 35737953443865)) (node (lf 2056395) (lf 7231790284410349322248) (lf 2056395) (lf 2056395)) (node (lf 3408145) (lf 130856380121176) (lf 3408145) (lf 3408145))) (node (node (lf 121506572181645) (lf 6641584557038233780252) (lf 121506572181645) (lf 121506572181645)) (node (lf 12953575583) (lf 1062934733606715404) (lf 12953575583) (lf 12953575583)) (node (lf 7047258181) (lf 9003074032256896827400) (lf 7047258181) (lf 7047258181)) (node (lf 3293511) (lf 882806686598234160) (lf 3293511) (lf 3293511)))) (node (node (node (lf 4764852231) (lf 107212853313564) (lf 4764852231) (lf 4764852231)) (node (lf 8633859947400709554314) (lf 864783492264230952) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 13624729743) (lf 16844718116) (lf 13624729743) (lf 13624729743)) (node (lf 140203907735727) (lf 134150351650836) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 96217938911367) (lf 1144030864524427348) (lf 96217938911367) (lf 96217938911367)) (node (lf 91882494649641645356941328) (lf 139649654702126) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 122610110881943) (lf 1071964473856475204) (lf 122610110881943) (lf 122610110881943)) (node (lf 1711438234393477180) (lf 17180917796) (lf 1711438234393477180) (lf 1711438234393477180))) (node (node (lf 7895918115861830975622) (lf 105557411676176) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 516147) (lf 139653010145376) (lf 516147) (lf 516147)) (node (lf 6510338135) (lf 127552476479496) (lf 6510338135) (lf 6510338135)) (node (lf 3490079) (lf 828753594659684388) (lf 3490079) (lf 3490079))) (node (node (lf 8191210140077751713934) (lf 864776895194464284) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 141300197728441) (lf 882790748645785614) (lf 141300197728441) (lf 141300197728441)) (node (lf 7449944167) (lf 891789696731217932) (lf 7449944167) (lf 7449944167)) (node (lf 3178857) (lf 1062968266563715120) (lf 3178857) (lf 3178857)))) (node (node (node (lf 40133852274697) (lf 1144006675268616232) (lf 40133852274697) (lf 40133852274697)) (node (lf 129754989961386) (lf 139649252048936) (lf 129754989961386) (lf 129754989961386)) (node (lf 6510157841) (lf 138005084799012) (lf 6510157841) (lf 6510157841)) (node (lf 8657969261) (lf 8707908119275567382548) (lf 8657969261) (lf 8657969261))) (node (node (lf 1543675923) (lf 954846689523597328) (lf 1543675923) (lf 1543675923)) (node (lf 134702591025331) (lf 131953475846196) (lf 134702591025331) (lf 134702591025331)) (node (lf 53332287348809) (lf 1153059506604736582) (lf 53332287348809) (lf 53332287348809)) (node (lf 70927023743041) (lf 15570108464) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 10330428896601853558792) (lf 14227767312) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1400987) (lf 1130511267736879112) (lf 1400987) (lf 1400987)) (node (lf 8657838169) (lf 9445480638052814864392) (lf 8657838169) (lf 8657838169)) (node (lf 3457327) (lf 972885277557686308) (lf 3457327) (lf 3457327))) (node (node (lf 88859811120682653817520134) (lf 756691603917439006) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 97926681079912863791333380) (lf 137998641790996) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16040911015) (lf 8707754992490189996044) (lf 16040911015) (lf 16040911015)) (node (lf 3449251) (lf 9445777902016500924472) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1597579) (lf 95668450738192) (lf 9445831952908610863174) (lf 1597579)) (node (lf 31339370061861) (lf 10603790366) (lf 31339370061861) (lf 31339370061861)) (node (lf 57729259987013) (lf 2056228) (lf 57729259987013) (lf 57729259987013)) (node (lf 7449976939) (lf 828740400520134670) (lf 7449976939) (lf 7449976939))) (node (node (lf 11476770955) (lf 954862087988478004) (lf 11476770955) (lf 11476770955)) (node (lf 131404458745999) (lf 1144008871808401452) (lf 131404458745999) (lf 131404458745999)) (node (lf 102762974726248130400632852) (lf 138001863180336) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7852433461) (lf 1071939182068531222) (lf 7852433461) (lf 7852433461))) (node (node (lf 117108525703317) (lf 10603446288) (lf 117108525703317) (lf 117108525703317)) (node (lf 93696104703966975552176150) (lf 12885524544) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1827037) (lf 7305541231908302716936) (lf 1827037) (lf 1827037)) (node (lf 3547567) (lf 134153572876356) (lf 3547567) (lf 3547567))) (node (node (lf 237595) (lf 10200989720) (lf 237595) (lf 237595)) (node (lf 1564735) (lf 85221546786828) (lf 1564735) (lf 1564735)) (node (lf 1990887) (lf 7969885227341442498568) (lf 1990887) (lf 1990887)) (node (lf 3522881) (lf 1153012772662280230) (lf 3522881) (lf 3522881)))) (node (node (node (lf 13221568645) (lf 810737553325326360) (lf 13221568645) (lf 13221568645)) (node (lf 127554691580040) (lf 783718698971414568) (lf 127554691580040) (lf 127554691580040)) (node (lf 7047028745) (lf 16846258284) (lf 7047028745) (lf 7047028745)) (node (lf 131957302050988) (lf 82473304375316) (lf 131957302050988) (lf 131957302050988))) (node (node (lf 85771370446980) (lf 1335368) (lf 85771370446980) (lf 85771370446980)) (node (lf 62125695688721) (lf 95662612480046) (lf 62125695688721) (lf 62125695688721)) (node (lf 9002984002601856041108) (lf 1130522266074546232) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1144050111280365782) (lf 9445777883324803252246) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 47830836387863) (lf 11543085072) (lf 47830836387863) (lf 47830836387863)) (node (lf 106115288703129) (lf 16107044936) (lf 106115288703129) (lf 106115288703129)) (node (lf 794717) (lf 6124994647185017716744) (lf 794717) (lf 794717)) (node (lf 3424537) (lf 134155988795496) (lf 3424537) (lf 3424537))) (node (node (lf 990895282651873420) (lf 92369446043676) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 17114325151) (lf 1098963530625744908) (lf 17114325151) (lf 17114325151)) (node (lf 7315693605) (lf 675616912335618060) (lf 7315693605) (lf 7315693605)) (node (lf 3490135) (lf 1098979471933243440) (lf 3490135) (lf 3490135)))) (node (node (node (lf 9597689991) (lf 13087506460) (lf 9597689991) (lf 9597689991)) (node (lf 24741897609229) (lf 105564391079976) (lf 24741897609229) (lf 24741897609229)) (node (lf 130856783528134) (lf 138001863180324) (lf 130856783528134) (lf 130856783528134)) (node (lf 16040911023) (lf 9445480644649884631060) (lf 16040911023) (lf 16040911023))) (node (node (lf 783713206178758790) (lf 15033720928) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 16308920467) (lf 8265006135112823734324) (lf 16308920467) (lf 16308920467)) (node (lf 135804116164807) (lf 1107993270875504708) (lf 135804116164807) (lf 135804116164807)) (node (lf 14093889002893308837950) (lf 108862791794726) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 963857191810515078) (lf 105558217064464) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1564861) (lf 698136016694919176) (lf 1564861) (lf 1564861)) (node (lf 6376054815) (lf 140746616209416) (lf 6376054815) (lf 6376054815)) (node (lf 3260709) (lf 1098969576328445988) (lf 3260709) (lf 3260709))) (node (node (lf 417827) (lf 954848888547246108) (lf 417827) (lf 417827)) (node (lf 140750441922748) (lf 1044920335231418382) (lf 140750441922748) (lf 140750441922748)) (node (lf 7986864231) (lf 7969741114352389636108) (lf 7986864231) (lf 7986864231)) (node (lf 3342697) (lf 7305793459875714990136) (lf 3342697) (lf 3342697)))) (node (node (node (lf 79791760533807327459983364) (lf 864785697394393132) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 129754989961356) (lf 810742494550982700) (lf 129754989961356) (lf 129754989961356)) (node (lf 1513271052548505616) (lf 91269867372582) (lf 1513271052548505616) (lf 1513271052548505616)) (node (lf 132507192107241) (lf 10066624534) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 14161207443) (lf 774704900767711248) (lf 14161207443) (lf 14161207443)) (node (lf 134702591025301) (lf 117653516124214) (lf 134702591025301) (lf 134702591025301)) (node (lf 53332287332377) (lf 1071975468972752984) (lf 53332287332377) (lf 53332287332377)) (node (lf 8657838145) (lf 16509747248) (lf 8657838145) (lf 8657838145))) (node (node (lf 84122774184073) (lf 17046683664) (lf 84122774184073) (lf 84122774184073)) (node (lf 4362575925) (lf 1044920334828765192) (lf 4362575925) (lf 4362575925)) (node (lf 1153045214564942040) (lf 972852292208689160) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3244337) (lf 1062958370958917668) (lf 3244337) (lf 3244337))) (node (node (lf 783718705347707014) (lf 7084324430306089467934) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 125358554259650) (lf 891797948303196180) (lf 125358554259650) (lf 125358554259650)) (node (lf 9076870068535266164902) (lf 9003056020057410568204) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3391869) (lf 9002902928456405270596) (lf 3391869) (lf 3391869)))))) (node (node (node (node (node (lf 1106053) (lf 3539325) (lf 8781623064364780814404) (lf 1106053)) (node (lf 1384489) (lf 95668115193886) (lf 1384489) (lf 1384489)) (node (lf 56630687899719) (lf 1130537656821645332) (lf 56630687899719) (lf 56630687899719)) (node (lf 13282128667113555558440) (lf 9529851918) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 92919001325703) (lf 1008900885470511148) (lf 92919001325703) (lf 92919001325703)) (node (lf 25841409253391) (lf 98967589650476) (lf 25841409253391) (lf 25841409253391)) (node (lf 14295916691) (lf 972868789379727398) (lf 14295916691) (lf 14295916691)) (node (lf 132507124990184) (lf 127553416003606) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 46731190542357) (lf 10469212176) (lf 46731190542357) (lf 46731190542357)) (node (lf 1098979476296319124) (lf 139646433067062) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 12691792317210304249880) (lf 1130534363923857512) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 141303419248833) (lf 127555697705016) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 101715094446217) (lf 6641584554839210524696) (lf 101715094446217) (lf 101715094446217)) (node (lf 4094074909) (lf 1130537656016338952) (lf 4094074909) (lf 4094074909)) (node (lf 140752589652184) (lf 7305739390291907379208) (lf 140752589652184) (lf 140752589652184)) (node (lf 3277113) (lf 1153040260453302308) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1409359877) (lf 123156241842192) (lf 8781713156148537688168) (lf 1409359877)) (node (lf 57727112224777) (lf 123155906297886) (lf 57727112224777) (lf 57727112224777)) (node (lf 57730333745223) (lf 12349300792) (lf 57730333745223) (lf 57730333745223)) (node (lf 7315742797) (lf 1071934784022020110) (lf 7315742797) (lf 7315742797))) (node (node (lf 1155085) (lf 131952334995510) (lf 1155085) (lf 1155085)) (node (lf 1071961176664227982) (lf 131952938975276) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 134705007239381) (lf 138004279394352) (lf 134705007239381) (lf 134705007239381)) (node (lf 134706416615604) (lf 1098960780235505686) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 117108525670533) (lf 864783491727163408) (lf 117108525670533) (lf 117108525670533)) (node (lf 31339772813337) (lf 9371909865326282195008) (lf 31339772813337) (lf 31339772813337)) (node (lf 1827027) (lf 78074452492296) (lf 1827027) (lf 1827027)) (node (lf 3293449) (lf 129755660517446) (lf 3293449) (lf 3293449))) (node (node (lf 1269899) (lf 10201137176) (lf 1269899) (lf 1269899)) (node (lf 4228309039) (lf 1130511268005314572) (lf 4228309039) (lf 4228309039)) (node (lf 1925283) (lf 8707836055084459556872) (lf 1925283) (lf 1925283)) (node (lf 3260741) (lf 8560172046994641551398) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1105927) (lf 10939990040) (lf 1105927) (lf 1105927)) (node (lf 3154485291) (lf 7822230227550390878248) (lf 3154485291) (lf 3154485291)) (node (lf 15772246155) (lf 16510050422) (lf 15772246155) (lf 15772246155)) (node (lf 13503521126143666995246) (lf 101165002326036) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 1171471) (lf 131954482479180) (lf 1171471) (lf 1171471)) (node (lf 62125695672337) (lf 954858784151928878) (lf 62125695672337) (lf 62125695672337)) (node (lf 48934106488855) (lf 1130537659237564472) (lf 48934106488855) (lf 48934106488855)) (node (lf 2089211) (lf 13288128548) (lf 2089211) (lf 2089211))) (node (node (lf 118207768879251) (lf 95662612267024) (lf 118207768879251) (lf 118207768879251)) (node (lf 105565532881048) (lf 16107044940) (lf 105565532881048) (lf 105565532881048)) (node (lf 761933) (lf 9127100424) (lf 761933) (lf 761933)) (node (lf 3473693) (lf 140753327095916) (lf 3473693) (lf 3473693))) (node (node (lf 10551960982613777399822) (lf 95667980976156) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 11806208975238779568176) (lf 10403037198) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 16443580645) (lf 107761535320076) (lf 16443580645) (lf 16443580645)) (node (lf 3375457) (lf 1062957271447273520) (lf 3375457) (lf 3375457)))) (node (node (node (lf 11208351879) (lf 963859941058854942) (lf 11208351879) (lf 11208351879)) (node (lf 90671650296583557193433100) (lf 11274879016) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1071978770662473870) (lf 127553751547940) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 7584211053) (lf 7231952420594004721684) (lf 7584211053) (lf 7584211053))) (node (node (lf 1140973577) (lf 17046986878) (lf 1140973577) (lf 1140973577)) (node (lf 31339638464533) (lf 954862082686812212) (lf 31339638464533) (lf 31339638464533)) (node (lf 9076770979996205891734) (lf 1044943975603830854) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 9445881521099733975230) (lf 134151559610406) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 31337759301641) (lf 5100863504) (lf 31337759301641) (lf 31337759301641)) (node (lf 1564851) (lf 137997836386312) (lf 1564851) (lf 1564851)) (node (lf 15101321375) (lf 1098953083654012936) (lf 15101321375) (lf 15101321375)) (node (lf 3227943) (lf 127550328537124) (lf 3227943) (lf 3227943))) (node (node (lf 88253503491431971867082756) (lf 116558702215196) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1614019) (lf 1107970730014720014) (lf 1614019) (lf 1614019)) (node (lf 6912794663) (lf 1098955282677366796) (lf 6912794663) (lf 6912794663)) (node (lf 3285391) (lf 9445615772429915291704) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1597573) (lf 3441023) (lf 9445777908613570691140) (lf 1597573)) (node (lf 57727112241189) (lf 86866519310366) (lf 57727112241189) (lf 57727112241189)) (node (lf 98531217821732469624815622) (lf 85222217777174) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 132506789388457) (lf 127552879132686) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 92368171745412) (lf 864786796906020910) (lf 92368171745412) (lf 92368171745412)) (node (lf 91277957880799342247591950) (lf 864785691555921964) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 8929188018558074372242) (lf 1130533259983028262) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 7986913395) (lf 140747555733526) (lf 7986913395) (lf 7986913395))) (node (node (lf 99516071190675) (lf 783713199668314128) (lf 99516071190675) (lf 99516071190675)) (node (lf 31339772698647) (lf 1144046255204073526) (lf 31339772698647) (lf 31339772698647)) (node (lf 123709622493337) (lf 1099009161364930670) (lf 123709622493337) (lf 123709622493337)) (node (lf 1157564758318907584) (lf 135252279214136) (lf 1157564758318907584) (lf 1157564758318907584))) (node (node (lf 828746454143238280) (lf 6641602569237720039448) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 499741) (lf 698139315498287116) (lf 499741) (lf 499741)) (node (lf 106994141370981130044981282) (lf 7305793433487435923464) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3506491) (lf 1153049056546455588) (lf 3506491) (lf 3506491)))) (node (node (node (lf 2483134469) (lf 548880) (lf 2483134469) (lf 2483134469)) (node (lf 57728185999369) (lf 6641602578033813061672) (lf 57728185999369) (lf 57728185999369)) (node (lf 7047028805) (lf 13288824902) (lf 7047028805) (lf 7047028805)) (node (lf 7315497005) (lf 8560036925811680657422) (lf 7315497005) (lf 7315497005))) (node (node (lf 42334217707533) (lf 1080969474624847936) (lf 42334217707533) (lf 42334217707533)) (node (lf 26941189365777) (lf 864786790262161454) (lf 26941189365777) (lf 26941189365777)) (node (lf 134704738771093) (lf 138004682096688) (lf 134704738771093) (lf 134704738771093)) (node (lf 134705476960436) (lf 8560117995003019984918) (lf 134705476960436) (lf 134705476960436))) (node (node (lf 7822122132367603810436) (lf 783720896249823248) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 35737953542185) (lf 131948912148552) (lf 35737953542185) (lf 35737953542185)) (node (lf 1728715) (lf 8707502788712033533960) (lf 1728715) (lf 1728715)) (node (lf 3162383) (lf 140750776959046) (lf 3162383) (lf 3162383))) (node (node (lf 10478164998020038606860) (lf 711654507863588892) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 8523341871) (lf 1130522263121756172) (lf 8523341871) (lf 8523341871)) (node (lf 1876069) (lf 9076842994153359736840) (lf 1876069) (lf 1876069)) (node (lf 3211591) (lf 8707908129171172032550) (lf 3211591) (lf 3211591)))) (node (node (node (lf 4764803079) (lf 89620667088924) (lf 4764803079) (lf 4764803079)) (node (lf 11745452171) (lf 92363809013800) (lf 11745452171) (lf 11745452171)) (node (lf 7315496973) (lf 91269867290660) (lf 7315496973) (lf 7315496973)) (node (lf 16175194343) (lf 127553281785876) (lf 16175194343) (lf 16175194343))) (node (node (lf 96217938911371) (lf 139648916504652) (lf 96217938911371) (lf 96217938911371)) (node (lf 62126769446929) (lf 117659421818926) (lf 62126769446929) (lf 62126769446929)) (node (lf 119311441748167) (lf 1044942876092203076) (lf 119311441748167) (lf 119311441748167)) (node (lf 1711438234930479196) (lf 15972810788) (lf 1711438234930479196) (lf 1711438234930479196))) (node (node (lf 118208171532435) (lf 98960878764048) (lf 118208171532435) (lf 118208171532435)) (node (lf 516157) (lf 139652204838996) (lf 516157) (lf 516157)) (node (lf 15101304989) (lf 107761266884616) (lf 15101304989) (lf 15101304989)) (node (lf 3408159) (lf 140753863966836) (lf 3408159) (lf 3408159))) (node (node (lf 999886538786652302) (lf 98966515908636) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 11806492703664705568816) (lf 1130494775464869902) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 16443547845) (lf 129751768203276) (lf 16443547845) (lf 16443547845)) (node (lf 3228003) (lf 1098987168514752560) (lf 3228003) (lf 3228003)))) (node (node (node (lf 13356032135) (lf 92369915920424) (lf 13356032135) (lf 13356032135)) (node (lf 90673421238059478307602444) (lf 117659019165736) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 7584096333) (lf 130852286480420) (lf 7584096333) (lf 7584096333)) (node (lf 70926084202545) (lf 9002893894868871446548) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 3288473613) (lf 783709901133381648) (lf 3288473613) (lf 3288473613)) (node (lf 93089501971846011145191444) (lf 8855392017465150701620) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 53332287348821) (lf 1130537660177088582) (lf 53332287348821) (lf 53332287348821)) (node (lf 8658083953) (lf 13153894448) (lf 8658083953) (lf 8658083953))) (node (node (lf 48929945329673) (lf 589840) (lf 48929945329673) (lf 48929945329673)) (node (lf 1466539) (lf 828747552714588168) (lf 1466539) (lf 1466539)) (node (lf 1826975) (lf 7969741112153366380552) (lf 1826975) (lf 1826975)) (node (lf 3440941) (lf 891813885987192868) (lf 3440941) (lf 3440941))) (node (node (lf 1368103) (lf 6346436652957855711262) (lf 1368103) (lf 1368103)) (node (lf 1613893) (lf 85222083559444) (lf 1613893) (lf 1613893)) (node (lf 15638257831) (lf 8560172032700990390284) (lf 15638257831) (lf 15638257831)) (node (lf 3162487) (lf 8560262128882793775160) (lf 3162487) (lf 3162487))))) (node (node (node (node (lf 1597575) (lf 89620801110032) (lf 9003056051943247773766) (lf 1597575)) (node (lf 31338833174537) (lf 105563719991326) (lf 31338833174537) (lf 31338833174537)) (node (lf 1035945575395639430) (lf 1098963531296833558) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 128108541542568) (lf 135249460641806) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 1138699) (lf 11678277678) (lf 1138699) (lf 1138699)) (node (lf 105015105872015) (lf 954857684640268332) (lf 105015105872015) (lf 105015105872015)) (node (lf 64327403610133) (lf 1107976778201088038) (lf 64327403610133) (lf 64327403610133)) (node (lf 16309182643) (lf 882787994900398102) (lf 16309182643) (lf 16309182643))) (node (node (lf 117110136283283) (lf 86866519113744) (lf 117110136283283) (lf 117110136283283)) (node (lf 65424633159703) (lf 12885491776) (lf 65424633159703) (lf 65424633159703)) (node (lf 123159866671256) (lf 630578717038575624) (lf 123159866671256) (lf 123159866671256)) (node (lf 3326211) (lf 127556503011396) (lf 3326211) (lf 3326211))) (node (node (lf 972878684850667656) (lf 98966247473176) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 12685058221) (lf 137998104821772) (lf 12685058221) (lf 12685058221)) (node (lf 1876163) (lf 9002893888271801679880) (lf 1876163) (lf 1876163)) (node (lf 3408193) (lf 1044926379994775590) (lf 3408193) (lf 3408193)))) (node (node (node (lf 4630814725) (lf 139646432993296) (lf 4630814725) (lf 4630814725)) (node (lf 128105521160329) (lf 8855211866882985787432) (lf 128105521160329) (lf 128105521160329)) (node (lf 57729259970569) (lf 15570526312) (lf 57729259970569) (lf 57729259970569)) (node (lf 131957302051044) (lf 9445624756539425865742) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 95118293049483) (lf 13086851144) (lf 95118293049483) (lf 95118293049483)) (node (lf 62125695688745) (lf 864786790799114286) (lf 62125695688745) (lf 62125695688745)) (node (lf 9003002018649834406084) (lf 1130511270958104632) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 13798700558169410289718) (lf 8560262110191096102934) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 7822230220957885309060) (lf 94563100622864) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 11511025036863824265240) (lf 1080981565829988424) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1663131) (lf 7305577260705321746440) (lf 1663131) (lf 1663131)) (node (lf 3162391) (lf 134154915053656) (lf 3162391) (lf 3162391))) (node (node (lf 846763051944411276) (lf 756690504137375772) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 17114341567) (lf 1130533258238197772) (lf 17114341567) (lf 17114341567)) (node (lf 7047258149) (lf 9445840926023005159432) (lf 7047258149) (lf 7047258149)) (node (lf 3342663) (lf 972878680487821360) (lf 3342663) (lf 3342663)))) (node (node (node (lf 2617434119) (lf 954852741669879836) (lf 2617434119) (lf 2617434119)) (node (lf 1417261) (lf 864783492532666408) (lf 1417261) (lf 1417261)) (node (lf 16040681615) (lf 101165472088100) (lf 16040681615) (lf 16040681615)) (node (lf 16175194287) (lf 135249863294996) (lf 16175194287) (lf 16175194287))) (node (node (lf 10671480967) (lf 14362632278) (lf 10671480967) (lf 10671480967)) (node (lf 3691421747) (lf 864790088797044788) (lf 3691421747) (lf 3691421747)) (node (lf 135804250415303) (lf 1130534361507938372) (lf 135804250415303) (lf 135804250415303)) (node (lf 1711431637323710524) (lf 11140464678) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 963857191877664914) (lf 4832280592) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 516139) (lf 139654083887216) (lf 516139) (lf 516139)) (node (lf 8523620447) (lf 129751499767816) (lf 8523620447) (lf 8523620447)) (node (lf 3178789) (lf 972868784883023908) (lf 3178789) (lf 3178789))) (node (node (lf 303139) (lf 864776895462899740) (lf 303139) (lf 303139)) (node (lf 106115624304824) (lf 891797947900542990) (lf 106115624304824) (lf 106115624304824)) (node (lf 7986815079) (lf 972854491231846412) (lf 7986815079) (lf 7986815079)) (node (lf 3211625) (lf 1153049056546455600) (lf 3211625) (lf 3211625)))) (node (node (node (lf 40134926016521) (lf 783720904101576748) (lf 40134926016521) (lf 40134926016521)) (node (lf 129753983303820) (lf 7084333445201925619756) (lf 129753983303820) (lf 129753983303820)) (node (lf 7583899665) (lf 135250333057060) (lf 7583899665) (lf 7583899665)) (node (lf 7584194609) (lf 9003056024455457079316) (lf 7584194609) (lf 7584194609))) (node (node (lf 10134659219) (lf 10200743952) (lf 10134659219) (lf 10134659219)) (node (lf 134702322573461) (lf 139650057355316) (lf 134702322573461) (lf 134702322573461)) (node (lf 53332287348761) (lf 1044953871208480856) (lf 53332287348761) (lf 53332287348761)) (node (lf 70927023611969) (lf 15838576688) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 10330573028832560988180) (lf 14362001424) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 2056363) (lf 1130512367248523272) (lf 2056363) (lf 2056363)) (node (lf 12987084341976450695256) (lf 828737101985349640) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 3506479) (lf 1044942872669356068) (lf 3506479) (lf 3506479))) (node (node (lf 88859811120685952352403462) (lf 92369580261406) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 97926681115941660810297348) (lf 828747553519894548) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16577781959) (lf 8560262104693537964044) (lf 16577781959) (lf 16577781959)) (node (lf 3187075) (lf 9445831945212029468728) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1335443) (lf 10939187216) (lf 9445840960107865620550) (lf 1335443)) (node (lf 26940786647049) (lf 963857187447865374) (lf 26940786647049) (lf 26940786647049)) (node (lf 40136939708425) (lf 11141341222) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040960235) (lf 882783596853886990) (lf 16040960235) (lf 16040960235))) (node (node (lf 13624254603) (lf 12080021539) (lf 13624254603) (lf 13624254603)) (node (lf 855780147877691534) (lf 954857684640301100) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 119311307530437) (lf 108862053597232) (lf 119311307530437) (lf 119311307530437)) (node (lf 13724904574675183108148) (lf 1098960780235407382) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 99516071190661) (lf 1144001175226662928) (lf 99516071190661) (lf 99516071190661)) (node (lf 93696104730989123407757334) (lf 1144019866924712000) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1810643) (lf 7969624018563054534664) (lf 1810643) (lf 1810643)) (node (lf 3178761) (lf 135253084520516) (lf 3178761) (lf 3178761))) (node (node (lf 253979) (lf 105563317338136) (lf 253979) (lf 253979)) (node (lf 4362592311) (lf 137998104920076) (lf 4362592311) (lf 4362592311)) (node (lf 1892547) (lf 8560181037701221892104) (lf 1892547) (lf 1892547)) (node (lf 3547567) (lf 7231952430489609371686) (lf 3547567) (lf 3547567)))) (node (node (node (lf 10000375941) (lf 89620398653464) (lf 10000375941) (lf 10000375941)) (node (lf 1044936279962468488) (lf 8855220874082240544808) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 57730333745161) (lf 15973179502) (lf 57730333745161) (lf 57730333745161)) (node (lf 130307833233580) (lf 675621310382129172) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 94567463469188) (lf 589891) (lf 94567463469188) (lf 94567463469188)) (node (lf 35737416605737) (lf 954858784151896110) (lf 35737416605737) (lf 35737416605737)) (node (lf 9003002017000365523092) (lf 1130531062167699512) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 139654554599654) (lf 11140382756) (lf 139654554599654) (lf 139654554599654))) (node (node (lf 47832447000599) (lf 810743593928343568) (lf 47832447000599) (lf 47832447000599)) (node (lf 101716973658265) (lf 17046683720) (lf 101716973658265) (lf 101716973658265)) (node (lf 6510321693) (lf 675614714117668872) (lf 6510321693) (lf 6510321693)) (node (lf 3490073) (lf 135255500439656) (lf 3490073) (lf 3490073))) (node (node (lf 8117414155484147122316) (lf 9371702679952213475356) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1144019871287591070) (lf 1130537656284774412) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 7852564549) (lf 9395535884) (lf 7852564549) (lf 7852564549)) (node (lf 3178841) (lf 1153022668266995760) (lf 3178841) (lf 3178841)))) (node (node (node (lf 10134560903) (lf 89620801306654) (lf 10134560903) (lf 10134560903)) (node (lf 26941055082509) (lf 92364077596712) (lf 26941055082509) (lf 26941055082509)) (node (lf 122059348295822) (lf 108862053597220) (lf 122059348295822) (lf 122059348295822)) (node (lf 17114718383) (lf 882786895388868628) (lf 17114718383) (lf 17114718383))) (node (node (lf 9346855575561) (lf 15033983072) (lf 9346855575561) (lf 9346855575561)) (node (lf 1089970077883973778) (lf 105565196386356) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 135804116066455) (lf 1153029267149291588) (lf 135804116066455) (lf 135804116066455)) (node (lf 14093889002892771967038) (lf 118758396592166) (lf 14093889002892771967038) (lf 14093889002892771967038))) (node (node (lf 1253401) (lf 954868679756480528) (lf 1253401) (lf 1253401)) (node (lf 1548467) (lf 698139315229851656) (lf 1548467) (lf 1548467)) (node (lf 8523603999) (lf 74770012209160) (lf 8523603999) (lf 8523603999)) (node (lf 3309861) (lf 1153012772662198308) (lf 3309861) (lf 3309861))) (node (node (lf 1368227) (lf 10469572636) (lf 1368227) (lf 1368227)) (node (lf 140750441922744) (lf 1130531059349127182) (lf 140750441922744) (lf 140750441922744)) (node (lf 7449927751) (lf 8560036924712169029644) (lf 7449927751) (lf 7449927751)) (node (lf 3244397) (lf 7969876246530466807864) (lf 3244397) (lf 3244397)))) (node (node (node (lf 79791760605864921497911300) (lf 94568939323436) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1433647) (lf 7084360466799689891884) (lf 1433647) (lf 1433647)) (node (lf 1513271053890682896) (lf 137999849750566) (lf 1513271053890682896) (lf 1513271053890682896)) (node (lf 141303419363565) (lf 101165136543766) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 14161436819) (lf 783712100156669968) (lf 14161436819) (lf 14161436819)) (node (lf 134702859460757) (lf 131948912115766) (lf 134702859460757) (lf 134702859460757)) (node (lf 48933972287513) (lf 1130534362850115672) (lf 48933972287513) (lf 48933972287513)) (node (lf 70926084087873) (lf 17180917808) (lf 70926084087873) (lf 70926084087873))) (node (node (lf 101715094462613) (lf 702645109585575960) (lf 101715094462613) (lf 101715094462613)) (node (lf 4362575917) (lf 1130531058946473992) (lf 4362575917) (lf 4362575917)) (node (lf 123709958095064) (lf 1044909887320358920) (lf 123709958095064) (lf 123709958095064)) (node (lf 3424565) (lf 1153030364848504868) (lf 3424565) (lf 3424565))) (node (node (lf 1035923583082487970) (lf 774706002158518302) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 116561454579844) (lf 972862741596012564) (lf 116561454579844) (lf 116561454579844)) (node (lf 1908841) (lf 9445399576558056931342) (lf 1908841) (lf 1908841)) (node (lf 3416479) (lf 9076689904751377694788) (lf 3416479) (lf 3416479)))))))
set_option maxRecDepth 524288 in
private def p28893 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x461e2f184cb081d46168ab804f0fb60204393c7c50e4d460e0c1805f012146062fb8063082d45fe01c9136a2fb171c30b50df83ae437a8bdc6a505b618f28b6c1d922d945e60ac800b011945de0ec8311043207d48868608a2eb1d9c399c7f10e6545ce2d4859d22e3136420b516f8016001c0a9516d8bb6015c0fa430b846e024a183c30b06be0c1a8b5c54d0ac215fa849c06f212545a608e85510975459e2b18582a2cb15b432986e4a13b0eec84e516387060e3453f415b82b6391c0b78f0482b705b40b98e4c82af056c0098156865f0cbc3575161a2c2458c76582231e0d458e113822f1d8545866aa8d4d044a351a8afcf4f1daa0bb472c515d9a6235641768d4687bf0e8c2ac83de93330ccc192832f13311abe4cb833515bd05960b28e4d1e0a058c742416582ca391c0b58e3c82cb05c40b28e7e8d5303dc09646418d3a279a31ec6af0b2a1aa22c9c6410b2618f28adc547015e0f84317826d0fd7200c3b8c7eb0ee14566232845d014603728abc5d90c0d12962528538a2ab026c05d51538d221a9a8a8c6910b9e1a9a0e9c36306ba159c0e9514f81a2008207dc0fb06120d1a102c3b9040945362c885930cc1452e295845ea2931e4c3ee51478bb6016c30391458e261f520f5c1d7005e09940f551438c3e18fa8a0c09b01b944fe2b48538a26f026c05f46c58d8e1c32360c6c10b3a1b1208ac115226d44f60ef85f9040944ee1d990a08b0f14742c351398ac615fc2c3c52108b916162c3851d0b091e461ad879f0f21203e18d880f0f071fd43c151378aa20f3a125c27504fa092c05e509f8772427a0dec1a1037944d62b3857ea267026c05e5131834e068405e4485890a1a62897c1e104960082883c04f220d44b681e8341025944ae18881f48e271c4c3d6840ca25300542d647ed8bce10361f2840c8fcf1f9c3f650d983064362893c36306ea09ca892c043025d448e0ef85f50b5944860fa911fa09e1c7a88ec0fd09a2123a88dc56308bd446602e90dca22f01fc3acc759222b1fe439051138fb21df63f8877ca2231814887c1f3221b413c3ea510b8fee1de2884c0ef1ba1441e1f2840d00fe1eb43fb871ea20b10f42118b76a207092414f4cc7998e0b9c603510180ba117a3ddc7f50f7543fe1f390fd807a100a87dc5ad0d921a4c29c50f98bd2184a87bc3a107910fd61f183f4a1eb0f9420450f38eae43c63fb87aca1df43bc8788ee104123b2a878c221042a3afa877cec11dea083c76b50ed83ae07aa875c05f011943a602e806308bd439e1c486d0a1cb17a430850e387c616d421783f48e5b1cb43ad50e18ac615fa86fc2e70b6e00cc0f647858b6a10cc3034337866e1d8c3fb8784a1bb092405080dca1b703bc0748db8818b15c41de86e88183030400480c487bf0f7c2bb47c9833e0ea409d81c487c30e3431786d487bf0f343e487cb0f3507460d181d0826f15943638705076e1ba2098c131001604da04ac3e106ba0f7a049c095000e024a86cc05f0125435e02183fe8f8f20243e3473d8fea1cf286ac3bb0dd5434e2e483fca1a3077c1198202a19f19b42ea8608a19b16dc0f550cb89ae105a864c5ef04050a56050829501b9431e2fb90b8a18b010c09950c387060f32860d03313c602bc4e250bf81ee0562375c6c70dd51e1e3f38786a17b17341fe4be5a17a181a3f1c7f70fc52f8e5f28be30a7142f685d87d68f531f143d450bb8ff21d6285cc6910d8542de17083468ec303e41bc47198e321d82052c1a701491f063f387c0a14f0bac578474da14e1d3285ac643054942ce36382050bea17e437550b18bf2080a857c1df040942b607b8152a06b153c81a50ab81b60a92854c39b0375429e40587c6824f049c08a8020a14b04440908020a147036c850c249054906ee2a881baa13f15bc0d180db03a54276363856d0cbe1ba284dc1df0bf60812396c7f10e5942664d6834114e942460d090908fbf1fc43ef50978d221a9284ac7f90f45424e2fd82028f7b1f2c3de5091872a06f2847c7a90f8a1d7a846c77f0fea1d12845c14b032d42263d187f90fad421e3bf87f51001421612482a0a10717ac30850818b8e1a9c2ce86108c37164435f46198c32164430d507f8e362012838c0a70c4a41c283ec5f10d7d41ee0398d4aa0cb0e2c832507990121fea83bc39307ad41d61a083d6a0770cf481d42a986de0aa2839c1e103c60de2838c24904f141be82f83caa0db1e5c3a1c7ff0e8541ae82f83c8a0d30e5c139506787d60fb429c44cd89021332832c54b0c561b52831c249072e0de2830c19d0a9606b282fc7fd0f2d41761cc905b82360f3a82cc3a1073e2ac282bc54b0da541560918198a0a7173c20150518eae413e3fb87628f3b204c1e4871d8e3a1e723e6c7130f9a163a3bac7eb0ee941361dd83b30e151dce4058772a09703dc01050498346074a823c48309751ff63ff87fca08b067c16783a3079a071c821c7952083202c3a6503f90221d563e587549013202c404503d867640ee1c883d6a0730e5c13a50379012202c3ca5035873606f23a4c3a10702067415683cd01561e6c0d7871b8e361d2239ac7430ffe1cd2819d033154602b449e5033815602c44b941bb834204740dd43d18b46166c0d181d102961b0a1e7c1a103750d3e1e8834f079d40c60cf855907460712817c32b073e0f3a816c44308b9) (ReplayFast.packedGroup 6 0x17c91f9239030603f28c5c5270a5e117a07ec7b308c217a48c5815901fa469291fc05f064208ec890923d9d96108c76352398642017c91c87b324773b242108ec6a47308ec8908f78a46f1fb42f38281245d48d63838094a467159c824515b8a9e06e27bcd15b1ef2108c7c052318fda179c1408211245f1edc3b581f2a42f1a0430c520da41a3d9c1088f58a41b08641158f52a3eb43842b19222a3d317d41004f75a3d23de420c8f74a3d310b42108f72a37b10343d887b908fe15cc28a51a58c22144c28a91bd0b8e153425f518b8d02144c28a91878a9a459a8c2c56f077a41228bcc053216719ac85951778b8a18428adc43908423dea890c5fb082d1ece2f684168a0f176420687b321e21f043ea850722ae12442d78402a22343842b1921681f703dc07d50cf8bf21afa866c06522f142ce2ed9176901710ac8c247ff842e44823fcc5db22211fd62ed90ce8fe3176c90647d3871a456a3e8c1df21651f3e02491f48f9719a48f447c5809a46923e1c05b230d0cbe1e0832e8f3f075c86641ad833a06b20e1c19f0385071e0cf81c683d3075c0f441e783ae079a0f6c1d703d906be0ce81ae836306740d841ab833a06aa1f9c3e307e50fe61f183f8838b067c0e241f783b207da207c3e5081d07ce0ec81f288230f9420847938866462a3a5c79f0e951cfe3e5873e8e2f1e4c38b47298f261ca23dac7c50f691dfe3fa877e8e2b1ffc38a451b9016146a3c0c80b0f011ee63f887b88e571fe4395458f8fa6163a3c7c7d10b1d1e363e7858e8a371f0c28d435b8f1e0d6a3c5c78d06b51c563c5835a800b1c5400247178e2e00128c9c5cb232544ae0d0912aa45b153c89a522b8a1245aa8b9c06d22e50c2e0c6830aa34f016c8d3518187d24602102c1df04091216364848483d716f40f5511d87da44728b2c6c722c91fb602d87eca1bf089486f50d787ce435a83bc3b320ed42f61f390bca1a70f9c869429580ce0a5281ac1a1206904060d281008d331b2434c425583c20952372c6c70dc91b9e36386e68dd31b1c374420183be08020ffc1df03fd06de0d081b6837306840dc41bf834206fa0fec1df03f90ffe1f383fe8c471b2c311441787d2105a16fc1e305bd123e1f6848e839f068c0e741d5834607520e6c1a30399415e1c7905688030f9c20043fd87ce0ff2914c06b216147b62b691ec88cb17dc23250d180d64342062c6c70189426e037909aa44f0d241c8834a881317641f291990811489624184e0a18f0514010478588661e1217bc4df218d09f617b837884ef09dc1b0827ca44714842315221807a0fa42e78400a43f195c343518b806a462a90ec0190175444610a9110a4370fa426b9180a433147490bc52108bd48562e691be840701840ef85f50405484e1708132a21f018411890b08ed71e4c3b550cf842a07648678283221d44460ec82830cda4442908d10d0c09483e01e9182a28b17648a24785806a1e14844918a866f086419b520d843202148868606a417465c30252098a5e13aa903c1df0bf207fa858c1df2161462e1f185b5231547de83683c6a1730f948fb44b18bf242e2252c4b1094948160ec828b03e50fde1f183f6a40716cc30341f583b207d2900c06b227947fe2e59096a3fb176420651fb804e05bc04051f981a600828fbc4c7081d46560ec9194a3eb176c8d251f38b6a17543368604a3671a442e791b2a3e342248ab51498e52452430251efa2921ca28f6c65f21a947ae0c384c0a2e3447c03d47f780da45c2251c4a30a71116622c853888cb0fa403684df082d1186230852908c91cbe3fb872e8fcb1fc43f251e984c616ec22891c68ec71d8c16851e58bce016c0ec828323c9479e0c484c0a3cb18740f991e38c8e47863b587930fd1477e2e491a8a3bb1c048edc5650b0546a625691a88f13202c3c4835aa3b317b48de51d7876e1c0c1ee51d5872e0c228d2c1d9042646928e9c5630af947462e2861f0cfa18ea205c3e508151efe0c487ad80760232282c7ad0fee1efc28251a380b6468c8d3509383be424a8e7c17d012143260ef90c8898300ec04544bd897a147c26051cd85d623c28d1d1a30ed5472e1c9827288070f9c201512b8aa206e2885c52f0a5213823d1c7a30ff2016c8954763a2161d8a8e4c5ef046a46d239bc7f70e6d46fe1f391be85e70be41798378810b076404251c78c3a18c28e2c2fd0261470e34a86bea2e317b41f49170a30f0f9418b9187234e1c4e38987b4a3830fa42e291bf808210028dec5c90c2146768ce87aca1970fa42f590caa377162488351b983be080a3f7c7f70fdd46de2f691b58b92185a001c003019546ce25a82fd0d5544ae3d787ec810b179489540838106000404251a987ce46a28d8c5e7220d46be8c88636a35b1d0c3a75115a22a1e8a8d5c1b3026946a60218402a34f07642f381f4a1a317bc868512183b2059c18791210105469614081f2a3471e4c3db87eca3430f942f184c5081d467e1de857103a11f763ee876a866f0c3c175833722d946763fb871f0101466e36086c30be204da389c7c50ed1135638987a089a313542688538a333181c8cbd0f10fa9465614181f2a32718e48c8c5a30d4943f61f185bf09260fda274c3e921f9139e273852709d1463e1218a66a31b120c272518b892a0fda8c4c5cf095643fa829c3e720a51f763c987dd0c05)) (q (ReplayFast.packedGroup 6 0x3a4419b809301fa0cdc3ee81f700aa0184890823102d63b1a3c2c117020105ae76587f50f0a3b0c0b58ec88feb3b2c4d184c70f0a3b2226ac03122f10156030912100aa024401e803909a9015603091211d3201541038b3483ef380c75f87f5066e03f43ee8e7d0fda1edc3b585e700aa07dc7b98a0c930716fc1fb41f79346260c0a081f705023b023fac7f524863b1a506ca0d143604ec57e4a0d827e04f45064989827e103a3face0301fa1f743fa8ac1066e380487789889c031fd43ee8e00966f2cdc3024e01840e48fa4c1cf73130526264c48a63027e293a3fac0fd0fba018c92687f4927f0a040f947dd866e38743ee8e1b00c2448470f924b007a08d404847dd81fa3874700893f066e1f74921918b1c3d1f769258e25248e018c8c0924d0bb600f48c48e2b1c4e024471483170cd6081c2d987dd22d93a4611a8092800b00140654e1d866e024c07e8e1d1d220cdc49f8e931d9703a47604e939cfa08dc92d918923be0c1c7618e411d263b4274dc5290b053a4e0b191cc9d2348f470ec0630f66105c2c88dd92491033607480cc9bb300f4200496b8bd6185a49fd23b00c61ecc8d243379c0625ac70e83371bb200e407e8e9b031a24fc7638e911d863afc7498e229d2306347488ec69d3700e47638e9b00c2015404782071d963b042ec8679081a43c43ea924f0c0a2cdc7624e9b831a3dd274ac395079d3a4e1088ec09d23015474a8e9124623a4a59bc5af08012cd674d8e930bb219e420691970c1125ae7018e1d066e03f44b54ac19d22014c74c8e9b1d26085491b496b88c244447b9896b1eaa03248298ac1166a195c23c8b369eab414c50d4e23861e468a70ec33701fa018c8c087b322424934711818d1eaa380470e8e2b1c4a386c713805721653d5685f8ec29d3f118c74ec09f01793a5e16c81009c4703f419b8e2300c6493489087b30feb3a5c0288ecb1d7e3b3c3fa8ec09d2f3a6c7488e9d24823a4a711ce9f1c450cde19b8e969c7f1a043084337866e380a49fc23500c2023a19bc337127e062491d493f9eaa38fc2e491c9031a4624183833708c217a430886571c823b0c75f8ed11d820bac0748281127d3d5619b923c9c7f0cdc6ec80391eb23de219bc0fd00c646043d99121066e06248d2433782be46940c69189066e38fa750d20d1ee23d5410a8f609c7f0c1c74a8e911c7e3a8456c4dd99b7e376474b8ec5089a3dec4b34e979d2e496e76384191d893a5e03187b32491001639980049b7b14a42bf44d59b7a3a6c74c8e970bb2015401884d522f149563dc87a49d3f38048c08e2b09922ce26eccdd924b6495271fce3f1d2a0bac74f525b831206348c48f7b24b50cde7658e411d863b4419b8ebea4b70c1c4a78ec31c820bac768525988020ffc2e784ba8c171f54304c60b0b12182292bc567039d49567bd92531bb203f44b5c96b20a73b1c76484c71cf93dd675f8ec320a63dd48d18ec6a0a70c3c73e44b5896a414a929c03d00c6105c2c88400a48b2ce40a08b00a487018c3d94dd99bb2462e01e8f58a2eb15c40ea4dd99bb2018c91e4dd99bb248f262fcc5f18c214e26eccdd901fa46048909175031a46928c1ca11064a282a8bacec31d7e3a845298f7584323b2a7b9c56f039d37667bd923d040e105c89085d3047606346ec4ea1861e0c447504e21889a0fd207ec0fd22e918562e2867d0c29141e02f815881fb388402f85070f6603f401d8039007a3dca710c05f0a0e1ecc07e803d00163dd40c181589c3f388420c8e1ea2eb017c07e910d801605627b9c1831ee63dee70180e31b7d3dce4b592192316444425c896d12d213bc764450781fa002c02f815900be3dcc0c081830a0e3b0a7b9c05f01fa002c04481589edf42249274f6da21a493a58acb151ef610bc7b94affa49e16d401a87d7212a0fda07ec0fd00be491402f8aff0f6603f41038235046e3d5470e8f611ede014c91b84191eda3d662e484009bb3460c8ba8f5900a60a040f987670e66032c04c8dd90872375a57fc05f15fe490a928c0530502176c0f9524f8b6a1812926c5f3082d492e71284231c414926765842f1d89491e712842f1c3d490e07e805f248649147bc82071d8608c491f524581220604761524380be105c89085f3234a3b047018ecb1d7e3b3c920c0530fe9469676584391d9145d671184391c493d667ab84391eb10336029828103e645d40664f8b8cf219c47c551839eca10e47b35179889a438a58ac42308323dda07ec32100be03f4048918302fa3b2428387b308c2486491d918b222217a48bc86151d821a0476a80950aea0f1458a51799c823b2419085c90b8e3b1425c83071da212541758ae08a0f3b2476584390a0e3b1c8bc92291d8208ac8d2517988723afc10c8a668a0f3b2c21c917881fb017c10380fd0a0e08d43d9923f9c063b1c75f8ec1245f015491b51bda45e1fb2283c05f0a0e2bfe0c1808c95c7173420047859c063b2c7638ec100aa176433c91bc8a0f03f402f85070f09269657f89a5064e2b8a91cc6790cee3e228d2c5d90cf218243ea90f1081a43d402a8e23098a38aa3c2cec902b203dc7208171134d141e8d2820702be05f47648e031d963b1c72080550bb21e142068ec521e2141c3ea860908f225ba8d2c05f22f3105c23291210be6380c85fcecb1d7e3b4c8bc8ece81fb017c91c8183217e) (ReplayFast.packedGroup 6 0xf2a441c1a5034e22044418020a6834d041108215189d4d066338209191533460d281a7268200849a28cd1268f1664200534586c60dd413c8c6b176a097c2268880a6830d8c1ba8279176a4d0463553438bb2441a9a0c3e719a2097c2268882a67f08848d2879ea67b113c2258ba4a34309845ca4505898a14148d0533b816206ba99cc4fb12dd4cde2e685cb096d4cd637e853d20de1b52999c14f02a20082355c59d0b221aaa0e7c56b0296073a998c56b02960742997c52f0a5213923a6c1c704df1d342bb426b84de0d4c13552098ad24824233532d871602ac0d74d87883210c46c3532b8b22166c994c63f0d0d4c9e08d8306a6430dfc15693209eb735947c4821b1eb50a9e03484ea85470a9c1b482a2823b047489552a187324a82992c65f0e1d4c8e0348416a643091c136531b8e02195498d531f95ca0c8c580531d8dda459a98dc3bb0dd141762a7905ca06f40dc36e53198206456a98bc0c723e94c563838584a627091c15787d2a6231a74178530f89160402986c3b320e94c2e01d808ea613147c27243db87220cf41ed530780ce07f2982d09308c14bbe9778800a6070ec42af86dea60315942c052a1823606da3bfc38b25421a743a588070efd4bfe2a386d4a5fb153c870527b848e49ea97dc1f9069142d62a790b4a3b701ac85640f98d2a03e285ac70523b51dbe06390b48edb1e243b6826885df0e1416b832503ca0bbc3b7826ea5f3153c8b3529b8a9a4a6a97bc77305214bd623284608eff18bc2a386d687c3151c1f0476f8efe1dba979c69d210d4bc62b08582a5df1eec24e52ed8c6a18cc2d652eb874a1b72974c3890d3a1b4a973c2d906014b963768584a5c7191436f52e18b0a15fc2b2870aa5bf173420152dda0d61b4a96dd05f0da94b5e2a792d6a5b31c042c252d7a06a0f3c01f80b7021a008296ac2d7210f0e2484386d28cb3173c20041ff83fe426c32c8460a5a717d40ff52d18a9e0f3a967c06705494b3632b82a0a597121c08052c9841a3e5a963c341010e065a962c393254d4b0e24184e2a583104c2d652bf8ac214342c052bd8a1a438295dc50f21c14ae62a7870722cd4ade1d886dd256b40fc0e34b538d6a2d4a959c1050359421e84382f0a5630c24957c36f04e94ab61b48274a5570edc38283dca55304a41e752a787660f72250c4a10a714a962a78e94a5471ad436e529b8ac24a6a950c3850a8202c408581b0a53f15342c0529d8682025294dc5090b011ef63de8810a5331d0c39d529784e64a561268636a527010c57152918b961a9c2d18636a12312bc31e4ea58a9e42426b6c54f037934f67528d6d00b6016469e4d6d9d4a35b402b8d429d4b012c026804f1d494a3e2e19230a51b0874943528b8092039403d528982da484c3ac8082a50f00dc325908f21f9412e032904aa50b03c40415283a46203ac88b40f981f20b7a940c0671d2149fe01480eb222e49ba93ec56b03a138ae07680828f17176c0268f5503ea0b5c1d382910eea1e2a4c1c5db0b6e19e430247a388e61e8a3e7c49913050a260338e2a850f16dc01485db00921c8438f90bb209e1e7c0f687cf1eaa07d416b8385050e0a2493dc7890eda09b2888c027086a444293cc2e703cd1e8e3d183f4a4ef087c2e082ed00f61d640f64f6d8b863db219cc3c5067146ae01f91aaa4eb01ac8dc52738cf21822938c04107fd49be2db9230a33301fc3939198a4db1764215802924d716dc8a452698b6e175433691a52461499e26c9120a4cb00942ea80ed0cd645268a4807e89a7134c2678538a4c712b486b47dd8baa1f72930c5c32221497e2e190ed04ae44da25ac0430969497612f82d0a4ab1704918445988aa11628cac5e12329492623e87b90e45192e17492488c93171c308458b8c92162c325524b8b860fd2924c5c103d938862e18e20a48f177c01280ed220d490688f81f2a47f17bc30b523d8bf6080291dc67908461812875c18321d548de1cc81b6927f014c828893ea1130fd48448604a46300bc12f90eca42700d4906c2e703d9482e02b830f03e9468e01b841d234607b2889c2d1222618228f8c51d09c947a62f68616a3a7051c08051cd80be060404850c980c243228d2d0bb0fae18128d1d0bb0fae455a8ccc7db0c1144fe241913ea32f149c2bf5179806e170c88882e722db1eac38c81eca22312541fb50e383ee1d5a85cc221086642e271fc5e91c7d42fe12f893ca173170c876908f07ed42ce1c983d720a70da413c4be5a1be16dc5f24f7ba17607b27bcc063011d3dd601e808e9ee300dc2db86050fae42ec8768f6f84ae45fa7b6c03707ee07b424892128fdb176c3f64e299c52426a7aac5db043607ca765c04d043647ea74cc5e700b60a0c8de44ef92ee25e427789749d2716d48f884d4966f1764211840d21e21f5459b4e91853639f62fa90ae9c570a6c8f44e2981b6055a713cf6f09a912a624686950201128e25484a29c4b016485c4b3584e2188459a4e1f84a216b270ec1010041386e296853708bd380e20284609c03166c31b4b35813a095257ec337249d2b062a690e08c2b17a430a460b842a182a50dc44b21c52836871925508f9268e90c91d28feb153425c47eda4a219e47b6460ba4a219e4827860a8fbb1034335920a866f1f540fbd0f10fd905ae2ec840d0b6a466207ec5712091015670181f7066e))) (q (q (ReplayFast.packedGroup 6 0xf6436d8b8316e62dbc5c5842d089a0f145bc8b1f21962e2236dc36b0a5a1ba4078935507de432c2188cb519be33741e286db12c90fbe21d84311995096e9a98b5884b309cc2c941c98152308c441836306d607245ac8b8316e62dbc338844d165e1a0c5c583d9078a2c4a0e4cc23034602a40d2837506c609cc5ec81c9172609640af815284b34a1439090bb18562d7460d41c995362e4c12f8bd901e231bc62b8c0f18b619c40b3844d24924a12054c8830b8a069c0d283e924de077c0108c230a6e0dd41b181a10a5a0dc4021827308c60fbc07880a904b61fa45ec8301039211940ca82591066097c6318c1718de2fbc391867126a21ee44bf80b108f907261b1837106024484296836b0a661bac2728139039120ce0d089c1150226440828bff02e62fda12cc36306e20c045ca8b8f174205b417389948393068c063819b034224544818935129e25c44ab838705ae0ec42af825903911fa611990928e2b25ac272425b834e06941f481df0042010c2fd852d06d6432c375825b0466185a12dc1a3018e066c1b181a106e20c0448a8903126a253c4b88957070e0b5c1d8855f038e09663a7871504b2096c5ca40a99846220c937836306ea069c0d2827307de03c489084c307d2077c0108043004617ec0548b95171e10ec10f8bad21961fdc5e08b91009603d40b08bb524ee1c7c5de873722fa050c1198313174102a621d909b015242fc63740a984fe069c0d283e903be008402185c5004617ec0d0852d06d619c449e825f18c62fbc86587f70dd631dc607804b01ea02a436d8c7b0e2f1a0c30840a9906e162c48488330fd202a438b43ef834e06941f481df0042010c1f7802316b22e0c9ac80ef0ce2097c5af91b697131b6c5c44b5f96be0d8c1b8820704662dbc180927905ce1d6c542877d0d060b541e28b8aa6ff01fc88f9194a6fb0b8431e526fa4de14dc1ba852d06d6069c0d1935f05420374231525d98b619c492e537b886232028b8c04d22e246529afc8830b8a0dd41b1934f8c3e19f4139863aa4df181c611837506c62ec45be8c8b01d6084c1398c67047a097c490526d84be319a748c02500562e92282c4950a09252e4a5893b12660ac44b0493b855a0aec49d494b925e252c162894299a3177c8834bd9843e08a462b472d8b36184205ac72d01692d7610f928e8c0f220c5ae861f0c0e0dd41b18b650b9a09cc31f4b65887a10bc5b94b5d8c0e308c0d381a3087a2d645c18b650cda097c110926f01de1d6c3be8cd105a22d7413f80dc96d333f48f98cca8c0f308c5b0822d0c0e03c45ec8bad0cf249b45ca85b700524d7c39387db0c0a17542eb8bb916d2135c9264c1582aa304a5eccc2316c203c4303934f1d22306c60a8bd89d2308b429b852d0a4a14cc62f927f24d201340248ced190a3a445eb4bd9845a49fc934804919fa116c5ec4e2b8fae425426a4c15845a49bc93f92690ebe012402587271c56057c0aa8c1508b62f0a9afd28500fe057c025815517214d3e012935ea4db2e545d491c5809e49b2889c07f009e30ba87ec5370a5a1172678c05b0ff12ff6110926e8d53135c25846079846181c3548b5916ca088493790bb0fae2d945f3c22124e51aa66158c23045a06845f38b950b6e00a493987d70fb642ec39381ed250a0b840af816902de2e445c780430d512f9e5f3822d17fa305e0d281a31c56057c0b4934e97cf08b493790bb27012da61168bc118ee49fc934804f0092344c678845b17cd181e3038c22881f013c20746078c0e08b45b48bfd8e4e1f6c9394b698c0e08b49bd8b69212a4e025b4c22d005616d41f7879307ee43f42488c27182e03ac715807f02be2da402681a1192a47145f94b69982e03ac03f804f1c5605a40af81a5034e077c5b48bfd008a4df25b4c1a103462da260bc1a1171e2ef417e813102be05fc040804b17212da68ed813105fa305a303cb590c0e08845b246078c0e174c2ea85db17062da4857928104fe2d745b280e104be19e488946078b6a181c3eb90bb26fd4dee115937b27031f5c939537b845642ec33c86090fb61c9c9bd8b5926ff4a3c5b2537d87d200829bdc17325094de630f912282ab06940d184d902a94dde2eb8606a6eb0bb445053738a6e14b42f485ed08b94dc62cd863ea6df1bcc57b536d8b8a4dae33e86108f6b469c3b487b508214da62e4923e8ccb199430148839106308a9b3c0ef089a24da9b2c18d01254d7e11693429107220c61d4bb58096058403d488386c60dd413c888326be2ed45b0535d89560c225dacbb5007a30ac99ec26326b92ed65ac803d176a4cf29afd35f17254d8e02786730b6208b421585d922914d8621e845b19cd4d7e075826306c60dd413c844f126d4d762288aa2a67b4cf4551511587ea445403f47e18fc21ea41fa535ba1761dea9accc5b007a2d929abd16f18254d562188cd4a6a710c45d25351834a068c0af8161269f054c607534d8ab21d328d0c5ef215d334614280e105a132a62f7820098d70fa42334bb598d646845da4c6b84be098c6354be397c60a141408c9097c714dc29685250a662f341418be291070d8c1ba827919a232a45ce8c5304ca220a9a3cc8105022f52668ccd106c60dd413c9346a6972e641048b94a68f4d1c1318883889e220a9a3c1a5034e2e541308883267a0f9c9a38020a693106445b53458746) (ReplayFast.packedGroup 6 0x2e64642924719211f0e26a80a915fa019c5bc871716e62df4032804711da176c5c18e91004a009c5ce8ba917221f0c5dc8b8f19e21ffc2d98ba123662ef25c1c5db0152011c47684d500fe1c7c8278f5517060a0c8838c9e970713542ed88ed220e33b25bec0a9008e23b46528bb119163414012937e96f302a457e80670e2e23b45ec8b79194a339c5d88c8b004a07225bcc4d515fa2de45ec8c3b0c3e23b45be85d9220e3a442e6863696fb135438b80a9008e23b464f867916f91f0e5d88b9117322f0421587c296f32de40128b9296f3135447680a9008e1c5c57e80670cc62df45bc8ca5084a07246454b7d99ce2ea4012843d23312de62ec842b11da13548834b73884a10f46734afd9c361c5e054807109aa01bc11e8b788a0b322c64891f31901135661d87170a0a1352425c5c50c2d1c5e1038afc8e2b17145be46dba59e42c226ac4d516c1141660d8227186d135626a884b18451356103852d0a66333c0af8187031a0604684871503be42c45b984e50db6448426a8c0b185e30cc5f68c2b188e016428246db831a14b40c085332162139429b92430db51c566678181031a081c29685330e2e2e0c2e2871524851c5e38b8b829a13081c02e806100c62e0c29685370c2a119a667cccf19ef001c01c80a899c717148f4463b834a069c31d4ccf840e024429b852d21d1332629b852d21d202a2633c37506c6068413a80c0982f107c2064c0f834a069c0ef806f004130062e1803717ff445c8764bf7841a01fa5f1c20d087a176c9354bdd8abe071a5ecc42526c12eb6132820d14692e962a5838f0da92e5682183ca971b01bc91e4b8b887a16dc1139264971340cc4834b83a682308a5bcc8ed12592d6629b852d08c528365fe89b7a6b60b42498c425248d23f62278aa28ec70a0c3b1919491db02a46118b9301c203ac5e3805d16c1220e01b85c3136e4a3a26ac88309aa10742198ce29107332466784271995135626a8ce68c77165c2cc802089ab106c67b40a9815218ec0ef8b7318460dd40d2836303420dc40d38b9301de220c1038235046209cc26a83e9004200ec044830116be28342178b5917f623f44768105126128366678c6704be4d9a26ac4d5199e319c673844d0062097c2e190ed083226de84783f489ab14dc29685250a6619e44db8a0d09aa389c3d585d90e322ff462f4a0d9992316c2ec8bfd0b6e46924dbc423085e3322441cc23141a220c31d80a903be2dcc4db85f50c2a08045c9837506c609cc5bc8b8309aa1eac38c8bfd18352e0e5ac8b8914652de633c842f0cae2d645c48a36941b220c31d80a903be2dcc4db861518462e4c1ba8363199e11341398c6704be2a8a4dbc0a90c76077c5b98c23034a06845c189b7040e08c45068b9517622ee45d28ba1006e16dc21791f30fae425485d83f703da437c24882e1171e00ec09a4a0d984602a431d8b8306c60dd413980ef03be2dcc29b81a10a5a069c0d18b5f08c6037413f8b8b26ce10bc93649b7984602a431d8b83141a077c5b9837506c609cc5bc8023007643f491e827f136e03bc9b38b8b999e316c66a8b8924ba4d6c5fe49b797622e9421789b69713333c1108c5a96f314dc0d2852d034e008457fc3e908b928360ef8b7316b22834217926d176128360ef8b7316b206940d38a8116f20fa40108023007626dc077825f089a319c7c58a0c936f06845ca8bb117722e3c2e182210cf2175457f91f30fae42ec0f6810b136d2e0e054863b1106171411a923e96b32d645d24b7d8d06184a425cc1b043a309a31dc37506d6069c0d1884b0c760a8406e4afd8b8a4dcc30b463b909618ec57e4b798a6e14b429285331752097c62f4b6f983e0a0c61f4afd88b630ba425c36306ea09cc0548c2311062bf44258be323a22dbc5bc8bfd0ebe1ea458f84d5268d2de65ee828119152dbe62782811795212e57e836b06ea0a7c1b1827303422dbc43b884b0162224a5b7cc2315fa03bc1b58375053e0d8c13980a911062dcc5b78b79125e097c62d842f18cd2de629b852d16b92dce0d281a707ce00f40104b6f98462bf4077837506c609cc5b74b5da3a2118a57ec3750c760d8c13980a91846220c29b81a50a5a069c5d48b99171a2e541f4820908c62d74010803d174a2bf48e887ed17612d761b58375053e308c5cc8b8d01d20a0440e4afd974a47442178bb08c7718ec202836306ea09cc0548c2311062bf487e935f16ba2dcc2118419199d2dce0778b6f83422d7e4b38903016224d247dc8fb125602c44904b5d834a069c01e802116ba21fc12f8c1a96bb0d8c1b8842308424b7c6338cf7095612b412f8d0918020c24176887895fb2e645ca820915f90cde19b898295fb2bf45d28b1f8b9a376257ec5e708323a645dc91d1176219e457e463b86c60dd41398c2311060f9c2cb85a50c76198c58f8ba517324d2c20c85e71d322ee48e88afd17612d6612f8c5a963f0f9c615844d26912c4e1ba836b034e068c06e845b05412a0620290fc8c0f0ba451741c9842646c2054c8831846181c05481c91383171441990fc92cb0cfc11c48378b8a20ce33e90e48e2f081c29b852d0db7185422e425b8bde184a0e4cbb116fa339c078804f084a0094633821f23764a0a054c607186e220c1ba83630b8a4d3c93787e91106171493785fb0e2e02a40e4852d04b6308c1b1836b0dd2)) (q (ReplayFast.packedGroup 6 0x1b9a062c65301890d7e1b7835f04e91f0e1cb92af06051eae2a581ae8f4b019c89e440f881e118a3c9c0ad035d103e8a0806908b90d6e1db8b1686b30ef48ba428d86b20e7c14683c6861b0e7c1568247078e0d6c146c30d05190d562e59378863f00ac2da880b0bb216d48ab802b0fae1f5484a90f107ee13cc207431d863e0d5418e4205840a07423c5c04d1ea91e1e84a90bb1ed91cde01b85c307ed1c963928737045a086c71647379c62084c71747259a5234ac10a8d2c8e3304f409f8a108d53290415c8a5c8aeb135c360452d8b9646ba282c2ed03d9135602d87dc87df48440f9437180ca05721b1c06501b9069e2e18037034d0a6e046808f031a08ea023c04719ee44c4664428780b60a1a0d3c7cf05da45b2023c04716c1055601b85c321d9011e61d8155106e43f40aa8c3b0a6e14b402380a900d20fbc231414380d22c4a023c047187648541f48143181e308c1ba81a506d6069c14d806908b64dec9aa802105420a0c44b429b987605542f685c526d62d62023c29b02860fa4607804716260fa40a18c0f06c601340248bcc86c70fa40a18c0f18460d8c0aa8c3b238213541b8867d02aa30ec2f69176808f0d8c0aa8c3b23820fa40a18c0f18461354023837107df17b49b6437181e20dc40d081a718de33543ff8c0086e306840d386710ffe1d8c6278c0119010d8e61d81550a6e14b4054836300d2449c5ae436389aa308c1b180a911da011c61d81550b8a2ea4012807f0e3e413c70d8067190a46544198cec86c72a0461d883702a90ce600b91288287308c0a1829b987627040aa42878bce46f20a1c007015201040aa8c3b06ea0dac2f6814303de0a1c86587f726da0a8414d843118550a6e0f78b6f188e302c18b8ab0850f01342f6803f0082008c0068007001e30ec2e284d507de0a1c14d8bef01e201fc600871f04ae413c8ca91d118090a6e02083ef009a008c26a8c3b05361c8438f9095209e465407883392222318c67e8c0104ae474219ccc3b0b8620dc637429b81e201fa143c3ef009a135461d8bfb18b6332c14380f123f645c493b871f19aa3364827861f0b5a1a4466e85e50f8a116c5ea414381e230ec0aa80070152029c01f8143183e0a6c020802309aa14143f4871902de020c3908725212a42ec3c38339196a498462b4339800e02a4020803f06c60dc418085330a4a12e40118c3b0672316c24a87cf18e615d434192908aeb0d8c296836b0a4a0f642be8c7b078a15d4590433989aa30ec17386a924f2192c12b8cd90e520ce466f47298d06464a38ccccb18c632ec38bc5c325111aa62e192128c17182c47881071201182e085810911d5141600380a9007e2fb2206c7ab0e52020a14dc5ed000e171429b83630a5a0dac1b890cb26da0a6c37584630602031c07881a3034225c44818915129e157c1d88387038e1d3c3a181af035614fc2a2810512da25a428788f2828710c40a1429b846647a20a1c007015200fc0208bfb19020a1c0788142850f05bc1438cca8287001c054804118b600fc5fd8155004613541f787b3098617b486587f719ba304c0258bb501ea49dc38f8cd90e6e45f40a18233062632d20aac07118761c5c0aa921516ca30da143c15f02c230520aac155186d066e072807e82ab0a6c38b84d5081a182c0038041007e05540cd8c230cf20a1c22d85050b6a1e2c8f9924f18de30142eb92891a26330c89e827f0d521e943d5877d0e521c64169808303da0f040af90b68d5347cc3e787931a1e1aa45b4478b800e068c3eb87db212a42ec39383f700fe020c025815f0f1645bc5f5478b8f164d42282c1a318b62fec2db8cd50baa18143ed872701062ed40af9356850f19e4020819b007e0fa426a8c3b0a0a316c5fd8bd50b6e012403f87210e4e42ec3ed81ed0c0a0bb42eb85d519b233741438cd48a0b19e4020819b007e0fa426a8c3b03421f0c060825713061c8439390bb0fb61e7c8f9924f17de175c3e78504930701fc0248bc68f87068c3d5872900fe020c024804b02be45bc5e1478b821207b2282cc6f18ee31cc143c61f0d22172c891419b89aa068407880e719362f4422d8cad0baa19ac92787d721762dcc06041558c16001c14d815501e2039c5898bd082ab1c5c305803f000e103414d84d5033601fc041804d0096057c5f98c1102aa05bc643419b8e2e182c01f8041001a103414d80a709aa1c9c3ed87c3050e01340cd42878e4e1f6c390909507d2135461d8c7d190214145f986790c3e17cc3e7924f192a175c2e58c970d2216b20cdc5b709aa1c8485d81ed0f3e0e1439387db0e3e413c0cd898317c63d543358247050e1e2a3e1cc5b18a6313c2da86790bb61812305d1310e2d103614d83e90e2e13540d081a70002008c01487c3181e03c433c80c304ae313c3b18c6f0c16116c5e5429b8e2e30ec87e840d053600ac014921518b50a6e14d84d501e22bf4390911295fb03c426a8537034214b42928533034e42ec06182570f3e2bf462f429b96f2001c26a8257053642ec3cf8c1a85370a6c3d791fd185d0a6e0d381a3009e01340248c8517ae0a6c06e4b7983420302206c40d193d2dce26a82570f3e314a206c04f0342069c2068023017910362ec84d50342314c06082570f3e43cc2064afd89aa4d0a3ffc25701851f0e0148c528e2f1354054871715fa019c5bc8b730f86) (ReplayFast.packedGroup 6 0x119422e52afa0be415a954c44b16f14a8e2fb86bea3830ed481d4f97844a3e5a710d1c11e0e388410d8d4ca5331c0c3745291a382353476c821b1e0d481e2f49206a50b41b41e551b3a53205ea7b3c54525093d4e8a08007226535fe6538039236505260a48f729abf357c7b392c91afd357e6af821b044e3d4a944c54507024a1608381aca50703c46a6527f80ba018414f4d698cba46e414f4d5f9abe083c6b452798806010413951bd872e46f293bc5f50cc107f600881fc8a5314a4937c0b7014949b61c78792a4d7195c15152699eaa3dca933c38f20c1499611d868301294986976925d99ce16b26a2c6b5027e351285cc3b10abe42e498152518cbe1b6c8f6503f876240fa925c73d02f1492605e8272a48f07440329048a47f0e5c09280b9036d48f60458ca7007606da91dc7fb2443202448152139dae381c1458ef8994f00e4045422b845e2dc41158b7e845f2db464c822f194d48463528302a41318342d652078bd61baa8fdd0dd228209e28fcc0390119333e2b48ccea3ef17e40338200a34b0eb437791a4a3d3017404791db801203728e2c55d0762240c0a090b8842f471411182171d7d47166a4820b1a8d47068e08219042e35528e0cee1045e3522259c6a50b5a12cc83351138ade07448899048a37b00e4139503f84920a7c84280c70c8640fc5ee4203854a080c14f51bb80c246e28d9c011017946c6121823b00c244f273ec0611cf946be01d8306a34b191463e903fa07e4c0a396c5c50e5a18da8d1c55b17612fae31a8beaa1570ee48555199817209ca266c4f30999464e09d831aa2ef194c34551758abe1f228b8c547089e1b528b6d20725a6426c0fe930700d648228b4c00703f9453e1cf832b079533560818cd48ae315c41de80fca28b0b6407b8300a2630dbc184512987061b4a855c6572155448e7aa904886a70d4c1e351218296064a88bc56916252fee1cb8bfb0601444e0a28f54a22309446734ccf999e138a687cd0f0f2543f60558dc28dd3194c37450f387021e4a873c70d1dfd439602e80650321431e0c281d0a17f0dbc6654c339866204a85cd03f038942de09182d91ed9337e0f18cde8edf4c0c3b78bdc91d7052c47550a3a0fe1eaa676c65f19d931f62af8c7ca06705248634f8b80ba023a7b6c14525953d5606b914e8dd315b43744ecb8332064c02f808e968b2cec2368b449d27488425c4e918a16120c8b44e318a961b52717c3ad038d38b606c91f89c3f069416c906281ab152c1c78e1f0359033e06a80ce9c4f047c18344a987320b640898101060a12a424386a4983f03241d68c1e83ff4c1c0ff4e219c124c1c76c4e1fa0fe415a3a3c7710e8d386e8a08007226d34b61cb863504f533761238cdd181534ae0898125004134a635283069a27410c0e14d0fa0da0f32684d043079934163128c6699fb410c0e340fd8fa2019c07e437586de0d841ba8cba99ef0dbc1b08302819f033c0104cf1821e0082635c3eb18d51b5e2a186d691b70b6c34c473f8e7e1e6a46cc8d911b616b2676c3bb2145339e221862299bf0b640104cdda5ee1d021c6c38d0a96302c83f86d499b31d0c6054cd58d360c22667c52f08b9332e1508cb50549332636390d50a7217dc34984dd0d85330e1e78cad037932ee8398e1f06f132d603391b8995b00fc05f4ca5837a0f3c01f9136993f41b41a74c9b85861f4a64bc23d0695325686d8dc301c6381a648c0670479322e86e914120d1321e0768dc2990b0eec8504c8185b60de263ec0c9038d31ee0a081c298ef16542c886c298e72fec18447df8fbe1d6a637c37920e609342d64aff87d62bfa631d043078d317e00c815898b701840fe4c578dda4272629c0a104a9313e2b883bd0dd525a62a88968986f0e7c8374c338e3a0f2a60fc55d038d306e1d181c68fa70e0c1f087d3100e0d5c38e83cc982f1dc49904c1587322da2609c1410aba0712608c3972561303e31492fe9817152c9964c05a0ca152c83f932c97f70dbc13d4bf38c5e373a326c64d0c9e16b25f7c399079d2fb62b4846297d70e5c5f1c24904e91e8e23b87a297b300cc93b4bd7883245125eac5630fd10c7e20e831e89ab108c26a4bd1842645c25e6c38326692f2e110927e978f00dc85c47dd88461f725e1c5c323452f062118e92977b176491d4bb9885e389a3f6c42f0fd905ae20e816a976b173c1fe4bb1875e4b8a282c5c10a0924ee15c893a9753013c60b4ba1804e2ed25cec55f256d2e661c392b2972710fc7654b91806649e25c7c22124d12e0e11391c496fb00bc7104a8187162a024a7c55f129d240e1d589028f570e3c3d54b79806e492a5b9c54325d11f3e01a87ce96df05fc8ed4b698aa24aa2258c4db09612d96036926696bb08549284b59876a48ca590d06b21cd06ee1ca81ba91d715bc4754b1380de448257ec3b52661196e1dd865b03f64212540c549267527062a491f72675260e2b3850f0b0125c62a483cb20da4cea4b6d21504e525a61e781bd0136049a4a7c3b10db924562a18107071e06b2481c55b254524061bf82c3078d23b62af90411012071418986dc8f2715243c948eb8772036c0ea48378bee137420b483387364b5a405c6510b5a1b2416d90628ca307ec328908486b34bd41ac47ff86ba09d23f4c4630a4215f23e3c5670e0e160a2bbc5770f8e1b723e2c571077a)))) (q (q (q (ReplayFast.packedGroup 6 0x11940db86c3017e010401c84d703223c546a98e4d1de63a14078843102c223ca9fbc2db0d2234ac18453418ca615b437580fb0f4a0e64329857326824a840db91db0a2e04946a98f351de63b7c6e583ff01e20a0c78a93f5889a251a9f9c3990342168c6298c8089f72c8c27d8b168e9b0d3c3ca879720821ff43a693f194420f8450149f593ea242c3e989ee95f3249c2388a56942b28549a683a912aa11c457c4a15922611c450a53ef92264c4c50a53ed933e13f459153e9874e4d344898a15262627f255ec47508e22af29f2c47114bd4f6e15582af124d4f5e99c8938a6a30d3c1bf83cb27060b0c1d189108aab15642aa8a24a28b171c3434ced8a3e0402492cb4b04a91d362ac8c1a895315641d1874c81f703ec8c24359866a0cac4924255935613d44d340fb84aa4fb407d856d077a194c62783990d8e0684839835909522bfc7aa44a9873245121acc35915fe4d421accc7709524f5c7aa40fb8ada0ef43298c4f07321b1c0d0907327d22da42b683bd19da03f43298c4f0e060d2c1ac83990d8e06841de90730ca6313c381856d27b608f4903868327ca2bfc1af86931eaa044c34880fb02014f6e1cc86c703420ef48398653189e15b411b8aff0d0e3d548ff82d927b54fb691f8254a7d70cac5828a8d193625625a5c4f709fa2d2a9edc113061124be9ed892f057e248a516c2c305720b2451653e9a7b207429f3c98d06562a34559895926262c124c6c98d11ed4d467aa82d926a14f961cc86c703420ef483986530ada2bfc7aa811327bd26364c693e393521f4c4c953e185921aa29efc6530c1e1a0c2d686a5088644c431153dd85720b0c53d498d85720b0c4c653d592e60f8449e53d388ea11c45984c5f8e061bb4549896315764c4c58e43d18022317a12ac255077a194c627856d230a074492380d10732330c9e984df0b0d09561cc83bd230a0344661856d03a2194c627909f0342052c1e8825519024f5436153db855a0acc49053d98296444c9ebc5a90b3e1b0a9eac5f70b0d24ce15a82ab12654f4e1cc815926be044c0db4a8b955e255457c931315154e269c491ad18254f46009800702694ea6540906d264138c61c787430ffa1eac71880a727514f3e5d89079181d41165a289788dab41e436a4b93870641123c5c78b223e2e4a9e6c0810eb243b29e5c33b05bd0ce69d783390b59476e02e91db01193aa61878ea886e34eec1b853c99db20c5c73f53c7a7764b4a9e2d0731ea94f0e05c8119036d4f066af8273277f00e489953bd830207429ddc0190026037219cc339003a03729dcc61104754ede19f808904714d2e06c82a28f3b1e7448150f787060c8c5b9905f21ed31f60a08790863304ec18c46e182ea4d2c0e1429387260ecc14946d187561b821d7c3af18f909761c2825d05d20b8c36852e982764ba40e2537385ae4dca9dac3830da92cbe2258b2e82933d540a48020a1f717dc87d519385ae0c9c8c9538b8b224b8a178c32705e1411637d9044a0c34e2c83053b383060742904c60f24114ec63298c4ea6e70e1c9b99388a75f006c00a80dca75b0edc9c853ab864e0c6a9d4c62504ed42368468b98a4db0e3c9365311870e4e24846931096171a5c24582de95e72ca45798b0aa6ab0ec49aa53a78a3a488a7ddc3a51f754e962468698a74737140778eec9a4703bc0788d2296a32d4458553a1803202f23b7d04110121dba843c69d0a86042484346e18ab61b82687c3811a1d4e7e1c48c0ea73b4e2483f8b72a7370cc49428b98a733077c11d537382164dca9cbc03901794e562c88660a0eb0ed483a5393876a4e461c983dc95e70c8c579538f8d221afa90ec5ed0b5946ae01f921d23551aae34886ab0d7d0c661d4878120820c640e181ef018e0a7a97fd2ff0e8941c61c7938e901f00fc8aa479187561ad440789028da31e4440386d085270924838880d0e9e1dba147c29306ae0a3a9c7c7430ffa41841759056a623042c988538d8bde32d29c5c2ed20ad4e261c38545021606b29c3c54b02164bca9c2c79727070e7c1e55071871e152c3a187fd20e11dbe1d8876ea4a30924928526da4da41fc6074c138752304a9bfc5910d4d4946928865f210941c63d590710da94dee2e386a6a6f309143c443d987660f629b9d08d05e14dae00d800d01794d9e01f830089a313447794b518d6a2d42664c65f19914d860738d4aa5bf4b7c3ca535fa6b6443405f426d86fe09b29adc011000e02fa476c3ab11da1d029acc55f076207125eec3b117b94d5e8b7808c920341b448053558796410c8ba53538b8e0c1a935c0db24d54d46089930ea69f190c06382a2a60b4c14151459b8b46166c361534b8e7a1d429a4c5f90d853eee61986de91c322b437988e09ec307840ef82a08fd71fac3684de19f763d841328de0a68f04a418052b5a6060ec42af92b48dc31ad43704cc99992119a640c6c9190135a601f8306854b35a415253439aaa35241078d46a68315b4207933b8a421114661533580ba0232996c6910c361a92891c56f20ce448a990c37f07994bfe39e8176a583118c230844325814bde2c98ef6a5eb111405f52e98ea21cf40ba52e38476090c03090aea5bf20244a747478e8e09b296bc3a50de60f32969c06502a54b3e08b8f54a5970edc94c4267848e099a964c07302e94ade82f83cca56745040039154a563) (ReplayFast.packedGroup 6 0x4bb4633448f80d215b43638417162617dc0a190d52776123a254c80b24a10dae38180fb01fa15cc06386530ada1b1c37680c109524354375836b0aaa11748ac852f00ca017403384eb0a22387c4a3819709f60c845a5874c8aab4eec06085730aa614f422a80692136116424784d3128e13ec545847508e22af44ed87491529123e20b859d091d12a607d80c10e0603f42b98553018e15b43298aff0d8e1bb4371869308ba40b429785550d761ae419c859909521e9465a860f0d0e47fc2e687d30a2e0cfc27e83068fa7138c82d813909f61f4c1d1903121861d3c3fe93d508ea11c41618a948953194c2b680fd0dc61bb438180fb018e1b1c2b9855301821a4c816855508ba14bc29e84a90d0e47fc4a084e309da145c4f7833f047525060328941047a08ec19f93568953194c2b68aff01fa1b8c376870301f6031c36385730aa60304349902d0aaa1aec35c83390b321174297853d0d06434c30785c71282138c276851709520a841b78cf70316063402281011c5912a650a84a91266370c77b8ec104ca28024a0c06522b20a841b7836119ee0c240bf834a8aab03042b98c770a220ff431f8f3309f613bc2aa87d30746071c23a84710e9e276c66c8a948d2701a42fb80a909ba105a19cc5ad1ec20ce227ec10f023e38b20a1c14308b103f62b980fb0aa615b43298aff0d8e068c1de8c4f09fa0e5c83980fd0d761ae426e92ed205a1a1c2d682718b8e092c13b8275007e44c207ec3bd0d8e068c27e839720e615b406d80fd0ca6313c2b980fb0aa62bfc381859b18ee43743499113023e4edc87d8c7707fa0c849de896b008a1a1c138862521de250457c498d85b245124a0c5730a2225049e984ee928326344a083a1179925064a08fcb873e2f324c6d3e11f964f049f24693872e035c06880db077a1c0c2b681d1219a056400582d901ee02f41808de5069513f62b683bd01b603f432980d701a203ec57f87030dda1a4c99884fc89bb137422c44fd818215cc28b894709f6263427e850116651a4e1de80fd189e166c63b863f0d0e481c30b86c30b560b6c3498e1f276e00848199145821e040270fc5730a22030470f50fba12e389a86ec45521f5418e1248beb1ec2498282dd05b1e2a10bc7984f339e663bcc6e5933d1e29416e7798dcb1e6a3cc45c78ec89c3f24944a3cef31b963cd476f80ef05062514234894696d3173431f40fb87322da407d4e0d897212ec7ac85cf26512d2e9ee893d055a2532502d313144124ce2d4893293fb2d2c29e89f2823727f49f78a0481f715b4329811b073203ec911905a92230a141408ee48fa72884501934127ae1f4c1cf89109a5b417c1a74a8ba67225d2277c57309dd28b61d193de930b27cc5454933930a24cc9ed8a30930b29dc51d82c1128524be1b386ea914b4d9c6b4917b0b9645122d4ca2d125d03ee329811b01f61c0c45293ed130a16a24c9c59d0b221a924c2d23f130a0e8c2b68c6b0732118c2308521088a2fbc08989931a5644bc47793e304e9264e20a892491df078c4c945a98ada194c2d448a581f61c0c2b686530236198c4528257190a15cc23184610a42145c84d8bef1e6a3bcc7068edf020603a414280530ec623bc4a0890f1286084c108839f0ab24ba2452c56d0ca6046c2d4c3992676118a08dc11b0e0613ec08d85a9247e14f406387030d8e1bb49a8934d075227cc1ce88a3114a387c716411b8b5203ec0d086c7242213b4696811b2542439483191409a5b48442d4923f0ca615b43638aff1a5a0eec70f8f611c5934b627680fb0ca615b49e38d2d00d2117429784e3124934b607d85a9278e13b41cc856d21ba450469681bd0a3e139449252118a7a031c37684a926a1418e1dd925120c62fac908535181f62d2a993c06500ba0652696d3af0ada194c57f914122b234b499352b787064adc89453278732068432986e30bee32049305211a2f60cfc9934985930a13f45114de584ee41a434183690fa31f4411e49f3a69a12a41d683a9155d27c66f289f305720b244f84de5921e244c159890a93e7281415a89f296972884238891c932716ac2cc92108b5316a437183bb073a031c07d83990e06194c2b686ed0ae614f499d8e1b254206f49e3851f08ba426c28b84e513263ce4742934d1dbe0c5c5084993a7da2d2c6f2899327ce4d429efc3830795280648684711401430e9eb81c320821e5486153d794064fc482f9320a17f1ff41f04a8b95164fa450249f9a17e27e415c890ca17f0ab4161890e9bcb1e543cb90410ffa4fc42ac81c693eb37941328f648b53194c2b686eb073216a42ce86b927e6036499d841708b916a62d484ed0ca615b437583992676117423289f502364a848bf819093eb194c2b683992676117457f85a90d8e068483980c701f61c0c37693ed13ea4d042ac83a3038e41043ca90bf226e06dc0898e2d27ce4d449ee93d6a17f1c0c2d493ed00d2194c2b686eb0bee2bfc1cc86c7034241cc07d8009024a03740db8039217e4f7c121868727c70c843128bcca683280c1619339123142fe1a590bf060127d63a693eb27c623da2d4c6530ada1bac1cc86c7034241cc9a080d901a627d42d493f693eb15b432983990d8e068483986eb2682036406993f893df285487784a9121627bc16189f49f973f4c6be842b1f954fe61cc8cc30a422bfc22e8d2b0bee)) (q (ReplayFast.packedGroup 6 0x1684010851785b21e1227bc5990b4e18fa277c2d923a509c62c8937083ff07fc07e86530ada118c230852f0a4209c4031851706e2486c375809306ce0d740c6830086e33a4c25d427183fe1c0c07d82710ca6118484982a306e2129c877892c894f03a44a042718ca611843819093054609c43e943719c0e1c942a941ff83fe13bc07e86530ada13dc02e851723d20eec8f684a7243640b48589085054218fc1b7836106e113de32981ff0e0603ec27780fd09ee0eec8f680d90db61a1c8588625210a0a8431080c10c7e1a4c87786a306d633dc485896b124d1b6e32983bb01b247b42b68703240e432c22e852f0a4246e41dd856d240e194c150861722fa172425f8cf702460d2a27bc1ff018e1c0c27786ed09ed1216350848489ef13b44fe42f7858628e212ac25509ee140459c41ff81fa07fc06c82f70a2e47b432984a721620eec84282a106de0d8431083710c7d145e091812b0115129e32983bb01b215b4343920723720eec2b686530d0e481c7b080d301b22bfc150836f06c2185c48683718d460c2217bc4ef03fe47b41dd865305ee0a5436d42f78ca603f40ff80d905ee1a1c1dd856d210a0a84310837108ba14bc29093370c7d0dc607e870303fe036417b91ed08ca1d24091851685ef0eec2b68703240e46e432983bb0ada481c17b845d0c2e148429786a30b9212da17bc65307760a841b0836f23da0dc4091819105ee0c221b8c65307760a842b692070c2e0d2c3518cf683ff13bc27a8f8b0ca615b41b886eb03fe0da41ae84ef01f63d4c25387030d2609cc4994371a3ee194c25386870c4a011c27780fb1ea615b457f87030d2624cc1b88a548d273b0477a8ed71df2370c57c8d4a894f13bc8f484ef01f63d4c341870303fe129a27ac009000e0372253c27712663b0476b8ef71b86352c2278bac8943129c25044ef877a15b4824856d0ca62bfc1de80fd0d8e13bc7c58093007a2d2c22e93b3022d13be2b986530e0603f455e80db03fe031c62783bd0ada1b1c3768b4b08ba14bc29081d1156e13bc25684ab09b60c1c863851489df13bc998812309761a6c52a84f50d2513be1a58e2109de3cc46a98f351e463b2402785b70fb92ade0e8845d15fe15cc08b84db0a2a06149488692822f148429781a3097212dc095811705fe4f1227ac4fb156e13d423a8976956f14f458b9059256d29565c58ab7128b251452a4ab789ea2b3c4bb82b9164925164a282c9056a2ada4a2c95b056625125c5c4fb0aa7154c52ac929147a0ae452a46938aa61a4a5a5c653155f15b462783bd155d2be60268b8a957b15b457f8c4f077a481c30b85990d461724557845d0a5e148425f812b259d2abe23281d0951716ac2d086c2942b0e5c637448f9e62123c2ea8f34842f085c6a68ec3043e3bb2500c6b909c927be1ae86ea9337077c11c496b86420e8c5e6492b8ffa4ed2492c21b1771245e1b3835d0611243601d8cf1012123e601d8308914b0b0c1648a3887bf0e5c13b8be31ea50d7e1ef890f122e23e448683a12751038e071835e8ab30504557451783221d22288c18703023872071c0e301ce34521afcdb901da349a07ec6530ada03f4231844301f611842ac835f23da321415181f90182325454585110d0e18fc2e68c7709ae416a288c68321a6432c799435f8ab203ec32980fd0ada118c222846106be145c28893970d9f426c11e45118ca61a1c31a84610ae63254545909b047a13a428845178ca61a1c2b68463088611842b980c10c7e32542e68a8b2136144611d905b067e145a1afc55901f6194c07e85730ada118c221846115fe1a0c86985ed0c1e1444367839704ee0d7c125827526d600fc49546cf818232545458f328a23194c2b685170a220cfc20a84d721361bac11c836706ba1efc18045598e0603ec32980fd0ada46142308463088a14f43768925171a1f4c1cb82710d0e43bc3128635125a325405e936b272e229401f800b000e25041a589f10ab21b3c0c884ed01d227ca367c9f10ada118c297846115fe04e4232815d0dd64b041ce88db038a1a6c3a787fd0d9d09c61cb86830bda09c430b4941a6c2381a495c3690b5a0c2434886ea924b194c98247d3818232545c689330fa6484c8db90ef124509be2ac826f03891f4e0608933192a370c90993f51ddd1d361d18cfc8e93024c1a5916109de3cc47428edf1aa63c1421e830f02ce266a349d3e51251155608f810f1ea9154e23a8469125513ee27d8553041e089c6b745539ac6086c7ab44fb9f0236941068fac89df262c2808a6689bb136c0e844a9872e01040218c72891f3cc478a8bb91b950dae07780f11a290d8e03486e30bee0ce435c841684f30dbc1b083088287321c6a540fd8ada194c57f80fb0ae6154c07e836b072e050c22e852f0a6e111413c837121aa0d8c2754371872e194c36386e30d761ae483992ed20c63d4c13b42798ca615b407d8aff0ae6154c07e836b072e050c22e84450e06144424790d50dd63d4c06e837106d20e7402e806704f2251c31284fb124a2f341908196891f194c2b680fb15fe15cc2a980fd06d60e5c0a1845d088a14dc81686c70dc631dc83984a918ee15cc2888f530f4a03744a3805d09de24944b2896b21de11d49f241438ca615b43638069091e104c26e90d5275e426c8fd814309124bb226ec4130d8e1a4c26e86b926d6) (ReplayFast.packedGroup 6 0x11823f6c2150fd9242e1d48c7a904704447b647dd8a9a260a282c0330a091dde16e93a4861b1ddc18647d3806e497a3e8c5990b42185a350c3810d411e162e387c28a6f136429b4703874a0e841cf8ab48dd736442178da48dc70c0c25a83008d9f0e2c0d746a396021ad459c46a1a50a06ba16cc10f05b1196e253892c8ca3032471746239336185a310c52b0a6a118a2bbc68108c1154e2b484e28a7b12d467b453780da105a28bc5fb0b590b6e0f182da8a2b2fb420b42db86de0b6c92e4501a4521382253c941094e03c4693425384a6188a277c4a907fd09362d6824d24c113762c88416897f114477744b386ce0d7418144b18032002c05f422f822e24b2115c22b045d1286295853508b9121e243815c890b0b6c242448f871625c21efc82508d2208a115c22b045208b465f43759a560f3a14ad3d305290dc61c081ae86c7078413a435f87064b5a19cc625008d0c16027816a85b3122c27742bf95021d2c40383e084df0ff486b85cf060d09462e591910c7d092e2e38302840b1ad459241ff874a4ada0a1c38b057e2702095c5570aed045e1b5814281fb0e6466f830281f7194c08b846103fe03ec0958087011203f42b68653022e31ac23181230a5e148422283710a16060c2a984168257194c08b84610ada194c07e811701f615cc031808d001a04ac01e8c6b08c614bc2908371097e145435186a1258103ee329811703fe03f423080fb067e048c0c7905509b21fdc589824081f703ec07e81ff022e194c2b6846308861484297846118d608141cb8c8504a2092c34186ce84a315b4003800d0256426c6f2823d008218343078621097d081607d80fd022e194c2b68463088a14bc2308c6b018208141dd91ed05463d84232806f1626145c01086b912160fec96042058ca6045c23081ff0d9e15cc32980fb01fa045c230856d08c614bc8c280c1192a1bb4222853d18d6081427687f70a2a145c26b84150dd60d9c1ae839d04a2008440b881f102a04ec137425182564d74485420583fe183c30686830ca603ec07e811708c215b4231852f0a4246140608c95088614dc63586c70dda08147068f59096e317c49e86a105fa12cc36d93e71bc108162b68007001a1ecc2d6916f1401046e2fc92010409045e08b81ff01fa03ec329856d0ae62bfc08d805d0f7e094416c833f0a16060c044913301520c1422e91590a5e0eec7b085171c590c1602e856d230227bc18242d980ba1efc2b68aff0a2a02348ed8483007a0eec8f6921b0d721aec22e902d067214842504251877a313c9d982508237045c0ff80fd01f6194c2b982d906c6145419f8123031e046c04d80bd1ea6259471384b123d9046e08b857306c6145432980fd03fe0b64091833f031e019408d8397191609561248272823703f40ff81170ae60d8c28a82550e0603ec32982d902460cfc0c7899b0ada2bfc27680c70dda046c1dd91ed1c5a1194243845d205a31dc290863f080212fc34386a106bd0d8e2b9865301f603f40ff811705b215b457f836301824dac7a983df0c6a092432d91ed0d7249821b1c5730ca61c0c07d80fd03fe045c16c84ed018e1bb41b1811b04ee322c3418c9086c7120c2b6865315fe0eec8f68f6109ae136c35c835f0d7640b428b8687067238b42e6890a86bf1a0c306860f22220ce208dc53d13e6046c4c242d98ada2bfc1de8c4f01b6094419f90b713363d542b893b684ab0cfc48584ab1c4d094626e85148237046c1c18dc31a9603b41af411b93f2046a08bc56d0ca607fc07e80fb04a20e5c08b827704e61a0c1b4824904aa1bac19f91b084ab07fc128839701f603f4329811704e61e1488c8254822f15b43298aff013602f40958041097a1a8408b8f530776194483141178ada2bfc36383bd189e074408b92b084ab09441cb827304920d8a128c65301fa07fc2b68251067e048c82a93270326022412a82d9046a0c1c34386a30c7e40b484d846523d90b662b6865315fe0dd41dd8f611c5a0a8416c838d86c20c021bac6530ada456423286eb06ce0d74180429592de11a44b94255877a313c9988a8b27b1094607d80c10dda194c07e81ff0ada2bfc10386630f0a095402e808d23b604ac01e83bb097a1a8c3508251054208c411a8687091e45bc3128165052a1404479429588ea277c1c6899084a30eec363825106ea18fc903868684ab194c07e870301f607fc06087850ada2bfc1038363077647b4371829503f6095435c87d10d0e18943e987dd06d614044ab895b11e60cac48645018a0223da486c9571f96256a485c12b00891f760608ef51b86352c21e80ed16bd1f4e0608ef31aa6372c798836b087a2d7a3e8c6830c1e339c19c4255962609547918d531e6a24c46e546e3877609fc10386c70db2198c15086e304aa1ae435d83750c1e08f2371cef31aa63cd476f804d0b1647848ca43638ca603f43c2856d06c6019c84d915886c7194c07e81ff0f0a15b457f894704aa120c9e384e525861b8c03480dd01421f4432986830c1e339c1b147858ada2bfc36383bd189e036c06880d703a21194900845d205a251c08b8255029e1ae435d87490b320fec0104749880200342d647258db6208444782af10f91b6e36d881d055a206a36dc2c3057221da349d13320d1188635085ac89431a8c25f43058ada1b1c22a8417094217dc49783048aa7))) (q (q (ReplayFast.packedGroup 6 0x31c1ef43e7876642121efc9112425037675080dd043a08841048fa081bb11d41058f96801f003c1ef88de803b319462e849318e9005e1bb8274801f2bfc1ef88df002e153c06e800f0dda160a007c3df11be005c2a781a101ba419c00783df11be005c2a780dd07cd003e1ef88df002e153c1b281bd06ee11bc007801d0cfe09d405f40dd87be158c46f401788de0f7c46f83eb0e0e005c00e83ed258a4e441da80dd07d10fb61f585a50b2e003c00e80c30c7e11bc1ef88df0e0e1f8404a868d061620aa1f5c3ed11650fa61f483eb22350fb642c83df11be217447483ed1ec6459a42cc65308dd11d67c9820f1f710f7e1ef847108ea22da42acbcd0601214e1c992ad27211b5606392b48b3f1b54981456d889a112c6e7446f88de167c2b688de8b3f11bc523859f10b2215423588528b3f167c4728be90cea19ec77b459f8b3e165c45d861120b523962d285970c6d2176376885c918f0e841e6483187264aaa237c46f11ca3c6c615482b822e20c2237c46f11bd20961bb836504e911be237882b08e2231a237c46f10493d9e7b38107236521765f4885c9c9b3a147265055877a4cc2823cf031a9a10ac7835031883e35527fccf6b1eba084c6b34fcb87064b727d6c38920d62dca67ad05f16e5338683681ac98970e0c8a7482588f220921f3c3e71896419a460c23123710f9e46083e919ea0f9c20c8ce091d31bcc4744a478342153c5234fa598da340c6858bb7171e32aa7b1c54f17d2214a78dc6ef11d13b6e11082091f59378e2b084e28fc31f844604d919f9a3d8c1328de29b1f0ecc8814cd99e020f147774abd8b7a2af23f0c7e1085a0fa41f387e108423c4a3f0ccd907d20f9c78d82071ff2364411a82371f9640c48238fa51db6363c3f083c520a9363e3318d910d021a0c6c791e5200941564598f1b19b20f9c7fc8d91046e0252823c4191ff140c620c8fdea00f14741e74edb9db641547984edb9ff20f9c76d45b18baa16c27fcc3e91e453c6e1f48f1b1e453f2e20c8fc29e37167c2cb861707ce364276dc41d1e29388e12f8df89b23108c20c90029b1f10648034cd99b1e0fa41f38cd91b2210646ce4cd987d20f9c21284311ff130be7118f0e98570fb44604aff8ac62bfa1f6c3e9185633641f68419185d33661f48cd887db416461583eb07da3b6c2bc857b0a713b6e1f48eda98570fa41f38c2d1e423c4c615842120623c525f4c8c10b3e165c82d8be90c2d3b6e21684191e452fa6460905b20b20fa41f390550cc61a043418edb08623f2c20c8f271aa23bc479485bb046e3c0c92d803704c2411c5f44edb840e416c1f483e71e263bbc78d8f19084a177c30e8d4f046a3b6c02d828323c6465282dc3e907ce416c78984231e2d416e20c842f1e4941661f483e71e42106479750558b3e165c3084d8f88760fa41f38d8ea08f1f7c8e34d8f885a10846c74f879f0e499a81bc10324cd40c62bd857920cd40261c883dc9f0b0e941e548cd889e3c622b6c3e907d62334237856d1f0a2392800d1710f553f2e226844b14013e1e83f8ba49f0b194c22e4f6d8d36040c06a4a478d8e15948334a01a1462e921fcc49907f126ee2de8a00936b042408289ba930f291c4da8107130d037e03091ea80f7037c03d49898092039c21e807e8103012c04041f5a09e43c44c481f497ff013c0148bfe9ec316dc30240818052059c11180809e6b0e549534883889a220a779c5c104be26dc9184e219c423cc42118f229dbf28942788a229d273a4c74184c91e593a4e26384c51d193a167428e4909263952742c497092a3c72717c4b90cb212ea713c5bd17d1388621c84211e49387e2a6857e977b16dc1108bbc9c3b187c9ca86369c1b00dc1fb4be984c208748764bcf871e41bc5d24bc5979e2f1418b8be898f70134078821318f5114610d85db01e219e42284e078a6a14ac8804de58896297a6ebc493168136e629a914a9adf1a042504a6f94de358e53a86b514a534ae61082191851349e027802702da020267ec6c90d8e433a530ca610d3a2912678c1850a25339e1418a3c99bf2d8c20f8c2c99b310646184cbf99ca108c67c45178d961b241f4851695f319e457c4c878d921b1c6434ca98fae1822648c6c90d8e4a8a645c43916f5321e2fb84d70d79114630291ef08a132162f98ce898f719a43b14c7396020cac58b4c6fa63e2c5a635c6c90d8e1afa332c6cb0d920fa490e45b18b6219921afc6f306bd317e1b2836d0d8e30d61eb870a97ef138c3604bcd895e1a925d6c43918692e2e2d9860296bf10e42178ccc96970a0c5594b258afe1b12590c4d90306433257cc66b195d0fbe10a805b07dd2af613090ec956f014c10a828107dd2ad61308dd687b7173c4c14135825e0f6c09a4a8b8b6a10748ab46318cce1874132863087df176c1f74a55820e4bfc7b34a398ace0ed40e84a0184c2087c9e649fd80be00ec8e7458d8b1a1a7a3f0c7e1200210b480a47e18842106480447cb80522fda228c04d042601fa018c45100621f843e549f98bbe1f324f9d0f108210d7e1d2855b206e0d7a4f7c5270af927069e8930a8d9b3e143668f869323192c84783f8930b0df4162862b164106fe2a781be93071534284904692e3499c8d681c492d70e0c162862b25b64c824a3c323079125063068686925f2dcc34e92ee921b019c65445158a2a) (ReplayFast.packedGroup 6 0x4d8c0118b3688fb11f4882822117ce1f5c3ea90bb21e21e7c000802923fa2dda23ecd0316fe33a407885bd043e10945ff42d5802e1b2c2e686390cfe128212cc0170d9609642e692150c72198c33f82d518d22d9c6308b9718e208b449842d584be2ecc5ad8bab01e22e0a12cc3f301e209646368d0319d619e45c1425987e60f8c02082610cee31a4630822d009e2cda03fc031003a313412c807f07e60b5463482611a050fce5b3826117010b56626801d0062096403f8c3d01e210f411686790c121f643dc862f08f901fe03f80170a222d8a03fc3f304b231a46818b7f0cee16f4078821f005243b43ad875f0efa1c9c16a82d10782003c020801706ca10041ff859900fe2f7c034809b12d2030a03fcc690052087c0788049050201fc646843b162633e428486c487e7096400b83e307e6340c5bf8bb3089e03c449b43f384b20f8c00b851107e62d6a288c43d01e224d21f9c3e301de24d421e88fd17010f8e1f983e318d90fce130825f176d096600b86cb16d1005e1bb836504e6485400b4031803a30e40188c4d06ee0d9433c8c2d085e174c2ed867f1172096438a837706da0fcc2888db9053e17ec4604511801e00e41b9853101361444046471580c6381a2edcc41183a175421786790d9608844418f610fae42ec0aa82570c7e172c2ed8f710c41176e2da89208ba731340188c2d085e16d433c86cb06ee0d942e982730c7e164c2e5867f0bb608b438a85d523e62ee43eb8b97124326d45df471598e2220c5dd45db8e2a2e122e9c00f189a00740188c2d085e16d433c86c90ba6176c5b382210e2a2e141aa8b87136a32a238acb67044216d436591f30fae42ec0aa82570c7e172c4da8b868bb700c46168c1d189a00742e9842f0cf22cf4078822d005610bc2da86cb0cfe31048f987d70fb6425485d87271c1a05540f6808300fe095c084804b0c7e172c00781df0a6a14ac231809b136a301c60c803f2095174e11e8c21085e16d433c837706da0854532867f054228f41418c71170a00dc22843f38d8e387217ec08d277a4502018cc2d003a00c417e85d107e6112c2178b3087e7003c1bb836504ea1b2c3648c6904c2112c33b8a951542220420c8687190a16b217ec01d00620ddc1b2827507e60bf42eb85db085e112c54a826118f233f462843f386ee0d9413a801d18f631a217ec37706ca09d421786730b760a1c2258a9505fa0b044b342fd8c0a42243eb8035212a2fc41f982fd0b1f124431e42878ce616ec01b8261267d00c66368d030cf200dc2e18221085e00c4143924f0fae425485d8e0d03da12449be42878bae176c7a28cfd191d00c60078d030d961b242e88d0d0062174c2ed85ad03be323a018cc6d0b86493c4da87d6803b003c62686cb06ee1b241b2801d03be17bc1198cfd0b5a186438a917d0b5e1724340827500620a1c2c78c2d187a3074448c26108962a522c7c89118ba334c130892122fe163c2278ba6924331745ba821f01e22482448c431085a224467d9365170122462258b630b1f45fc551826107c7098c5cb428798aa32bc6558c9d196232cc0eb80370c3a112c1f185dd0d1e163c3d492a907f210c45fa80df16d900c6626801d046618643408620803b3134365837706da1b1c143801d0bda116c340829f0cc100762f685230a622d2c44891b70e2a45f425b801d194632ac64e8cb10896375a00ec37706da0a842f686170b5e0d9413a86190cc614d48db83e900c614548bf8a0d003a31c46498d0b148e335c104844b146900762988523096e00c41418a97003a31b462e844b158d00c66478c83173610b40184a9784120a0c5204a0d99fe31946448d01175e082414180ef1de50fa61bb836d05420d9413a8c2b07d22834216843116f528365068a9704c22f346738c8e952f14c429184b718a200741418abe941b14c429184b714662a5c5e6801c87d30ddc1b2827518e20fa45c28cff148e10ec519489196960ddc1b2852b06da148c3638237141a0a8413a8d4911222e1467f8d0b148e10ec33b887f19be2a62448c89118ca32245bd8be919f52246338889116d62d9c5c0828304c229e443b8cde9123081c21d80f11122323c63682830bc2013492087ca912319c444886650b92183c5978c2a912321fc4488261050631426a4c237194632bc5b68cab0876199c45e8cdf16792d2e1bb836d190e0a846128c211a922d2c6244d498fee30325a5cc41062e2d2a66fc60f0cc931ee130844b154530ae6418cd316ea317466b8be984c231ea143cc4d050e2bfa5e6c209043e2daa143cd6f046e081c61886cb0a6a14ac363845d1c7e17a42e4866119be09fc1438c2095ff35bc30c4a4798e209846854a0d8d0615fc38447b58bce016c3da49f393e61d5a4dac037212a42ec706869d03d9261e1418a7891bf038446f48558d920d941b985c710aa4dea488c31115b123a601d805f02fa023235ec5910d7923962418509096d0e361b7838c91bf088412f8a0c91771b1c385426b83ca09aa45bce7f1a9a058472348b39316292c1988a5c90bb26d44c344bf897e370a42cc859089e112c6f648599bf21134802482b9e3212647a147e19abe1f846aa82131dc11f8611682151a911b96164834e8b4b0b0c990459786fa0cc41e544758a9e4c72237c5650dc90fb61c08f8487d7148c295858287d332bc10f8b8487bf)) (q (ReplayFast.packedGroup 6 0x5c01881df07d2000c1438c65197a333411283f70a2e0c7c3eb927319450c7e6328037197a08942db9095217607b418f84b687ef319401b8cbd044a16dc3648ce51786455c17084b70fae425470684910d5a0c7e2e58a1b19f50a1e00b803107d2000c1fb8c1d185a30a42db86c90d8e089494382870b1e0c7c67785db006e16dc3649095217638340f6849105c21ab42e58a1b19d5163e2db8b77170e2f0c8ab82e10fae42542c78e0c850f0a1c61845db8fae4ddc8678cf2850f08948bc92870b6e1b2429185310bb22f0c8ab82e10fae1f5484a90f11c1a389424885db180e14d435685cb050d176e60685d181ee05f401d878687ef0fdc60e45cf81d2032a1fbc031002e0fa40018c4d0d961b1c1fb8cb7193208842e785db0ba2198c33692771989174664c8cb70c0e188466285d1171e2e8a310cc99196e0ddc1b2867f198209d444845d184421742303c2210d961b1c93b8ac3198a0a142ea8b8f17a63dc45d145db993208841b2836d0a461b1c33c88831746174432b86068ba3331431085d51ee1173e64c85ff16e2090c281c0f112510fde00b83e90bfe000c112918f07d2089401881df0a2e16bc00b8003189a0d941b686c70bb6173c01b83f703da42ec3eb85030c110fde1f48225002e000c01881df0a2e17fc2ed85cf1626313417083f70ba232c43848609167a1f5c33f90bb1a22188494785d51ee22efa384c36506da1b1c281c66318690fde01b8225098616bc363863d09220fdc3d390950f821f5c28186090ae6198c384428798062fd460485d7050d173e1bb836519b632742e585cf04c209d454d45db86ca0dcc34d82e906062b9200bc3e916be000c1f480310bb61a6c1b983650606077c21c8c65096e1de428b85cd19f6328c00b87148ef317fc65f471584c22a1a2edc4390bb5173e2e785cb19a5176e6808b5f03be17fc2e78517197d00c61f485db00620fa42ff80030bb608fc387cd2b14cd176e1f48bad00060fa42ff823b1a56176c4fe8a4f181a30841878c288bb7000c1b28373060229142ed82ea8c470c8c9c1460787ae438438745f18a561b1c2988c9117ed176e36485230a621a9c31e85cf097114d631e9151097112de65e82e91a01124e38a8c2887e70fcc541862915090fce317862b15d10fa661c8003189a1b2c1bb86c906ca14d42f8937b07d2317c34182750ba612dc24983f30bb60bac8ef860714ce10c465b82e919b5181e62e8c6d086237922edc37706ca09d45228a2f086210942ed826118ba46dc63045db99a646dc67544b7993231542ed8b6d044612da2e9c00f1336482225bca450862109464e91b719410fce2498b7116ce0fcc3038b868927124c5b8821d16cd124e10f822918b10fa6626800306ca0db436385d307d2183c61a43e98a621b242f8937b0a46174c2e484b70b8a186434083e9194632c42ed8c9d16da124c21d8ae087d3128484983e88ba7003c36586c90ba517c600786cb0d920d941b9824b0ba7174c33285ad0bde17c411c86188be3183457f45d38b42188a29acc39000631341b2836d06e60f5c29a830310aa174a29acc4d000630e41b6836507ae14d429587790be222ec3fb868108b91de6626800306da0d941eb85d3189a000c3bc836d06ca0f5c45d85350d0214ac0e8845d06ee0d9462688bb0d0609d48b186810d8e1c3429a85ed00c6490c286851522fe0f8c4c78a7d151229fc4fd877b86564d523bcc36d06ca0f5c1bb86c90a460b849bd82eb007617c40c488bb0d0609d43bc80110026330c09647798f7e0baa38ac2e9188917c61b6836507ae174a2edcc9918aa0ba465845d38a56148c59242eb8ba6316463a82eb17e1174e66382e905da2fe21f7c5c507dd0f8e1f18c55173e09946554511935e28249ce8a1888fb17bc11a91ba87df1a0c31c42fd896a173c18086a685ab01343e542598be23102048d0f121e901fe4f98504806310f464540038006309200ed0bf0f2d000e018807f007a2b8c018807f007a144400e80030462037c048818d05f9007601e852b06da4ef4046400384b200740188c1d002e0ddc1b686c7000609fc150829f0c86031c22d85d304c2340c6758c8f0b6e19e41f74003803a00c403f8c1d08fa144412c803d002e1b2c36385db05aa188400186430be616dc33086630e2a09845f08ab7191d1c562db86c7153a27fc98188110eaa2f7455b8c2085ab116c16a868707c63e9454c86291529176e12c8511006201fc01e80170a6a14ac363845d08be190c06382d507c6174e54e92b513fd144638a807e88fb08841048c8c84b301fc29a852b21d20074018807f007a096423e823105360964710447d807a02440c68e2085fb148c298925884b300f400b86c90a561b1c29882fd239a02440c68c3908fa144412c8621249a41f427245118872322223ec52b0a62443c2728b1285fb307400b837706da081c11882fd1a06323413086770006116c3438d070542261a001cd030cee16f41308c8d17be0a0402980e905a21dec3bc90bb0e5e000c87642fd8462308460e8231007a005c1bb836d04b20a7c310924d05fa29ec140843917b6321c26c8bc515190bf61308c3c84b30ddc1b6845b0d0e0a8416a8af904b10b56295836d05f909661f18aa114f20a0c685844f177501fe018801d189a01fc12c82d508fa48e46348c6d16ce3184078822d009e) (ReplayFast.packedGroup 6 0x2ec201884f10f61a0c25785ad097e232243dcf9d1d523efa427c00d003602ec427881f21fa21ea45cc8551172373a1f7ceed1d8609842d393991e220fbc78448b9906622e46df49b585ae421a4d7c25f178d263e95783ca9083068c42048d587024a1494448bd90924a2446a489d97ba4d3c9814887910e0ab444a488d87460e7c42f46558caa0a82444d26710ff040c4c1448fa68a1e5c3a19289110a0e8c24792891185213637d88e2908716842cc81df001a005404686110479210636383bd20e520e637e88dc8dff1bfc47143c9879220e442143c9909a0f2444e483f83be0784966480b901624bc40d82c51051202e41088af058e21f2234c84108d116b67ec8f691f8e3f542169286895f3edc6f08fb5085a21fa234c89911460cc441f4129901622a423483b3076a005400f812906760cf40a984af03be21cc4358897108e07c409d8ea2895f225c44582ab10e504a6405835d08d2078c180810306061a6c1db85990b561a9409484af0b5a1bb42c2886f911223722d6c0d510b511a640583b30b3216ac23485ad0d4e22f443d8899111a21bc15581e51ed522f640585ad08d20ecc44b85990b561a9c43981df03e23e6c155888a8b5b22a440583b3112e16b444582af105916b6234880b076e0ed42d085990b561afc3538fdb03be3e6c00a801f062e0c447538fbd0682054a2a8c6ef176111a6405888b09ee0edc2a888bd10261a6c2d385a10b3216ac2d6846911ba23942d585a10d7e23243178f4511ce22a4462c6b511ad11a623488c88aa3204c2a6855111ba232444483e1100a1c6c540885a901713dc405888b119218bc61e48898de2239a440c8c5111218a4440480b9116202c31788c8918b18bc31588c49027204c450483d9ff220f47cd820d1b05202e405882c842b396c73282151ced21e67ab82151f01215e06e887290271a74469480b808e41cc4058395001a006c05d81169017215c405881310e5202e1ca800d003602ec1c88599003e16ac43c9399225a1a9c4058dbb1ba24dd46df4879872a003400d80bb0722169c11b809507de16ac6e78f091d9a21549bd887905d23d0a42bc395001a006c05d880b1b850ce60f081e307260d8c19c8378907b087c1048d72907320f408588388793041442b426d9006201c3b8871d04da0d5c1e44987873602fa4b4c1390f2122ee17388ba926f1d0c3fe907120c23b0a49ac5a70b320e6c498c63706c524be16182cf11112486718938492230e7c1d0888c8fe31ad43f848fd87460e9443648c18ab61bcc9758e311019165e1d286f316e6417c2cb48bb85d20352426c1070212213244dc89b084a10c4736489b9a6e106469a484191360c9c1918840913720f4195889a917309846e14891855e223a3a6c74d069d21de0ef81e1273219f4150485590663b3412f8ef6906709941318ec090270b040ef81e105920ad4166887d10ee22241d992cc9017216c055888a8fff1bf445847f185ae4eaa3f7c32326e502f6008800701791f2e5ca81c48f83152405686a08f4f0e8415693a88f470e8c15c8d090ca11e1e1dc92328ef30e8c1c0880d1022204c3a187550e3a06bc5ee80e10799003e1dc800e8e93171c84b473f872a153c6b68735079d1aee245814f09c91ae635d86b906e5141e283800b21d51cd651c864d16b11bde1c192db079904ae37b812a8e2b159438283b70dcd1c3e1c08ce107d91c263cb81030e86499a0bdc17b0e7e0f2a365c3a506fa152c379939a801f159c919800f03a104ae1d2812a8d8b153c98046ad8c961a3c3ab87ef0d6d16ee1099194881b00ac218804d22290fd62dd8431081a0fd2326c09b007e003a310d04906ba06f2303c34d1dd9176e12487ff2109066e024819a80f7187c2f98372804b0124012807a81e703cc39a81ae8baf1584912400f801e412a2d6c00f0e910dd6007837481fb003c07e458f801e2852126c00f04990b6e00782da8aab003c2aa44fd801e13f20a4c00f0291163600790328a57003c9344523801e193228bc00f222514460078e2c89ab003c7aa40cf801e033a25bc00f1975124e007880a86ab003c1aa43f7801e20ca1f4c00f25d90f96007933287c7003c8524127801e049a1bbc00f225d0dce00785ac8043003c010436587ca27e2175c5b30b1a480a12cc0e7220d08ae2eb8b8a8063179c02d87a317ae3d8200bc4ad2189000e1158031002e0fa4001836506e6308460e8c2907ee10f42178b63185a462490d830309262444624422b8062005c1f485ff00060bac115823f1a56308460e8c29179216dc02987f11892486c61884d504b231aa175c00307d200c469585ff05d608fc53342eb80060fa40188d2b002e17fc1bb86c906ca0dcc02e823b23ce0c0452282eb0d4e172c13a8a3322fe0f8a115c00307d21c3c018cc4d00060fa400b8031096e441425b83e90bfe000c121822b14cd12de6268003002e0fa401883650a560db4291837300c212dc1eb86c50f7e0c041e785170a1e14340c181d1181a4914288451780c2024c0468207007a00e46378cb719722f045d144b780620fde2118c30863f150c49742fd807a0ffa018c06f06e6424c2ff803106ca0c0c12187bf05d60a1e5728aeb08da254a018c1df0a2e172c018868718bd00c684d865718bd005e01880030d920d941b982fd0006005c1b9836506062b942498c1c8063))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3134141867f0605084610888b11116077c1f38655104a0e4c28c88268423222c2d3859903be084425784b710b60e6c1b186250c6e030c16587fb208220242ab8849113a205c41d455786420cc40f188a1268e23ba25bc4af001a078400d81a9096e0e5c92444b791420cc442344af895e06a400681e1003612dc1ae9248896f12bc0ef81e10542195c2a584b70c4a2e94402871b0f56029c139839711422e6440a8844896f07840ef82a103520f04058800d003e09dc81c80a7025a22843d5874b100e415c34d932522bd12be2d385a10b32077c0f085ab03c6216c0d0839b06c618dc25782a1096e146633f8c4c895f169c2cc885b07360d8c31b80c30c4a0ee428c8383095d146641d886310be312c2a386d48423084444543c387760de2108c2110786146442d83810aae0c84490881f059e229a2abc5a10b32077c2ab82cf277220622abc5a10b32077c9dc88708a3307849b5827306ba20fa1e1c3830785048e19f812287870e6c1b185a70b3218dc1cd83630c4a084406183c3095e0c8409189fa895f077c9a284af0f2e233c3fe85568787030c31283c311ce0e9435283cb0a321b5649587968d4b077c0f083a507961e543cb88090ffa1b7c32182a10772218c2abc54727690f0e061862506420f0c36a85570d4a20343fe82ca8aaf030c36a85570ab6205c43488671053153c95e481783c242aa36ac87510da0ee443b46a583be078436f86430d4a0a82165d3b50a8e2322108c1e105960b2441480c3106a0e0c10890ab102d084616581df0daa12bc1ae83210652084410e836301ba229c3418f5e895f12bc9a246d583be0784150829f0c861b523c8c2d70f21209e2d38599126102d601780b521d91fbe16b8c7c8e1f0f7c90987099c260a0c70246e78a921a8219cc33902511a961dc886a8187077c0f080c28cab0ecc19c4651831644d22a2c8a3074e223a1e4c50d22410b16064874c835f0e041e687950f2e41043a181af0a3214fc43488950ca2209a15fc185069506b605888b081ab06040c684e481870eec32a40b1801a007c06180d5035a142409780b10792142440985990b561a9472a40b18b32030c0d685ab0a121a9406a801f001a04bc4b580b0835b035406181ad057e48ac162448f93e6211a162c599001a007c2d5812f1a510afe0d680d501860f042348599001a007c2d586a7025a260c4098990835b0354061885b0b32003400f85ab25ca06b406a884701860afc97286b10ac2123c70f80d50186158442d8599001a007c2d581e3025e1a94184835d0dce1c04162448f8a8a216c06180d525ca0c841c088fd07961e5c3a1848f117a263c3669266891f216c06192e506421514247870f05f20bec4c1448f90b60e0446a80d50b32003400f85ab025e1a94432896b091d151642d80c301aa0afc97288470d62151447388410e120b122a2c321074a0fb446a87970e8620b4190870f18160e5c17c82fb1306221215fc0d50186216c2cc800d003e16ac97281ad10b6030c06a92e5057e0e742a285610fde1b1c3738701058a311c83947ef873e0e9445547098e021f1215fc32107020f2c4c787970d361d0c93381031306266c4b582bf122a211a366c69b10fd184e984857c857f230c15f88848a8b151497280d50186216c2cc800d003e16ac0d683210702078c30982c5108222341e5898f0f2e1a6c3a1903706110b16190839711c6222c83282c51a59184e2a5832107821c2c47383a50e1e0e5c17c82fb0d9a260c4688901110915162d085ab25b21afa0d6c6a7025a260c4cd41438de6239a06ac0c309ee234c2cc85ab0d4a216c06180d50c260e042a28321067e050c38483cb0f2e1d0c0d6810312d61a84286898f179e125c44582651d911c261ce933111191b362a28381131e0f2c3508bcf0f2e1d0c9338103092e25ac36682651115050e1c086f3109a222447388c910e612fc0a1889711160acc4b58709078d184e27b881311a622843f788a889ef14348b540d581aa16842cc81df2772184c42b40d58b3216ac27b86a70186216c43d89ff142a0354081898311a64e744504a15818613dc2cc85ab0d4e00344098a0d8a9a100447249ff8de6239c25f89f9912e0ae4416487b911221ec37688a111520b5c19193112536234a444c39d07460e944889331097e21b243dc54b0b3216ac3538381079a4adc3cb88130e86222227bc123072e02c6058885a860707840f18c3f18820de2061c87b10b60c0c38085a10b561b0c8b240b19116003400d88c909ee030c0588bf286070c0c42688e313f20e7c45449f9979e18a44644303909a0c8447189f911160c0c4fdc8a1064622a24fccc0510590c0e1cb8302902b0b3c40a49f3865622a24cdc813079203524c8c3c91cd525ae0f191d492031bec4b5430383c60c0c7b683008e1f0e9438748c1873e2404605470f8702078c2a586f3131e3354387412383c6048a43dc85b11ce1bcc46b88a912061ad4406882d11821d0c605888a8b5b1c0406244bf8aca4c6a257c7952082202444e41238602048c47740fd81fa0c841a787970e861ff442d8ec111162e9413287aa81fb12bc77f8599133637649cc85a10b3218443418307003e006c006801501fa04bc24882071d823bb477d8ef71dde16f401b844b132112be183801b001a005407e899b2732081c2d0859903be4ee4091817d0312) (ReplayFast.packedGroup 6 0x1340248231004d01360268d5b087a00cc533404d804a037c024c0571dd100ce01280331e1e3b4c113820f1ab6037c7744033844a3b4a012c0251df9009e21e8d5a804b3b4c0138e17004a3cfc72b8033009a16dc1108ee90092356c0598f450b9a025c3eb90bb17fa1e7c6e982572286020c7a540979e7e025c5de8f2c812f356c79f8221087a116c04b40b39ab601347748f3f044200cc3398abd21761f5c21e8f610baa4a047a540499e7e088405990bb0fae2c7c7a286730092032c79640499e8a3cfc22d8048816708845fe879f1ede374a04bcf4b0baa19b47b040279da6013477480251e7e395c019802704fe0a147a580971e8a39f46ad80e50165032e2db85d90c0502ce0128f3f1da6088472b8033157a1d7c3938673009a3ba40cd8ba1170610fc7468f2d16ca3ce204bced3009a3ba40128f3f1cae00cc01382851e9617d413f85cd0802001c8574027804e356c07280971e8a48546e9867911bd025e1108673157a09844db4027844200f40138dd3242a3d143398abd04c21d6c3be80e905a101262d88f4a804f237c3398ae31e89009672b80e11c2e3bf40e48f2d03e6462c6ad80e5004e01247ac80411da6374c10f825f01320094065827f171a08cc787809717221d6494540258132009c39887330e5642ec39180b303ce041401241c99dfa07248e481f39dd2013476941c99cae3bf40708e1701d207dc2f48d5b004e10940e48ee905aa3c3c11480971a4e07cc47987210b12063c85d825885ab08cc8da4259a1a23c3c769821d241907de0708e0283e7109412c40e181c2019c0f7cee902df015c76940e19da6015c7748efd0b92038479c91c91ab603c49b482331e1e025c0b784ab07f905be72b8f0f05ce356c7a6830717b223c4027818f0fee3cb2070ce5700ae3ba477e80e11ab608d47ba40e189da01c410f80f1087605bc49488f30466066205ac0411eb1025e0b9816d1e72477c72b40579dfa013602b8f1f009a356c0fb8f2d012e385c22d8f4b23163cfc01e806303de0a6c30284391e71025e0268d5b00ae3c7c8c58f3f0cf208241408b5d11be03a43b38dd30efa4854168807b84c23d1202bc07b1c2e07dc79680b500f6385c0268d5b0412178433880571106374c01c8f71061e3cfa02bc671012e01ec70b81f71e5a01346ad8209085e10b479f8f390bda14dc74680570ec6095c12f917f1ba5025e03d8e17009a356c10480ef1ba600e43e9807b1c2e07dc7968757209e025c05ac45b1e95025e03d8e17009a356c0fb8f2d04121b548ca842d00ae3ce45908e8c80f703a40268d5b016a374c01c8053050207dc796806304121fb479f85ed01c207cc0aa87570eb61cbc3be85cf05a2025c33186770cf63d1410885c50c9201ec3bb802083e707dc79685ed04c24db47a240e183ee3cb40268d5b00c617b402980c704123d2c28a867108861d8c12b82611e8a171431f40b58b86082412f80e10132113405a404d83e63c7c21885bd1e7e07cc78f85c3009a082407882d5081a30047a5844b04ae47447a245bd83e63c7c2e18029086e11420f9c04d03ee3cb410481f31e7e16f48ca8b5d1e96116c70b45bd80521d9485d8bfd157a0cde6e992151e8907ce014804d04120cdc2de8e170502066c390871f2176413c55e81f31e8a162490a92311ba516f60fb8f2d08b60b547a5433783ee3cb42e485ed009a082419b8e1708b63d2c078843b232a3ce43b491a90a6e1c9c72b8ba11d190cde19b843b1e710cde07281f71e5a17242f68029041246a429b8e571d1a2e840b0872117a242ec7a591d9157a19f47a241f783ee0cdc2128d5a866f07dc19b84191e3d0cde8c5833683ef16f40fb8d5a8b7b00a407881c8866f3cfc19b84231e7d0cde2db8209228d07de10481f7066e3cfa0fbc209245e385c02e86a51ba600e40fb87570fa63c7c90a8f751e8a08dc2de8abd04c23c3c01981e91cae0ba425a8f4c8d4b082474c8f4b21c600bc2f48abd24aa3d147a6867d0c910c3e104830f0d76017c875808f011a3ce411b817d0d4a3c3a35dcf2d04121aec11b830b1e72139c7498a628d773a341048c2e861f08240318f79011a08dc78786bb1d1a0c3c4ab86d51e96116c0748e168dab082474c8f2d05aa356c03186710bc203a40778e171ba600e43028f1f1ee23cfc7bc808d046e3c3c35d8e8d24161d9485d87d28d771fdc0be8f390d4b45e472b460580c607bc8c58f3f011e02342db87f90476060402b8e8c85ab03c416a911f0b75020e33685d503be03c421e8cd122921814796804b0fb63a34393864d0106395c0af816f1c52136479c466b8baa19ac103842f249e1f5c84a8b791da5195672b85d10fad18c6005800702b107ae22785bd03d61f7c31845d7836646aa1fcc03507f116ee02685ba8b4b14242eb45578ad61aea1ecc39307b114662a688e481bf08c406f425d84ca0972249cbeb09250c363cd830c86a3068c891428d86a20a321e8c3d126bd13be85e84ee86eb0e641ba424d8a4609320ffc6f303fd12de2e2938a8447088c38b44af8b8a1e12238c3a923250b2e1d185a485071a0c1e993988423222c10882cb07260a0c1b143df903a224c23888948507169c2cc8637112e077c14183b5275e12bc33f83df0e1112be77582811c310c0e0f081e30d8e0edc1bc42cb842227e445842838c4a011c83981df1842)) (q (ReplayFast.packedGroup 6 0x4ebc909407b80fa01ec061808304221b6c44888208107030c9d781df0ca6484c1ef407b80fa169c2cc86390e223d1c77f8ed504c2084200fc873009a01f400f807b10d6020c458884711520124473401f809a21cc03e88a90b4216ac35f80250b321a9c04181df002a007c05880fd1e9e03ec386882902b903f62cc85ab0d4e204c4358e9111ce471446b40fb9dce0c5c74540b183be005400f846902a60d1c9e4407d8b42003400f85ab025201f449a80fb06820cec35f80b10dda22a4012886f254a04cc94d88c511cd02c609480b1126903ee094839306c6077c93240b18252095c108839306c6309477f82830671013643981df009a04a41c9825706c602c41088c251dfe0ce41e9823b0d06209a058c12907260d8c3128047060604ac05386ed253a0f741da885b0f561d0442388a910d641048ba88e6809b216c0b588b110e602c402681ad001a007c0b6815901f604b445080fd04220ab438680c3112d03f61c08ec11c8a0b9c176898e81f705641c081ad01f60f343cb8e31070206b40ac80fb079a1e5c3fe80fd0d36415a07dc21104ae1c3406180fb110d05b60b581ad0e2205620b5c8b1035a20e2026c1ad1162013405888730b4216640ef816b04764ee442d8051105a050c7608eff0e1a1a0434180c31df23bdc0f581ae82d7216c45483210702237429f80510d422f3c49088331115013602688dd11c611e4416404d90b602ec026870d02b33bfc76a821104be098450040bb8b4216ac82a86c3276102c605880ba81c3153428940bb8252056405d839f074a22ac427881f018624ba05dc12902b2003400d887d10a2228c1d588b50186038440580bb21f90566488854481c304a42d38599001a006c061881b101602ec31c88551b8502c643980e1016222c2070c257073a16842cc81df001a007c2d58339207a0e4c36383dd07ae1bb489686a704221afc5fa8cb118aa31fc65982ed062a2262058c39d016220e412b8211184a056204bc6ed01c20134062809682b3216c12b85a10b3216ac0f182111c623b0461187970b1e0d3c45d88a082870b0c108412b83c2472c09441239eb6048c7d7820d1b55048e113820f1ae1038643086fd10d1037e3e49043205d032e2b68dc6812f169c2d085990b56025c45886fb11b102ce2b688cc813340bc09d8d12812f1bfc37c88ae809b01344704083828622c2040c54f001a006c1e7898722b501f60d08395060501ee1cc812280af120c28484e480a31ffc41c88ac809b1bf437888b4809712941fd863a80930e0c3bd403583f24d2a014d0930a01009e20c8b7c800b014404c8004804b009c79f80251e3e10bc0144033a00e0742014c0351ab600cc01380291e7d00ce0138f3f009200cc304404980923cb40128f1f006a356c01580271e7e16d43ed87270096374c4c48e1708b63d2c77e845101063ba2025c0271e7e00947158f1e8093009478f80351ab6009c1828f3e806b00d40248a66806b01240138f3f006a3cb42ec816f1dd2009478f82311da63c3c0258a8b17ca1952025ce8d00b2009c79f802502d63c7a024c0271e7e3b4c1108efc806b009c79f8efd006a0884769403582de3ba4849803509da3bf40b78ee91626009c79f8c47189208c47698f0f0092374c33c804b1e96114c2698ca9004a3c7c01b80271e7e16d484a90bb0e6e437c0f684911cae0b840c481b50261012e0138f3f0cf2009478f85d523e619ac7b887d50fb2112470b87e30efa1ee407482850b160b4c095847e809300944418f1e806b3bf40128f1f0092081c769804b1e72009478f8049040e05bc7748ed304623c3c8bc8e57004e3cfc77e9117162600d42e89380806b009478f8f391da608c4787928d1e9a081c01b803500c2077c99784e509161224010809b009a1f5c85d8e271e8a0d545f6404d804e3cfc0128f1f23e618247a5867306aa3d12024c16f21263ba201ac0271e7e009478f80390076374c72b8ed3092a26ba017c1830a0d009e0f780251e3e009c11a8d5b0862009478f8027046a356c01582331e1e3bf47698207009a1c84391909521761df439b8e2702aa192c2488f4504ae3d3439491d11ea23d2c33783c5004e3bf47698207004a3c7c9478dd3006a395c11a8049005e0a14169404d806a395c0128f1f004e08d46ad802b04663c3c77e8ed3040e077c0cd80811c2e3a34326804b9106374a01ac0251e3e009c11a8d5b04663c3c76980490862088a013d0c91ab6009478f80271cae10c402480351e1e088c76940499ab603c477e4035a192356c8688e8d0096009478f84310092009c72b80350bde01f439090950f9e45f47a64049a192356c0138e5702da058478790d11d1900be0128f1f007e1f4c70b4027804e00bc06f8d5a805f3b4c2f7802f196a385a017c02f01ce009478f84311251009e8648d5b1e1e3bf401380251e3e10c428140338cf23bf2013c2291df9009601280271e7e010c7ac402f843e3bf2014c22d1df9009e76980291e72009c0198025096a3d342d982e900921244017875d21761f9c3eb843905d500be01284b51e9a0ba432581e9005e374c90a807b1df9012686b80248053498c01240279da63c3c01280571dd2498c02682311ab600a477e8027004a311c6248f3900923a340258169179626ec19b404983be010c07b8b6f02fe01ac0ac80210ad6435c22284a4804f) (ReplayFast.packedGroup 6 0x120c25c860b011912e601e803b0971182e02f8063258501fe02d807e8c13385477d80e51ab107ce2b481d1029e02c20b8c1f31eca3e541078fd282b7056c6988d4d02e2354a299c5911c0114c629985308933393479b84991e2918160d287608c074a5c13b45f5a13644f427345d9817a47e22eac0732685140e8a080650a0517469dd84f50265070624181c08a6314c4585837885e30b5c08282f08b9f053c16f45bd870223fa2d5c5ab0f8916de16782b9059228fa2dac3a5073e284a03ec07d261d16ce15c88c68b632c7405689d88b57136c8cf45a7928a3bb22d0c60f0d0d16662cc85a1083a40c22d0cf25086e35422cccf131e2e10ac6a7458f86ba414a2c6c03d008606422c5c35d04e507ae823803d03d51626305890511ea04144a843c38d8e09241e1457d80ca42b22aac39b079d079e2aa81e715f514062808a228ae70b3c538456d859e0ae4569455583ce26741988ad88a8b2b7c34e8b228a7f147c8f8452b92a62dcc4ba452992ea1a744a944ef976a13ba291c0b1091611642a940a58a42029228ac2490a29147624486988a2f1164275451587364662288c37d0c45051e0a6814689bb02dc26e41c18736147c24581c1079e02e40994507829a4b1a281c41509cd140634e8a0a828f051c00f44fd84e609dc2e2929486ef0c9c4da4353863648fc07e80b102a201f41bb835289d301a400f4129a6620d9c0e7814b01a204a414d930e86ab0ea41aa40378026001c0994031806e170c01842c585720b1226ec0b9003d13561a09234839b152c3798779129d049e380865322ce1a2c9d381e30b0d025e34a934880670ee4124839b089200cc0e68097024e14a48244033828a0434019428f83e20a3a249c04d0cae03642499304894b00f40cc4495872641d2249c0350099123e4bb8479968611b459c44698a1e387a228c54f08920e6c02683cf00220a6a224c39b2785103683c8b72852302dc28f8129024e0402146c28d03861ac43a9904108de1dd43ca864305210a361d1832b0276070c3a9875120821dd43c1879505190f6632b83d90d1502661d1809887f7024c94843f78abe0e8c111854707061bdc95b83cd0c5a189c3ca880925d64c0c2ee868f0c8e1f941fd42e98d3e1f9c1fb400f8a9e003a002c2e900090fee174878c87ef0ba43c743ef85d21f321ecc3d922760f9c119938c87d30ea409d810712e10f9638086e887c749c486b915a86a71114937429186a60a421efc70521390f163a7935886eb1c1c79a43718a920ec437388ed06e10dce3a087fb20010d8e24488da84430e84110435b813e007a1aac13b0dc107562b5807d03a90d4620a85528673026c0c890e50072007a18dc48b029e044c74b41cd8772025c0e6428d851a0c6a19bc05122550cbe03184dd09d10c760f8831c864b1c142c24315a40e1842187d18508b62aba182c7fd0e86499c366905680af158402b42e985d2232a181c4c9129d0bb603e925685d71c042b2865322ca1fa42be85870bee4c8a007c39b206a02dc1e780b9001d0ba645f846d105d08d636c823485ab1b0401242d387fe0ff400384dc85a300f4031808c855318a437d85470ded0a6e0868128850b04240bd4283859e343a12cc70b0b0909362a7839b206a00341e742358d821ad4012422d8e0e4e42112c54f0afd088e16785470c521bda110c2b91a1d08463148ba483ef1c142c041f39db621e20f7c32f116507ae7808f07083a3c0a0f4c383186e44a20f3c1e7064e0cac56f41e7932e0c8c4cf41e380d21eca065ca9f15064e744e140b38166032a042c20b010904be01f93a1025d078658b835b2531077e26484c51d55072612780a483830e6c0de41b58a860c940d9c2d725e506be1b382a8835b3aac75884c51d59066e723816f82de066c4bf810b1341066e082810913b905be4e58995020e2b82006c00d0c9905b600686b8801f0034007416b801a1cd20acc00d0e7d054e0068664829300341ba4143801a0932096c00d0aa904ae00684fc825300340a44127801a163207ec00d0a5503ee0068522819f003428b40c3801a0d4205dc00d0a2102c600684d4812f00340674083801a124a040c00d07d101f600683e480f700341f14051801a049a026c00d07ed00860068372803f0034010401b836e06e41ae851d03a100562a791dc801b005400681df21dd005600682070fa100360068573003e0704439804d00fa025c00a801b00a201ec77f870d10820e644458347091e0fba03dc873009a007c006801500fa07042b980971dfe1c3405d871080a3005403e81c10ae6025c1cd884121cd006e439804d00fa22c200ac07d038215cc04b81df0422095c405801510420abc935888e802b01f40e08573012e050c416400d803e21cc02681df001a005446e854f0ace014403d922d0b06006c14d823c8037013400d868306c6330a03dc873009a007c03d800d002a02040d9808d022e20b203dc54f00f60d741e78083031648b2041c1df002a08e43df922c80f7159c0ef81d1226a431c0c1823880a321cc026801f0ace153c2d0859903be01449dc8651079e0d74863922c80a3210c439401f809a21cc00f807d00a2153c041807b23ba24d2041c0510b4e166497c8701126a18e44408ef680f7202c061872480a301ec03e805080f7077c0f0807b04ae0e6c49a821104ea030c1ef8eff0cfe))) (q (q (ReplayFast.packedGroup 6 0x2dcc1348f4f0ff60b0c40483030a3629ec9818f37088240d43218579081d086e1c48568823b00540db897d129a1bcc10d90a9023a24f4053825c843706dc00a897d0de615740cf824705c214ac4ba87fb1002120434e854310121eec28d8563260611044b7864309e2103c98c849c802b091c00a83cd0436091c2a8850f21521b143768a070adf28145014551879a06dc2618a2914461bec2408a1d14462dcc40087bb0a861a7476f849b89360fc451043cd848e00540db82470a9e0f041e6840d8a1e4b821e6c21b036e157412382e10c7a15b413486fb169a1a745a68b3d168e0f8c1f88f1c84d30e8c1c487a3079a33d4566421b923a091c00a81b7048e153c10d850f2152047436280a70dda09a44a6421b8746067c4bd8975129a25bc37d82bb090213c47d6831f0436040c2aa893c848f0a5451381b705220a541e0838905c22b44579856e836f10340db92b9048d103612381b70986005409441b7848e06dc14a83950986475c3864247848e07d42068ad303762b3485a92a502062b543778481063e13c4562440d9576091e0fa8247081a28a41c485510ab616ec5104551a16a28aa206ca17048f15440fa8247081a2d1c2368b3c881b42d420691a5216a06ec5a7440d8aba10342398b48848f154406482472152047422385931c361a847198a910c5e2c6a350c4470b26386c719862b0c522a3a123c1f505c2151431e8247088e3bea123cb231656153c1cd83cf02062c743148247162d15460fa86a11226243c48d81bb216a246448f855b081b1544377840c8d4325340fa8963216a15741c4897b12fa16ec4b94673852a2d122b7c2b90742318c60f4569a63a1e8a148c29512f107d614a9044836f0a5459441afa13e282a094c10f05a9025e05d91ed0cbe025c0d740a5825204340fa80a500221372094c449019e0d9c1cd81b705220f3a052c56f023204340fa80b10149002e0e781290296002a291c67313d10ab6156897c821f148c596401980320cfc08786a0828749c40a141b38a8606ca291c4c3040900ae225802a85bf0df436a40ff81fe0b7a28bc1a30a450fde2b4851687eb1bcc1fb402b80560fd2392c72513ea098c55a47259f06388c7ea46af8d5e066235cca2b0d722892391c14115191b561cf894686a31b545a4414d829a0d42181d04110120c0c9ac414186460502390c23d06891c268608b888d6b074416b832312d10ce684f894c80370df435a400b8016046419c801a8dff0e841d289c88d6b0c8c384467393da1ad44e942ffa13e285a0a0c1410ce5013e027919d1751092e125861684fb0bfc13e46cf8dfe26aa1c5c38b0e8e1b3a041c249207218cc041471f884a404a21bc4371e291c5e1618a368dff130c36080250dd71bfc4d6424f849e0a92045c0610115122624484e28daf194c23046af801a065a133c0a704cd19264c986488d2f326c56443ad959e1b040128ad50d6a2aca1c2c59d26fd0b9635a8ad885bf1a5c16f42af855e0af455342e3a5021a1a156c6b512b1099e1bf82ad04cd0ac63fe86af15d509a649e825d8dfa25ca10dc385075a086a123c3890d3a150c134848109e24bba10dc2470c56086c171825d056109a634e86d684371db417287eb04d1083e1078d671f1a086c7ae42278e261baa0aec00b000e0572107c717041e089c6b947179f6208346d64713885a10e421d8d92899b03dc892427b899a1ef43684143a17a09ea07dc14301f62502266c55b09991c4696f83ec85630ac493d470d96aa1b045a8802489e713cc52a41d5888a0752384c3a50f39142e16b832318f9043e087811f003d0776285922483b7076c0ee87888dff1ad44ce46fd8c5e0f8460b88028df31c1c9c946f18d121a2c67185868977153425d46cd8d9a304a374c9a911ee11b44d3432986522672346d0bd21a61a32373cc3325d507be0f7899e8dcb06841cd83c28dc3137481a46df827e04f450746db820a041c573466f8f0219ba36ac2351609093e127801e899b04fc35a84cc8d9b1d5440886d0888f111c4a546c3866a1b9235dc6b515191ace2278d1e840b081457d42e98d660ba235cc90314210dce82083728d5f0f8454346a7874623521d4c8b306661aba1b9c38f06e503d609d83a901e90c76196831c8d4b02bc05689c48cc318d413b45bb8dde4f3a14dc04f0b75088e37d822283eb046414d405980b207d2223c661088d04561cd81148b4318d42d042f1870e0bc21ecc70707b11a861cb92e683df0f040f74235898608d2337c3ab0cdd16d61d185b487f316fc1fc469f867618f233dc249239519e61c78936861b0dfc186426d86fe09b233bc381131d19ce1d187ca83eb179c0fa46718df62612337c13f0fe119b60af885c8c430cac31040f5820a25c2002c0f5000919ae156893c8c430e049c14447888e2ae41638a76888f0af41578a90814b41241b480a50c41094e22382528ccb326c5444661859e24ec1618a788cab03ac6a64651a13642bc32784608c9b129c8fc8c948c97011c68291268c8f17b427041fda60e07f21c6c03b071a46f2305c0b312e507f60fe860a8bbf25b413a45bb8bbe104438985ba8c771a2c34484610b8a104c30b44898912139a31cc60f0041187e30f85e90cfa1982316c2cd056a2b4a313c5c504ed188e15e8a708c37165430d460ba2d2075208ac11509b9122624486be8973) (ReplayFast.packedGroup 6 0x2c9a0e3c6f5167d071685e8276800b06743148004834b1bcc1c183a50ab60cd416488d5179e3eec33b828d06bd05665148629144102a60d280bb008e18940038c67015100b60168159052100b60ac8672800b0e3c1088f8714021fec016904103b6071400281c6810b264c8be400186221a3c35686b700021fcc3b58084811708c4045428d8c3a1a3c2dc82e8839b1bcc0e6831307d909b614a847e84d70a5456e4269852a2922133c29514b1097614a847a849f27040cb4227865604ec1d182b901920a32112c61b2105086e244864f199d08361a688b30cda391a0f2c9bd14e229a4936892c834f3cac78981a71c9506ee36d89e513ae27342cb89e081df393c2118e4a806306ec0778dcd1b8e37046e480311b7d06ee7788ed71dde3b040188ef481c315942c280e10b05012e0088445009506e61ac832d12a906de15b82b312c102be0db89b3015e26e20dbc0ab015a28d20daceed0caa37120d9c063082d06be22a84d28283153c5f741298c7a14a44b7893d12ea25cc1f8862f2021006e00d8ade814b31bc58b896f15360294598411d9ab23cf479b878b1dcd04661138713086e10c4801410d9aee10c47da40ff852a2cea073cd5901e23bea061cabf155606cc558409783ea153c027c015257a123a00dcb2303662bea00ac01520ba07d200ac01503ea006c1ca92a5021a0464752930d0a9e013c652935b0766093a027c01503ea006c952907703164bf200dc01b03ea005402784bf012e030c0d7827f12a64dbc073889f150e2bac16183f481cf19945764097802a07d4249804e806b195c06c80352609013e00d8097009e164c1f9870b00663d1a061c01b15bd013e04b81f5002a006c56f89530252427c1f18a0b0c7a0fcc2c9804f018620ac7288119021a062405d8d5701ce3842061c3a315de088c573409783ea025c38592f8809f1b143768a87036e2bd200dc01b0dda013697c81f4806700cc37d86f316ad00ce59586ef1659006e0fa8015003605641ca81bb261a4a9485a8103009a030c0199183142206cc5114033803606ec00a839503ea4c3485a92a502060134061863d1d4a029c1ba804f006603fc5a68b0912ea0b1c31582ee81ff07941c484c30d821a742a18b731f22047440182ad161a1dc4160862b04d5030e1c48a53018629b2027c01520ee0c843f78b0d12b211cc582404d96222d3c0da8a7480672a94240831f09e22a6a00dc1f5002a013c25f80ff009a0504019909f09861ae4508880d00361ff41618b73140642a45114033962228ac1918033155202945a4414192b225f448e856707721ad2026c37d002a12fc2a7855d03720504588804d25762c22026c69d0a862dcc0ff87fb05920b0c820880914a62a3444e81f9009903fe0fa804f002a12fc08784c305a9013e00a80ff041a427c02785b5071215740dc8141161a088c582420d81fe2cac57d8b2d120620343fe939f1639013e5158a11123a013c51441b992b2142c4be40ff83ea153c20681f50aca153c00a81b901fe0834584897514460c8c0198aa5014a2d02106c69d16e6201c38e820d213e284451482cf05bd08364ac891d073e00cc10640ff8712157407f8141161103fe1d1855d033e0e2436381a109021a742a18b730ff6201c28d871d088214e407f86e5041a0b2c391420d92b225ec49e83230ce106e60fa85650a9e00540d08b230902150c5b987fb05fe410457d819f0aba242c28d80c7088233220dbc62b059e0e8c64d86f70a862d02094c50f0aca089204bc1f5002a130c0d0839b009a11241e18013012d030e34e854302390296161862f015e09b41f0404f859e006a00ac01503ea417455681f520ba00540278953014a4ae457a40a588e62baa027c1f520ba0054094804f03724dbc57b855b05ca4bac22882b11019013e2a7905d02be1b1c8cf9185077a16b42b880a5028a111c06180230232164c1f9830f22b63e647e6917f0082179c6c08fc71ed20834027412983ea417400a821b025206dc1c1936f04b9086e0fa80150252086c0dc425d819e282a10dc54f20ba4774505855d01922e4c57a41b983ea00540dbd05d15bd04a60fa905d002a254a08ed23b0da5033e2ae87a2802b047406781f5002a48b42878acc823b07d423a801503ea124434e81b705c218f409480cf023904a60ac815f233e46142b885ad028a111c058830f07c6008c08c915b22fe06e208ecb730ff62b549108ab2819f00540fa80cf0252047410d854f04b9086e37687dd04350976870850f12ea0ae45a7801b1611047609481b703ea11d4240854f21c213b418f811d057219aa08ecb7310061dc41d090f71f5a04745464129802a07d40ac84c3019e04a2123d25703a20d74652421b8de62d3a067c15905c2057c8c283bd0ae216b40528447019e0c3c011811922b6029c8bf80410436091c5918b41169a2a9437d86fc848f143c0cc84bd068a420411e421b85c2124434e863d0373360c7cd8fcf107a3f242f3804f883e013a0dbc0a50029047608182e704ce06e200ac1b7002a047410d8a2b140e1bcc1238a23215215ba123c11d002a28ac0db86f3048e153c240869d0a862dcc40087bb21c22874276849a8437247408ec247036e00541c4855d023a086c28790a904ba2b5453d86f30d2d097697287a2843715740cf854f05c218f410d8ad5159a1bcc240869d0a86)) (q (ReplayFast.packedGroup 6 0x1d5c3af90bb21e21ea43eb802702da069a018c00b0b0e15ac816846101b6314c0eb81f508ba0a540a780b10dda13b491580d1021a04e41b7834709de030c3438b350062166403888f90d361ba40bc873b0ffa03c4236905713c503c682b89068063081c4b78117046200c2061c1f508c248ac2c3800b068e13bc0a780b103ae1bb42b5845d052a13b4068810d05de036c0a880c30a5a0c2447c80f08187030c2cc824e83d7090c474838d03d6066a0a1c32107ae090c1c681e68123434c23080d1021a036c62980b106de1ba404880930c3208b4341834b02860aec31e83a905d2039c6a6816b00e6298215dd36717f505ae6c38f008123118406d8c5321a61bb4068810d06de1ba40128091045a1a0c30685a10286030c07d90af04721a64190869b02d60aec16d8b17113611b40838b1885b7275c23689d485771c0c33b89e313ce15040f489d282d725bc44d8907020e25d2048c46101b6314c058802301a2043404840f182721ba4081812f02ee045c39e897b0f321104381834f07960aec2de4091840e434c385864909fa40f40b593bf0122226c0b68588812325bc048816f22ba03c4722425d962e1bcc59f4143825e09da061d1f904ed011625081f50ad6068c1bc923303a203440a7810d008a030c37c922b205a050c1eb815504ea4f2c2ca863682ab07d437c909f00161ba4049916d0c3216644b785d514ca11cc52f40c38b0e07d4919856b03a2034408680450f8e075c37680c3168e055423b8972818707d4919856b03a2034408680450f8e030c4bd846b12dd075e8b381f4818707d4919856b03a2034408687c70b2603040f980c3016505564b389db180a2a52086c54f049a330a022c1f5246615ac0e882ef03e6491c84f81a306f2002c37484c303ae48ac2c3902d2272459c26d870b0cc604340228c73004a3c2c7818f010bba43d43d787b121761ee412e844d0896371478480c1277e1a0c12b8ec322c20552086c3fd04de16542e740458e16011404991f9021a024c0f391af22f6264c2e392e2821b1c2c0f586830c1a183c16d93a305d1011637485990d0609d40608045022e04c40968c81021a174c49940018bca0002177c1f5189e136c89c41d78346075c1bc422b8c1a18e202dc05b08461064806405b9ffe10bc80c4027804e016c177822b1ce1009e2f1802685df016c1158df31ff611341fc405ba02e10bc7fe40278822016c2118ddf004e3e9a0ecc1f50f4a42bc86882310b4a16441fe859883af07d491981f3004615ac92381d1213e002c0d184c306da0dfc915858706960d1c870820705c20bcc17a84db004a01fc85790d1046216441fe8599012101fe10383c903ae3ca47728f491d9e178c03f41d7840e198c2ee81d71dba3cac76381d90d1e1704282875721760fbc3eb861d04563c9c3418f2483af177410381d71d7e016c20887b70ed6465476041d78bba075c773805b08221ebc85d81ed0b5e0ff417741d783ae1774331868f0b8214143ab90bb21e20d943eb84110c3a08ac02d8ee30d063b821e4ce531c9639547218e410bba016c20885c11ef61eba1bfc70b06db07d4191c58722cd0bfe2368075037639a46998419007a399a174c63d026216242948e6a849f25bc598821b88e62cf20e7c16d12f6069e235897281230bfc0488ec51d8e3b442f190f521e239043d087ce8123069c0f685e301221d5a0b6c46d08ee2d1a0a5c20707f504b64b1832b12b104a6363852f088605b41fb40c3807a045a00ec37f0de600741e5400b8016006e28681f48017052c0fa905506da006c005932d0519006e0fa905515fa0962005c12903ea0db400d88eb0296073c998836906ba002c82a844915fa15ac146821b0c36104c35f85a3018504a6127933106ce073c0a58191261e1142061c5850dda438429d8103025a0c8c0cb83210252030c1c1896f05d20ae44e889cb21ee2772094c1190d0609d4060811702510c8e9df81870b0a1bb4139863f064602941e493a30a510f267f2842d1fe10c8e637812908da2bac1918b04849f07d41b6800b039e41540a58afd051a186c84b83c9025a0d1412743c9a6620d741b38afd07920c241a2436d8ad611a200dc8eb0296073c06b85f526620d9c005844915fa006c0c8930f277e02c404481f195f6258c52e85b115762c5c0f88ddb085a377200dc1f515fa073c096814b06da065c19080d101ae01ec08185850dda006a1b6c1cf01a2035c03d812d26620db482a814b15fa061c01d85170a7e1aac2a28f0d18de117e4b1846d1639114604480b0889341540a5858d0296073c058848b0aa6104c2ab91c30aae208c30d8402888f023c7c5841508bd11064ad846b12b90ba667085b2800b1bbc1c782e90abe001221bcebd1b62058473c440d87ea108c6d243f587e610e42108d9e87e710f421d871e87db041c7c343e18a3e465a1e6c34d075222da1cad22b0805077e0ef8fea863f13142638eba841b04c4106431394422c744f186a716810c3e744830f1aad0c4620a8512861f058472843039d0e058472742ff85de3b442df8ec485df170c2e08f1c85d3157c2dd42df85be2972173c335065a2bea172c6df0276287a16fc3350656294a16ad06d25110b2e30c811885671bec59e42b18a423a6a14ac5211b790a3629f92bc84230e9437341f78aca07da102c483091604ca087c205021e) (ReplayFast.packedGroup 6 0xab44bb41c38d762aa20ddcd91037637541308df48377097c1318f7c833725f43798962826f04dc1738329133d04de16f898a81ff04b447b407980f200c2077c0ef006102b62cc803081470fc40184099814613a2041c3431a9900c64b78137167e06ec58b8099074a00c44ef8083167a0a0c598408383762c5c0e181a30062277c09b8b3f03762c5c04c83a5166202b41108d0f158a0b2416183b914ce020c54d4031826e2cfc0dd8b17013203fc2a78031143a48b484f8ac505722cc49898547153607fc1cd869b079e498c580819b0a320d4c59990f715c900c60dd8031162d070e0188a1c837703fc0dd8137167e1bbc4b781c3143a00b44ef926d1661070e09b8b3f0dde000c4b780ff234a2b141d981c3052609244ef876f0342153c74a87fb20ee2cc4179939f15c9070e4b78a9b0c560b1c33192f6837704dc59f8b3d0e0e16140dd8a1d0abe2c040cd850d25364bc44d38b330a9e0fa44ef41bb967a03fc38383b5005a1be43e3900913be2cc454d854d15ca1dfc599413792de03fc0e18b170e0a04dc9d68a9b058e071c59e413783762a6c0e381371679071e0e181e0837703fc0e18831162d04de0e380ff03862c5c85a89df03762d6406381370c8633741ef8ac4838f03fc0e18b17216a277c2a58357038e2a6c055862b0715071e07f81c3162e1c149628ac5074e2c020e1c1bb01fe070c3768701167a25bc1678b310552326c93683a11536277c0078ac483872cc44b7821b018a06ee50e81bb162e070c9658b3c83872cc4239896e815b0e043c987430f2e16cc3a08809015a2c0448183710c4214442478a090dd223ac55541bb806225ba0dcc6f31459065628f89ee82cf158430940f38372249a06fc32d15ad01260248335066609aa024c267066209a2018c3a307822cc402489df01e6037c59e828318ae00c206fc04913be2cc458090f30e8241043a1879701e603fc25f8b3f039a4d62024cb31012e0124374409987821b6412e404981fe2c0404c8ac502ce037c1678b3d097e012459f40df81fe0e8c06f8b3f097e088c59e41678566026456283c101fe12fc12e409996020f0407f82b901920264376822704b903ce1d1819f03520e042a480ad21e61d043a1871b20821e5c07f8ac50572032411083af183e0f1c12780f303861bb459f848f0642059c038813907ca194c3748b01263e0da42868195061a2f5408f8693153500761d2801c834f10041ed83fe83371b0401286a3167d04361c98be30c2a1714086416f8a9e456c1e791f900ba074a0a8c2870d3a05420b6c6ed257d0556566822116810546599846d1681052e57a869d1699037e2af80de828714340c8413180a6413c011411ba11a0bc2086c25b07cd03c638c86ea81df0fd41f9840d1b3903b65ab8b531619036e05988b91545035e17286df1605034609884a3253d030e2ca86bc814b041c578409194da1a7452540058762001203fd39f16e62d0203ec38522f901662f6932a808b011450640238bc24812010c46100fa008c0038021077a0ed41dc839d06d20d741b3800b03ea1ba42b581cb00fe0244284858708ba0f3c29784eb0236186c1fe80a518e6034410380c31c8e38f47258e491c860d1c02c82e10eae39042e181ec8187030c0b740d181260d2c45b40c3a65a0c22052c587079e1ba405286e90b0e0f3c0b6932d0c360ff423680c30b3203bc47c81ba8187186c1fe858722ce1a0c13a80da814b161c8b3812d0dda117c48388d512e9024601081cb199d01fe0fa802100fa00fc021803b0396001c1de83b5077215ac261845d0a5e13ac08d807e80fb00841b380a5012201f2052c1f50ad6119c22282ec812300841da83b9001615ac26180d7039602c4245808d09d6046c048831b068e079c7858f031db2353414d8eec812315ac01081cb0162122c27583bd03ea154c06b83b90236498c005808d076a130c899807f9a7a0c8c385807f0122166203fc07f01231a0c08b860a80ff198c03f8edd1e523c946a88f131b921784492407f88161ec43dc8663022e09b2010c02103e600842b581d508cd01f6068807d0161008602d8021001607d42b584c3213e48cc0e882ef0b0e459c89c86ed09b60244383807f073209341f1834703ce3c0c7808419014901fe27686ed0272008c003837b0dd2030c1cb807f025a25cc4838a5512be25243d3893880ff0e5c17084ed02720dec374802501da0afc17d82f900fe42bc2f7932a81db0304376826f01b62c5c6398703079637143cc80ed2495036e06087091b9210646e340c38dd204c41a381e703360bfc17440918e1600b41c8839307aa164c0e7813102de391c7298e510cce269202dd22b03e9011628c8043130500c60e38b16804f153489f4021a4fa05440a78045001607d4374856b098611842c3845d205a034406d82ef0a5e0a54629810d03ae48ac26d80910042024c0fe80270062166493184ef029619b4077403187ae31cc2d3402783ea48ac005834b069213bc0aa40218986002c0fa804524fa053c0a8856b205a1184177845d0a5e0a542c381d72456136c04880db18a6095c068810d01620dbc103814303d600c43e3903d0d3e04c428e802102de39547258e411c9e17042044021840e07d4230856b08ba0a5426d814f0162008c06d902d02a2002c26181d90bfa08f401091f9007a16bc58a805b21da)))) (q (q (q (ReplayFast.packedGroup 6 0x18f41439108855f05448844145a13e4f8484f8abb213e0ad4354410f867e01fa058c0b1028a07d42b3909f0a1a431c1da83bd01cd02c605881f5213e05643808707021d0a2e286908a828b07d40589235213e16b4087c00b01cf1b041d680250572043a058c1f50516427c029800b091e0abc8cf81450ae246142b380b101124edc23482870c7a039a161c56d15760af459540998a9a120c96180990a710abe14584c30509014e2db80528517427c14582af15a60b1c53d428b83ea28e409c8afd091e0ed48e0909f092a0e4c41883d707ba0c84376828b03da0b34569428b856a0af457a8a510f2229ca143c14b059e1512142c6c1004a043c16780ec84e709cc16482cd05822a42139c273058e0b3c51842738e2e296a12cd0850c2a09da021c2c500861292122c48f0d82009408782c91ac5070e24786c1004a043c16181c2842b100c16241f19b920b7c6e641eb85ca097c6bc41df8c3a008c2f0828b23c506560ca8de283970df414241b99b6219d46d541ad835a06e47f484cb1fe506e626381de82d3353478281691cfd067e2258d1a830f25cc317893c830325cc48389750efe24f20b6c91d05e2288206ac2f11609021664f928880ff02140fa80c90c3206e40f2816d05ea0cf40c3818d030207ac31e8325254a0a1c03f89ed03962d3c0858e7680ff06340c0833d030e07ac31e92a514720e24377807f1362279c4e98641033e0ec42af8b7305ae40ac06a87fb07a60f549bc853083d715344c184830a6a015a03fc33d030e48ac31e807f1612042c34e8e7680ff0604377922b070e067419e8a3906420eac16b93871446157c06a851f257e0f4c1ea8531048a1e243fd807e81ab1bbc915856101aa1ac436e880d0ffa01fa0b6c1e5031a06040fa808503720c942b0833d030e4a94190815f2132292c4de8a530dde0b5c0b6938703d6463453641eb80c6292c41b81f114d21fd431e809103d629b20b6c5612586378c0b68a6c83cb02140fa81b90ac2032430c833d030e4a940c0818d06422bd44f58b0d05ae079410a92c31bc62d340b6c51f02da4e1a10acaf500c620dc0f88b470fea18f40a58b4d03d7042c0518e6e83cb4a944f58a71067a2bd42b0918d09ce18f40a58b4d2126042c10a41b9810a03240c381f5254a06040c681b90dda1c14360848f0c3200940f280ed05ea09ca0dcc18d02b316140fa40c9810a07d40c69314810b06e40c681f502b22b0496c8187031a03240f581f50302288c12c8085265a264c162826d03650966742849882b3032404b81f50302063419085850dda09648cf89b1142e28440ac839f179d032606481b983ea158c23482fc819303240dc42cba77e118a064c0c90c3106e60dc8181031a0b148c08025091e084413942c5858a3c9479882a71e2d06e60c381f5031a06e406486190412061c0fa818d0372084617382571e290826798825f1e2d072617a892c837300f40d340c98372025c0fa818d13b2161438086ed019106e604b81f50302063419081c921c216143768701037214fc35882091212157c1c18210837307d40c685850e02072419081b9091d0b1616282cb05e63c4a162cf2305523c520dcc1b912f9072604b81f5030206340e4856107460c8487085210a7e161422386b10dda1c0401c8c95018e2e743768b490f8227b20e4c09703ea0634190848f0aba0b1417585850dda07249cb82f9018e325217ccc1b0e9a1d3c1648743137e43cc53542c5891e07d4190818d037315741c186f303723eec3ca864320824c5c60d41c9858a0e8c51687950f2e41043a18c1b018e072417c89c883930a543e087ab014e072456540c992c62cb458e80c906e62f72064c0c7019247d432b8aba85f3195c8fa42739e621324743420992c61c444be41f1807a0ffc2a68e2e83771c9415981ba83d7025c0c3818d030207d40f8820880a709cc0f5892700a6250a0f5c1eb057a28ea139ca5b03d625ea0f8c18d030207d42b381d10772316c01e803903e2061c0c6818103ea159c0e883b900720e741b4835d06ce09cc2d4834506121a6c19090e10a7616143768fca8413159c0e8836721c233b407e407d80fa43ba0b8c17104ae097c7d38fc504123dda018c43500610bd6300803085e710cc018407780ee00c2178c46d00610bbe23b803085db10c401842e7885e00c2172c43b00610b8627c803085bf10ac01842db885200c2165c42700610afe21280308577108c01842b3884200c2156c41f00610aa620e8030854f106c018429b883200c2149c40700610a3621f8030850710f40184257887200c2113c257044d09be19a92c884db143414641c5a4e207120dbc15f0751014e15a81b68047014c011401980260062135c5c921fd09a6380846e84cf1bcc5a4425f885a00c2000cecd1dc600047a1425d89fe00c212dc0ef015a14241fe406580ca0a9a12bc31f1d6e132c811424f8dd2143c869424d84920e4c1d98378844f3ad480984c9203101d603a803084473abc7f781691b15086e3748097226507fe0748d2483fb17b40d7841683d70b240f541f383e628d41618a5683e70b041648a8e82d700c41d4834d012605aa0f6ca410c4624b20f5c2cd056a2ae20adc19902b61ba20f0c5fb0bde02b20ecc16b0061046608c803083ab0b2c01841d388d600c20e7c5cd21fd07361db900883972d3c34e8af6838f) (ReplayFast.packedGroup 6 0xa0c7f691b71fe907c60f88d4f04130b9c6aa41f1850607c2101c20305da0b9c6c541fd83fa3532101cd8505063f820fec2ed1e0107de6c682ed1fcd07ce18182bf09b23c920f8c2ed1e2d07b66ae8f21055a3cba0f5c2ed05ca40120eed353060e264c30b41c383863ff415f8d9683870bb416141ab899a056a0c9c6b31b4d064614190248297052c7904171917224f20a5cf3b00623572090c267163904761768d5c82233c8486982fd1e8204361418d5c81db3c8414d8f2e81d73c841738f4081d307ac7e182ed1af90396108820881bf037c78b829b1e49037e17382bb1e25032e170807502f102c603481fc813705442944053914a0bcc1608a928003026c029800106964a0a055c61b0c2d026e000813680fb07bc03e8a4d064e290a03ec99901bd014e000809280871aa416482b51575000603e80010ce600640588053008602ac178809b0bda07cc3138616813711f405d91e90cae026c0f940bb8aee268a055c07d06d5010e03e836b008601fc06e80a985e229a2021c019212603bc03f80610086023a029c07d003202a4071805321264e340774053803201f400082730152038c055805304920a841dd870b0066348a055c45b01de189c87c40a98002014c139807d003202a404d80ab053a3252055c27300a602a412482031f1600f412c8171057102a68dd853304ed026e124858b0541026612a835d214101f603e8673012e02c47a980c12266010404c801902324e342c280190232026c34181d4813700642ed865703a9026601c8f8a80fb025c2538039055d015e6a882a71a9d00a601f9132800319cc00c802900ae13541a080950e0a026c01280e90ac200049718243047616442fd808903ba0852000c6730052015c26a8341012a1c14058801900fa026c01280e909aa0d0404a87050136009428391a10986081c04c84b70b924534054870f15a62b2431480011e1102a628190b301b502662b08341012a1c1426a8239277217b42f4853309ce442c233813911d2140c9528307216622e404c409b8682025438284d5044a0d048d8407d8ce6015c1a080950e0a01f401286c124564cb203ec67300ae0d0404a870509aa00a4074807d068248ac4c992e280fb1354915864880af19cc00c9315005218b40f640298ce600a491a80950e0a015c2a6807d257a02ea03ec0570ce600a404a87050dda41dc91a8097016201f408184f7091e1b04012852301da3e1c1638669151a2aa43668a0280fb19cc02b854d076600a404a870520ee48d404b903b003202c40c981990272021c03e8385271e009404c82c7257a03b204cc6ed138a2a1c5548a030cf20f1203ec983090e12ea02bc673076600a483b80972076006431e805700fa02640608dc51b9636ec24b90a680fb48d403e82c7015627aa03ed0770d4a025437680ca80af19cc1d9903b0c7a0f5c1b0837b012a1c143769077246a025c05881030bae4424280814b058e271402b81ab0e821dbc55440578d4a032a014c0970ce60ecc81d827f00320d0403f8057072620c4124822d021a02ec2b0853100fa18f404d819100521f84048811d1ca9026e1c98249076614c41a0817f27a2139415280f90be202a4126407d80ae19cc1d98341106208b40724057868201fc33983b32076006402b8191013615340fb80eb070a49d4915903b070a4e3c0128341091e01f46b140eb8a9a07dc4c184bb0176149c383858081370d0403f8097076640ec31e809b1ab203ac04cc0c11ba1015e1a0807f012e0ecc81d81c300ae18f46ac860901d6203c6e8405782fe0d0403f8673076640ec00c854d0222048498a81f70176158402b861b0be2454c62180990c11070e1a086730766006404d854d03ee4c54072d22b0177123c36080ba813740ec0a840198ce60064286809b012a1c1436080250032026c04a8705246a143407240e9875a0af407640e585de03b205dc0251ac60b34076409b8a1a005400c850f0162063404d87050439026e19e834108f21b040128d6300ee18f40a88d58802b00542474019803219cc28680e90176026c072415d8466176a04dc0970162057c08b84a70136070c0ae821a8387129c0f18097022e12fc0e18657064644cc341803f0bb608cc0c740e5803219cc28680e901760394589823c81cb02b411e82cf01d603940f88245242a0b8a167cd5505763542161c29b1b41026e08b8f53094d019e08b92b3094d006633982cf01d20b0c19f80970a1e02ec08b84a70c9235a404d915500322594033801e859f03a4161833f0176090a161c6730a1a123c04b850f01620b0c1678af5169a2c344f5938914510b0e1778b2a848b382c16f8e0e81d307d428680e90d520b0c12242f385ee2972161c4bf057315cc52e421d822e129c84e8f5281d302ec0fa850d091e0b2403b80e9056a0b340588d4d030a091469d821d097e2caa10ec55913e103a610e8d468177063405d81f50a1a025c07482b9071a023c7c580bd21b50ae61398933097e0912157c0bd011d03a60fa850f017618f414380e91c2a3e2c01c9108850f02441648544817719cc05d850d012e02240438c95050b158c093924d1d3d049e74e911a817714342878183024e0abc04b80890ac602ec142865f23da460422e852f277e263414342af8a1e143409384bf012e02240e182490d2618f49df82ae824f0b0c09380e6850f)) (q (ReplayFast.packedGroup 6 0x93e12781f484b309a40fa425584b607d2129d13903e9069e0d381f4849b20a40fa4045808a07d2068c0d103e9091e88d81f4804f009c0fa416782ce07d20b7c16f03e9091613681f484870e540fa423d856207d2115c3e103e908a614a81f4828305040fa40e181c207d210fc6f903e9084e1ec81f484230f940fa420fa62a07d2102c30503e907fe17581f483fb16b40fa41fba30e07d20fcd2b903e907be25f81f483cf0fac0fa41e18a3207d20e6ce1f03e907264c181f4838f1f1c0fa41c3a57a07d20e0d23503e906fe8ee81f4837b4a6c0fa41b9a5b207d20d8d2e103e906a695581f4830347d40fa4175a2b607d20abc56103e904ce2bc81f4822b14240fa41018a1e07d207cc56303e903de2a681f481eb1c040fa40b98ace07d2045c70703e902062c181f480df15fc0fa406b8af607d2027c54f03e900de12f8fdc806b0acc12f8f128067095c792402d85ca408200bc01705da0b9c6d74017a01a0a0c6cc401383ea000c37683ea801f00cc04b800f073648f40168249237207d42c8839b0a9e06f408a927903c1003e0fa80970172013c019802d017e0d0c035806f002600dc1cd800f03421ba401a801702d500d6247808b006a06b201bc1f50736153c1e781f5005a025c040800700de01ac01b82050a12378a040c1f50dc200cc0168013091603dc8dc81f50ac217e42fd84ea806707d4016839b0492068407a84bf0066433c364869506f20a6414b80c70aea1182019c1f501f200b40fc8515012e0e6c007854f01020f3c0fa8561215a00ca040c1f501f203d401681f90a2a025c1cd8509010218f43bb84dd026606fa07cc1f5206a07d401680f501f2003c04b815703f20e6c2a784dd020205ce87081f482030404040c1fb01022f8a080c48d05ba1a64848810081f307d425f86c081eb013c01681fb03f2145404b8347011a04d4121403581f20f0a019c20509c900b604b804f068e079c016839b0492177c0fe402d83ea14540638097073609242a79335011a0a8c14f8063079e004c0278097002e079c1a383bb006a19748268033026a00b2063d2fd03e902fe1d481ee817307d41cd92d08117123c0ab86c10359014681a81f4809f07d41d98ea5017202dc83b92a5012e0e6c124800f069205cc02780c7017e022c97d80f500a2181434f8501170d02fe0fa800f018e28440fa90b5258a003c9528ea50dda363c1f3845702ea1b042478643012e15f41d980c7145605cc02780b70dd2092413d8d45144649fc05f417583ea025c2a781a10ac207040018538818f07d40b9804f20ee4b1404b834906421bb41d992a502061ba41ba90b5049206046c7903f018e05d41aa8ada82eb05d45838473161d06060fa8ea5017202dc83b83b3254a025c1cd8249011603d45b1860482eb04ec16b817506321ce20b9c95303ea25cc2a3800f254a040c96286ed20ee0c8448e837512f6025c37490b5273e1fec3c0895903ea11c496a81c7245614a209ac619042a1842018c0311aa63c8c1568f14824b1ecc0038f5882272e34486846082170a6c6a141058012001c01c8336817f0cdc01c8115017d013e2a78075009e1ba207ec1ff1a7d03d628a81f9003d03ce34180e4819300ac34182530455029e30c82152105020e00292cb12f900361489235067a135406487070b0a143428785290c7a1a340e1800d0e2a25f2002c2910db200144bd8707010648d419e85850a1a143c0c581c70d8214a431e8e7b12a6042c4ba4083800a25ec1c789730dd2020c148870712e615240d4891d12b20ed437c90090e12254c082818103624a6c3a0866f12ed020e14887070db2157c4ac83e901ea45d409d897512a61d3c3a8875525361d0c3c1881112ee071c3608a810f561b44242893d014e190c33d86890d162534319831d045624b2002c38f12e6152431486ef181e1fec40480050b3e03cc4b98549071e1bbc314859f181e1fec3b9808312b21bbc148891d16b20ed457e80c70dd248ac4ba837712a640f449682b7051d03ce37789772346020a002c0050c8a020e19c891c800b00144b9407d84ee24f202bc6c1038e0092024c2631a2d00b67fa8fe705523fb2015d217042a38fa006c00d0d820edc1488565216a466c3488c770b3617dc58984652302105c07083e50026001c0af897b0c6e0c5423483ff026a14a40c783410392083c81481b90056402a006c1cd0d81000604b81f5009205040928113073235b4374805700fa137407e800f047a00b4006806b0106000404f8e091db20a0449182131a99027e1ac80f2810700b409b8eec80fb015c11e8049028204941cc8d6d0a9e1ba401681a10422091405f83d11dda30946a5809f02e61342024c6e900fa012403a823d005a0d0c1d48d4c80fb01f4374802d069a091c776407d80fa020c4964211926644dc3c34083805a08a410f821080fb1ba40168291047a020c1ac807c828b14a47864049805a0a440a286e90092181a123c02d036d09162a78567048d080e1a68202847b08f402f89fd194e456a11ec56724ae074402e835d2479015e016834a8063015c01882db1e2508ce78e8d5900623cda116cf051a9a00c4780422584ca346210ac60f03a7074c10a421d9a9e0afc78940cb827e032a10dc2ed1aad074e0e982ef12e508565a382f112f508461a68ec283d70a0c0f590d3204107de0fb8d8d057e) (ReplayFast.packedGroup 6 0x1364167407782ea006c098807900ee23da098c175003604c44c541758266144c0ab920f030a05d48b0822e82fb03e422e417582ae04cc9384157a1b2055a0b8c1330a25055e09980ad09b233c405684d902a72c4c94880a9815224b2085c10b1a8100160028906826704040a98101012604cc6a7815703f6022c0b841578202024c09980f91a9e03c460a815702e3186410440f1869a03c20abc101012604cc6a7820902660404049811501ee048c04087b30d0602f40a64153828e055c47b413382021ba40a3810101262d8424f84ad03f604cc376800302ea054c0fd817112e6040404981d3022a00bc011844f1a2905c624f84ad03f604cc376800302ea040404981710576355405a811682eb03dc0d0912b0aaa14e402092f482e3127c07b8b611aa2116407181538082054a0abc0771315054e24f80f71d3a14e20a3c079026301d4496412d9de20a6c77741238246087208fd24d023e04ae01f868682470bb414d8d50823f490c926868a81e703cc14d82ed1af503ce6bc82bf1f8103c605f8d4c8047008c15f8d5680473c9c10d8022805b0484178819a804703c40118d0319a617240a940239e3203e407980f11876008c016802721ae434c17281eb03e6039a016cc3b05a6049407b853905ca127c810402381e603c422a8453005a2c4c169812502460b9481084ab24c63e2471c90271f5e40a473a8023021f4144282402d88aa03cc0788413005a14dc08a926301ce434c73a81611d7100b60168f59008209dc071893d05ca1c92079c0f11b2a36ac2e483fd080203dc00387b3022a05ca078c2831b2a03c412b8da681e303c426c9263061e039a078c5ff162635c45c08c3b24c60b4c6b281231a7203dc255849f01f211646da85391a5e14142298757026236ca073c6e901cb040400d82d281931014731918b1cbe0a6c73040ab85763cc204ec09d05ca0acc6d1409d9b520afc80a409984be0b946b540719bda0a6c6f8406d80e20a0c21b4047817e080a01fc1d3002f02ac3418017005e045485e80de805f1a0c00b80df008e00fc3188ae2802f011c01f80ab09b201b400b910d15c5005e055803f0a6e011c26c85fb08ca03d4341808b005e325c00b823b252229ba023c625008e1a0c01f80ab00d61bb400181cf0202060c0c290bd015a2c4c8b982412522447422c865a807f02ac0e9868301ea032404c86e9007e037c0e78101031a062404e80e5162608ea072c189031a040406f8b1324360374183892d14de024400c8fda813b172c8bd863d04a20e5c180403f83a602ac04c86e9039e032434180ad013a2c4c00a818b04824a444968117017a00fc8998262813b073c34180ad162603d40c7809d067e1b0400b87e114dd02760e78683015a2c4c13640998192074c33f80f50d06022c05586ed01be039404c8b130e1e0a8c1d640998c4a037c0af8115082a19340f887bf23f2024c0ba809d01320a8c128812d04620c1c174409d882a1efc0af91f902ea0454073870f0139039e20a865081cb1bb400180ab00d6074c3418625008e032406f81af03a61a0c06480ab01be01a4376800300d604cc04580f50c4a011c072848f08b220dc012815f01ce1c6474040e785ce03c474340e581be074406d83b900ae039c77a82e71ddd036e0d78f728193074c07a80ab217a485458f8115022e015a055c0ab0192036c09a85ed0069036e05580e4819303cc055c5cd242a2c7c05580a701920f54301859281932c7c05390bd01ee06c2053c683014d02ae9498b1f02b5029e08c8045217902866f682e71bed02764e383ed159902266f882bb1bed01fe0ab80f70971012e3418158808b03dc0b94035806a099a004c04b001202240d383ff096a06f437680448097002403f81f50096016c00f863d01363c7203fc01b01ca006c0ac81570452073c0e9825f049a1a04165807a8097006c1158265014d002600d804b00fe039412681cf00124e5c2f686170c4e036a03fc1590456055c27082c50c3217ac07a80aa8097006c01e807f1d96006c043817d0095021e01e8f788023004430c407b84ee3cca008c4e70bd6055c07a848880130024008808e803f01ec2f6801b026a043c0a98617067e007c12d81c302b206640cb852501ea1a0408f84df028e060406480a102560d8c1df827c803f01ec2f6810f0c2e0b6402d81cf049a09ac0448087003e02740a6c27701b5043e03d8215021e01fc031930b26a5043e03d85ed026a043c30d814d0036171c2e48215039e0564122868102fe03a46088279122e332c499414d842a424c2e385c9003633dc25981590d0212bc07482a11265043e00d807b0bda06e409a407b80b6073c00d8157045613843a4810f04d601ec02084a9022e05c2087c157003608ac2708159029a07849a9861b042a043c07a81d483c3016c0ab801b045613843a485eb029a185c19f8306829b006c0ab811f0456138c0be803100f71724121404b8456154a022c1c903c2120c00d8157029a01ec001804b0089029e0ab8135014e191a0fac01b01c9073e00d815903ea016c134801b039e0392134c05b217a09a2136c08b0e4109a600d8159023207d6341872c813b030404e9038806f07d4159803684cf3c5414d8f2283eb3fa414d8fde8287050c0fa426589aa07d20cac19503e9098e14281f4824f049c0fa40bb817607d212dc28b03e9))) (q (q (ReplayFast.packedGroup 6 0xf402680c100ce2e246e14041826618f40db8fbd1aee02440398528807b002404940338dd20b8427d402b896201041ad401980661ba402480191d1e056407680eb00c60c2c3df8f1102c6396200cc0330092017401e809305a2023499a8061003208dc03c802b24c6015402482d1032a005c0e94079809200f432c4055a036095c80a402b80563dfc7398fab1c6e407480d80551fa100ae15d802a80ab043c5ae402ba05638ec7d98f8f1cf23f5c28285e7127d0066024803d011a01840498019037a09ac11d40198032012401e808d00c24cd4168805d1d1e01540ac9189091e1ba409f813d005637fc7398e5d05260aec06680c88057058c7f68ff700fe3e8a00cc049007a0b4400c86e91eb2498c797848f05c200aa02ec2070066024a024c10d00be3a3c0368db1009217bc2f685eb1aea07b46d1817f21a6132c18b8133040e1ed2024c06d1b6204d402e8da3009204746cd405d880a005c02e81ec80db01b403c82ed1e4101e615f805f00663a3c8ef8f5921a61ba400381bd02c21ecc739406d85da017c01981570dd2498c036405f813a052c024805f04ae0b946d8405f813a052c02481911b5101760de90d28093434c0de8124805f136406d4017891e0024374802f080a0b8402480170a260b1405d805d23f205cc2c3867d00f5005e07b805f002e075a02fc049005e017c00485d90299017e024802f009a0024082933500f10126202802f2316002401e93350dae100406180250996023402f810a805f021c04490d301ee075c04485c9237e00bc08b804900f902262028174810f0afc14d8d4e8093008c15f804904c20892024c0491d8101fe08791a680f310142bb80de80e303d40704045842e081c8499161040e085c022938d08c101a610380bf01e201cc1744045842e458410386810512195c5c68044809700cc0b84045847a091a01dc84b0d1100d6965803502421bb40628045024200d4019803b0dae1ba44b9807503de476c27a93bb16c23d64108865303124b4c03c836706ba05f42c385eb01ae04a410a834b049605aa022c973007600d409086ed02b2011403490cb0311011601d87f70dda00d409080c500661ba403a81892436135c06b80fc8077048401a86ed22ed00de08c82d301dd00d65a386fb163900ce00481d280570aec8124029820605ea00ac16905c2057c00a816905fa05a40af803700c61eb40b24015802a123a00fc16f007623a499a8f72801f0524007401985fa005608a807e801b1ba4004c015001a007c3318159001200640778683010d00660f28237005100260068159002a0024331802b003207940d9859d0b2217cc02c803f01f500ae0ac81e30056060200cc009001a046402282d2802b0704004801900660054589812524a608fa00ac033001a012c077803d006a002400a801f08021984384404b80e2003400f804b010f045c043404b801a012a043c1bb00f901c68c58032806b00cc006801f00e2021c8e48034810f022415982571be501c603882e505663472038cdf1057e347a01ac033003208e48c5823a80670064004800d002a007c019803500e20acc12f8dea806b003400f82c500120054384804b04ed00ce0198119036616742c885f3006a1c24050825704be37ba01ac0fb005e1a2a019c1ff2486078c016814b007e008c071897310b20b940c24019801a007c004803300322c4c0ff802d0152021c9218035045a0264172825f04163582043cb1301b900d6921814b007e01ea00cc01900670024006848f006602a404380ef007a1004047805f00c231dc01a4087a31646d42f78216806b06b411382bb04ae08647d44033810e46dc0048152803300d4006c009003204044ba80ab12b225dc0198235001a1a3404d8962815703d402b409b82460634076818319b1006600c80330202007c09682fd022d00ce004803300c600540af80e6812f038c00240338012493424784170bee0964019801f012e00bc0598350812f002492687b30d1500e6045868a80670024080815f065e0054073401f8012005404b8033003e057c127809b0072048a04dd133024d025e01980090f66005405e40338066007c00480e503e2018c08f403381be007c0809270805300a415980aa805300cc791401f803e00e40048015017a4efc131401f803e00c405a80ee803f002400a800b817a105c3d98591237e04649df803904c5002604b80090016016c00dc2fd24e20ff485e80230cc2061a005c00b002e002402d82fd21a649c400d80ef0d0e116c071400b837a002400d82fd21a62ed486b92710016007c38480290422245c04d40299a4237ec1468dfc803f42f4938858f0421002e00483fd0c3642f4869801b0016083c34281670c8604e4178816d005a42e45a440098036007c0048118803f006c10781c3049a062c00f863d02ba056401a802b09be4e9c0048143046603a4014836b0a51057600d81590316006c004863d046614a40e7824d0016022c0158117030203a428180c10d5e0574143418b80360112057c0af11f5062607a9164830b113c0cf40e781ce07c43d981e303e203e405e80e312e602cc01f867d047a118a0c1c0a312e505fe80f82bf1b6d05d616782bf05063c920abcd9b0506403a098c44b1f3e3f8c0ef8e3482173a0c15d8e8680f3042c15f82ed1d650016002897c80ef01dc0ab920f02ea) (ReplayFast.packedGroup 6 0x3e4f387c11681003607c83830656001c02d80810dda4e0c3cb800d13ce23047188aa4801b03e403784ed00ea0cac1c180810dda4e0c3cc873d02f204ec09c87970ffa0e7c0bd81030a8623541bb91291362273c34d891703a1002e5a788d513d9001e07c8009091e001436082350d9e00941c1832b027e001c29184f311822d3c55480f70102032c3768e310e75001e07c848f00120014367832b009e02043768c4b0f321cf40654005801201c2001c95902762472000c0010cae4c1400080050492084c00486e9000604cc06980d9000e024c006800f0d0640e4005400f8002195c07c86f101010036000804f001d001e0008657000e1a2a005c34d00b100160008657000a00e4004834b000a0034060800b22c202bc6e682831a29002e00180090dd2000432b80050072002c006801101b204cc260830704a21a1a008c0090266024c02c400d8002195c002812b0099002e000865701f200249d380930102000400180090266195c230831101f2118c22280050072002c65680c100560504023400b81c6061c01f8022800b000432b93050006000432b81ef01a60364002800b001a00441b687f7005a0062008c0530012024c374806b022e01040a480c0801b001401e400b8006000400280d901a60024049865703de066c49e800b069a00341b68d5d0fee01b2006c06b0d06052406088b88017002400286e90006027c00081ef0336024c0998c27001601ac00990d301620762005c009012607da002c08b0002195c00240038002000c0ac8007807e487a001c0010cae000c0458213000b1a2402a884a8007000407c800902b21a0c00180c7018235fc124800500120734097815a8007002409b80c70012000c07c81590d061ba437680010cae07341298313236e02ca002d0390699000e84f8001800e07f4001802d00061bb40038001043e071c1da80c101ee4024013863d000a1c240a891091bcd000e00380010006087c0e3808b076a03dc80480310c7a030404580050e1205448848de880070024374800d0016000c5208a5d044229a2006c0030016001c018804305e22c741c18ac9066a021436187970f2a06741d081db16822d243658205034a123a005c007000226f40018073001a001c01880430002276437f86c3066a1e6439e89e30a8e4adc34d800b027209bc0bc8103092e07244f3400b8016003401980110029003600380310006010c000848f13b227b4291835e8017001c000800b13b2002c09984ed0006002452e8b23133e01cc1c7899f026e3d9a005c133000600240058381001a262c5208a6d05aa16ca006c00b000600243748381026613b403983351ece0552005c0070006010c0048093000226f483d89808007001c00680010172068c0048093000600cc01b800b0266012c03581d1005e0d9c1ae834b026e076437182e8801700dc0048093000e000401d8011091e005c170814700163672008c009012600f409b8011236e08b201ec009069500ee01b80158012024c1a58137044600541418d88801725cc053800b032500de00380370012024c00080b9069604dc1168009039a06aa01bc00901260004099804b09b201dc0a7834b026e0764174912503b900ce0048093069604dc0fb4031801203d49d8809300be006426d804a804f022c04a8009244e06a2003c0270076001c01b86530c3e022c4294027804e04cc01d803d038a07c2013c20f000f00ec004803d0dd2009c099803300a201641cb80370062001c022820100910166034820c809300cc013813300121ba401d803d0fc2012410640518066009c0998037001200ec01e834d072e001c022804989de07c2022c65301f21a0430f808123f6486425387f703360062003c6530012001c18880bd022e19844b98403015a187c0594033804e04cc01b8009007600f40278051009a02dc3408033069a05241888174806700dc026867f0d0200ec02880b7009e15541cd802702660024374803d0066052418880ad0a7a09d2019c03d001218f40db85d1094e0512013c037007a00240ac868101de114c5c6803b0cfe209408c864b0dda0714013848f0066297449689f714820e0c0674037806e00ec07c8159007e09dc114840e806f00dc089803100121ba401d803d0cc604cc8be804b0c2e46d431a802300b21fdc18884cf09ae062402e802d00060124035864b07ee0d2c02287c3036e129c098897280bb00ec045839323f618ea02cc031006e46d401e8122806f00ec01e803703e201dc099803900121ba493184ef079900de01e80f9023200dc0e683fe806f13d40c04031807a03e42c8864f00620164209804b039a00da02cc0ef04aa012a018c0f90bd617b422e846122b214bc27a80651eb2012c018403b807a00ec3278055126609c402c868708c213d47ac80f280ab193c04582710d1100ee02a803b00ba24f449682ab129901760fc80c1007a045a01dc0550116017401d803880bb00f402a820f026607e406092cb00ba03cc22d809680bb022c346405580aa00fc01e893300aa017400486e901f20184035806326b6030470d820100ce0524222840f0d02129c3f0892c80cf0d340204063822e25cc77b844f1b85018600486e9126600f4030807900c6019c0c38ef680f300241a6863d036e3ef40da852880c748dc86b80e880c3031c060405d81f204cc0e640559266)) (q (ReplayFast.packedGroup 3 0x2e07c804f002601bc0d0802f01021a04010400380b625d44b188d5020e4a24376819b0e8a056439e84ed0b56000c0bb4007800e0bc458e400780121ba4003805b073e0cac00581bf01ea013c0ac85ab001a0bc401a400d8222003c0518312801703e4195800700b60e7c004800b009e020403786ed09da01d40068b4f070605ec3bd81031446050400f83471a99003607c8075009e01bc27680810dda0cac1cf81cb01f201d4027806f09da020437682f115d60e0c01481408017001c02d800d0a7600b403a838306560e7c9c1800b0f2e1ff4007825d11aa072c0bd89e3139e07a49da8103003a1a6c3128c111389) (q (ReplayFast.packedGroup 2 0x2043748001038203dc34f81e70a4a013c19d823d01a214ec0028151000e279c4e781091ca9001e72a811b0149001607c8003011602040278083120d000e0038003000a015a001c0f9000e258c1c1839f001223dc07f805b0006241c0d0804f010201bc0df86ed12fa004c3bd891d003e00bc005801b0159) (ReplayFast.packedGroup 0 0xe9800300020352001c959000303e400480030116)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28893 : (runProg 6 (evenMask 217) (s28893,get4 s28893 0) p28893).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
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
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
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
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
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
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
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
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  intro h16 h40 h60 h62 h72 h80 h82 h88 h91 h100 h102 h103 h104 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have good : Claims4 f s28893 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3876,Z7740,(R u1 Z3 1)⟩,⟨Z985,(R Z5213 u102 102),Z985,Z985⟩,⟨(R (R Z1761 u100 100) u102 102),Z6210,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨Z2647,(R Z7054 u82 82),Z2647,Z2647⟩⟩,⟨⟨Z165,(R Z4334 u102 102),Z165,Z165⟩,⟨Z1154,(R Z5433 u100 100),Z1154,Z1154⟩,⟨(R u45 Z2084 45),Z6410,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2871,(R (R Z7297 u16 16) u80 80),Z2871,Z2871⟩⟩,⟨⟨Z455,(R Z4755 u72 72),Z455,Z455⟩,⟨(R Z1354 u82 82),(R (R (R (R Z5669 u60 60) u91 91) u100 100) u124 124),(R Z1354 u82 82),(R Z1354 u82 82)⟩,⟨Z2260,Z6644,Z2260,Z2260⟩,⟨Z3298,(R (R Z7434 u16 16) u80 80),Z3298,Z3298⟩⟩,⟨⟨Z599,(R (R Z4918 u60 60) u124 124),Z599,Z599⟩,⟨(R u29 Z1503 29),Z6012,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R Z2484 u80 80),(R Z6824 u88 88),(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3572,(R Z7546 u82 82),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4006 u72 72),Z7818,(R u65 Z34 65)⟩,⟨Z1002,(R (R (R Z5282 u60 60) u102 102) u124 124),Z1002,Z1002⟩,⟨(R u40 Z1823 40),(R (R Z6300 u16 16) u80 80),(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R u113 Z2714 113),(R Z7086 u82 82),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4458 u60 60) u124 124),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1196 u88 88),(R Z5477 u102 102),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2165,(R Z6460 u88 88),Z2165,Z2165⟩,⟨Z2982,(R Z7318 u82 82),Z2982,Z2982⟩⟩,⟨⟨Z500,(R Z4784 u72 72),Z500,Z500⟩,⟨Z1413,Z5733,Z1413,Z1413⟩,⟨(R u109 Z2315 109),Z6728,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3352,(R (R Z7452 u16 16) u80 80),Z3352,Z3352⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z5014 u100 100),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1555 29),Z6058,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2514 113),Z6853,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3632,Z7582,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4078,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1040 u88 88),(R (R Z5337 u60 60) u124 124),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1871,(R (R Z6336 u16 16) u80 80),Z1871,Z1871⟩,⟨(R (R Z2786 u102 102) u126 126),(R (R (R Z7188 u16 16) u80 80) u82 82),(R (R Z2786 u102 102) u126 126),(R (R Z2786 u102 102) u126 126)⟩⟩,⟨⟨(R (R Z297 u72 72) u102 102),(R (R (R Z4580 u60 60) u100 100) u124 124),(R (R Z297 u72 72) u102 102),(R (R Z297 u72 72) u102 102)⟩,⟨Z1213,(R Z5545 u100 100),Z1213,Z1213⟩,⟨Z2188,Z6516,Z2188,Z2188⟩,⟨(R (R Z3048 u91 91) u124 124),(R (R (R (R Z7399 u16 16) u80 80) u82 82) u88 88),(R (R Z3048 u91 91) u124 124),(R (R Z3048 u91 91) u124 124)⟩⟩,⟨⟨Z531,(R (R Z4814 u72 72) u91 91),Z531,Z531⟩,⟨Z1456,(R (R (R Z5799 u60 60) u102 102) u124 124),Z1456,Z1456⟩,⟨(R u45 Z2334 45),Z6769,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3451,(R (R Z7478 u16 16) u80 80),Z3451,Z3451⟩⟩,⟨⟨Z724,(R Z5092 u100 100),Z724,Z724⟩,⟨Z1606,Z6094,Z1606,Z1606⟩,⟨(R u49 Z2531 49),(R (R Z6933 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3729,(R Z7643 u88 88),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4210,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1108,(R Z5375 u100 100),Z1108,Z1108⟩,⟨(R (R u103 Z2026 103) u104 104),(R Z6368 u82 82),(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨Z2835,(R Z7229 u88 88),Z2835,Z2835⟩⟩,⟨⟨Z356,Z4706,Z356,Z356⟩,⟨Z1307,(R Z5610 u100 100),Z1307,Z1307⟩,⟨Z2236,Z6568,Z2236,Z2236⟩,⟨(R Z3237 u61 61),(R (R Z7417 u16 16) u80 80),(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨Z567,(R Z4855 u72 72),Z567,Z567⟩,⟨(R u93 Z1486 93),(R (R Z5970 u16 16) u80 80),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2409 109),(R Z6796 u82 82),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3496,(R (R Z7501 u82 82) u88 88),Z3496,Z3496⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5158 u102 102),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1658 u80 80) u88 88),Z6152,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u49 Z2588 49),(R Z6971 u88 88),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3816,Z7691,Z3816,Z3816⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3880,Z7753,(R u65 Z20 65)⟩,⟨Z990,(R Z5237 u100 100),Z990,Z990⟩,⟨(R Z1786 u39 39),Z6228,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R Z2653 u60 60),(R (R Z7071 u16 16) u80 80),(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨Z181,Z4354,Z181,Z181⟩,⟨Z1165,Z5442,Z1165,Z1165⟩,⟨(R u109 Z2121 109),Z6424,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R (R Z2890 u88 88) u104 104),(R (R Z7302 u16 16) u80 80),(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨Z475,(R Z4767 u72 72),Z475,Z475⟩,⟨(R Z1358 u82 82),(R (R (R Z5690 u60 60) u91 91) u124 124),(R Z1358 u82 82),(R Z1358 u82 82)⟩,⟨Z2269,Z6662,Z2269,Z2269⟩,⟨(R (R Z3311 u124 124) u126 126),(R (R Z7439 u16 16) u80 80),(R (R Z3311 u124 124) u126 126),(R (R Z3311 u124 124) u126 126)⟩⟩,⟨⟨Z606,(R Z4942 u100 100),Z606,Z606⟩,⟨(R u62 (R u29 Z1507 29) 62),Z6022,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u49 Z2490 49),Z6832,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3589,(R Z7552 u82 82),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4034 u72 72),Z7834,(R u1 Z38 1)⟩,⟨Z1006,(R (R Z5307 u60 60) u124 124),Z1006,Z1006⟩,⟨Z1827,(R (R Z6308 u16 16) u80 80),Z1827,Z1827⟩,⟨(R u62 Z2748 62),(R Z7092 u82 82),(R u62 Z2748 62),(R u62 Z2748 62)⟩⟩,⟨⟨Z255,(R (R (R Z4502 u60 60) u91 91) u124 124),Z255,Z255⟩,⟨Z1200,(R (R Z5507 u60 60) u124 124),Z1200,Z1200⟩,⟨Z2175,(R Z6474 u88 88),Z2175,Z2175⟩,⟨(R (R Z2995 u124 124) u126 126),(R Z7342 u88 88),(R (R Z2995 u124 124) u126 126),(R (R Z2995 u124 124) u126 126)⟩⟩,⟨⟨Z504,(R (R Z4789 u72 72) u100 100),Z504,Z504⟩,⟨Z1418,(R (R Z5744 u60 60) u124 124),Z1418,Z1418⟩,⟨(R u109 Z2319 109),Z6735,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3359,(R (R Z7457 u16 16) u80 80),Z3359,Z3359⟩⟩,⟨⟨Z671,(R (R (R Z5026 u60 60) u102 102) u124 124),Z671,Z671⟩,⟨(R u29 Z1565 29),Z6066,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2518 113),Z6868,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3639,Z7598,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4118,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u93 Z1070 93),Z5347,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u40 Z1935 40),(R (R Z6344 u16 16) u80 80),(R u40 Z1935 40),(R u40 Z1935 40)⟩,⟨(R Z2811 u39 39),(R (R Z7192 u16 16) u80 80),(R Z2811 u39 39),(R Z2811 u39 39)⟩⟩,⟨⟨Z308,(R (R (R Z4610 u60 60) u102 102) u124 124),Z308,Z308⟩,⟨Z1218,(R (R (R Z5556 u60 60) u102 102) u124 124),Z1218,Z1218⟩,⟨Z2199,Z6534,Z2199,Z2199⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R (R Z7404 u16 16) u80 80) u82 82),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z543,(R Z4819 u72 72),Z543,Z543⟩,⟨(R (R Z1463 u91 91) u124 124),(R (R (R Z5815 u60 60) u102 102) u124 124),(R (R Z1463 u91 91) u124 124),(R (R Z1463 u91 91) u124 124)⟩,⟨(R u45 Z2338 45),(R (R Z6780 u16 16) u80 80),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3456,(R (R Z7483 u16 16) u80 80),Z3456,Z3456⟩⟩,⟨⟨(R Z749 u16 16),Z5114,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1628,(R (R Z6112 u16 16) u80 80),Z1628,Z1628⟩,⟨(R u113 Z2551 113),(R (R Z6937 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3762,(R Z7649 u88 88),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4234,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1117,(R (R (R Z5387 u60 60) u102 102) u124 124),Z1117,Z1117⟩,⟨(R u40 Z2041 40),(R Z6380 u82 82),(R u40 Z2041 40),(R u40 Z2041 40)⟩,⟨Z2844,Z7239,Z2844,Z2844⟩⟩,⟨⟨(R u40 Z363 40),(R (R Z4728 u60 60) u124 124),(R u40 Z363 40),(R u40 Z363 40)⟩,⟨Z1322,(R Z5621 u102 102),Z1322,Z1322⟩,⟨Z2240,Z6580,Z2240,Z2240⟩,⟨Z3261,(R (R Z7421 u16 16) u80 80),Z3261,Z3261⟩⟩,⟨⟨Z574,(R (R Z4861 u72 72) u100 100),Z574,Z574⟩,⟨(R u93 Z1490 93),Z5978,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z6806 u88 88),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3505,(R (R Z7507 u82 82) u88 88),Z3505,Z3505⟩⟩,⟨⟨Z905,(R (R Z5180 u60 60) u124 124),Z905,Z905⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6164,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2602 113),(R Z6981 u88 88),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3825,Z7698,Z3825,Z3825⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3885,Z7760,(R u65 Z24 65)⟩,⟨Z994,(R (R (R Z5255 u60 60) u91 91) u124 124),Z994,Z994⟩,⟨(R Z1791 u39 39),Z6242,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R (R Z2675 u100 100) u124 124),(R (R Z7077 u16 16) u80 80),(R (R Z2675 u100 100) u124 124),(R (R Z2675 u100 100) u124 124)⟩⟩,⟨⟨(R Z191 u100 100),(R Z4382 u100 100),(R Z191 u100 100),(R Z191 u100 100)⟩,⟨Z1172,Z5460,Z1172,Z1172⟩,⟨Z2136,Z6434,Z2136,Z2136⟩,⟨(R u113 Z2921 113),(R Z7307 u82 82),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z489,(R (R Z4772 u72 72) u91 91),Z489,Z489⟩,⟨Z1369,(R (R (R Z5706 u60 60) u91 91) u124 124),Z1369,Z1369⟩,⟨(R (R Z2289 u100 100) u124 124),Z6692,(R (R Z2289 u100 100) u124 124),(R (R Z2289 u100 100) u124 124)⟩,⟨(R (R Z3316 u124 124) u126 126),(R (R Z7443 u16 16) u80 80),(R (R Z3316 u124 124) u126 126),(R (R Z3316 u124 124) u126 126)⟩⟩,⟨⟨(R Z613 u80 80),(R Z4956 u100 100),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u93 Z1527 93),Z6038,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2506 113),Z6841,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3596,(R Z7564 u82 82),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z4040 u60 60) u72 72) u124 124),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1023,Z5316,Z1023,Z1023⟩,⟨(R u40 Z1831 40),(R (R Z6316 u16 16) u80 80),(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨Z2757,(R Z7112 u88 88),Z2757,Z2757⟩⟩,⟨⟨Z267,(R (R Z4542 u60 60) u124 124),Z267,Z267⟩,⟨Z1205,(R (R Z5522 u91 91) u100 100),Z1205,Z1205⟩,⟨Z2180,(R Z6484 u88 88),Z2180,Z2180⟩,⟨Z2999,Z7351,Z2999,Z2999⟩⟩,⟨⟨Z508,(R Z4800 u72 72),Z508,Z508⟩,⟨Z1425,(R (R (R (R Z5758 u60 60) u100 100) u102 102) u124 124),Z1425,Z1425⟩,⟨(R u109 Z2323 109),(R (R Z6749 u16 16) u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3384,(R (R Z7468 u16 16) u80 80),Z3384,Z3384⟩⟩,⟨⟨Z696,(R (R Z5070 u60 60) u124 124),Z696,Z696⟩,⟨(R u29 Z1569 29),Z6078,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2523 49),Z6873,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3645,Z7620,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4146,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u93 Z1083 93),(R Z5359 u91 91),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1943,(R Z6352 u82 82),Z1943,Z1943⟩,⟨Z2820,(R (R Z7197 u16 16) u80 80),Z2820,Z2820⟩⟩,⟨⟨(R u103 Z341 103),Z4658,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1224,(R (R Z5578 u60 60) u124 124),Z1224,Z1224⟩,⟨Z2219,Z6550,Z2219,Z2219⟩,⟨(R u62 (R Z3180 u61 61) 62),(R (R (R Z7408 u16 16) u80 80) u82 82),(R u62 (R Z3180 u61 61) 62),(R u62 (R Z3180 u61 61) 62)⟩⟩,⟨⟨Z556,(R Z4831 u72 72),Z556,Z556⟩,⟨(R u29 Z1469 29),(R (R Z5854 u60 60) u124 124),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2362 109),(R (R Z6784 u16 16) u80 80),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3463,(R (R Z7488 u16 16) u80 80),Z3463,Z3463⟩⟩,⟨⟨(R Z773 u80 80),(R (R Z5128 u91 91) u100 100),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R Z1632 u16 16),(R Z6122 u88 88),(R Z1632 u16 16),(R Z1632 u16 16)⟩,⟨(R Z2574 u82 82),(R (R Z6943 u16 16) u80 80),(R Z2574 u82 82),(R Z2574 u82 82)⟩,⟨Z3771,(R Z7659 u88 88),Z3771,Z3771⟩⟩⟩,⟨⟨⟨Z141,Z4298,Z141,Z141⟩,⟨Z1131,(R (R Z5412 u60 60) u124 124),Z1131,Z1131⟩,⟨(R u40 Z2045 40),(R Z6388 u82 82),(R u40 Z2045 40),(R u40 Z2045 40)⟩,⟨(R u40 Z2850 40),Z7259,(R u40 Z2850 40),(R u40 Z2850 40)⟩⟩,⟨⟨(R u40 Z372 40),(R Z4738 u72 72),(R u40 Z372 40),(R u40 Z372 40)⟩,⟨Z1330,(R (R Z5635 u60 60) u124 124),Z1330,Z1330⟩,⟨Z2244,Z6594,Z2244,Z2244⟩,⟨(R u62 Z3267 62),(R (R (R Z7425 u16 16) u80 80) u88 88),(R u62 Z3267 62),(R u62 Z3267 62)⟩⟩,⟨⟨Z581,(R (R Z4867 u72 72) u100 100),Z581,Z581⟩,⟨(R u93 Z1494 93),Z5988,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2424 109),Z6813,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3531,(R Z7516 u82 82),Z3531,Z3531⟩⟩,⟨⟨Z941,Z5194,Z941,Z941⟩,⟨Z1723,(R Z6180 u82 82),Z1723,Z1723⟩,⟨(R u113 Z2612 113),Z7002,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3854,Z7715,Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z3986 u72 72),Z7785,(R u65 Z28 65)⟩,⟨Z998,(R Z5270 u100 100),Z998,Z998⟩,⟨(R u40 Z1819 40),Z6284,(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R (R Z2679 u100 100) u124 124),(R (R Z7081 u16 16) u80 80),(R (R Z2679 u100 100) u124 124),(R (R Z2679 u100 100) u124 124)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4422 u91 91),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1192,(R Z5469 u100 100),Z1192,Z1192⟩,⟨Z2156,(R Z6452 u88 88),Z2156,Z2156⟩,⟨Z2942,(R Z7311 u82 82),Z2942,Z2942⟩⟩,⟨⟨Z496,(R Z4777 u72 72),Z496,Z496⟩,⟨Z1381,(R Z5718 u102 102),Z1381,Z1381⟩,⟨(R u45 Z2297 45),(R Z6719 u88 88),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3328,(R (R Z7448 u16 16) u80 80),Z3328,Z3328⟩⟩,⟨⟨(R Z617 u80 80),(R Z4991 u91 91),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u93 Z1532 93),Z6050,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2510 113),Z6846,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3616,(R Z7573 u88 88),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4050,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1036 u82 82) u88 88),(R (R Z5324 u60 60) u124 124),(R (R Z1036 u82 82) u88 88),(R (R Z1036 u82 82) u88 88)⟩,⟨(R u40 Z1835 40),(R (R Z6328 u16 16) u80 80),(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨(R Z2782 u126 126),Z7158,(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z290,(R Z4574 u100 100),Z290,Z290⟩,⟨Z1209,Z5538,Z1209,Z1209⟩,⟨Z2184,Z6500,Z2184,Z2184⟩,⟨Z3037,Z7383,Z3037,Z3037⟩⟩,⟨⟨Z512,(R Z4806 u72 72),Z512,Z512⟩,⟨(R Z1439 u60 60),(R (R (R Z5776 u60 60) u100 100) u124 124),(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨(R u109 Z2328 109),Z6759,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3432,(R (R Z7472 u16 16) u80 80),Z3432,Z3432⟩⟩,⟨⟨(R Z719 u80 80),(R Z5079 u102 102),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1593 93),Z6086,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2527 49),(R (R Z6886 u16 16) u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3691,(R Z7637 u88 88),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4176,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1096,Z5368,Z1096,Z1096⟩,⟨(R u103 Z2021 103),(R Z6360 u82 82),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u103 Z2830 103),(R (R Z7201 u16 16) u80 80),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u103 Z345 103),Z4694,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u93 Z1286 93),(R (R (R Z5595 u60 60) u91 91) u124 124),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2224,Z6558,Z2224,Z2224⟩,⟨Z3211,(R (R Z7412 u16 16) u80 80),Z3211,Z3211⟩⟩,⟨⟨(R Z562 u91 91),(R (R (R (R Z4846 u60 60) u72 72) u91 91) u124 124),(R Z562 u91 91),(R Z562 u91 91)⟩,⟨(R u29 Z1477 29),Z5954,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2386 45),(R (R Z6790 u16 16) u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3489,(R Z7495 u82 82),Z3489,Z3489⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5145 u60 60) u124 124),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1654 u88 88),Z6142,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2578 49),(R Z6953 u82 82),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3795,(R Z7679 u88 88),Z3795,Z3795⟩⟩⟩,⟨⟨⟨Z161,Z4318,Z161,Z161⟩,⟨(R Z1145 u88 88),Z5427,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u40 Z2050 40),(R Z6396 u82 82),(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨(R u40 Z2859 40),Z7282,(R u40 Z2859 40),(R u40 Z2859 40)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4751 u72 72),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1345,(R (R Z5654 u91 91) u102 102),Z1345,Z1345⟩,⟨Z2251,Z6632,Z2251,Z2251⟩,⟨(R u62 Z3278 62),(R (R (R Z7430 u16 16) u80 80) u88 88),(R u62 Z3278 62),(R u62 Z3278 62)⟩⟩,⟨⟨(R Z590 u16 16),(R (R (R Z4895 u60 60) u72 72) u124 124),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u93 Z1499 93),Z6002,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2467,(R Z6819 u88 88),Z2467,Z2467⟩,⟨Z3545,(R Z7532 u82 82),Z3545,Z3545⟩⟩,⟨⟨Z968,Z5208,Z968,Z968⟩,⟨Z1737,Z6192,Z1737,Z1737⟩,⟨(R u113 Z2616 113),Z7017,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3868,Z7734,Z3868,Z3868⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3877,Z7748,(R u1 Z4 1)⟩,⟨(R Z986 u91 91),(R (R Z5219 u60 60) u124 124),(R Z986 u91 91),(R Z986 u91 91)⟩,⟨(R Z1762 u100 100),Z6216,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R Z2650 u60 60),(R (R (R Z7068 u16 16) u80 80) u82 82),(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨Z166,(R Z4336 u102 102),Z166,Z166⟩,⟨Z1155,(R Z5434 u102 102),Z1155,Z1155⟩,⟨(R u109 Z2110 109),Z6412,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2877,(R (R Z7298 u16 16) u80 80),Z2877,Z2877⟩⟩,⟨⟨Z459,(R (R Z4758 u72 72) u100 100),Z459,Z459⟩,⟨(R Z1355 u82 82),(R (R Z5674 u91 91) u102 102),(R Z1355 u82 82),(R Z1355 u82 82)⟩,⟨(R Z2263 u60 60),Z6656,(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨Z3299,(R (R Z7435 u16 16) u80 80),Z3299,Z3299⟩⟩,⟨⟨Z600,(R Z4927 u100 100),Z600,Z600⟩,⟨(R u62 (R u29 Z1504 29) 62),Z6014,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R (R Z2485 u80 80) u104 104),(R Z6826 u88 88),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3575,(R Z7547 u82 82),Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4012 u72 72) u100 100),Z7821,Z35⟩,⟨Z1003,(R (R Z5295 u60 60) u124 124),Z1003,Z1003⟩,⟨(R u40 Z1824 40),(R (R (R Z6302 u16 16) u80 80) u88 88),(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨Z2731,(R Z7088 u82 82),Z2731,Z2731⟩⟩,⟨⟨(R u65 Z233 65),(R Z4470 u91 91),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1197 u88 88),(R (R (R Z5478 u60 60) u102 102) u124 124),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2166,(R Z6468 u88 88),Z2166,Z2166⟩,⟨Z2992,(R Z7320 u88 88),Z2992,Z2992⟩⟩,⟨⟨Z501,(R Z4785 u72 72),Z501,Z501⟩,⟨Z1414,(R (R Z5735 u60 60) u124 124),Z1414,Z1414⟩,⟨(R u109 Z2316 109),Z6730,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3353,(R (R Z7454 u16 16) u80 80),Z3353,Z3353⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z5015 u100 100),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1556 29),Z6060,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2515 113),Z6855,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3633,Z7587,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4094,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1041 u82 82) u88 88),Z5341,(R (R Z1041 u82 82) u88 88),(R (R Z1041 u82 82) u88 88)⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R Z6338 u16 16) u80 80),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2787,(R (R Z7189 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨(R Z298 u102 102),(R Z4594 u102 102),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1215,(R Z5547 u100 100),Z1215,Z1215⟩,⟨Z2189,Z6518,Z2189,Z2189⟩,⟨(R (R Z3049 u91 91) u124 124),(R (R (R Z7400 u16 16) u80 80) u82 82),(R (R Z3049 u91 91) u124 124),(R (R Z3049 u91 91) u124 124)⟩⟩,⟨⟨Z536,(R Z4815 u72 72),Z536,Z536⟩,⟨(R Z1460 u91 91),(R (R (R Z5804 u60 60) u102 102) u124 124),(R Z1460 u91 91),(R Z1460 u91 91)⟩,⟨(R u62 (R u45 Z2335 45) 62),Z6770,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨Z3452,(R (R Z7480 u16 16) u80 80),Z3452,Z3452⟩⟩,⟨⟨(R Z745 u16 16),(R Z5093 u102 102),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1611,Z6106,Z1611,Z1611⟩,⟨(R u49 Z2532 49),(R (R (R Z6934 u16 16) u80 80) u88 88),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3733,(R Z7645 u88 88),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4218 u102 102),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1111,(R Z5376 u100 100),Z1111,Z1111⟩,⟨(R (R u103 Z2027 103) u104 104),(R Z6374 u82 82),(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨Z2840,(R Z7232 u88 88),Z2840,Z2840⟩⟩,⟨⟨(R u40 Z357 40),(R (R Z4710 u60 60) u124 124),(R u40 Z357 40),(R u40 Z357 40)⟩,⟨Z1309,(R Z5613 u100 100),Z1309,Z1309⟩,⟨Z2237,Z6574,Z2237,Z2237⟩,⟨Z3244,(R (R Z7418 u16 16) u80 80),Z3244,Z3244⟩⟩,⟨⟨Z568,(R (R (R Z4856 u60 60) u72 72) u124 124),Z568,Z568⟩,⟨(R u93 Z1487 93),(R (R Z5972 u16 16) u80 80),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z6799 u82 82),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3498,(R (R Z7503 u82 82) u88 88),Z3498,Z3498⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z5162 u60 60) u102 102) u124 124),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6154,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2589 49),(R Z6973 u88 88),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3818,Z7693,Z3818,Z3818⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3881,Z7756,(R u65 Z21 65)⟩,⟨Z991,(R (R Z5244 u60 60) u124 124),Z991,Z991⟩,⟨(R Z1787 u39 39),(R (R Z6234 u16 16) u80 80),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R Z2654 u60 60),(R (R Z7073 u16 16) u80 80),(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨(R Z188 u72 72),(R (R Z4358 u60 60) u124 124),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1167,(R Z5443 u91 91),Z1167,Z1167⟩,⟨(R u109 Z2122 109),Z6426,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R (R Z2891 u88 88) u104 104),(R (R Z7304 u16 16) u80 80),(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨Z478,(R Z4768 u72 72),Z478,Z478⟩,⟨(R Z1359 u82 82),(R (R (R Z5699 u60 60) u91 91) u124 124),(R Z1359 u82 82),(R Z1359 u82 82)⟩,⟨Z2272,Z6676,Z2272,Z2272⟩,⟨(R (R Z3312 u124 124) u126 126),(R (R Z7440 u16 16) u80 80),(R (R Z3312 u124 124) u126 126),(R (R Z3312 u124 124) u126 126)⟩⟩,⟨⟨Z607,(R (R Z4949 u60 60) u124 124),Z607,Z607⟩,⟨(R u29 Z1508 29),Z6026,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2495 49),Z6833,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3591,(R Z7553 u82 82),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4036 u72 72),Z7841,(R u1 Z39 1)⟩,⟨Z1007,(R (R Z5311 u60 60) u124 124),Z1007,Z1007⟩,⟨Z1828,(R (R Z6310 u16 16) u80 80),Z1828,Z1828⟩,⟨(R u62 Z2749 62),(R Z7093 u82 82),(R u62 Z2749 62),(R u62 Z2749 62)⟩⟩,⟨⟨Z261,(R Z4510 u91 91),Z261,Z261⟩,⟨Z1202,(R Z5511 u100 100),Z1202,Z1202⟩,⟨Z2176,(R Z6476 u88 88),Z2176,Z2176⟩,⟨(R Z2996 u124 124),Z7344,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z505,(R (R Z4790 u72 72) u102 102),Z505,Z505⟩,⟨Z1419,(R (R Z5747 u60 60) u124 124),Z1419,Z1419⟩,⟨(R u109 Z2320 109),(R Z6736 u88 88),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3373,(R (R Z7458 u16 16) u80 80),Z3373,Z3373⟩⟩,⟨⟨(R Z692 u16 16),(R (R Z5044 u60 60) u124 124),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u29 Z1566 29),Z6068,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2519 113),Z6869,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3641,Z7604,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4134,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u93 Z1076 93),(R (R Z5349 u60 60) u124 124),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u40 Z1936 40),(R (R Z6346 u16 16) u80 80),(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨(R Z2812 u39 39),(R (R Z7193 u16 16) u80 80),(R Z2812 u39 39),(R Z2812 u39 39)⟩⟩,⟨⟨(R Z323 u39 39),(R (R (R Z4611 u60 60) u102 102) u124 124),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1219,(R Z5558 u102 102),Z1219,Z1219⟩,⟨Z2209,Z6542,Z2209,Z2209⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R (R Z7405 u16 16) u80 80) u82 82),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z545,(R Z4822 u72 72),Z545,Z545⟩,⟨(R (R Z1464 u91 91) u124 124),(R (R Z5840 u60 60) u124 124),(R (R Z1464 u91 91) u124 124),(R (R Z1464 u91 91) u124 124)⟩,⟨(R u62 (R u45 Z2339 45) 62),(R (R (R Z6781 u16 16) u80 80) u88 88),(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,⟨Z3458,(R (R Z7484 u16 16) u80 80),Z3458,Z3458⟩⟩,⟨⟨Z767,(R Z5117 u100 100),Z767,Z767⟩,⟨(R Z1629 u16 16),(R Z6114 u82 82),(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R u113 Z2553 113),(R (R Z6939 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3763,(R Z7653 u88 88),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4242 u60 60) u124 124),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1118,(R Z5389 u102 102),Z1118,Z1118⟩,⟨(R u40 Z2042 40),(R Z6382 u82 82),(R u40 Z2042 40),(R u40 Z2042 40)⟩,⟨(R u40 Z2846 40),Z7245,(R u40 Z2846 40),(R u40 Z2846 40)⟩⟩,⟨⟨Z365,(R Z4733 u72 72),Z365,Z365⟩,⟨Z1323,(R (R (R Z5622 u60 60) u102 102) u124 124),Z1323,Z1323⟩,⟨Z2241,Z6584,Z2241,Z2241⟩,⟨Z3263,(R (R Z7422 u16 16) u80 80),Z3263,Z3263⟩⟩,⟨⟨Z575,(R (R Z4862 u72 72) u100 100),Z575,Z575⟩,⟨(R u93 Z1491 93),Z5980,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2421 109),Z6808,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3506,(R (R Z7509 u82 82) u88 88),Z3506,Z3506⟩⟩,⟨⟨Z906,(R (R Z5187 u60 60) u124 124),Z906,Z906⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6170,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2603 113),Z6992,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3830,Z7703,Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3886,Z7776,(R u65 Z25 65)⟩,⟨Z995,(R Z5257 u91 91),Z995,Z995⟩,⟨(R u103 Z1808 103),Z6254,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R Z2676 u124 124),(R (R Z7078 u16 16) u80 80),(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨(R (R Z192 u72 72) u100 100),(R Z4386 u102 102),(R (R Z192 u72 72) u100 100),(R (R Z192 u72 72) u100 100)⟩,⟨Z1173,(R (R Z5461 u60 60) u124 124),Z1173,Z1173⟩,⟨Z2150,Z6436,Z2150,Z2150⟩,⟨(R u113 Z2933 113),(R (R Z7308 u82 82) u88 88),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z491,(R Z4773 u72 72),Z491,Z491⟩,⟨Z1370,(R (R Z5708 u100 100) u102 102),Z1370,Z1370⟩,⟨(R (R Z2292 u100 100) u124 124),Z6694,(R (R Z2292 u100 100) u124 124),(R (R Z2292 u100 100) u124 124)⟩,⟨Z3318,(R (R Z7444 u16 16) u80 80),Z3318,Z3318⟩⟩,⟨⟨(R Z614 u80 80),(R (R Z4963 u60 60) u124 124),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u93 Z1528 93),(R (R Z6042 u16 16) u80 80),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2507 113),Z6842,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3613,(R Z7567 u88 88),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4045 u72 72),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1024,(R Z5317 u100 100),Z1024,Z1024⟩,⟨Z1832,(R (R Z6322 u16 16) u80 80),Z1832,Z1832⟩,⟨Z2764,(R Z7113 u88 88),Z2764,Z2764⟩⟩,⟨⟨Z268,(R (R Z4544 u60 60) u124 124),Z268,Z268⟩,⟨Z1206,(R (R (R Z5529 u60 60) u91 91) u124 124),Z1206,Z1206⟩,⟨Z2181,(R Z6488 u88 88),Z2181,Z2181⟩,⟨Z3016,Z7353,Z3016,Z3016⟩⟩,⟨⟨Z509,(R Z4802 u72 72),Z509,Z509⟩,⟨Z1427,(R (R (R Z5771 u60 60) u100 100) u124 124),Z1427,Z1427⟩,⟨(R u109 Z2324 109),Z6753,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3385,(R (R Z7469 u16 16) u80 80),Z3385,Z3385⟩⟩,⟨⟨Z714,Z5073,Z714,Z714⟩,⟨(R u93 Z1581 93),Z6080,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2524 49),Z6874,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3647,Z7622,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4152 u100 100),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u93 Z1088 93),(R (R (R Z5360 u60 60) u91 91) u124 124),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u103 Z2015 103),(R (R Z6354 u82 82) u88 88),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u103 Z2821 103),(R (R Z7198 u16 16) u80 80),(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R u103 Z342 103),(R (R Z4662 u60 60) u124 124),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1226,(R (R Z5581 u60 60) u124 124),Z1226,Z1226⟩,⟨Z2220,Z6552,Z2220,Z2220⟩,⟨(R u62 (R Z3181 u61 61) 62),(R (R (R Z7409 u16 16) u80 80) u82 82),(R u62 (R Z3181 u61 61) 62),(R u62 (R Z3181 u61 61) 62)⟩⟩,⟨⟨(R Z559 u91 91),(R (R (R Z4835 u60 60) u72 72) u124 124),(R Z559 u91 91),(R Z559 u91 91)⟩,⟨(R u29 Z1470 29),(R (R Z5857 u60 60) u124 124),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R (R Z2381 u102 102) u126 126),(R (R Z6786 u16 16) u80 80),(R (R Z2381 u102 102) u126 126),(R (R Z2381 u102 102) u126 126)⟩,⟨Z3464,(R (R Z7489 u82 82) u88 88),Z3464,Z3464⟩⟩,⟨⟨(R Z774 u80 80),(R (R (R Z5135 u60 60) u91 91) u124 124),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1639,Z6128,Z1639,Z1639⟩,⟨Z2575,(R (R Z6944 u16 16) u80 80),Z2575,Z2575⟩,⟨Z3773,(R Z7667 u88 88),Z3773,Z3773⟩⟩⟩,⟨⟨⟨Z158,(R (R Z4302 u60 60) u124 124),Z158,Z158⟩,⟨(R (R Z1142 u82 82) u88 88),Z5414,(R (R Z1142 u82 82) u88 88),(R (R Z1142 u82 82) u88 88)⟩,⟨(R u40 Z2046 40),(R Z6390 u82 82),(R u40 Z2046 40),(R u40 Z2046 40)⟩,⟨Z2853,Z7264,Z2853,Z2853⟩⟩,⟨⟨(R Z374 u16 16),(R (R Z4741 u72 72) u100 100),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1336,(R (R Z5644 u60 60) u124 124),Z1336,Z1336⟩,⟨Z2246,Z6596,Z2246,Z2246⟩,⟨(R u62 Z3268 62),(R (R (R Z7427 u16 16) u80 80) u88 88),(R u62 Z3268 62),(R u62 Z3268 62)⟩⟩,⟨⟨Z585,(R (R (R (R Z4873 u60 60) u72 72) u102 102) u124 124),Z585,Z585⟩,⟨(R u93 Z1495 93),Z5990,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2435,Z6815,Z2435,Z2435⟩,⟨Z3536,(R Z7522 u82 82),Z3536,Z3536⟩⟩,⟨⟨Z959,Z5197,Z959,Z959⟩,⟨Z1733,Z6182,Z1733,Z1733⟩,⟨(R u113 Z2613 113),Z7003,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3857,Z7716,Z3857,Z3857⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z3990 u72 72),Z7786,(R u65 Z29 65)⟩,⟨Z999,(R Z5271 u100 100),Z999,Z999⟩,⟨Z1820,(R (R (R Z6294 u16 16) u80 80) u82 82),Z1820,Z1820⟩,⟨(R (R Z2680 u100 100) u124 124),(R Z7082 u82 82),(R (R Z2680 u100 100) u124 124),(R (R Z2680 u100 100) u124 124)⟩⟩,⟨⟨(R u65 Z221 65),Z4426,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1193,(R (R (R Z5470 u60 60) u100 100) u124 124),Z1193,Z1193⟩,⟨Z2157,(R Z6454 u88 88),Z2157,Z2157⟩,⟨Z2946,(R Z7314 u82 82),Z2946,Z2946⟩⟩,⟨⟨Z497,(R Z4780 u72 72),Z497,Z497⟩,⟨Z1383,(R Z5721 u102 102),Z1383,Z1383⟩,⟨(R (R u45 Z2312 45) u61 61),Z6721,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3337,(R (R Z7449 u16 16) u80 80),Z3337,Z3337⟩⟩,⟨⟨Z618,(R (R Z4992 u91 91) u100 100),Z618,Z618⟩,⟨(R u93 Z1534 93),Z6052,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2511 113),Z6847,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3618,(R Z7575 u88 88),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4054,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1037 u82 82) u88 88),Z5329,(R (R Z1037 u82 82) u88 88),(R (R Z1037 u82 82) u88 88)⟩,⟨(R u40 Z1836 40),(R (R Z6330 u16 16) u80 80),(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R Z2783 u102 102),Z7162,(R Z2783 u102 102),(R Z2783 u102 102)⟩⟩,⟨⟨(R Z294 u72 72),(R Z4576 u100 100),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1210,(R (R Z5539 u60 60) u124 124),Z1210,Z1210⟩,⟨Z2185,Z6506,Z2185,Z2185⟩,⟨Z3042,Z7386,Z3042,Z3042⟩⟩,⟨⟨Z518,(R Z4809 u72 72),Z518,Z518⟩,⟨Z1450,(R (R (R Z5780 u60 60) u100 100) u124 124),Z1450,Z1450⟩,⟨Z2329,(R (R Z6764 u16 16) u80 80),Z2329,Z2329⟩,⟨Z3433,(R (R Z7473 u16 16) u80 80),Z3433,Z3433⟩⟩,⟨⟨(R Z720 u80 80),Z5081,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1594 93),Z6088,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2528 49),(R (R Z6902 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3710,(R Z7638 u88 88),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4178 u60 60) u124 124),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1098,Z5369,Z1098,Z1098⟩,⟨(R u103 Z2022 103),(R Z6362 u82 82),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2831,Z7224,Z2831,Z2831⟩⟩,⟨⟨(R u103 Z346 103),Z4696,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u93 Z1287 93),(R Z5597 u91 91),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2225,Z6560,Z2225,Z2225⟩,⟨Z3216,(R (R Z7413 u16 16) u80 80),Z3216,Z3216⟩⟩,⟨⟨(R Z563 u91 91),(R (R Z4849 u72 72) u100 100),(R Z563 u91 91),(R Z563 u91 91)⟩,⟨(R (R u29 Z1483 29) u61 61),Z5956,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u45 Z2394 45),(R (R Z6791 u16 16) u80 80),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3491,(R Z7496 u82 82),Z3491,Z3491⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5148 u100 100) u102 102),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1655 u80 80),Z6144,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2579 49),Z6961,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3799,(R Z7685 u88 88),Z3799,Z3799⟩⟩⟩,⟨⟨⟨Z162,(R Z4322 u91 91),Z162,Z162⟩,⟨(R Z1146 u82 82),(R (R Z5428 u60 60) u124 124),(R Z1146 u82 82),(R Z1146 u82 82)⟩,⟨(R u40 (R Z2051 u39 39) 40),(R Z6398 u82 82),(R u40 (R Z2051 u39 39) 40),(R u40 (R Z2051 u39 39) 40)⟩,⟨(R u40 Z2860 40),Z7290,(R u40 Z2860 40),(R u40 Z2860 40)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4752 u72 72),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1346,(R (R (R Z5660 u60 60) u91 91) u124 124),Z1346,Z1346⟩,⟨Z2253,Z6636,Z2253,Z2253⟩,⟨(R u62 Z3279 62),(R (R (R Z7431 u16 16) u80 80) u88 88),(R u62 Z3279 62),(R u62 Z3279 62)⟩⟩,⟨⟨(R Z591 u16 16),(R (R (R Z4898 u60 60) u72 72) u124 124),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1500,Z6004,Z1500,Z1500⟩,⟨Z2473,(R Z6820 u88 88),Z2473,Z2473⟩,⟨Z3546,(R Z7533 u82 82),Z3546,Z3546⟩⟩,⟨⟨Z969,Z5209,Z969,Z969⟩,⟨Z1758,Z6194,Z1758,Z1758⟩,⟨(R u113 Z2617 113),Z7019,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3873,Z7735,Z3873,Z3873⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3878,Z7749,(R u1 Z18 1)⟩,⟨(R Z988 u91 91),Z5224,(R Z988 u91 91),(R Z988 u91 91)⟩,⟨Z1765,Z6218,Z1765,Z1765⟩,⟨Z2651,(R (R Z7069 u16 16) u80 80),Z2651,Z2651⟩⟩,⟨⟨Z167,Z4342,Z167,Z167⟩,⟨Z1158,Z5439,Z1158,Z1158⟩,⟨(R u109 Z2115 109),Z6414,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R Z2887 u104 104),(R (R Z7300 u16 16) u80 80),(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨Z471,(R Z4761 u72 72),Z471,Z471⟩,⟨Z1356,(R (R (R (R Z5677 u60 60) u91 91) u102 102) u124 124),Z1356,Z1356⟩,⟨(R Z2266 u60 60),Z6658,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3300,(R (R Z7437 u16 16) u80 80),Z3300,Z3300⟩⟩,⟨⟨Z601,(R (R Z4934 u60 60) u124 124),Z601,Z601⟩,⟨(R u29 Z1505 29),Z6016,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R (R Z2486 u80 80) u104 104),Z6829,(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,⟨Z3581,(R Z7549 u82 82),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4016 u72 72) u102 102),Z7822,(R u1 Z36 1)⟩,⟨Z1004,(R (R Z5300 u60 60) u124 124),Z1004,Z1004⟩,⟨(R u40 Z1825 40),(R (R (R Z6304 u16 16) u80 80) u88 88),(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨Z2734,(R Z7089 u82 82),Z2734,Z2734⟩⟩,⟨⟨Z244,(R Z4472 u91 91),Z244,Z244⟩,⟨(R Z1198 u88 88),(R (R Z5491 u60 60) u124 124),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2171,(R Z6470 u88 88),Z2171,Z2171⟩,⟨(R (R Z2993 u124 124) u126 126),Z7323,(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨Z502,(R (R Z4787 u72 72) u91 91),Z502,Z502⟩,⟨Z1415,(R (R Z5740 u60 60) u124 124),Z1415,Z1415⟩,⟨(R u109 Z2317 109),Z6732,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3355,(R (R Z7455 u16 16) u80 80),Z3355,Z3355⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z5017 u100 100),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1557 29),Z6062,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2516 113),Z6863,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3635,Z7590,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z4106,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨Z1042,(R Z5342 u100 100),Z1042,Z1042⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z6340 u16 16) u80 80),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2796,(R (R (R Z7190 u16 16) u80 80) u88 88),Z2796,Z2796⟩⟩,⟨⟨(R (R Z299 u72 72) u102 102),(R Z4606 u102 102),(R (R Z299 u72 72) u102 102),(R (R Z299 u72 72) u102 102)⟩,⟨Z1216,(R (R (R Z5548 u60 60) u100 100) u124 124),Z1216,Z1216⟩,⟨Z2197,Z6520,Z2197,Z2197⟩,⟨(R (R Z3050 u91 91) u124 124),(R (R (R Z7401 u16 16) u80 80) u82 82),(R (R Z3050 u91 91) u124 124),(R (R Z3050 u91 91) u124 124)⟩⟩,⟨⟨Z539,(R (R Z4816 u72 72) u100 100),Z539,Z539⟩,⟨(R (R Z1461 u91 91) u124 124),(R (R (R Z5808 u60 60) u102 102) u124 124),(R (R Z1461 u91 91) u124 124),(R (R Z1461 u91 91) u124 124)⟩,⟨(R u45 Z2336 45),Z6777,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3454,(R (R Z7481 u16 16) u80 80),Z3454,Z3454⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z5099 u60 60) u124 124),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1624,Z6108,Z1624,Z1624⟩,⟨(R u113 Z2549 113),(R (R Z6935 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3756,(R Z7646 u88 88),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4226,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1114,(R Z5378 u100 100),Z1114,Z1114⟩,⟨(R (R u103 Z2028 103) u104 104),(R Z6376 u82 82),(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨Z2841,(R Z7235 u88 88),Z2841,Z2841⟩⟩,⟨⟨Z359,(R (R Z4712 u60 60) u124 124),Z359,Z359⟩,⟨Z1311,(R (R (R Z5614 u60 60) u100 100) u124 124),Z1311,Z1311⟩,⟨Z2238,Z6576,Z2238,Z2238⟩,⟨Z3258,(R (R Z7419 u16 16) u80 80),Z3258,Z3258⟩⟩,⟨⟨Z569,(R Z4858 u72 72),Z569,Z569⟩,⟨(R u93 Z1488 93),(R Z5974 u82 82),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2411 109),(R Z6801 u82 82),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3500,(R (R Z7505 u82 82) u88 88),Z3500,Z3500⟩⟩,⟨⟨Z894,(R Z5164 u102 102),Z894,Z894⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6156,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2590 49),(R Z6975 u88 88),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3821,Z7694,Z3821,Z3821⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3882,Z7757,(R u65 Z22 65)⟩,⟨Z992,(R (R Z5248 u91 91) u100 100),Z992,Z992⟩,⟨(R Z1788 u39 39),(R (R Z6236 u16 16) u80 80),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2661,(R (R Z7075 u16 16) u80 80),Z2661,Z2661⟩⟩,⟨⟨(R (R Z189 u72 72) u100 100),(R Z4374 u91 91),(R (R Z189 u72 72) u100 100),(R (R Z189 u72 72) u100 100)⟩,⟨Z1169,(R (R (R Z5451 u60 60) u91 91) u124 124),Z1169,Z1169⟩,⟨(R u109 Z2128 109),Z6428,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R (R Z2892 u88 88) u104 104),(R (R Z7305 u16 16) u80 80),(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨Z486,(R Z4769 u72 72),Z486,Z486⟩,⟨Z1362,(R (R (R Z5702 u60 60) u91 91) u124 124),Z1362,Z1362⟩,⟨Z2275,Z6680,Z2275,Z2275⟩,⟨(R (R Z3313 u124 124) u126 126),(R (R Z7441 u16 16) u80 80),(R (R Z3313 u124 124) u126 126),(R (R Z3313 u124 124) u126 126)⟩⟩,⟨⟨Z611,Z4952,Z611,Z611⟩,⟨(R u62 (R u29 Z1509 29) 62),Z6030,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u49 Z2496 49),Z6838,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3594,(R Z7554 u82 82),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z4038 u60 60) u72 72) u124 124),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1008,Z5313,Z1008,Z1008⟩,⟨(R u40 Z1829 40),(R (R Z6312 u16 16) u80 80),(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R u62 Z2751 62),(R Z7095 u88 88),(R u62 Z2751 62),(R u62 Z2751 62)⟩⟩,⟨⟨Z262,Z4534,Z262,Z262⟩,⟨Z1203,(R (R Z5518 u60 60) u124 124),Z1203,Z1203⟩,⟨Z2177,(R Z6478 u88 88),Z2177,Z2177⟩,⟨(R Z2997 u126 126),Z7346,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z506,(R (R (R Z4796 u60 60) u72 72) u124 124),Z506,Z506⟩,⟨Z1421,(R (R Z5751 u60 60) u124 124),Z1421,Z1421⟩,⟨(R u109 Z2321 109),Z6742,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3375,(R (R Z7459 u16 16) u80 80),Z3375,Z3375⟩⟩,⟨⟨(R Z694 u16 16),(R (R Z5055 u60 60) u124 124),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1567 29),Z6074,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2521 113),Z6871,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3642,Z7612,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4138,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u93 Z1077 93),(R Z5352 u91 91),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u40 Z1937 40),(R (R Z6348 u16 16) u80 80),(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R u103 Z2816 103),(R (R Z7195 u16 16) u80 80),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R Z325 u39 39),(R (R (R Z4612 u60 60) u102 102) u124 124),(R Z325 u39 39),(R Z325 u39 39)⟩,⟨Z1220,(R (R Z5569 u60 60) u124 124),Z1220,Z1220⟩,⟨Z2212,Z6544,Z2212,Z2212⟩,⟨(R u62 Z3169 62),(R (R (R Z7406 u16 16) u80 80) u82 82),(R u62 Z3169 62),(R u62 Z3169 62)⟩⟩,⟨⟨Z547,(R (R (R Z4823 u60 60) u72 72) u124 124),Z547,Z547⟩,⟨(R Z1465 u124 124),(R (R Z5847 u60 60) u124 124),(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u109 Z2356 109),(R (R Z6782 u16 16) u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3460,(R (R Z7486 u16 16) u80 80),Z3460,Z3460⟩⟩,⟨⟨(R Z771 u80 80),(R Z5118 u102 102),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R Z1630 u16 16),Z6118,(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨(R u113 Z2554 113),(R (R Z6940 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3765,(R Z7655 u88 88),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4250,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1119,(R (R Z5400 u60 60) u124 124),Z1119,Z1119⟩,⟨(R u40 Z2043 40),(R Z6384 u82 82),(R u40 Z2043 40),(R u40 Z2043 40)⟩,⟨Z2847,Z7248,Z2847,Z2847⟩⟩,⟨⟨(R u40 Z366 40),(R Z4736 u72 72),(R u40 Z366 40),(R u40 Z366 40)⟩,⟨Z1327,(R Z5624 u102 102),Z1327,Z1327⟩,⟨Z2242,Z6586,Z2242,Z2242⟩,⟨Z3264,(R (R (R Z7423 u16 16) u80 80) u88 88),Z3264,Z3264⟩⟩,⟨⟨Z579,(R (R Z4863 u72 72) u100 100),Z579,Z579⟩,⟨(R u93 Z1492 93),(R Z5984 u88 88),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6809,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3527,(R Z7512 u82 82),Z3527,Z3527⟩⟩,⟨⟨Z907,(R (R Z5191 u60 60) u124 124),Z907,Z907⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6174 u16 16) u80 80),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2604 113),Z6994,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3847,Z7704,Z3847,Z3847⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3974 u72 72),Z7781,(R u65 Z26 65)⟩,⟨Z996,(R Z5259 u102 102),Z996,Z996⟩,⟨(R u103 Z1809 103),Z6278,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R Z2677 u100 100),(R (R Z7079 u16 16) u80 80),(R Z2677 u100 100),(R Z2677 u100 100)⟩⟩,⟨⟨(R (R Z193 u72 72) u100 100),Z4402,(R (R Z193 u72 72) u100 100),(R (R Z193 u72 72) u100 100)⟩,⟨Z1186,(R (R Z5464 u100 100) u102 102),Z1186,Z1186⟩,⟨Z2151,Z6438,Z2151,Z2151⟩,⟨(R u113 Z2934 113),(R Z7309 u82 82),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z492,(R (R Z4774 u72 72) u100 100),Z492,Z492⟩,⟨Z1378,(R Z5712 u100 100),Z1378,Z1378⟩,⟨(R (R Z2293 u100 100) u124 124),(R (R Z6716 u16 16) u80 80),(R (R Z2293 u100 100) u124 124),(R (R Z2293 u100 100) u124 124)⟩,⟨Z3321,(R (R Z7446 u16 16) u80 80),Z3321,Z3321⟩⟩,⟨⟨Z615,(R Z4981 u100 100),Z615,Z615⟩,⟨(R u93 Z1529 93),(R Z6046 u82 82),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2508 113),Z6843,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3614,(R Z7571 u88 88),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4046 u72 72),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1025,(R Z5318 u102 102),Z1025,Z1025⟩,⟨Z1833,(R (R Z6324 u16 16) u80 80),Z1833,Z1833⟩,⟨Z2773,Z7118,Z2773,Z2773⟩⟩,⟨⟨Z270,Z4550,Z270,Z270⟩,⟨Z1207,(R Z5531 u91 91),Z1207,Z1207⟩,⟨Z2182,Z6494,Z2182,Z2182⟩,⟨Z3018,Z7364,Z3018,Z3018⟩⟩,⟨⟨Z510,(R (R Z4803 u72 72) u100 100),Z510,Z510⟩,⟨Z1430,(R Z5774 u100 100),Z1430,Z1430⟩,⟨(R u109 Z2325 109),Z6754,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3393,(R (R Z7470 u16 16) u80 80),Z3393,Z3393⟩⟩,⟨⟨Z715,Z5075,Z715,Z715⟩,⟨(R u93 Z1582 93),Z6082,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2525 49),Z6875,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3649,(R Z7633 u88 88),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4156 u102 102),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1091,(R Z5363 u100 100),Z1091,Z1091⟩,⟨(R u103 Z2016 103),(R (R Z6356 u82 82) u88 88),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2822,(R (R Z7199 u16 16) u80 80),Z2822,Z2822⟩⟩,⟨⟨Z343,Z4670,Z343,Z343⟩,⟨Z1227,(R (R Z5585 u60 60) u124 124),Z1227,Z1227⟩,⟨Z2222,Z6554,Z2222,Z2222⟩,⟨(R u62 (R Z3182 u61 61) 62),(R (R (R Z7410 u16 16) u80 80) u82 82),(R u62 (R Z3182 u61 61) 62),(R u62 (R Z3182 u61 61) 62)⟩⟩,⟨⟨Z560,(R (R Z4838 u72 72) u91 91),Z560,Z560⟩,⟨(R u29 Z1473 29),(R (R Z5867 u60 60) u124 124),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2383 45),(R (R Z6787 u16 16) u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3465,(R Z7490 u82 82),Z3465,Z3465⟩⟩,⟨⟨Z776,(R Z5138 u100 100),Z776,Z776⟩,⟨Z1645,Z6130,Z1645,Z1645⟩,⟨(R u49 Z2576 49),(R Z6950 u82 82),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3793,(R Z7668 u88 88),Z3793,Z3793⟩⟩⟩,⟨⟨⟨Z159,Z4310,Z159,Z159⟩,⟨(R (R Z1143 u82 82) u88 88),(R (R Z5416 u60 60) u124 124),(R (R Z1143 u82 82) u88 88),(R (R Z1143 u82 82) u88 88)⟩,⟨(R u40 Z2048 40),(R Z6392 u82 82),(R u40 Z2048 40),(R u40 Z2048 40)⟩,⟨(R u40 Z2854 40),Z7278,(R u40 Z2854 40),(R u40 Z2854 40)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4744 u72 72),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1337,(R (R Z5647 u60 60) u124 124),Z1337,Z1337⟩,⟨Z2247,Z6600,Z2247,Z2247⟩,⟨Z3273,(R (R (R Z7428 u16 16) u80 80) u88 88),Z3273,Z3273⟩⟩,⟨⟨(R Z586 u16 16),(R (R (R Z4886 u60 60) u72 72) u124 124),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u93 Z1496 93),Z5992,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u40 Z2452 40),Z6817,(R u40 Z2452 40),(R u40 Z2452 40)⟩,⟨Z3540,(R Z7524 u82 82),Z3540,Z3540⟩⟩,⟨⟨Z960,(R Z5199 u102 102),Z960,Z960⟩,⟨Z1735,(R Z6188 u88 88),Z1735,Z1735⟩,⟨(R u113 Z2614 113),Z7004,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3861,Z7722,Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z3994 u72 72),Z7795,(R u65 Z30 65)⟩,⟨Z1000,(R (R (R Z5274 u60 60) u100 100) u124 124),Z1000,Z1000⟩,⟨Z1821,(R (R (R Z6296 u16 16) u80 80) u82 82),Z1821,Z1821⟩,⟨(R u49 Z2682 49),(R Z7084 u82 82),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u65 Z226 65),Z4442,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1194,(R Z5472 u100 100),Z1194,Z1194⟩,⟨Z2159,(R Z6456 u88 88),Z2159,Z2159⟩,⟨(R u62 Z2965 62),(R Z7316 u82 82),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨Z498,(R (R (R Z4781 u60 60) u72 72) u124 124),Z498,Z498⟩,⟨Z1384,(R (R (R Z5722 u60 60) u102 102) u124 124),Z1384,Z1384⟩,⟨(R u109 Z2313 109),Z6722,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3339,(R (R Z7450 u16 16) u80 80),Z3339,Z3339⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R (R Z4999 u60 60) u91 91) u124 124),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1553,(R Z6054 u88 88),Z1553,Z1553⟩,⟨(R u113 Z2512 113),Z6849,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3619,(R Z7577 u88 88),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4070,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1038 u82 82) u88 88),(R Z5330 u100 100),(R (R Z1038 u82 82) u88 88),(R (R Z1038 u82 82) u88 88)⟩,⟨(R u40 Z1837 40),(R (R Z6332 u16 16) u80 80),(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R (R Z2784 u102 102) u126 126),(R (R Z7173 u16 16) u80 80),(R (R Z2784 u102 102) u126 126),(R (R Z2784 u102 102) u126 126)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),(R (R (R Z4578 u60 60) u100 100) u124 124),(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨Z1211,(R (R Z5542 u100 100) u102 102),Z1211,Z1211⟩,⟨Z2186,Z6508,Z2186,Z2186⟩,⟨(R Z3046 u124 124),Z7387,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨Z519,(R (R (R Z4810 u60 60) u72 72) u124 124),Z519,Z519⟩,⟨Z1451,(R (R (R Z5783 u60 60) u100 100) u124 124),Z1451,Z1451⟩,⟨(R u62 (R u45 Z2332 45) 62),Z6766,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨Z3434,(R (R Z7476 u16 16) u80 80),Z3434,Z3434⟩⟩,⟨⟨(R Z721 u80 80),(R (R Z5085 u60 60) u124 124),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1595 93),Z6090,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2529 49),(R Z6918 u82 82),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3722,(R Z7640 u88 88),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4180 u60 60) u124 124),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1101,(R (R Z5370 u60 60) u124 124),Z1101,Z1101⟩,⟨(R (R u103 Z2024 103) u104 104),(R Z6364 u82 82),(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨(R u103 Z2832 103),Z7226,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R Z347 u72 72),(R (R Z4698 u60 60) u124 124),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u93 Z1299 93),Z5603,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2229,Z6562,Z2229,Z2229⟩,⟨(R Z3234 u61 61),(R (R Z7414 u16 16) u80 80),(R Z3234 u61 61),(R Z3234 u61 61)⟩⟩,⟨⟨(R Z564 u91 91),(R (R Z4850 u72 72) u102 102),(R Z564 u91 91),(R Z564 u91 91)⟩,⟨(R u93 Z1484 93),Z5958,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2395 45),(R (R Z6792 u16 16) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3493,(R Z7498 u82 82),Z3493,Z3493⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5150 u100 100),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R Z1656 u80 80) u88 88),Z6146,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u49 Z2586 49),Z6964,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3800,Z7688,Z3800,Z3800⟩⟩⟩,⟨⟨⟨Z163,Z4326,Z163,Z163⟩,⟨(R (R Z1147 u82 82) u88 88),(R Z5431 u91 91),(R (R Z1147 u82 82) u88 88),(R (R Z1147 u82 82) u88 88)⟩,⟨(R u40 (R Z2053 u39 39) 40),(R Z6402 u88 88),(R u40 (R Z2053 u39 39) 40),(R u40 (R Z2053 u39 39) 40)⟩,⟨Z2867,(R (R (R Z7293 u16 16) u80 80) u82 82),Z2867,Z2867⟩⟩,⟨⟨(R u65 Z447 65),(R Z4753 u72 72),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1349,(R (R Z5666 u91 91) u100 100),Z1349,Z1349⟩,⟨Z2255,Z6638,Z2255,Z2255⟩,⟨(R u62 Z3280 62),(R (R (R Z7432 u16 16) u80 80) u88 88),(R u62 Z3280 62),(R u62 Z3280 62)⟩⟩,⟨⟨Z593,(R (R (R Z4902 u60 60) u72 72) u124 124),Z593,Z593⟩,⟨(R u29 Z1501 29),Z6006,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R Z2482 u104 104),(R Z6822 u88 88),(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3547,(R Z7534 u82 82),Z3547,Z3547⟩⟩,⟨⟨(R Z983 u91 91),Z5211,(R Z983 u91 91),(R Z983 u91 91)⟩,⟨(R (R Z1759 u100 100) u102 102),Z6198,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨Z2626,Z7024,Z2626,Z2626⟩,⟨Z3874,Z7738,Z3874,Z3874⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3879,Z7750,(R u65 Z19 65)⟩,⟨Z989,(R (R Z5232 u60 60) u124 124),Z989,Z989⟩,⟨Z1773,Z6224,Z1773,Z1773⟩,⟨(R Z2652 u60 60),(R (R (R Z7070 u16 16) u80 80) u88 88),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z175,Z4350,Z175,Z175⟩,⟨Z1160,(R (R Z5440 u60 60) u124 124),Z1160,Z1160⟩,⟨(R u109 Z2116 109),Z6422,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R (R Z2889 u88 88) u104 104),(R (R Z7301 u16 16) u80 80),(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨Z472,(R (R (R Z4765 u60 60) u72 72) u124 124),Z472,Z472⟩,⟨(R Z1357 u82 82),(R (R Z5679 u91 91) u102 102),(R Z1357 u82 82),(R Z1357 u82 82)⟩,⟨(R Z2268 u60 60),Z6660,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨Z3310,(R (R Z7438 u16 16) u80 80),Z3310,Z3310⟩⟩,⟨⟨Z605,Z4939,Z605,Z605⟩,⟨(R u29 Z1506 29),Z6020,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R (R Z2487 u80 80) u104 104),Z6830,(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,⟨Z3585,(R Z7551 u82 82),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4030 u72 72),Z7833,(R u1 Z37 1)⟩,⟨Z1005,(R (R Z5304 u60 60) u124 124),Z1005,Z1005⟩,⟨Z1826,(R (R Z6306 u16 16) u80 80),Z1826,Z1826⟩,⟨(R u62 Z2742 62),(R Z7091 u82 82),(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨Z247,(R Z4498 u91 91),Z247,Z247⟩,⟨(R Z1199 u88 88),(R (R Z5503 u60 60) u124 124),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2174,(R Z6472 u88 88),Z2174,Z2174⟩,⟨(R (R Z2994 u124 124) u126 126),(R Z7340 u88 88),(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨Z503,(R Z4788 u72 72),Z503,Z503⟩,⟨Z1416,Z5742,Z1416,Z1416⟩,⟨(R u109 Z2318 109),(R (R Z6733 u16 16) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3357,(R (R Z7456 u16 16) u80 80),Z3357,Z3357⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R (R Z5018 u60 60) u100 100) u124 124),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1564 29),Z6064,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2517 113),Z6864,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3637,Z7591,Z3637,Z3637⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4110 u60 60) u124 124),Z88,Z88⟩,⟨(R u29 Z1044 29),Z5345,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u109 Z1917 109),(R (R Z6342 u16 16) u80 80),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R Z2810 u39 39),(R (R Z7191 u16 16) u80 80),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z300,(R Z4608 u102 102),Z300,Z300⟩,⟨Z1217,(R Z5552 u102 102),Z1217,Z1217⟩,⟨Z2198,Z6524,Z2198,Z2198⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R (R Z7402 u16 16) u80 80) u82 82),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z542,(R (R Z4817 u72 72) u102 102),Z542,Z542⟩,⟨(R (R Z1462 u91 91) u124 124),(R (R (R Z5811 u60 60) u102 102) u124 124),(R (R Z1462 u91 91) u124 124),(R (R Z1462 u91 91) u124 124)⟩,⟨(R u62 (R u45 Z2337 45) 62),(R (R (R Z6779 u16 16) u80 80) u82 82),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨Z3455,(R (R Z7482 u16 16) u80 80),Z3455,Z3455⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z5112 u60 60) u124 124),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R Z1627 u16 16),(R (R Z6110 u16 16) u80 80),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 Z2550 113),(R (R Z6936 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3758,(R Z7647 u88 88),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4230,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1116,(R (R (R Z5379 u60 60) u100 100) u124 124),Z1116,Z1116⟩,⟨(R u103 Z2029 103),(R Z6378 u82 82),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u40 Z2843 40),Z7238,(R u40 Z2843 40),(R u40 Z2843 40)⟩⟩,⟨⟨(R u40 Z360 40),(R (R Z4726 u60 60) u124 124),(R u40 Z360 40),(R u40 Z360 40)⟩,⟨Z1321,(R Z5618 u102 102),Z1321,Z1321⟩,⟨Z2239,Z6578,Z2239,Z2239⟩,⟨Z3260,(R (R Z7420 u16 16) u80 80),Z3260,Z3260⟩⟩,⟨⟨Z573,(R (R (R Z4859 u72 72) u100 100) u102 102),Z573,Z573⟩,⟨(R u93 Z1489 93),(R Z5976 u82 82),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2412 109),(R Z6803 u82 82),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3501,(R (R Z7506 u82 82) u88 88),Z3501,Z3501⟩⟩,⟨⟨Z904,(R (R Z5175 u60 60) u124 124),Z904,Z904⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6162,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2591 49),(R Z6979 u88 88),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3823,Z7696,Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3883,Z7758,(R u65 Z23 65)⟩,⟨Z993,(R (R Z5249 u91 91) u102 102),Z993,Z993⟩,⟨Z1789,(R Z6238 u82 82),Z1789,Z1789⟩,⟨Z2667,(R (R Z7076 u16 16) u80 80),Z2667,Z2667⟩⟩,⟨⟨(R (R Z190 u72 72) u100 100),Z4378,(R (R Z190 u72 72) u100 100),(R (R Z190 u72 72) u100 100)⟩,⟨Z1171,(R Z5455 u102 102),Z1171,Z1171⟩,⟨Z2133,Z6432,Z2133,Z2133⟩,⟨(R u49 Z2895 49),(R (R Z7306 u16 16) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z488,(R Z4770 u72 72),Z488,Z488⟩,⟨Z1368,(R Z5704 u91 91),Z1368,Z1368⟩,⟨Z2281,Z6690,Z2281,Z2281⟩,⟨(R Z3314 u126 126),(R (R Z7442 u16 16) u80 80),(R Z3314 u126 126),(R Z3314 u126 126)⟩⟩,⟨⟨(R Z612 u80 80),Z4953,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u62 (R u29 Z1510 29) 62),Z6034,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u49 Z2505 49),Z6839,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3595,(R Z7556 u82 82),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4039 u60 60) u72 72) u124 124),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1009,Z5314,Z1009,Z1009⟩,⟨(R u40 Z1830 40),(R (R Z6314 u16 16) u80 80),(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R u62 Z2754 62),Z7101,(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨Z263,Z4538,Z263,Z263⟩,⟨Z1204,(R Z5521 u91 91),Z1204,Z1204⟩,⟨Z2178,(R Z6480 u88 88),Z2178,Z2178⟩,⟨(R (R Z2998 u124 124) u126 126),Z7347,(R (R Z2998 u124 124) u126 126),(R (R Z2998 u124 124) u126 126)⟩⟩,⟨⟨Z507,(R Z4799 u72 72),Z507,Z507⟩,⟨Z1424,(R (R Z5757 u100 100) u102 102),Z1424,Z1424⟩,⟨(R u109 Z2322 109),Z6743,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3382,(R (R Z7460 u16 16) u80 80),Z3382,Z3382⟩⟩,⟨⟨(R Z695 u16 16),(R Z5063 u100 100),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1568 29),Z6076,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨Z2522,Z6872,Z2522,Z2522⟩,⟨Z3644,Z7618,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4142 u91 91),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u93 Z1082 93),(R (R Z5353 u91 91) u100 100),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u40 Z1940 40),(R Z6350 u82 82),(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨(R u103 Z2819 103),(R (R Z7196 u16 16) u80 80),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z340,(R Z4618 u102 102),Z340,Z340⟩,⟨Z1221,(R (R Z5574 u60 60) u124 124),Z1221,Z1221⟩,⟨Z2217,Z6546,Z2217,Z2217⟩,⟨(R u62 (R Z3179 u61 61) 62),(R (R (R Z7407 u16 16) u80 80) u82 82),(R u62 (R Z3179 u61 61) 62),(R u62 (R Z3179 u61 61) 62)⟩⟩,⟨⟨Z551,(R (R Z4828 u72 72) u100 100),Z551,Z551⟩,⟨(R u29 Z1468 29),(R (R Z5851 u60 60) u124 124),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2359 109),(R (R Z6783 u16 16) u80 80),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3462,(R (R Z7487 u16 16) u80 80),Z3462,Z3462⟩⟩,⟨⟨(R Z772 u80 80),(R (R Z5124 u60 60) u124 124),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R Z1631 u16 16),Z6120,(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨(R u113 Z2556 113),(R (R Z6941 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3769,(R Z7657 u88 88),Z3769,Z3769⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4266 u91 91),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1121,(R (R Z5405 u60 60) u124 124),Z1121,Z1121⟩,⟨(R u40 Z2044 40),(R Z6386 u82 82),(R u40 Z2044 40),(R u40 Z2044 40)⟩,⟨Z2849,Z7254,Z2849,Z2849⟩⟩,⟨⟨(R u40 Z369 40),(R Z4737 u72 72),(R u40 Z369 40),(R u40 Z369 40)⟩,⟨Z1328,Z5634,Z1328,Z1328⟩,⟨Z2243,Z6592,Z2243,Z2243⟩,⟨(R u62 Z3266 62),(R (R (R Z7424 u16 16) u80 80) u88 88),(R u62 Z3266 62),(R u62 Z3266 62)⟩⟩,⟨⟨Z580,(R (R (R (R Z4865 u60 60) u72 72) u100 100) u124 124),Z580,Z580⟩,⟨(R u93 Z1493 93),Z5986,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6811,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3530,(R Z7513 u82 82),Z3530,Z3530⟩⟩,⟨⟨Z936,Z5193,Z936,Z936⟩,⟨Z1712,(R Z6178 u82 82),Z1712,Z1712⟩,⟨(R u113 Z2605 113),Z6995,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3850,Z7712,Z3850,Z3850⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3982 u72 72),Z7784,(R u65 Z27 65)⟩,⟨Z997,(R (R Z5265 u60 60) u124 124),Z997,Z997⟩,⟨(R Z1815 u100 100),Z6282,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R (R Z2678 u100 100) u124 124),(R (R Z7080 u16 16) u80 80),(R (R Z2678 u100 100) u124 124),(R (R Z2678 u100 100) u124 124)⟩⟩,⟨⟨Z194,(R (R Z4410 u60 60) u124 124),Z194,Z194⟩,⟨Z1191,(R Z5466 u100 100),Z1191,Z1191⟩,⟨Z2152,Z6442,Z2152,Z2152⟩,⟨(R u113 Z2939 113),(R Z7310 u82 82),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z495,(R (R Z4775 u72 72) u102 102),Z495,Z495⟩,⟨Z1380,(R (R (R Z5714 u60 60) u100 100) u124 124),Z1380,Z1380⟩,⟨(R (R Z2294 u100 100) u124 124),(R Z6717 u82 82),(R (R Z2294 u100 100) u124 124),(R (R Z2294 u100 100) u124 124)⟩,⟨Z3327,(R (R Z7447 u16 16) u80 80),Z3327,Z3327⟩⟩,⟨⟨(R Z616 u80 80),(R (R Z4988 u60 60) u124 124),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u93 Z1531 93),(R Z6048 u82 82),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2509 113),Z6845,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3615,(R Z7572 u88 88),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4047 u72 72),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1035,Z5323,Z1035,Z1035⟩,⟨Z1834,(R (R Z6326 u16 16) u80 80),Z1834,Z1834⟩,⟨(R (R Z2781 u102 102) u126 126),Z7144,(R (R Z2781 u102 102) u126 126),(R (R Z2781 u102 102) u126 126)⟩⟩,⟨⟨Z281,(R (R Z4556 u100 100) u102 102),Z281,Z281⟩,⟨Z1208,(R Z5532 u100 100),Z1208,Z1208⟩,⟨Z2183,Z6496,Z2183,Z2183⟩,⟨(R Z3023 u60 60),Z7377,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z511,(R (R Z4804 u72 72) u102 102),Z511,Z511⟩,⟨(R Z1437 u60 60),(R Z5775 u100 100),(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R u109 Z2326 109),Z6755,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3422,(R (R Z7471 u16 16) u80 80),Z3422,Z3422⟩⟩,⟨⟨(R Z718 u80 80),(R Z5078 u100 100),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1583 93),Z6084,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2526 49),Z6883,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3651,(R Z7636 u88 88),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4162,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1095,(R Z5364 u102 102),Z1095,Z1095⟩,⟨(R u103 Z2019 103),(R Z6358 u82 82),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u103 Z2823 103),(R (R Z7200 u16 16) u80 80),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R u103 Z344 103),(R (R Z4682 u60 60) u124 124),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u29 Z1255 29),(R Z5587 u91 91),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2223,Z6556,Z2223,Z2223⟩,⟨(R u62 (R Z3183 u61 61) 62),(R (R (R Z7411 u16 16) u80 80) u88 88),(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩,⟨⟨(R Z561 u91 91),(R (R (R Z4839 u72 72) u91 91) u100 100),(R Z561 u91 91),(R Z561 u91 91)⟩,⟨(R u29 Z1474 29),(R (R Z5870 u60 60) u124 124),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2385 45),(R (R Z6788 u16 16) u80 80),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3488,(R Z7494 u82 82),Z3488,Z3488⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5139 u102 102),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1653 u80 80) u88 88),Z6134,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u49 Z2577 49),(R Z6952 u82 82),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3794,(R Z7677 u88 88),Z3794,Z3794⟩⟩⟩,⟨⟨⟨Z160,Z4314,Z160,Z160⟩,⟨(R (R Z1144 u82 82) u88 88),Z5420,(R (R Z1144 u82 82) u88 88),(R (R Z1144 u82 82) u88 88)⟩,⟨(R u40 Z2049 40),(R Z6394 u82 82),(R u40 Z2049 40),(R u40 Z2049 40)⟩,⟨(R u40 Z2856 40),Z7280,(R u40 Z2856 40),(R u40 Z2856 40)⟩⟩,⟨⟨(R u65 Z434 65),(R (R (R Z4748 u60 60) u72 72) u124 124),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1343,(R (R Z5651 u60 60) u124 124),Z1343,Z1343⟩,⟨Z2249,Z6630,Z2249,Z2249⟩,⟨Z3274,(R (R (R Z7429 u16 16) u80 80) u88 88),Z3274,Z3274⟩⟩,⟨⟨(R Z588 u16 16),(R (R (R Z4891 u60 60) u72 72) u124 124),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u93 Z1497 93),Z5996,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R Z2458 u16 16),(R Z6818 u88 88),(R Z2458 u16 16),(R Z2458 u16 16)⟩,⟨Z3542,(R Z7525 u82 82),Z3542,Z3542⟩⟩,⟨⟨Z962,(R (R Z5205 u60 60) u124 124),Z962,Z962⟩,⟨Z1736,Z6190,Z1736,Z1736⟩,⟨(R u113 Z2615 113),Z7016,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3866,Z7731,Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4002 u72 72) u91 91),Z7796,(R u65 Z31 65)⟩,⟨Z1001,(R Z5279 u102 102),Z1001,Z1001⟩,⟨Z1822,(R (R Z6298 u16 16) u80 80),Z1822,Z1822⟩,⟨(R u113 Z2708 113),(R Z7085 u82 82),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4457 u60 60) u124 124),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1195 u88 88),(R Z5474 u102 102),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2164,(R Z6458 u88 88),Z2164,Z2164⟩,⟨(R Z2970 u60 60),(R Z7317 u82 82),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z499,(R Z4783 u72 72),Z499,Z499⟩,⟨Z1385,(R Z5724 u102 102),Z1385,Z1385⟩,⟨(R u109 Z2314 109),Z6724,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3351,(R (R Z7451 u16 16) u80 80),Z3351,Z3351⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z5009 u60 60) u124 124),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1554 29),(R Z6056 u88 88),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2513 113),Z6850,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3620,Z7578,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4074 u91 91),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1039 u82 82),Z5336,(R Z1039 u82 82),(R Z1039 u82 82)⟩,⟨Z1838,(R (R Z6334 u16 16) u80 80),Z1838,Z1838⟩,⟨(R (R Z2785 u102 102) u126 126),(R Z7174 u82 82),(R (R Z2785 u102 102) u126 126),(R (R Z2785 u102 102) u126 126)⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),(R (R (R Z4579 u60 60) u100 100) u124 124),(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨Z1212,(R Z5544 u100 100),Z1212,Z1212⟩,⟨Z2187,Z6512,Z2187,Z2187⟩,⟨(R (R Z3047 u91 91) u124 124),(R (R (R Z7398 u16 16) u80 80) u82 82),(R (R Z3047 u91 91) u124 124),(R (R Z3047 u91 91) u124 124)⟩⟩,⟨⟨Z522,(R Z4813 u72 72),Z522,Z522⟩,⟨Z1453,(R (R (R Z5787 u60 60) u100 100) u124 124),Z1453,Z1453⟩,⟨(R u45 Z2333 45),(R Z6767 u88 88),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3437,(R (R Z7477 u16 16) u80 80),Z3437,Z3437⟩⟩,⟨⟨Z722,Z5087,Z722,Z722⟩,⟨(R Z1604 u91 91),Z6092,(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨(R u49 Z2530 49),(R (R (R Z6932 u16 16) u80 80) u82 82),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3725,(R Z7642 u88 88),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4206 u91 91),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1107,(R (R Z5373 u100 100) u102 102),Z1107,Z1107⟩,⟨(R (R u103 Z2025 103) u104 104),(R Z6366 u82 82),(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨(R u103 Z2833 103),(R Z7228 u88 88),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z354,(R (R Z4700 u60 60) u124 124),Z354,Z354⟩,⟨(R Z1304 u91 91),(R (R Z5605 u60 60) u124 124),(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨Z2235,Z6566,Z2235,Z2235⟩,⟨(R Z3235 u61 61),(R (R Z7416 u16 16) u80 80),(R Z3235 u61 61),(R Z3235 u61 61)⟩⟩,⟨⟨Z565,(R Z4852 u72 72),Z565,Z565⟩,⟨(R u93 Z1485 93),Z5962,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2398 45),(R (R Z6794 u82 82) u88 88),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3495,(R Z7500 u82 82),Z3495,Z3495⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R (R Z5154 u60 60) u100 100) u124 124),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1657 u80 80) u88 88),Z6148,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u49 Z2587 49),Z6965,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3813,Z7690,Z3813,Z3813⟩⟩⟩,⟨⟨⟨Z164,(R Z4330 u100 100),Z164,Z164⟩,⟨Z1148,Z5432,Z1148,Z1148⟩,⟨(R u40 (R Z2055 u39 39) 40),(R Z6404 u88 88),(R u40 (R Z2055 u39 39) 40),(R u40 (R Z2055 u39 39) 40)⟩,⟨Z2868,(R (R Z7296 u16 16) u80 80),Z2868,Z2868⟩⟩,⟨⟨(R u65 Z452 65),(R Z4754 u72 72),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1352,(R (R Z5668 u91 91) u100 100),Z1352,Z1352⟩,⟨Z2257,Z6640,Z2257,Z2257⟩,⟨Z3284,(R (R (R Z7433 u16 16) u80 80) u88 88),Z3284,Z3284⟩⟩,⟨⟨Z594,(R Z4911 u100 100),Z594,Z594⟩,⟨(R u29 Z1502 29),Z6008,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R (R Z2483 u80 80) u104 104),(R Z6823 u88 88),(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,⟨Z3566,(R Z7538 u82 82),Z3566,Z3566⟩⟩,⟨⟨(R Z984 u91 91),(R Z5212 u100 100),(R Z984 u91 91),(R Z984 u91 91)⟩,⟨(R (R Z1760 u100 100) u102 102),Z6206,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨Z2628,Z7052,Z2628,Z2628⟩,⟨Z3875,Z7739,Z3875,Z3875⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28893 ok28893)
