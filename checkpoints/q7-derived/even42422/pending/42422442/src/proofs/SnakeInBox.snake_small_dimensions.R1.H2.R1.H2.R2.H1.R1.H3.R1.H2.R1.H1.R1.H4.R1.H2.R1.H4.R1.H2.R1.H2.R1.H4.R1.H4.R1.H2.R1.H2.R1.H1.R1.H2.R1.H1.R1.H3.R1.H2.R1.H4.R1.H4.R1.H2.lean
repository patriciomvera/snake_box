import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H4_R1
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
private def s31709 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342661) (lf 57349) (lf 57349)) (node (lf 99517413531813) (lf 9297942718657935556624) (lf 99517413531813) (lf 99517413531813)) (node (lf 1548349) (lf 1130538756333289492) (lf 1548349) (lf 1548349)) (node (lf 106994141370981130044981282) (lf 8560262105793049591822) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 40134926016521) (lf 3359103) (lf 40134926016521) (lf 40134926016521)) (node (lf 128105521160329) (lf 7822284261949826400280) (lf 128105521160329) (lf 128105521160329)) (node (lf 8412670172896167502018) (lf 1130531063107223622) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1049465172316979368) (lf 9076545771971115532324) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 1140973581) (lf 810740302842593320) (lf 1140973581) (lf 1140973581)) (node (lf 35737416622121) (lf 8265096202707324796972) (lf 35737416622121) (lf 35737416622121)) (node (lf 13758931085) (lf 6789149491433807593480) (lf 13758931085) (lf 13758931085)) (node (lf 1103514964915290292) (lf 1153055656166457382) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 48929945346069) (lf 954868679756505152) (lf 48929945346069) (lf 48929945346069)) (node (lf 135802102669491) (lf 1008916274136858696) (lf 135802102669491) (lf 135802102669491)) (node (lf 135254427451590) (lf 7231862344203410636812) (lf 135254427451590) (lf 135254427451590)) (node (lf 3162383) (lf 1153049061109858372) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1597587) (lf 3539279) (lf 1597587) (lf 1597587)) (node (lf 56628003282983) (lf 9298023783451228373008) (lf 56628003282983) (lf 56628003282983)) (node (lf 16980091053) (lf 1130511269615927332) (lf 16980091053) (lf 16980091053)) (node (lf 1876069) (lf 6789149498030877360148) (lf 1876069) (lf 1876069))) (node (node (lf 110512261243017) (lf 810737552788455440) (lf 110512261243017) (lf 110512261243017)) (node (lf 59926672416811) (lf 7084324435803647606824) (lf 59926672416811) (lf 59926672416811)) (node (lf 48933166964805) (lf 140754334580840) (lf 48933166964805) (lf 48933166964805)) (node (lf 15906726061) (lf 1153029267752779812) (lf 15906726061) (lf 15906726061))) (node (node (lf 3422740499) (lf 878307491996762156) (lf 3422740499) (lf 3422740499)) (node (lf 7717969971) (lf 7822320302841473335342) (lf 7717969971) (lf 7717969971)) (node (lf 15101173905) (lf 7231952413996934955016) (lf 15101173905) (lf 15101173905)) (node (lf 7852466233) (lf 1062958370958917680) (lf 7852466233) (lf 7852466233))) (node (node (lf 84122774184073) (lf 1008918479804039244) (lf 84122774184073) (lf 84122774184073)) (node (lf 31339772813353) (lf 1130494775062216712) (lf 31339772813353) (lf 31339772813353)) (node (lf 14564368585) (lf 1044912086343614476) (lf 14564368585) (lf 14564368585)) (node (lf 3195173) (lf 1153052359779008582) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13221568645) (lf 3162467) (lf 13221568645) (lf 13221568645)) (node (lf 1384489) (lf 7084306412609045069848) (lf 1384489) (lf 1384489)) (node (lf 4362575921) (lf 1130534359494672422) (lf 4362575921) (lf 4362575921)) (node (lf 15906676933) (lf 8560181044298291658772) (lf 15906676933) (lf 15906676933))) (node (node (lf 42334217707533) (lf 756694357796782104) (lf 42334217707533) (lf 42334217707533)) (node (lf 1062944631225090188) (lf 7379562412976084877352) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 13490512009) (lf 7969624018563054534664) (lf 13490512009) (lf 13490512009)) (node (lf 131407344877742) (lf 828753594659766310) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 117110136316053) (lf 819754099167117364) (lf 117110136316053) (lf 117110136316053)) (node (lf 93089501971846011145191444) (lf 8265060178308352278580) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 64327135043605) (lf 8707836055084459556872) (lf 64327135043605) (lf 64327135043605)) (node (lf 9445872513900345131196) (lf 140753863868464) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 761869) (lf 6715299469142098378768) (lf 761869) (lf 761869)) (node (lf 3825541145) (lf 137998104920076) (lf 3825541145) (lf 3825541145)) (node (lf 2056403) (lf 8707754992490189996044) (lf 2056403) (lf 2056403)) (node (lf 3408175) (lf 1153052362060709992) (lf 3408175) (lf 3408175)))) (node (node (node (lf 2617434119) (lf 3285391) (lf 2617434119) (lf 2617434119)) (node (lf 57727112224777) (lf 8264925054926368129048) (lf 57727112224777) (lf 57727112224777)) (node (lf 1614019) (lf 1130522266074546232) (lf 1614019) (lf 1614019)) (node (lf 16577798375) (lf 1044917583901753366) (lf 16577798375) (lf 16577798375))) (node (node (lf 1171471) (lf 83568118751256) (lf 1171471) (lf 1171471)) (node (lf 91277957880799342247591950) (lf 7084360466799689891884) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 15772246155) (lf 675614714117668872) (lf 15772246155) (lf 15772246155)) (node (lf 16577880243) (lf 1153029267886997542) (lf 16577880243) (lf 16577880243))) (node (node (lf 10268893331) (lf 100060793167926) (lf 10268893331) (lf 10268893331)) (node (lf 9002839869819446395028) (lf 9298167919530025418806) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 134704470204565) (lf 7231763265011608305676) (lf 134704470204565) (lf 134704470204565)) (node (lf 3260675) (lf 9076861034940148318264) (lf 3260675) (lf 3260675))) (node (node (lf 6510092305) (lf 6641602564839673528336) (lf 6510092305) (lf 6510092305)) (node (lf 499763) (lf 1130531059349127182) (lf 499763) (lf 499763)) (node (lf 16980386013) (lf 747675606690611214) (lf 16980386013) (lf 16980386013)) (lf 3424567)))) (node (node (node (node (lf 1138821) (lf 3260743) (lf 1138821) (lf 1138821)) (node (lf 125906229469349) (lf 7822230214356251344912) (lf 125906229469349) (lf 125906229469349)) (node (lf 8389140541) (lf 1130504671606538262) (lf 8389140541) (lf 8389140541)) (node (lf 1876163) (lf 9076861011850404134926) (lf 1876163) (lf 1876163))) (node (node (lf 79791760605869319544422404) (lf 3473791) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 8560118005452542083208) (lf 8265042148516679974936) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 8412670172895966150788) (lf 1130538759688732742) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16040943819) (lf 891802890870849572) (lf 16040943819) (lf 16040943819))) (node (node (lf 3288473615) (lf 900827139132686376) (lf 3288473615) (lf 3288473615)) (node (lf 26941055115281) (lf 8264952088618760306734) (lf 26941055115281) (lf 26941055115281)) (node (lf 121509793800333) (lf 9002758780282980319240) (lf 121509793800333) (lf 121509793800333)) (node (lf 974951) (lf 1044936275599491120) (lf 974951) (lf 974951))) (node (node (lf 31337759301641) (lf 1008911876090257472) (lf 31337759301641) (lf 31337759301641)) (node (lf 101717107859607) (lf 9298167929425630068808) (lf 101717107859607) (lf 101717107859607)) (node (lf 135254024700054) (lf 9002749775282748817420) (lf 135254024700054) (lf 135254024700054)) (node (lf 3162391) (lf 1153055658179723332) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1409359877) (lf 3473749) (lf 1409359877) (lf 1409359877)) (node (lf 88859811084653856798556166) (lf 8265042144118633463824) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 532543) (lf 1130533259848810532) (lf 532543) (lf 532543)) (node (lf 7047258149) (lf 828743699055116308) (lf 7047258149) (lf 7047258149))) (node (node (lf 7379454317793297612932) (lf 878307490117713936) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 59926672416805) (lf 7084333443002902364200) (lf 59926672416805) (lf 59926672416805)) (node (lf 48933166964745) (lf 140754334613612) (lf 48933166964745) (lf 48933166964745)) (node (lf 15906480301) (lf 1153030367264423972) (lf 15906480301) (lf 15906480301))) (node (node (lf 945853788350218387) (lf 1008913530458210348) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 16308936883) (lf 8265096203806836424750) (lf 16308936883) (lf 16308936883)) (node (lf 1646737) (lf 9076626821371245559816) (lf 1646737) (lf 1646737)) (node (lf 1693418338057388088) (lf 1071975465952673840) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 119309428007063) (lf 123158389325902) (lf 119309428007063) (lf 119309428007063)) (node (lf 35737953558553) (lf 1130512367248523272) (lf 35737953558553) (lf 35737953558553)) (node (lf 14564270233) (lf 7969822179145682452492) (lf 14564270233) (lf 14564270233)) (node (lf 3326245) (lf 8781695132953935151192) (lf 3326245) (lf 3326245)))) (node (node (node (lf 11074183301) (lf 3178857) (lf 11074183301) (lf 11074183301)) (node (lf 57727112241189) (lf 6420241640352802766872) (lf 57727112241189) (lf 57727112241189)) (node (lf 141300197728441) (lf 138001057775664) (lf 141300197728441) (lf 141300197728441)) (node (lf 15369543845) (lf 8707836061681529323540) (lf 15369543845) (lf 15369543845))) (node (node (lf 112709673787531) (lf 783715955561054232) (lf 112709673787531) (lf 112709673787531)) (node (lf 1433647) (lf 7822320299542938452008) (lf 1433647) (lf 1433647)) (node (lf 15638012101) (lf 1152998479547695112) (lf 15638012101) (lf 15638012101)) (node (lf 17248936169) (lf 1098969576328527910) (lf 17248936169) (lf 17248936169))) (node (node (lf 954862087250813074) (lf 900827139937992756) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 101716973740197) (lf 7379562420672666271798) (lf 101716973740197) (lf 101716973740197)) (node (lf 102762974726248130400518164) (lf 8781695088973470040072) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 210014640652382) (lf 8560172056890246201400) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 1228942) (lf 684626313432203280) (lf 1228942) (lf 1228942)) (node (lf 106115288719529) (lf 1130522263121756172) (lf 106115288719529) (lf 106115288719529)) (node (lf 6510321749) (lf 8707836057283482812428) (lf 6510321749) (lf 6510321749)) (node (lf 3211569) (lf 9076870070726705397868) (lf 3211569) (lf 3211569)))) (node (node (node (lf 10134560903) (lf 3375481) (lf 10134560903) (lf 10134560903)) (node (lf 57728185999369) (lf 7527082313574408159256) (lf 57728185999369) (lf 57728185999369)) (node (lf 1613893) (lf 1130537659237564472) (lf 1613893) (lf 1613893)) (node (lf 16040911047) (lf 8560181045397803286550) (lf 16040911047) (lf 16040911047))) (node (node (lf 81605370723237347941498886) (lf 954870333587488792) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 96218744414351) (lf 9297969755648862617644) (lf 96218744414351) (lf 96218744414351)) (node (lf 12249124504285601153092) (lf 8707538817509052563464) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 8389566549) (lf 8560262118987189125158) (lf 8389566549) (lf 8389566549))) (node (node (lf 10268893319) (lf 1008906383028650038) (lf 10268893319) (lf 10268893319)) (node (lf 65424767508531) (lf 8265042170506912530496) (lf 65424767508531) (lf 65424767508531)) (node (lf 9002984002601856041108) (lf 8781289767206029213708) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3514795) (lf 8560181070686570725444) (lf 3514795) (lf 3514795))) (node (node (lf 417827) (lf 7527046280379342618640) (lf 417827) (lf 417827)) (node (lf 1414164371881738282) (lf 1130485979774369812) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 1135030266232471756) (lf 891790796242944014) (lf 1135030266232471756) (lf 1135030266232471756)) (lf 3506491)))) (node (node (node (node (lf 1138823) (lf 3375437) (lf 1138823) (lf 1138823)) (node (lf 125905692565637) (lf 7379517363785671557136) (lf 125905692565637) (lf 125905692565637)) (node (lf 499757) (lf 1130531059885998102) (lf 499757) (lf 499757)) (node (lf 1892547) (lf 7969669061156398088212) (lf 1892547) (lf 1892547))) (node (node (lf 92918464454791) (lf 684626312694005776) (lf 92918464454791) (lf 92918464454791)) (node (lf 3154485291) (lf 9298077831044803428376) (lf 3154485291) (lf 3154485291)) (node (lf 98531217785703672605851654) (lf 1130534362850115672) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 68726792478797) (lf 1098968476816900132) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 3288473609) (lf 1008898686447255592) (lf 3288473609) (lf 3288473609)) (node (lf 11215908654132681343016) (lf 8264961095818015064110) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 12322920488879339946054) (lf 882780298319101960) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 7986913385) (lf 140749836845104) (lf 7986913385) (lf 7986913385))) (node (node (lf 3825410069) (lf 918844288233209928) (lf 3825410069) (lf 3825410069)) (node (lf 7010591510958326464662) (lf 1008922871206674510) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 5973385289) (lf 7305658327697637818380) (lf 5973385289) (lf 5973385289)) (node (lf 3391773) (lf 8781623065464292442182) (lf 3391773) (lf 3391773)))) (node (node (node (lf 2483134469) (lf 3391835) (lf 2483134469) (lf 2483134469)) (node (lf 96218610196615) (lf 8265060158517142978576) (lf 96218610196615) (lf 96218610196615)) (node (lf 12953575607) (lf 140754334023716) (lf 12953575607) (lf 12953575607)) (node (lf 7852564549) (lf 140747420860436) (lf 7852564549) (lf 7852564549))) (node (node (lf 9597722763) (lf 79170072240144) (lf 9597722763) (lf 9597722763)) (node (lf 90673421238059478307651620) (lf 7084360464600666636328) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 57729259970569) (lf 1130538762775740532) (lf 57729259970569) (lf 57729259970569)) (node (lf 1957999) (lf 8707908128071660404772) (lf 1957999) (lf 1957999))) (node (node (lf 46732801155093) (lf 864786796906020910) (lf 46732801155093) (lf 46732801155093)) (node (lf 8929043885775664726162) (lf 8264961099116549947444) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 14295916691) (lf 8560172030501967134728) (lf 14295916691) (lf 14295916691)) (node (lf 2072701) (lf 1099005860212703280) (lf 2072701) (lf 2072701))) (node (node (lf 119309428007049) (lf 1135023667417153620) (lf 119309428007049) (lf 119309428007049)) (node (lf 3825655833) (lf 1130534357481406472) (lf 3825655833) (lf 3825655833)) (node (lf 761939) (lf 7305793435686459179020) (lf 761939) (lf 761939)) (node (lf 3260711) (lf 9076861052532334362712) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1105927) (lf 3342697) (lf 1105927) (lf 1105927)) (node (lf 31338833174537) (lf 8264916047727113371672) (lf 31338833174537) (lf 31338833174537)) (node (lf 140750441922748) (lf 138004279394352) (lf 140750441922748) (lf 140750441922748)) (node (lf 7047274567) (lf 9003074038853966594068) (lf 7047274567) (lf 7047274567))) (node (node (lf 112711552868493) (lf 819738699561877528) (lf 112711552868493) (lf 112711552868493)) (node (lf 26941189316623) (lf 1008898681950814248) (lf 26941189316623) (lf 26941189316623)) (node (lf 128106595131529) (lf 5534689829625983565832) (lf 128106595131529) (lf 128106595131529)) (node (lf 1941737) (lf 8560118003799113007142) (lf 1941737) (lf 1941737))) (node (node (lf 1237015) (lf 1008905283517022260) (lf 1237015) (lf 1237015)) (node (lf 103916265447573) (lf 9298023804341949300790) (lf 103916265447573) (lf 103916265447573)) (node (lf 117112149942421) (lf 9076861008551869251592) (lf 117112149942421) (lf 117112149942421)) (node (lf 1720439936224313406) (lf 1153030368606601272) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 204817) (lf 6346436645261274316816) (lf 204817) (lf 204817)) (node (lf 106115288703129) (lf 1130537656284774412) (lf 106115288703129) (lf 106115288703129)) (node (lf 6241820749) (lf 1153049057351761932) (lf 6241820749) (lf 6241820749)) (node (lf 3277107) (lf 1153056760375722092) (lf 3277107) (lf 3277107)))) (node (node (node (lf 11208351879) (lf 3219847) (lf 11208351879) (lf 11208351879)) (node (lf 92919941079177) (lf 7379517368183718068248) (lf 92919941079177) (lf 92919941079177)) (node (lf 97926090784102505085681668) (lf 1130522266879852612) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15503777959) (lf 9076861016248450646038) (lf 15503777959) (lf 15503777959))) (node (node (lf 9731956871) (lf 1008913529116033048) (lf 9731956871) (lf 9731956871)) (node (lf 855780147877691534) (lf 864785691690139692) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 12249124504285601103884) (lf 6789140484234552836104) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 139104664576213) (lf 1153040263003439142) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 12282159251) (lf 1135014320695902262) (lf 12282159251) (lf 12282159251)) (node (lf 65424633258023) (lf 9298077853035035983936) (lf 65424633258023) (lf 65424633258023)) (node (lf 14564352151) (lf 6789068428839538032652) (lf 14564352151) (lf 14564352151)) (node (lf 3211529) (lf 8560262135479863541828) (lf 3211529) (lf 3211529))) (node (node (lf 1466531) (lf 9297933711458680799248) (lf 1466531) (lf 1466531)) (node (lf 2056381) (lf 1130504671472320532) (lf 2056381) (lf 2056381)) (node (lf 1843297) (lf 140747018207246) (lf 1843297) (lf 1843297)) (lf 3408193)))) (node (node (node (node (lf 1204363) (lf 3490125) (lf 1204363) (lf 1204363)) (node (lf 8412526037914533249156) (lf 7527136352371890192400) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12953559213) (lf 140754333909014) (lf 12953559213) (lf 12953559213)) (node (lf 1925283) (lf 8560027921910960783380) (lf 1925283) (lf 1925283))) (node (node (lf 92919001325701) (lf 774708755769425936) (lf 92919001325701) (lf 92919001325701)) (node (lf 11745452171) (lf 9298113859841822457880) (lf 11745452171) (lf 11745452171)) (node (lf 13490512007) (lf 1130533264412213352) (lf 13490512007) (lf 13490512007)) (node (lf 59930162339885) (lf 8707691955289546227748) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 9731940489) (lf 783720897659125804) (lf 9731940489) (lf 9731940489)) (node (lf 11215908654132547092496) (lf 7822284274044454305838) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 100949364644899552838074382) (lf 1062924286098276360) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7986815033) (lf 1062957271447273520) (lf 7986815033) (lf 7986815033))) (node (node (lf 3825410057) (lf 112155421147203) (lf 3825410057) (lf 3825410057)) (node (lf 9076653869361651826838) (lf 1130481580922486792) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6510288921) (lf 828739301008605196) (lf 6510288921) (lf 6510288921)) (node (lf 3522845) (lf 9076843028238220197958) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4630814725) (lf 3375457) (lf 4630814725) (lf 4630814725)) (node (lf 8486322024707362447522) (lf 8265096187314162008080) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1564855) (lf 1130512369261789222) (lf 1564855) (lf 1564855)) (node (lf 16443580645) (lf 7305793440084505690132) (lf 16443580645) (lf 16443580645))) (node (node (lf 909820592747806859) (lf 1008885487811190800) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 103915460010125) (lf 9297969753449839362088) (lf 103915460010125) (lf 103915460010125)) (node (lf 128106595147973) (lf 6124949611188743929864) (lf 128106595147973) (lf 128106595147973)) (node (lf 7449731119) (lf 9003074047650059616292) (lf 7449731119) (lf 7449731119))) (node (node (lf 117108257235091) (lf 1008901984982138926) (lf 117108257235091) (lf 117108257235091)) (node (lf 31339638464533) (lf 8265006135112823734324) (lf 31339638464533) (lf 31339638464533)) (node (lf 48933972369429) (lf 8560181037701221892104) (lf 48933972369429) (lf 48933972369429)) (node (lf 14020088509751603462204) (lf 1099008059235991600) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 972878684850667656) (lf 6198790635077291409424) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 3825639449) (lf 1130484879725854732) (lf 3825639449) (lf 3825639449)) (node (lf 1810643) (lf 9076680866765797359628) (lf 1810643) (lf 1810643)) (node (lf 3457321) (lf 1153055659521900632) (lf 3457321) (lf 3457321)))) (node (node (node (lf 4764803079) (lf 3342701) (lf 4764803079) (lf 4764803079)) (node (lf 26940786647049) (lf 7084333434206809341976) (lf 26940786647049) (lf 26940786647049)) (node (lf 565315) (lf 138005219033136) (lf 565315) (lf 565315)) (node (lf 7986798663) (lf 1153055654958497812) (lf 7986798663) (lf 7986798663))) (node (node (lf 7527046280383705464964) (lf 900803493190197272) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 61026049810471) (lf 7527055302971760164908) (lf 61026049810471) (lf 61026049810471)) (node (lf 128107668906121) (lf 7969660047360073564168) (lf 128107668906121) (lf 128107668906121)) (node (lf 7986913395) (lf 1153022670817132582) (lf 7986913395) (lf 7986913395))) (node (node (lf 1252030384833748998) (lf 864791188510081078) (lf 1252030384833748998) (lf 1252030384833748998)) (node (lf 134702322458773) (lf 9298059833138968330294) (lf 134702322458773) (lf 134702322458773)) (node (lf 119311307415701) (lf 1153055654153191432) (lf 119311307415701) (lf 119311307415701)) (node (lf 17248821441) (lf 1153040264211398712) (lf 17248821441) (lf 17248821441))) (node (node (lf 794641) (lf 756683907470262288) (lf 794641) (lf 794641)) (node (lf 864792845495992472) (lf 137998239137806) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 761933) (lf 1153051256375050252) (lf 761933) (lf 761933)) (lf 3473717))) (node (node (node (lf 13356032135) (lf 3441021) (lf 13356032135) (lf 13356032135)) (node (lf 128104447402121) (lf 9297978751853001097240) (lf 128104447402121) (lf 128104447402121)) (node (lf 117111747322053) (lf 1130537660042870852) (lf 117111747322053) (lf 117111747322053)) (node (lf 13282128667113555558440) (lf 7969741127546529169444) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 11745222791) (lf 774711505823563816) (lf 11745222791) (lf 11745222791)) (node (lf 1071961176664227982) (lf 900814488709169196) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 112713566560397) (lf 9002749773083725561864) (lf 112713566560397) (lf 112713566560397)) (node (lf 139104664330421) (lf 9076861025044543668262) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1253401) (lf 918841539252813888) (lf 1253401) (lf 1253401)) (node (lf 93696104730989123407855638) (lf 8265096213702441074752) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16577618119) (lf 1153002877862707212) (lf 16577618119) (lf 16577618119)) (node (lf 3178765) (lf 9076770969544670511172) (lf 3178765) (lf 3178765))) (node (node (lf 88253503491431971867082756) (lf 7379481334988652527632) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1466539) (lf 1130531059751780372) (lf 1466539) (lf 1466539)) (node (lf 17248821469) (lf 8560172033800502018062) (lf 17248821469) (lf 17248821469)) (lf 3178821))))) (node (node (node (node (node (lf 155659) (lf 3162439) (lf 155659) (lf 155659)) (node (lf 95119098552453) (lf 7084360451406527102992) (lf 95119098552453) (lf 95119098552453)) (node (lf 4362575925) (lf 140754333892628) (lf 4362575925) (lf 4362575925)) (node (lf 1892581) (lf 8707836058382994440206) (lf 1892581) (lf 1892581))) (node (node (lf 40134926082057) (lf 3383707) (lf 40134926082057) (lf 40134926082057)) (node (lf 828755251310133384) (lf 8265006119719660945432) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 7822338331541218279556) (lf 1130533262130511942) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7449976939) (lf 1153012775078117412) (lf 7449976939) (lf 7449976939))) (node (node (lf 26939175854093) (lf 819747502097350696) (lf 26939175854093) (lf 26939175854093)) (node (lf 26941189333009) (lf 9298113870836938735660) (lf 26941189333009) (lf 26941189333009)) (node (lf 14832738445) (lf 7969741112153366380552) (lf 14832738445) (lf 14832738445)) (node (lf 1135041811574325428) (lf 882806686598234160) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 1677910025) (lf 954870336271843392) (lf 1677910025) (lf 1677910025)) (node (lf 105015777091751) (lf 1135017065582280776) (lf 105015777091751) (lf 105015777091751)) (node (lf 118761350283414) (lf 7305649320498383061004) (lf 118761350283414) (lf 118761350283414)) (node (lf 3244303) (lf 9076861041537218084932) (lf 3244303) (lf 3244303)))) (node (node (node (lf 7158066364012550996100) (lf 3375445) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 56628540203047) (lf 7527172381168909221904) (lf 56628540203047) (lf 56628540203047)) (node (lf 1564735) (lf 1130512369127571492) (lf 1564735) (lf 1564735)) (node (lf 7315726437) (lf 7969741118750436147220) (lf 7315726437) (lf 7315726437))) (node (node (lf 6198790635083801870468) (lf 819734301515366416) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 59926403964965) (lf 7379472340983537303592) (lf 59926403964965) (lf 59926403964965)) (node (lf 57729259987013) (lf 1130534364192292972) (lf 57729259987013) (lf 57729259987013)) (node (lf 15906676909) (lf 7969885242734605287460) (lf 15906676909) (lf 15906676909))) (node (node (lf 5570224147) (lf 94568939372588) (lf 5570224147) (lf 5570224147)) (node (lf 92487031301390908245950482) (lf 8265042160611307880494) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1679505) (lf 7305739390291907379208) (lf 1679505) (lf 1679505)) (node (lf 7047159865) (lf 140750776483888) (lf 7047159865) (lf 7047159865))) (node (node (lf 101715094462613) (lf 1135019264605519939) (lf 101715094462613) (lf 101715094462613)) (node (lf 31339772813337) (lf 137997836484616) (lf 31339772813337) (lf 31339772813337)) (node (lf 14564368537) (lf 1062926485121531916) (lf 14564368537) (lf 14564368537)) (node (lf 3227941) (lf 1153055658313941062) (lf 3227941) (lf 3227941)))) (node (node (node (lf 10000375941) (lf 3195235) (lf 10000375941) (lf 10000375941)) (node (lf 26940786663461) (lf 7379454317788934766616) (lf 26940786663461) (lf 26940786663461)) (node (lf 4362543153) (lf 1130537658029604902) (lf 4362543153) (lf 4362543153)) (node (lf 15906676901) (lf 8707754996888236507156) (lf 15906676901) (lf 15906676901))) (node (node (lf 5167751181) (lf 878294296514854936) (lf 5167751181) (lf 5167751181)) (node (lf 1062952877763674252) (lf 7822284270745919422504) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 119310502125705) (lf 8559919828922833928200) (lf 119310502125705) (lf 119310502125705)) (node (lf 16040960233) (lf 972868784883105830) (lf 16040960233) (lf 16040960233))) (node (node (lf 117110136283269) (lf 878301994975412276) (lf 117110136283269) (lf 117110136283269)) (node (lf 93091568025198314593337380) (lf 1008905279020580916) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 102762974726248130400632900) (lf 8781623031379431981064) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 9445872513900345000124) (lf 140753998102576) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1279072875734794252) (lf 7084234350616960499728) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 94298575369917379513745432) (lf 1130504670935449612) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 2056395) (lf 9076689873965052117004) (lf 2056395) (lf 2056395)) (node (lf 3457327) (lf 9076897090125446414440) (lf 3457327) (lf 3457327)))) (node (node (node (lf 4764917767) (lf 3342703) (lf 4764917767) (lf 4764917767)) (node (lf 31339370061833) (lf 9297942723055982067736) (lf 31339370061833) (lf 31339370061833)) (node (lf 1630403) (lf 1130531062167699512) (lf 1630403) (lf 1630403)) (node (lf 15638257863) (lf 7305793441184017317910) (lf 15638257863) (lf 15638257863))) (node (node (lf 43433863553039) (lf 107212584894488) (lf 43433863553039) (lf 43433863553039)) (node (lf 91277957943850287122169870) (lf 7379508371979579588652) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1053954476615417994) (lf 6789077433839769534472) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 2007157) (lf 7969885243834116915238) (lf 2007157) (lf 2007157))) (node (node (lf 10268893319) (lf 954863187500105782) (lf 10268893319) (lf 10268893319)) (node (lf 9002857884217955877012) (lf 7527172407557188288576) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9003002018649834406084) (lf 7305550241306580729868) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3350935) (lf 9003083065844430651448) (lf 3350935) (lf 3350935))) (node (node (lf 1297089473536000016) (lf 6715389541134645952528) (lf 1297089473536000016) (lf 1297089473536000016)) (node (lf 516147) (lf 1130534357884059662) (lf 516147) (lf 516147)) (node (lf 14832804045) (lf 7969741115451901263886) (lf 14832804045) (lf 14832804045)) (lf 3277113)))) (node (node (node (node (lf 1204357) (lf 3293511) (lf 1204357) (lf 1204357)) (node (lf 125905424130181) (lf 8264952072126085890064) (lf 125905424130181) (lf 125905424130181)) (node (lf 4094074925) (lf 1130511268676403222) (lf 4094074925) (lf 4094074925)) (node (lf 1876131) (lf 1153052356020912142) (lf 1876131) (lf 1876131))) (node (node (lf 79791760605869320014209030) (lf 3506559) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 1044936279962468488) (lf 918817892102406168) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1630279) (lf 140754334302278) (lf 1630279) (lf 1630279)) (node (lf 15772246187) (lf 972867685371478052) (lf 15772246187) (lf 15772246187))) (node (node (lf 1140957193) (lf 918826693899681832) (lf 1140957193) (lf 1140957193)) (node (lf 35737416605713) (lf 7084369475098456277038) (lf 35737416605713) (lf 35737416605713)) (node (lf 130305886822541) (lf 9076545756577952743432) (lf 130305886822541) (lf 130305886822541)) (node (lf 974903) (lf 1062950674377408560) (lf 974903) (lf 974903))) (node (node (lf 48929945346057) (lf 1008913531800387648) (lf 48929945346057) (lf 48929945346057)) (node (lf 135802102669479) (lf 1008918473160114252) (lf 135802102669479) (lf 135802102669479)) (node (lf 1777753) (lf 1153011673955860492) (lf 1777753) (lf 1777753)) (node (lf 3211543) (lf 1153056757691367492) (lf 3211543) (lf 3211543)))) (node (node (node (lf 2483101701) (lf 3178841) (lf 2483101701) (lf 2483101701)) (node (lf 88859811120682653817520134) (lf 9298059812248247402512) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 4228309039) (lf 1130534359360454692) (lf 4228309039) (lf 4228309039)) (node (lf 7852630117) (lf 972858889278455828) (lf 7852630117) (lf 7852630117))) (node (node (lf 7379454317793767399558) (lf 900809545336029200) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 59926672416781) (lf 7379481348182792060968) (lf 59926672416781) (lf 59926672416781)) (node (lf 57729259986953) (lf 1130537662861443182) (lf 57729259986953) (lf 57729259986953)) (node (lf 139104127590573) (lf 8560262117887677497380) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1220629) (lf 1135001675037114412) (lf 1220629) (lf 1220629)) (node (lf 12282388627) (lf 9298167915131978907694) (lf 12282388627) (lf 12282388627)) (node (lf 1843345) (lf 1153022668803866632) (lf 1843345) (lf 1843345)) (node (lf 2072827) (lf 1098997064119550000) (lf 2072827) (lf 2072827))) (node (node (lf 101715094446217) (lf 138546787237955) (lf 101715094446217) (lf 101715094446217)) (node (lf 4362543159) (lf 1130522262853320712) (lf 4362543159) (lf 4362543159)) (node (lf 123709622493337) (lf 8560117989505461846028) (lf 123709622493337) (lf 123709622493337)) (node (lf 3162407) (lf 9003056061838852423768) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13221666949) (lf 3211625) (lf 13221666949) (lf 13221666949)) (node (lf 31339370061863) (lf 7084324427007554584600) (lf 31339370061863) (lf 31339370061863)) (node (lf 106115624304824) (lf 138001863180336) (lf 106115624304824) (lf 106115624304824)) (node (lf 1892455) (lf 9002983966861419020308) (lf 1892455) (lf 1892455))) (node (node (lf 112711552835723) (lf 878297595049787416) (lf 112711552835723) (lf 112711552835723)) (node (lf 26941189349415) (lf 8265042157312772997160) (lf 26941189349415) (lf 26941189349415)) (node (lf 13490495625) (lf 7969633025762309292040) (lf 13490495625) (lf 13490495625)) (node (lf 1958121) (lf 1107976775717486630) (lf 1958121) (lf 1958121))) (node (node (lf 7822230218758660702340) (lf 918833290969448500) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 101716973740181) (lf 7527136373262611120182) (lf 101716973740181) (lf 101716973740181)) (node (lf 119311307530437) (lf 9076842994153359736840) (lf 119311307530437) (lf 119311307530437)) (node (lf 210014640652350) (lf 1153029269094957112) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 1556630) (lf 7822104113566684741648) (lf 1556630) (lf 1556630)) (node (lf 106115288719513) (lf 1130531059214909452) (lf 106115288719513) (lf 106115288719513)) (node (lf 6510321741) (lf 9002983962463372509196) (lf 6510321741) (lf 6510321741)) (node (lf 3244337) (lf 1153052362329145452) (lf 3244337) (lf 3244337)))) (node (node (node (lf 11208302727) (lf 3424633) (lf 11208302727) (lf 11208302727)) (node (lf 89464347826477860678582280) (lf 8264952076524132401176) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 46734412161093) (lf 1130538758749208632) (lf 46734412161093) (lf 46734412161093)) (node (lf 16040911015) (lf 8560262110191096102934) (lf 16040911015) (lf 16040911015))) (node (node (lf 9961593105863934074886) (lf 1008889885857439768) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 131403384971431) (lf 7379517379178834346028) (lf 131403384971431) (lf 131403384971431)) (node (lf 12249052438445024641036) (lf 1153003977105915912) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 8389566517) (lf 8707836071577133973542) (lf 8389566517) (lf 8389566517))) (node (node (lf 12282175639) (lf 1008906378532118582) (lf 12282175639) (lf 12282175639)) (node (lf 31339772698647) (lf 918839882334961728) (lf 31339772698647) (lf 31339772698647)) (node (lf 9003002017000365523092) (lf 1152999579327774732) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3547567) (lf 8707755023276515573828) (lf 3547567) (lf 3547567))) (node (node (lf 1351843) (lf 774698305979777040) (lf 1351843) (lf 1351843)) (node (lf 1564861) (lf 1130493676355878932) (lf 1564861) (lf 1564861)) (node (lf 6510338127) (lf 972855590743572494) (lf 6510338127) (lf 6510338127)) (lf 3522875)))) (node (node (node (node (lf 1204359) (lf 3391821) (lf 1204359) (lf 1204359)) (node (lf 6641602578041397330052) (lf 7527091316375616405520) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 8389107757) (lf 1130533258909286422) (lf 8389107757) (lf 8389107757)) (node (lf 1892515) (lf 8707538824106122330132) (lf 1892515) (lf 1892515))) (node (node (lf 92919001325703) (lf 878285499884830736) (lf 92919001325703) (lf 92919001325703)) (node (lf 11745468587) (lf 1008889885857792024) (lf 11745468587) (lf 11745468587)) (node (lf 12027736542807803314182) (lf 1130537661385048152) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 68726792478765) (lf 1107975676205858852) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 79724190736521) (lf 1008913530189774888) (lf 79724190736521) (lf 79724190736521)) (node (lf 11215841098488869093392) (lf 7379562416274619760686) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 12322848423038629232654) (lf 891787497708060680) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 7986913369) (lf 891820483057057840) (lf 7986913369) (lf 7986913369))) (node (node (lf 5972893717) (lf 954873085252239432) (lf 5972893717) (lf 5972893717)) (node (lf 9076653869361651925158) (lf 1135030259721961550) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 48933972287513) (lf 8560036924712169029644) (lf 48933972287513) (lf 48933972287513)) (node (lf 3440925) (lf 9002983994349209714758) (lf 3440925) (lf 3440925)))) (node (node (node (lf 4630618117) (lf 3473755) (lf 4630618117) (lf 4630618117)) (node (lf 100617059360903) (lf 9298077826646756917264) (lf 100617059360903) (lf 100617059360903)) (node (lf 12953575599) (lf 137999849750566) (lf 12953575599) (lf 12953575599)) (node (lf 7852564517) (lf 7231952420594004721684) (lf 7852564517) (lf 7852564517))) (node (node (lf 13624254603) (lf 954842291477438480) (lf 13624254603) (lf 13624254603)) (node (lf 90673421238059478307651596) (lf 7379508369780556333096) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 57730333745161) (lf 140754334679156) (lf 57730333745161) (lf 57730333745161)) (node (lf 7449960527) (lf 9003056033251550101540) (lf 7449960527) (lf 7449960527))) (node (node (lf 5704687637) (lf 864786790463569966) (lf 5704687637) (lf 5704687637)) (node (lf 1482805) (lf 7527136372163099492404) (lf 1482805) (lf 1482805)) (node (lf 1990867) (lf 8707745983091911983112) (lf 1990867) (lf 1990867)) (node (lf 1711436585663037532) (lf 1108013059601662000) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 828746454143238280) (lf 1135030262339436640) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 35737953542185) (lf 1130537656016338952) (lf 35737953542185) (lf 35737953542185)) (node (lf 761931) (lf 7969876222341210996748) (lf 761931) (lf 761931)) (node (lf 3309863) (lf 1153051261475323992) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1006706695) (lf 3195245) (lf 1006706695) (lf 1006706695)) (node (lf 57728185999399) (lf 9297933715856727310360) (lf 57728185999399) (lf 57728185999399)) (node (lf 140750441922744) (lf 138004547862576) (lf 140750441922744) (lf 140750441922744)) (node (lf 7047274535) (lf 9076861015148939018260) (lf 7047274535) (lf 7047274535))) (node (node (lf 112711552835717) (lf 864780748853870616) (lf 112711552835717) (lf 112711552835717)) (node (lf 61026184060967) (lf 9298113868637915480104) (lf 61026184060967) (lf 61026184060967)) (node (lf 15638143177) (lf 666607514862911496) (lf 15638143177) (lf 15638143177)) (node (lf 2105581) (lf 8707691956389057855526) (lf 2105581) (lf 2105581))) (node (node (lf 10256632912558071889926) (lf 1008913530995081268) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 101716973625493) (lf 7527172402059630149686) (lf 101716973625493) (lf 101716973625493)) (node (lf 121510599237829) (lf 1153051256106614792) (lf 121510599237829) (lf 121510599237829)) (node (lf 17249050849) (lf 8560262128882793775160) (lf 17249050849) (lf 17249050849))) (node (node (lf 532505) (lf 6420223621556246741008) (lf 532505) (lf 532505)) (node (lf 101716973658265) (lf 1130538755796418572) (lf 101716973658265) (lf 101716973658265)) (node (lf 8389369941) (lf 8781713105571002810380) (lf 8389369941) (lf 8389369941)) (node (lf 3375413) (lf 1153055660998295662) (lf 3375413) (lf 3375413)))) (node (node (node (lf 13355835527) (lf 3375485) (lf 13355835527) (lf 13355835527)) (node (lf 128104447402149) (lf 7527091320773662916632) (lf 128104447402149) (lf 128104447402149)) (node (lf 97926681079912863791333380) (lf 1130531062973005892) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9076870068535266164902) (lf 1153055655092715542) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 96216999387271) (lf 1134996726496591896) (lf 96216999387271) (lf 96216999387271)) (node (lf 1071961176664260774) (lf 7822284272944942678060) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 13758980293) (lf 7969732104954111623176) (lf 13758980293) (lf 13758980293)) (node (lf 139104664576181) (lf 8707908129171172032550) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 12282159239) (lf 900827140743299136) (lf 12282159239) (lf 12282159239)) (node (lf 65425170161703) (lf 954868679756595264) (lf 65425170161703) (lf 65425170161703)) (node (lf 16577667271) (lf 7305577262904345001996) (lf 16577667271) (lf 16577667271)) (node (lf 3227913) (lf 8707836088069808390212) (lf 3227913) (lf 3227913))) (node (node (lf 1351717) (lf 6641611572038928285712) (lf 1351717) (lf 1351717)) (node (lf 1564851) (lf 1130511268542185492) (lf 1564851) (lf 1564851)) (node (lf 6510338137) (lf 1153022669206519822) (lf 6510338137) (lf 6510338137)) (lf 3473729)))) (node (node (node (node (lf 1335435) (lf 3539277) (lf 1335435) (lf 1335435)) (node (lf 8412526040113556504708) (lf 864770298527350800) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 16980123837) (lf 1130494776941264932) (lf 16980123837) (lf 16980123837)) (node (lf 1990851) (lf 8707601874500905631764) (lf 1990851) (lf 1990851))) (node (node (lf 92919001391241) (lf 774698305241579536) (lf 92919001391241) (lf 92919001391241)) (node (lf 15772016811) (lf 9298167903037351002136) (lf 15772016811) (lf 15772016811)) (node (lf 15503777927) (lf 1130534363923857512) (lf 15503777927) (lf 15503777927)) (node (lf 68726792233005) (lf 9002839860469435924516) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 79724123619464) (lf 810742501865848876) (lf 79724123619464) (lf 79724123619464)) (node (lf 1466419) (lf 8265006131814288850990) (lf 1466419) (lf 1466419)) (node (lf 15101173961) (lf 1098953083654111240) (lf 15101173961) (lf 15101173961)) (node (lf 7986683961) (lf 140750642249776) (lf 7986683961) (lf 7986683961))) (node (node (lf 5972893705) (lf 954875276826345539) (lf 5972893705) (lf 5972893705)) (node (lf 9076653868811560468630) (lf 1130484879457419272) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 5973286937) (lf 882782497342357516) (lf 5973286937) (lf 5973286937)) (node (lf 3211553) (lf 1153049061244076102) (lf 3211553) (lf 3211553)))) (node (node (node (lf 9463472261) (lf 3408225) (lf 9463472261) (lf 9463472261)) (node (lf 8486285992611741450374) (lf 9298113855443775946768) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1564847) (lf 1130522264866586662) (lf 1564847) (lf 1564847)) (node (lf 15638241477) (lf 7969876226739257507860) (lf 15638241477) (lf 15638241477))) (node (node (lf 1155085) (lf 1008913528579162128) (lf 1155085) (lf 1155085)) (node (lf 130303739076749) (lf 7084369471799921393704) (lf 130303739076749) (lf 130303739076749)) (node (lf 110514274869385) (lf 630578717843881992) (lf 110514274869385) (lf 110514274869385)) (node (lf 13503516619794991923246) (lf 9076861023945032040484) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 117110136283283) (lf 1008901980485607470) (lf 117110136283283) (lf 117110136283283)) (node (lf 64325255864357) (lf 9298023803242437673012) (lf 64325255864357) (lf 64325255864357)) (node (lf 64327135158293) (lf 8707754990291166740488) (lf 64327135158293) (lf 64327135158293)) (node (lf 141304224719085) (lf 1108015258624950320) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 972878684850651272) (lf 6346364587667236257808) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 35737953443865) (lf 1130485979237498892) (lf 35737953443865) (lf 35737953443865)) (node (lf 1810635) (lf 1153029266142167052) (lf 1810635) (lf 1810635)) (node (lf 3391789) (lf 1153056759033544792) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1543626759) (lf 3162479) (lf 1543626759) (lf 1543626759)) (node (lf 57727649128485) (lf 7379481339386699038744) (lf 57727649128485) (lf 57727649128485)) (node (lf 581699) (lf 17181925424) (lf 581699) (lf 581699)) (node (lf 7986798631) (lf 738672805482364950) (lf 7986798631) (lf 7986798631))) (node (node (lf 918828891648401546) (lf 900827138058944536) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 61026049777679) (lf 7822203208151649861676) (lf 61026049777679) (lf 61026049777679)) (node (lf 8560262138234951729288) (lf 8559955857719852957704) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7852679251) (lf 7305793449980110340134) (lf 7852679251) (lf 7852679251))) (node (node (lf 1252030384766599174) (lf 878307492667850806) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 6936804533563976614036) (lf 8265060179407863906358) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 134704738771093) (lf 1153056753664835592) (lf 134704738771093) (lf 134704738771093)) (node (lf 141304157438144) (lf 9003056044246666379320) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 794689) (lf 8264898028930557345808) (lf 794689) (lf 794689)) (node (lf 833265998702641304) (lf 1130504671069667342) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 1024093) (lf 1153055654421626892) (lf 1024093) (lf 1024093)) (lf 3506485))) (node (node (node (lf 1122313) (lf 3473789) (lf 1122313) (lf 1122313)) (node (lf 101716168319113) (lf 7379562404179991855128) (lf 101716168319113) (lf 101716168319113)) (node (lf 117111478853765) (lf 1130538759554515012) (lf 117111478853765) (lf 117111478853765)) (node (lf 15638257833) (lf 8560036937906308562980) (lf 15638257833) (lf 15638257833))) (node (node (lf 783705509597364358) (lf 878296496611885096) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 26941189365801) (lf 7822338316140471222316) (lf 26941189365801) (lf 26941189365801)) (node (lf 130305886871693) (lf 9076536749378697986056) (lf 130305886871693) (lf 130305886871693)) (node (lf 1135041812513980628) (lf 1153051258119880742) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 1677910037) (lf 105564055650368) (lf 1677910037) (lf 1677910037)) (node (lf 93696104703966975552176150) (lf 9298113881832055013440) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 14161600663) (lf 675616913140924428) (lf 14161600663) (lf 14161600663)) (node (lf 3195149) (lf 1153040265016705092) (lf 3195149) (lf 3195149))) (node (node (lf 88255274414894044227608610) (lf 7527055287578597376016) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 2056371) (lf 1130533258775068692) (lf 2056371) (lf 2056371)) (node (lf 17248821465) (lf 7969885230639977381902) (lf 17248821465) (lf 17248821465)) (lf 3195205))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3211591) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 125905692598437) (lf 7379508356586416799760) (lf 125905692598437) (lf 125905692598437)) (node (lf 4362575917) (lf 1130494776001740822) (lf 4362575917) (lf 4362575917)) (node (lf 1925349) (lf 8781623034677966864398) (lf 1925349) (lf 1925349))) (node (node (lf 79790579942186610048679940) (lf 3408255) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1044936279962468516) (lf 9298023787849274884120) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 8412634141899923931268) (lf 1130534361642156102) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16040960235) (lf 828752495148138532) (lf 16040960235) (lf 16040960235))) (node (node (lf 1140973577) (lf 864783498371137576) (lf 1140973577) (lf 1140973577)) (node (lf 35737416622097) (lf 9298167914032467279916) (lf 35737416622097) (lf 35737416622097)) (node (lf 15906480269) (lf 8560036922513145774088) (lf 15906480269) (lf 15906480269)) (node (lf 2023543) (lf 891813885987192880) (lf 2023543) (lf 2023543))) (node (node (lf 3825410071) (lf 1008911876090232867) (lf 3825410071) (lf 3825410071)) (node (lf 105015777091735) (lf 8265096218100487585864) (lf 105015777091735) (lf 105015777091735)) (node (lf 135254427451542) (lf 7969732107153134878732) (lf 135254427451542) (lf 135254427451542)) (node (lf 3293455) (lf 1153051260133146692) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1089541) (lf 3391829) (lf 1089541) (lf 1089541)) (node (lf 88858040197222780681601030) (lf 900799095546380304) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 4362592311) (lf 1130522264732368932) (lf 4362592311) (lf 4362592311)) (node (lf 7852597349) (lf 9002758786880050085908) (lf 7852597349) (lf 7852597349))) (node (node (lf 7379382255801213173892) (lf 864780748316999696) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 59926403964941) (lf 8264916056523206393896) (lf 59926403964941) (lf 59926403964941)) (node (lf 40136939708425) (lf 1130537662727225452) (lf 40136939708425) (lf 40136939708425)) (node (lf 16980484301) (lf 8560181053094384680996) (lf 16980484301) (lf 16980484301))) (node (node (lf 10134659219) (lf 954857684640227372) (lf 10134659219) (lf 10134659219)) (node (lf 12282405043) (lf 8265060175009817395246) (lf 12282405043) (lf 12282405043)) (node (lf 1843401) (lf 8560117987306438590472) (lf 1843401) (lf 1843401)) (node (lf 1693418338862825528) (lf 1044953867785797680) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 101715094462601) (lf 1135019269370642508) (lf 101715094462601) (lf 101715094462601)) (node (lf 3825655861) (lf 1130504670667014152) (lf 3825655861) (lf 3825655861)) (node (lf 15101272265) (lf 1098955282677366796) (lf 15101272265) (lf 15101272265)) (node (lf 3260709) (lf 1153056757825585222) (lf 3260709) (lf 3260709)))) (node (node (node (lf 11074117765) (lf 3260771) (lf 11074117765) (lf 11074117765)) (node (lf 31338833174565) (lf 7527028270378879615000) (lf 31338833174565) (lf 31338833174565)) (node (lf 11806208975238779568176) (lf 1130538757541249062) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 16443547845) (lf 9076689878363098628116) (lf 16443547845) (lf 16443547845))) (node (node (lf 81000834017446539126980612) (lf 774708756306296856) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8707709974640019669132) (lf 8265006128515753967656) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 128106595147913) (lf 8707493781512778776584) (lf 128106595147913) (lf 128106595147913)) (node (lf 17248936173) (lf 1044926379994775590) (lf 17248936173) (lf 17248936173))) (node (node (lf 810731505810817156) (lf 864790095440904244) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 93091568025198314593337364) (lf 8265096207105371308084) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 102762089264516544363790356) (lf 1153040260990173192) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 9445872513899808129212) (lf 7305793459875714990136) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 12819030159) (lf 7379382255796850196496) (lf 12819030159) (lf 12819030159)) (node (lf 106115288719541) (lf 1130511268005314572) (lf 106115288719541) (lf 106115288719541)) (node (lf 137453719142602) (lf 1153030365653811212) (lf 137453719142602) (lf 137453719142602)) (node (lf 3522863) (lf 1153055660595642472) (lf 3522863) (lf 3522863)))) (node (node (node (lf 4765048839) (lf 3482023) (lf 4765048839) (lf 4765048839)) (node (lf 57728186064937) (lf 6715425574329711493144) (lf 57728186064937) (lf 57728186064937)) (node (lf 1663171) (lf 1130533261190987832) (lf 1663171) (lf 1663171)) (node (lf 15638257831) (lf 7969876227838769135638) (lf 15638257831) (lf 15638257831))) (node (node (lf 9961448974183116652550) (lf 954852741401444376) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 91277957943850287122137102) (lf 7527082324569524437036) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1679437) (lf 7305586267904576503816) (lf 1679437) (lf 1679437)) (node (lf 8389566579) (lf 8560181054193896308774) (lf 8389566579) (lf 8389566579))) (node (node (lf 12282175639) (lf 954863182198366262) (lf 12282175639) (lf 12282175639)) (node (lf 9002857885867424645268) (lf 900825483825446976) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 8117540287063797563540) (lf 8559928838321111941132) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 3449251) (lf 9076897063737167347768) (lf 3449251) (lf 3449251))) (node (node (lf 303139) (lf 7084324422609508073488) (lf 303139) (lf 303139)) (node (lf 516139) (lf 1130538755930636302) (lf 516139) (lf 516139)) (node (lf 16980353237) (lf 1153012773601722382) (lf 16980353237) (lf 16980353237)) (lf 3359035)))) (node (node (node (node (lf 1335429) (lf 3342663) (lf 1335429) (lf 1335429)) (node (lf 99517413499013) (lf 9297969740255699828752) (lf 99517413499013) (lf 99517413499013)) (node (lf 499765) (lf 1130512368188047382) (lf 499765) (lf 499765)) (node (lf 1925351) (lf 675621311187435540) (lf 1925351) (lf 1925351))) (node (node (lf 79791760605869320014209028) (lf 3539327) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 1044936279962452104) (lf 7822338305145354944536) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 56630151028807) (lf 1130531064315183192) (lf 56630151028807) (lf 56630151028807)) (node (lf 9224444023324234301610) (lf 1044925280483147812) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 26939175837705) (lf 92369916117032) (lf 26939175837705) (lf 26939175837705)) (node (lf 35737416572945) (lf 7379517380278345973806) (lf 35737416572945) (lf 35737416572945)) (node (lf 8707854107422429315212) (lf 1153012773199069192) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16577781943) (lf 1098979471933243440) (lf 16577781943) (lf 16577781943))) (node (node (lf 48932092846103) (lf 1135012670153392192) (lf 48932092846103) (lf 48932092846103)) (node (lf 135802102669463) (lf 8265096220299510841420) (lf 135802102669463) (lf 135802102669463)) (node (lf 53332287332425) (lf 747674507178983436) (lf 53332287332425) (lf 53332287332425)) (node (lf 3277079) (lf 8560262136579375169606) (lf 3277079) (lf 3277079)))) (node (node (node (lf 4630585349) (lf 3211609) (lf 4630585349) (lf 4630585349)) (node (lf 88859811120685952352403462) (lf 918813494055895056) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 516151) (lf 1130537657895387172) (lf 516151) (lf 516151)) (node (lf 7315693637) (lf 1062930883168043028) (lf 7315693637) (lf 7315693637))) (node (node (lf 7379454317793767399556) (lf 900827137522073616) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 59926403915789) (lf 8264925063722461151272) (lf 59926403915789) (lf 59926403915789)) (node (lf 57730333745221) (lf 1130538762373087342) (lf 57730333745221) (lf 57730333745221)) (node (lf 139104127393965) (lf 8707836070477622345764) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 3556974613) (lf 810743601377476654) (lf 3556974613) (lf 3556974613)) (node (lf 16308953267) (lf 7084369478396991160372) (lf 16308953267) (lf 16308953267)) (node (lf 123158994157712) (lf 7305793433487435923464) (lf 123158994157712) (lf 123158994157712)) (node (lf 2056435) (lf 140751984590896) (lf 2056435) (lf 2056435))) (node (node (lf 119307280490633) (lf 1008922877850550356) (lf 119307280490633) (lf 119307280490633)) (node (lf 31339772715033) (lf 1130531058946473992) (lf 31339772715033) (lf 31339772715033)) (node (lf 119311307448473) (lf 8707691942095406694412) (lf 119311307448473) (lf 119311307448473)) (node (lf 3211559) (lf 9076843038133824847960) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13221798021) (lf 3228009) (lf 13221798021) (lf 13221798021)) (node (lf 26940786663433) (lf 7379472332187444281368) (lf 26940786663433) (lf 26940786663433)) (node (lf 1153027620231151800) (lf 138001997414448) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7449944167) (lf 8707908119275567382548) (lf 7449944167) (lf 7449944167))) (node (node (lf 95117487743109) (lf 810737553325326360) (lf 95117487743109) (lf 95117487743109)) (node (lf 26941189349391) (lf 9298059825442386935848) (lf 26941189349391) (lf 26941189349391)) (node (lf 128107668906181) (lf 8707502788712033533960) (lf 128107668906181) (lf 128107668906181)) (node (lf 2105583) (lf 140748628820006) (lf 2105583) (lf 2105583))) (node (node (lf 954862087049461892) (lf 98966985883700) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 134702322573477) (lf 864791189248278582) (lf 134702322573477) (lf 134702322573477)) (node (lf 119311307530389) (lf 1153049057083326472) (lf 119311307530389) (lf 119311307530389)) (node (lf 210014640521278) (lf 7969885253729721565240) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 1556622) (lf 8264825971336519286800) (lf 1556622) (lf 1556622)) (node (lf 101717107875993) (lf 1130533258238197772) (lf 101717107875993) (lf 101717107875993)) (node (lf 8389402717) (lf 1153040261258608652) (lf 8389402717) (lf 8389402717)) (node (lf 3309873) (lf 9076897092324469669996) (lf 3309873) (lf 3309873)))) (node (node (node (lf 13355786375) (lf 3449251) (lf 13355786375) (lf 13355786375)) (node (lf 89464347826477860678565896) (lf 9297969744653746339864) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 42336097181701) (lf 140754334187576) (lf 42336097181701) (lf 42336097181701)) (node (lf 16577781959) (lf 8707836062781040951318) (lf 16577781959) (lf 16577781959))) (node (node (lf 9731956875) (lf 1008895936929988632) (lf 9731956875) (lf 9731956875)) (node (lf 131404458746023) (lf 8264961094718503436332) (lf 131404458746023) (lf 131404458746023)) (node (lf 12249124496039062568972) (lf 6125057697579801018376) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 7852433461) (lf 8781623047872106397734) (lf 7852433461) (lf 7852433461))) (node (node (lf 12282159251) (lf 1008913531129298998) (lf 12282159251) (lf 12282159251)) (node (lf 65424767508519) (lf 7822338327135587500096) (lf 65424767508519) (lf 65424767508519)) (node (lf 9003002018649834291348) (lf 6051198665889813790732) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3383707) (lf 9076689904751377694788) (lf 3383707) (lf 3383707))) (node (node (lf 1368227) (lf 7822194185559232315408) (lf 1368227) (lf 1368227)) (node (lf 1548467) (lf 1130494775867523092) (lf 1548467) (lf 1548467)) (node (lf 794719) (lf 1044913185855242254) (lf 794719) (lf 794719)) (lf 3350935)))) (node (node (node (node (lf 1335431) (lf 3440973) (lf 1335431) (lf 1335431)) (node (lf 8412526040113757855906) (lf 8264961079325340647440) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1024061) (lf 1130534358420930582) (lf 1024061) (lf 1024061)) (node (lf 1990891) (lf 6125057704176870785044) (lf 1990891) (lf 1990891))) (node (node (lf 84122371432581) (lf 756694357259911184) (lf 84122371432581) (lf 84122371432581)) (node (lf 11611234443) (lf 1134990677303214104) (lf 11611234443) (lf 11611234443)) (node (lf 12027736546106338197510) (lf 1130538760896692312) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 68726792429645) (lf 140748494602276) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 9731956877) (lf 1134999476013858856) (lf 9731956877) (lf 9731956877)) (node (lf 11215908654132681342992) (lf 7527136368864564609070) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 12322920488879339945998) (lf 972852292208689160) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 7986913337) (lf 972885277557686320) (lf 7986913337) (lf 7986913337))) (node (node (lf 31337759285257) (lf 1008916280780783688) (lf 31337759285257) (lf 31337759285257)) (node (lf 9076653869361651925142) (lf 9298167936022699835476) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 5973385241) (lf 8707610877302113878028) (lf 5973385241) (lf 5973385241)) (node (lf 3473693) (lf 1153040265150922822) (lf 3473693) (lf 3473693)))) (node (node (node (lf 2483200005) (lf 3490139) (lf 2483200005) (lf 2483200005)) (node (lf 127005875364007) (lf 1008885487811280912) (lf 127005875364007) (lf 127005875364007)) (node (lf 1581247) (lf 1130504672680280102) (lf 1581247) (lf 1581247)) (node (lf 6778560549) (lf 8707691946493453205524) (lf 6778560549) (lf 6778560549))) (node (node (lf 11476787339) (lf 954870333050617872) (lf 11476787339) (lf 11476787339)) (node (lf 95119232770189) (lf 7822230227550390878248) (lf 95119232770189) (lf 95119232770189)) (node (lf 12101460469257547055112) (lf 140754334695542) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 7449960495) (lf 9076843009546522525732) (lf 7449960495) (lf 7449960495))) (node (node (lf 83418980840614172431630340) (lf 900827139535339566) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 31339638579237) (lf 864790089736650804) (lf 31339638579237) (lf 31339638579237)) (node (lf 1728659) (lf 1153029265873731592) (lf 1728659) (lf 1728659)) (node (lf 1711436585662906428) (lf 140753058463792) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 972861642219094152) (lf 1135030259721961539) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 4362543157) (lf 1130538755527983112) (lf 4362543157) (lf 4362543157)) (node (lf 778315) (lf 8560172032700990390284) (lf 778315) (lf 778315)) (node (lf 3326247) (lf 1153052360986968152) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1543577607) (lf 3244397) (lf 1543577607) (lf 1543577607)) (node (lf 57727112241161) (lf 6641611576436974796824) (lf 57727112241161) (lf 57727112241161)) (node (lf 140750441906360) (lf 138004682096688) (lf 140750441906360) (lf 140750441906360)) (node (lf 7449927751) (lf 1153051256911921172) (lf 7449927751) (lf 7449927751))) (node (node (lf 774698310208405636) (lf 864774695835664408) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 34637904994319) (lf 9298167911833444024360) (lf 34637904994319) (lf 34637904994319)) (node (lf 14564270217) (lf 6789068426640514777096) (lf 14564270217) (lf 14564270217)) (node (lf 2105577) (lf 9002839861568947552294) (lf 2105577) (lf 2105577))) (node (node (lf 1252013892092182534) (lf 1135006073083625524) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 134702591025317) (lf 7822320307239519846454) (lf 134702591025317) (lf 134702591025317)) (node (lf 121510599237781) (lf 1153052355618258952) (lf 121510599237781) (lf 121510599237781)) (node (lf 17249050817) (lf 9002983986652628320312) (lf 17249050817) (lf 17249050817))) (node (node (lf 794649) (lf 7084306408210998558736) (lf 794649) (lf 794649)) (node (lf 106115288604825) (lf 140754333827084) (lf 106115288604825) (lf 106115288604825)) (node (lf 761941) (lf 9003074034455920082956) (lf 761941) (lf 761941)) (node (lf 3391797) (lf 1153056760509939822) (lf 3391797) (lf 3391797)))) (node (node (node (lf 11208417415) (lf 3391869) (lf 11208417415) (lf 11208417415)) (node (lf 101716168335497) (lf 819738700300075032) (lf 101716168335497) (lf 101716168335497)) (node (lf 97926681115941660810297348) (lf 1130533261996294212) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1908841) (lf 747687701318516772) (lf 1908841) (lf 1908841))) (node (node (lf 11745239183) (lf 1134990677303123992) (lf 11745239183) (lf 11745239183)) (node (lf 1071952929991475342) (lf 8265006130714777223212) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 13758980237) (lf 8560027915313891016712) (lf 13758980237) (lf 13758980237)) (node (lf 139104664461525) (lf 9076843010646034153510) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1237127) (lf 918839888039215168) (lf 1237127) (lf 1237127)) (node (lf 65424633159703) (lf 1008911876090347584) (lf 65424633159703) (lf 65424633159703)) (node (lf 14564253847) (lf 8707529812508821061644) (lf 14564253847) (lf 14564253847)) (node (lf 3293449) (lf 8781623064364780814404) (lf 3293449) (lf 3293449))) (node (node (lf 29140078370853) (lf 6715398548333900709904) (lf 29140078370853) (lf 29140078370853)) (node (lf 1564843) (lf 1130512368053829652) (lf 1564843) (lf 1564843)) (node (lf 1585320401457348696) (lf 7305793436785970806798) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3522881)))) (node (node (node (node (lf 1597579) (lf 3408207) (lf 1597579) (lf 1597579)) (node (lf 1368103) (lf 7822284257551779889168) (lf 1368103) (lf 1368103)) (node (lf 12685058221) (lf 137999715532836) (lf 12685058221) (lf 12685058221)) (node (lf 1990819) (lf 9002749779680795328532) (lf 1990819) (lf 1990819))) (node (node (lf 110511187435657) (lf 783715955024183312) (lf 110511187435657) (lf 110511187435657)) (node (lf 15771984011) (lf 6420241649148895789096) (lf 15771984011) (lf 15771984011)) (node (lf 1035937878814244998) (lf 1130537662458789992) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 13429788191944845590604) (lf 7305793448880598712356) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 1204243) (lf 819749701120606252) (lf 1204243) (lf 1204243)) (node (lf 3691421747) (lf 9298023799943902789678) (lf 3691421747) (lf 3691421747)) (node (lf 1679561) (lf 1107960283043069960) (lf 1679561) (lf 1679561)) (node (lf 7852597337) (lf 972886377069330480) (lf 7852597337) (lf 7852597337))) (node (node (lf 5973155865) (lf 1008918477656555596) (lf 5973155865) (lf 5973155865)) (node (lf 1515577) (lf 1130485978969063432) (lf 1515577) (lf 1515577)) (node (lf 12691792317210304249880) (lf 891789696731316236) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3244321) (lf 9076861042636729712710) (lf 3244321) (lf 3244321)))) (node (node (node (lf 10000343173) (lf 3490145) (lf 10000343173) (lf 10000343173)) (node (lf 8486322021408760414342) (lf 9298167898639304491024) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1581121) (lf 1130531060959739942) (lf 1581121) (lf 1581121)) (node (lf 15638241445) (lf 8560172037099036901396) (lf 15638241445) (lf 15638241445))) (node (node (lf 3020038157) (lf 1134996725959720976) (lf 3020038157) (lf 3020038157)) (node (lf 846771849111306380) (lf 7379517376979811090472) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 14564270279) (lf 7231754255613330292744) (lf 14564270279) (lf 14564270279)) (node (lf 16040943791) (lf 1153055656032239652) (lf 16040943791) (lf 16040943791))) (node (node (lf 99516071190661) (lf 1008913530592428078) (lf 99516071190661) (lf 99516071190661)) (node (lf 64325255864341) (lf 7822320306140008218676) (lf 64325255864341) (lf 64325255864341)) (node (lf 64327403610181) (lf 1153030365385375752) (lf 64327403610181) (lf 64327403610181)) (node (lf 141304224719069) (lf 140753461166128) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 172045) (lf 6420151563962208682000) (lf 172045) (lf 172045)) (node (lf 4362543145) (lf 1130493675819008012) (lf 4362543145) (lf 4362543145)) (node (lf 2056413) (lf 7969885229540465754124) (lf 2056413) (lf 2056413)) (node (lf 3457325) (lf 9076861061328427384936) (lf 3457325) (lf 3457325)))) (node (node (node (lf 2617368583) (lf 3211631) (lf 2617368583) (lf 2617368583)) (node (lf 31338833158153) (lf 7527055291976643887128) (lf 31338833158153) (lf 31338833158153)) (node (lf 614467) (lf 1130511270958104632) (lf 614467) (lf 614467)) (node (lf 6912794663) (lf 6789149499130388987926) (lf 6912794663) (lf 6912794663))) (node (node (lf 918828891447050372) (lf 918817891968114712) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 91276186993368266130636814) (lf 8264925065921484406828) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 5302231115) (lf 8707529810309797806088) (lf 5302231115) (lf 5302231115)) (node (lf 16577896691) (lf 7969876236634862157862) (lf 16577896691) (lf 16577896691))) (node (node (lf 10268893331) (lf 900819991971561526) (lf 10268893331) (lf 10268893331)) (node (lf 9002857885867424759972) (lf 1008906378532208694) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 134705007206597) (lf 6051171644292049518604) (lf 134705007206597) (lf 134705007206597)) (node (lf 3162371) (lf 9076843020541638803512) (lf 3162371) (lf 3162371))) (node (node (lf 4362280977) (lf 9297915697060171284496) (lf 4362280977) (lf 4362280977)) (node (lf 864792845495894168) (lf 1130512367651176462) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 15101305045) (lf 1153056753933271052) (lf 15101305045) (lf 15101305045)) (lf 3359031))) (node (node (node (lf 22541666230281) (lf 3506557) (lf 22541666230281) (lf 22541666230281)) (node (lf 128105521160357) (lf 7527136356769936703512) (lf 128105521160357) (lf 128105521160357)) (node (lf 125908377247941) (lf 140754334285892) (lf 125908377247941) (lf 125908377247941)) (node (lf 15638241449) (lf 8707610890496253411364) (lf 15638241449) (lf 15638241449))) (node (node (lf 1187857) (lf 783718705078321192) (lf 1187857) (lf 1187857)) (node (lf 35737416622125) (lf 8265060173910305767468) (lf 35737416622125) (lf 35737416622125)) (node (lf 14832738501) (lf 1153011673687425032) (lf 14832738501) (lf 14832738501)) (node (lf 1135041812513980596) (lf 9076870032243798425638) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 13745439023113) (lf 105558351306816) (lf 13745439023113) (lf 13745439023113)) (node (lf 93696104730989123407757334) (lf 9298167925027583557696) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16577618071) (lf 738667307924226060) (lf 16577618071) (lf 16577618071)) (node (lf 3244301) (lf 8707908145663846449220) (lf 3244301) (lf 3244301))) (node (node (lf 88255274378863047984037892) (lf 7822203192758487072784) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 2056363) (lf 1130534358286712852) (lf 2056363) (lf 2056363)) (node (lf 140752589652184) (lf 8560181040999756775438) (lf 140752589652184) (lf 140752589652184)) (lf 3227973))))) (node (node (node (node (node (lf 1106053) (lf 3227975) (lf 1106053) (lf 1106053)) (node (lf 99517145063557) (lf 7527082309176361648144) (lf 99517145063557) (lf 99517145063557)) (node (lf 532541) (lf 137998776008726) (lf 532541) (lf 532541)) (node (lf 1990885) (lf 1153049057485979662) (lf 1990885) (lf 1990885))) (node (node (lf 79791760605864921497911300) (lf 3441023) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1044928033423917192) (lf 7822320290746845429784) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 8412670170696942895236) (lf 1130537660177088582) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15906726091) (lf 882795691481890852) (lf 15906726091) (lf 15906726091))) (node (node (lf 26939175854089) (lf 878307491728326696) (lf 26939175854089) (lf 26939175854089)) (node (lf 35737416605737) (lf 7084360467899201519662) (lf 35737416605737) (lf 35737416605737)) (node (lf 130306960629957) (lf 8707610875103090622472) (lf 130306960629957) (lf 130306960629957)) (node (lf 974963) (lf 972878680487821360) (lf 974963) (lf 974963))) (node (node (lf 5972893719) (lf 1008911880586788928) (lf 5972893719) (lf 5972893719)) (node (lf 135802505339063) (lf 9298113886230101524552) (lf 135802505339063) (lf 135802505339063)) (node (lf 135254427353238) (lf 8707601870102859120652) (lf 135254427353238) (lf 135254427353238)) (node (lf 3277077) (lf 1153052359644790852) (lf 3277077) (lf 3277077)))) (node (node (node (lf 872488965) (lf 3424597) (lf 872488965) (lf 872488965)) (node (lf 88859811120685952419553314) (lf 7822320286348798918672) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 4362592303) (lf 1130531060825522212) (lf 4362592303) (lf 4362592303)) (node (lf 7047258181) (lf 9076545763175022510100) (lf 7047258181) (lf 7047258181))) (node (node (lf 7379454313395251101828) (lf 864770297789153296) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 26941055082509) (lf 6715398561528040243240) (lf 26941055082509) (lf 26941055082509)) (node (lf 57730333745223) (lf 1130538762238869612) (lf 57730333745223) (lf 57730333745223)) (node (lf 16980484269) (lf 8707755005684329529380) (lf 16980484269) (lf 16980484269))) (node (node (lf 14161191059) (lf 1008900885470511148) (lf 14161191059) (lf 14161191059)) (node (lf 12148170899) (lf 1008901980485697582) (lf 12148170899) (lf 12148170899)) (node (lf 15101141137) (lf 8707691939896383438856) (lf 15101141137) (lf 15101141137)) (node (lf 1693418338862694456) (lf 1062968266563715120) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 119307280507017) (lf 123151745400899) (lf 119307280507017) (lf 119307280507017)) (node (lf 35737953558569) (lf 1130511267736879112) (lf 35737953558569) (lf 35737953558569)) (node (lf 15101272217) (lf 140746883989516) (lf 15101272217) (lf 15101272217)) (node (lf 3309861) (lf 8707908156658962727000) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13221601413) (lf 3342691) (lf 13221601413) (lf 13221601413)) (node (lf 22542605918217) (lf 8264898033328603856920) (lf 22542605918217) (lf 22542605918217)) (node (lf 141300197744825) (lf 140754334040102) (lf 141300197744825) (lf 141300197744825)) (node (lf 16443547813) (lf 8560262109091584475156) (lf 16443547813) (lf 16443547813))) (node (node (lf 95117487743115) (lf 878296495538143256) (lf 95117487743115) (lf 95117487743115)) (node (lf 1062952877763625100) (lf 900812289685913640) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 14564270277) (lf 9002641686692668473352) (lf 14564270277) (lf 14564270277)) (node (lf 1958125) (lf 1062940778772693030) (lf 1958125) (lf 1958125))) (node (node (lf 954846693886673028) (lf 878307492533633076) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 93091568025198314593222676) (lf 9298167918430513791028) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 102762974708232082422267924) (lf 8707908112678497615880) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 9335178535360133824700) (lf 7969876246530466807864) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 12751913102) (lf 7526956208386795044880) (lf 12751913102) (lf 12751913102)) (node (lf 101717107974297) (lf 1130512367516958732) (lf 101717107974297) (lf 101717107974297)) (node (lf 1810525) (lf 8560262104693537964044) (lf 1810525) (lf 1810525)) (node (lf 3178801) (lf 1153056760107286632) (lf 3178801) (lf 3178801)))) (node (node (node (lf 9597689991) (lf 3252619) (lf 9597689991) (lf 9597689991)) (node (lf 57727649128457) (lf 7084360455804573614104) (lf 57727649128457) (lf 57727649128457)) (node (lf 1728707) (lf 1130534360702631992) (lf 1728707) (lf 1728707)) (node (lf 16577847527) (lf 7969885235038023893014) (lf 16577847527) (lf 16577847527))) (node (node (lf 9961593089371192508422) (lf 954846689523949592) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 91277957943849737030778894) (lf 8264952087519248678956) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 59928551661581) (lf 7969669054559328321544) (lf 59928551661581) (lf 59928551661581)) (node (lf 8389566565) (lf 1153030367398641702) (lf 8389566565) (lf 8389566565))) (node (node (lf 1253527) (lf 1008906378532012067) (lf 1253527) (lf 1253527)) (node (lf 1499191) (lf 7822320312737077985344) (lf 1499191) (lf 1499191)) (node (lf 9003002018649834406036) (lf 8707502790911056789516) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3482023) (lf 7969885260326791331908) (lf 3482023) (lf 3482023))) (node (node (lf 319523) (lf 7379472327789397770256) (lf 319523) (lf 319523)) (node (lf 417835) (lf 140754333843470) (lf 417835) (lf 417835)) (node (lf 16980353229) (lf 882783596853985294) (lf 16980353229) (lf 16980353229)) (lf 3391803)))) (node (node (node (node (lf 1597573) (lf 3408201) (lf 1597573) (lf 1597573)) (node (lf 125906229502117) (lf 7084369458605781860368) (lf 125906229502117) (lf 125906229502117)) (node (lf 8389107765) (lf 1130522263792844822) (lf 8389107765) (lf 8389107765)) (node (lf 1990887) (lf 6789077440436839301140) (lf 1990887) (lf 1990887))) (node (node (lf 84122371432583) (lf 734170311808974864) (lf 84122371432583) (lf 84122371432583)) (node (lf 1400875) (lf 8265060162915189489688) (lf 1400875) (lf 1400875)) (node (lf 43435608825863) (lf 1130533263338471512) (lf 43435608825863) (lf 43435608825863)) (node (lf 1941613) (lf 1062939679261065252) (lf 1941613) (lf 1941613))) (node (node (lf 3288473613) (lf 954870334661230632) (lf 3288473613) (lf 3288473613)) (node (lf 91880723694654925561987088) (lf 819750794927980590) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 61028197523471) (lf 828737101985349640) (lf 61028197523471) (lf 61028197523471)) (node (lf 135805928259766) (lf 1107986671322202160) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 1677893641) (lf 1135014321366990912) (lf 1677893641) (lf 1677893641)) (node (lf 135801968320663) (lf 9298167931624653324364) (lf 135801968320663) (lf 135801968320663)) (node (lf 6510288981) (lf 7231871351402665394188) (lf 6510288981) (lf 6510288981)) (node (lf 3375389) (lf 8707836089169320017990) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1409392645) (lf 3359067) (lf 1409392645) (lf 1409392645)) (node (lf 100617059377319) (lf 7822338300747308433424) (lf 100617059377319) (lf 100617059377319)) (node (lf 516143) (lf 1130538757407031332) (lf 516143) (lf 516143)) (node (lf 7315693605) (lf 1098959680723877908) (lf 7315693605) (lf 7315693605))) (node (node (lf 1006739467) (lf 918813493921603600) (lf 1006739467) (lf 1006739467)) (node (lf 90671650296583557193433100) (lf 6715425583125804515368) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 48933166948361) (lf 140754334629998) (lf 48933166948361) (lf 48933166948361)) (node (lf 9298226494919463764140) (lf 1153040262869221412) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 5704458261) (lf 819750800632234030) (lf 5704458261) (lf 5704458261)) (node (lf 16308920467) (lf 7379517383576880857140) (lf 16308920467) (lf 16308920467)) (node (lf 1745107) (lf 7969876220142187741192) (lf 1745107) (lf 1745107)) (node (lf 2056427) (lf 1062977062656868400) (lf 2056427) (lf 2056427))) (node (node (lf 119309428007061) (lf 1135023665269669972) (lf 119309428007061) (lf 119309428007061)) (node (lf 3825655849) (lf 1130533257969762312) (lf 3825655849) (lf 3825655849)) (node (lf 1008925627771322520) (lf 9002839847275296391180) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 3227943) (lf 1153049062452035672) (lf 3227943) (lf 3227943)))) (node (node (node (lf 7231862348606289805445) (lf 3309929) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 57727649128487) (lf 774702704026288152) (lf 57727649128487) (lf 57727649128487)) (node (lf 1153027620231151800) (lf 138003205521456) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7986815079) (lf 1153049057888632852) (lf 7986815079) (lf 7986815079))) (node (node (lf 112709673787525) (lf 819744752580083736) (lf 112709673787525) (lf 112709673787525)) (node (lf 61026184060971) (lf 8265060171711282511912) (lf 61026184060971) (lf 61026184060971)) (node (lf 119310502109321) (lf 1152999579059339272) (lf 119310502109321) (lf 119310502109321)) (node (lf 17248919785) (lf 7969822193439333613606) (lf 17248919785) (lf 17248919785))) (node (node (lf 954862087250813060) (lf 954862087988478004) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 103916265447589) (lf 8265006136212335362102) (lf 103916265447589) (lf 103916265447589)) (node (lf 134704470319301) (lf 9003074032256896827400) (lf 134704470319301) (lf 134704470319301)) (node (lf 210014103650366) (lf 8560181064089500958776) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 12751913102) (lf 9297843639466133225488) (lf 12751913102) (lf 12751913102)) (node (lf 106115288703145) (lf 1130534357749841932) (lf 106115288703145) (lf 106115288703145)) (node (lf 794717) (lf 9003056020057410568204) (lf 794717) (lf 794717)) (node (lf 3326257) (lf 1153055660864077932) (lf 3326257) (lf 3326257)))) (node (node (node (lf 10134610055) (lf 3187075) (lf 10134610055) (lf 10134610055)) (node (lf 101716168335525) (lf 7084369463003828371480) (lf 101716168335525) (lf 101716168335525)) (node (lf 97926681115943860034904130) (lf 1130512371275055172) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 16577781927) (lf 1153049058022850582) (lf 16577781927) (lf 16577781927))) (node (node (lf 96216999387275) (lf 1008889885857701912) (lf 96216999387275) (lf 96216999387275)) (node (lf 131403384938639) (lf 7527136367765052981292) (lf 131403384938639) (lf 131403384938639)) (node (lf 12249124504285601153036) (lf 738665108900970504) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 68727329169461) (lf 9076770953051996094502) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1237139) (lf 1135007172595253302) (lf 1237139) (lf 1237139)) (node (lf 65424767508503) (lf 8265060184905422045248) (lf 65424767508503) (lf 65424767508503)) (node (lf 14564352199) (lf 666609713886167052) (lf 14564352199) (lf 14564352199)) (node (lf 3178761) (lf 1153030369411907652) (lf 3178761) (lf 3178761))) (node (node (lf 1400995) (lf 8264916043329066860560) (lf 1400995) (lf 1400995)) (node (lf 1548459) (lf 137998641790996) (lf 1548459) (lf 1548459)) (node (lf 778319) (lf 1062927584633159694) (lf 778319) (lf 778319)) (lf 3375425)))) (node (node (node (node (lf 1597575) (lf 3457357) (lf 1597575) (lf 1597575)) (node (lf 8412490009117514285188) (lf 7379562399781945344016) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12953559221) (lf 1130537656955863062) (lf 12953559221) (lf 12953559221)) (node (lf 1925315) (lf 738671705970737172) (lf 1925315) (lf 1925315))) (node (node (lf 92918464454789) (lf 878294295977984016) (lf 92918464454789) (lf 92918464454789)) (node (lf 15772000427) (lf 8265096191712208519192) (lf 15772000427) (lf 15772000427)) (node (lf 15503794375) (lf 140754334449752) (lf 15503794375) (lf 15503794375)) (node (lf 68726792429613) (lf 8560118002699601379364) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 9731956873) (lf 783720904101576748) (lf 9731956873) (lf 9731956873)) (node (lf 11215908654132681310224) (lf 864786791201767470) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 12322920488879339913230) (lf 1044909887320358920) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 7986815065) (lf 1044942872669356080) (lf 7986815065) (lf 7986815065))) (node (node (lf 48929945329673) (lf 1135017070347386952) (lf 48929945329673) (lf 48929945329673)) (node (lf 9076626847213796245654) (lf 1130480481410842632) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6510288969) (lf 1153012773467504652) (lf 6510288969) (lf 6510288969)) (node (lf 3490077) (lf 8707908146763358076998) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4630683653) (lf 3318163) (lf 4630683653) (lf 4630683653)) (node (lf 6715398561535624495238) (lf 1134986279256702992) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 12819292335) (lf 1130511269750145062) (lf 12819292335) (lf 12819292335)) (node (lf 15906709733) (lf 9002839851673342902292) (lf 15906709733) (lf 15906709733))) (node (node (lf 13624270987) (lf 1008895936393117712) (lf 13624270987) (lf 13624270987)) (node (lf 130303739125925) (lf 8264952085320225423400) (lf 130303739125925) (lf 130303739125925)) (node (lf 13490512069) (lf 5460866824533992112136) (lf 13490512069) (lf 13490512069)) (node (lf 7449927727) (lf 1153049058962374692) (lf 7449927727) (lf 7449927727))) (node (node (lf 99516071190675) (lf 954870335063883822) (lf 99516071190675) (lf 99516071190675)) (node (lf 29140480991253) (lf 7822284277342989189172) (lf 29140480991253) (lf 29140480991253)) (node (lf 1744981) (lf 7969885227341442498568) (lf 1744981) (lf 1744981)) (node (lf 1711436585126035516) (lf 1071986461069115440) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 972878684850667668) (lf 1135030264486920288) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 3825639465) (lf 140754333794312) (lf 3825639465) (lf 3825639465)) (node (lf 1558297154291384394) (lf 8707745985290935238668) (lf 1558297154291384394) (lf 1558297154291384394)) (node (lf 3375401) (lf 9076897081329353392216) (lf 3375401) (lf 3375401)))) (node (node (node (lf 2617319431) (lf 3309933) (lf 2617319431) (lf 2617319431)) (node (lf 31339370061861) (lf 6715398552731947221016) (lf 31339370061861) (lf 31339370061861)) (node (lf 1597507) (lf 138005084799024) (lf 1597507) (lf 1597507)) (node (lf 7449927719) (lf 1153052356423565332) (lf 7449927719) (lf 7449927719))) (node (node (lf 918813498284261508) (lf 878307490654584856) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 61026184060943) (lf 7084333445201925619756) (lf 61026184060943) (lf 61026184060943)) (node (lf 15638012041) (lf 7231790284410349322248) (lf 15638012041) (lf 15638012041)) (node (lf 140753462198504) (lf 9076626837863919976486) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 10256632912558071889926) (lf 864791194952532022) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 134702591025301) (lf 8265042165009354391606) (lf 134702591025301) (lf 134702591025301)) (node (lf 134704738771141) (lf 9076897037348888281096) (lf 134704738771141) (lf 134704738771141)) (node (lf 141304224555201) (lf 9076770962947600744504) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 532497) (lf 7379454313390888255504) (lf 532497) (lf 532497)) (node (lf 864792845495992488) (lf 1130494775464869902) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 8389369933) (lf 9076861010750892507148) (lf 8389369933) (lf 8389369933)) (node (lf 3424565) (lf 1153056760912593012) (lf 3424565) (lf 3424565)))) (node (node (node (lf 13355901063) (lf 3416479) (lf 13355901063) (lf 13355901063)) (node (lf 128105521160359) (lf 8264961083723387158552) (lf 128105521160359) (lf 128105521160359)) (node (lf 97926681115943859833552900) (lf 1130534361507938372) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7047028777) (lf 6789149506826970382372) (lf 7047028777) (lf 7047028777))) (node (node (lf 11745222795) (lf 1135014318682636312) (lf 11745222795) (lf 11745222795)) (node (lf 1071961176664260750) (lf 7527172396562072010796) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 130305886871749) (lf 8707601867903835865096) (lf 130305886871749) (lf 130305886871749)) (node (lf 139104664461493) (lf 1153049059096592422) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1499287) (lf 918839882200670272) (lf 1499287) (lf 1499287)) (node (lf 93696104730989123407855654) (lf 1135012667535769664) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 16577667223) (lf 9002677717688710758412) (lf 16577667223) (lf 16577667223)) (node (lf 3326217) (lf 9002983993249698086980) (lf 3326217) (lf 3326217))) (node (node (lf 55528357437477) (lf 7084333429808762830864) (lf 55528357437477) (lf 55528357437477)) (node (lf 2056383) (lf 1130522263658627092) (lf 2056383) (lf 2056383)) (node (lf 15101305049) (lf 7969876223440722624526) (lf 15101305049) (lf 15101305049)) (lf 3547567)))) (node (node (node (node (lf 1335443) (lf 3457359) (lf 1335443) (lf 1335443)) (node (lf 30239724216359) (lf 8265006115321614434320) (lf 30239724216359) (lf 30239724216359)) (node (lf 16980091061) (lf 1130504672546062372) (lf 16980091061) (lf 16980091061)) (node (lf 8929278100447367282850) (lf 1153011674492731412) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 110512261177481) (lf 783705504496336912) (lf 110512261177481) (lf 110512261177481)) (node (lf 1417261) (lf 6641602578033813061672) (lf 1417261) (lf 1417261)) (node (lf 1646665) (lf 1130538761970434152) (lf 1646665) (lf 1646665)) (node (lf 13429720636300764741676) (lf 7969876235535350530084) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 1543675923) (lf 864785697394393132) (lf 1543675923) (lf 1543675923)) (node (lf 3691405331) (lf 900815588220796974) (lf 3691405331) (lf 3691405331)) (node (lf 1843405) (lf 140746615554056) (lf 1843405) (lf 1843405)) (node (lf 7852597305) (lf 1044943972181000240) (lf 7852597305) (lf 7852597305))) (node (node (lf 48932092846089) (lf 1008918473160097859) (lf 48932092846089) (lf 48932092846089)) (node (lf 35737953558581) (lf 1130493675550572552) (lf 35737953558581) (lf 35737953558581)) (node (lf 15101272277) (lf 972854491231944716) (lf 15101272277) (lf 15101272277)) (node (lf 3178789) (lf 1153051260267364422) (lf 3178789) (lf 3178789)))) (node (node (node (lf 11074084997) (lf 3514795) (lf 11074084997) (lf 11074084997)) (node (lf 8486322024707295297670) (lf 6346436649659320827928) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 4362592305) (lf 1130533259983028262) (lf 4362592305) (lf 4362592305)) (node (lf 16443613413) (lf 7969885233938512265236) (lf 16443613413) (lf 16443613413))) (node (node (lf 5167521805) (lf 1134986279256612880) (lf 5167521805) (lf 5167521805)) (node (lf 1062952877763674276) (lf 8264961092519480180776) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 15638012103) (lf 7305541231908302716936) (lf 15638012103) (lf 15638012103)) (node (lf 16040911023) (lf 1153056755543883812) (lf 16040911023) (lf 16040911023))) (node (node (lf 117108257235077) (lf 1135002774548742190) (lf 117108257235077) (lf 117108257235077)) (node (lf 64324987297813) (lf 8265042163909842763828) (lf 64324987297813) (lf 64324987297813)) (node (lf 48933972254741) (lf 8560262102494514708488) (lf 48933972254741) (lf 48933972254741)) (node (lf 9445872513900345131228) (lf 1108019656671526960) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 499725) (lf 6641512492847125954576) (lf 499725) (lf 499725)) (node (lf 4362543129) (lf 1130494775330652172) (lf 4362543129) (lf 4362543129)) (node (lf 1728715) (lf 8560181039900245147660) (lf 1728715) (lf 1728715)) (node (lf 3359023) (lf 1153051262549065832) (lf 3359023) (lf 3359023)))) (node (node (node (lf 4764852231) (lf 3244399) (lf 4764852231) (lf 4764852231)) (node (lf 57728185999397) (lf 783709903281045528) (lf 57728185999397) (lf 57728185999397)) (node (lf 680003) (lf 1130512370469748792) (lf 680003) (lf 680003)) (node (lf 16040927463) (lf 972859988790083606) (lf 16040927463) (lf 16040927463))) (node (node (lf 918828891648401540) (lf 918841536568459288) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 91277957943850287122169894) (lf 9297942734051098345516) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 15772262603) (lf 9002677715489687502856) (lf 15772262603) (lf 15772262603)) (node (lf 16577880275) (lf 8560172046994641551398) (lf 16577880275) (lf 16577880275))) (node (node (lf 100615582834835) (lf 900827140072210486) (lf 100615582834835) (lf 100615582834835)) (node (lf 9002857885867424759956) (lf 8265096208204882935862) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 121510330671253) (lf 6124958620587021942796) (lf 121510330671253) (lf 121510330671253)) (node (lf 3187075) (lf 9003074058645175894072) (lf 3187075) (lf 3187075))) (node (node (lf 6509764625) (lf 6420241635954756255760) (lf 6509764625) (lf 6509764625)) (node (lf 864792845361676440) (lf 1130522263255973902) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 15101305037) (lf 738668407435853838) (lf 15101305037) (lf 15101305037)) (lf 3408183))) (node (node (node (lf 40133852274697) (lf 3539325) (lf 40133852274697) (lf 40133852274697)) (node (lf 128104447385737) (lf 864774696573861912) (lf 128104447385737) (lf 128104447385737)) (node (lf 117111747289221) (lf 1130522267014070342) (lf 117111747289221) (lf 117111747289221)) (node (lf 15638012073) (lf 9002758795676143108132) (lf 15638012073) (lf 15638012073))) (node (node (lf 9346855575561) (lf 878297596123529256) (lf 9346855575561) (lf 9346855575561)) (node (lf 26941189365777) (lf 1008900880974069804) (lf 26941189365777) (lf 26941189365777)) (node (lf 15906480325) (lf 747672308155727880) (lf 15906480325) (lf 15906480325)) (node (lf 1135041812513849524) (lf 1153052357631524902) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 31337759301653) (lf 954868685058244672) (lf 31337759301653) (lf 31337759301653)) (node (lf 101717107957927) (lf 918844280381472840) (lf 101717107957927) (lf 101717107957927)) (node (lf 16577519767) (lf 6789140486433576091660) (lf 16577519767) (lf 16577519767)) (node (lf 3293453) (lf 9076843027138708570180) (lf 3293453) (lf 3293453))) (node (node (lf 88255274414891845003001860) (lf 8264925050528321617936) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1126004373065187498) (lf 1130537656821645332) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 843877) (lf 1153030365788028942) (lf 843877) (lf 843877)) (lf 3293509))))))
set_option maxRecDepth 524288 in
private def p31709 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x29289ac6dd0e1d44ce272909ea263118c33184c5093944be0f690308adb068405445698ad216e42b6480788320af23c1c05f08b6124c87588070006219c3c180e4890f118424350d781d2435c40347c784520c5c3d5c7c70f5544b633282792133134484c512b8ff21e264378788a2530dac115450b88c2011c285434b86a20d2c1ff5127a21643fc046c1e701191a7e341869ea24b02c407e80faa247047c0ab5121859203ea874c45b06ea43a488990ffa1fe202a285c50b0909142628484f90b8915e62bc85c4a23f0164885484390e2210c300511d83da08f225cc6630972426631d8680811b196c84c408b81160004046511b871608f288cc459005a11d2888c4612221445e01690f6a22b079c32d837504550f0e22183c2a223012c888511383ce1974115505d8cca4172888c4cd090d443e1688228a21b202c87f8228a217116c8745109836202aa883c007002e19142ab8486a20b200c0c4886f0ede0222881c7fb100944061ab814aa1ff20dc3d950fd8c2a1b0287dc5710b8943e61698228a1ef1164318853d08e943d603c9044a1e7168c878c52f0b0943be29f8474a0df19142ab906e9fdf11847f750ed86ea4372875c45b092605543c68808a1d3196424950e7909e02243bac8370ee943960d3839980d202a21cbc39707e60e62871c03b022642da870c05b02a9437e31c86808e8b07943a250dd83ce434a86dc1e705a208a407290d98f5e435e4338782a1ab079c128822921160222869c65300c208aa868c1e7023e05fc1b5822b02ae433e3d8878d90c21e32866c28109b202aa1b2c07309390d861b283ed06c140c603c903095d3059c2c24ae195d22cec2098ae095d31024201840515d11c0e09281448dff1c0c30386fea197175c06084f10d360acc43d87bd90ca1ef25bdc6eb0dda2dea864c29105c5431e324821a8aa315442e250c581620352861c6dd0df9430636e90bf8c8a1bf21c3c3eb03990e061c3838107fd42f66d0871d1b3d08fe21c843b047d42ee21b839090a31fb44284dcf9b9e372c38f8dc69b9f1c8c3908dce83fb079401882ad03f942e6092814aa16f02c406c50b5824a02c401150b38e561d6a858c1ed0cde08fa857c433207d42b61fa82bea1570fbc1fa8450a15322343f5c3e90fee1faa853c379214b221c3f0c86d0fc1428e15f82c7052a035a850c70f071e160a22ac1d908a9427e05880d6a13b07bc14a8022a1030164840509b9fc20f540a2509986da08aa84bc4330895425632e849188b612427dbc461090a00242714f579f6e1c7c38e8f569f6f3d943918fb6a1271c543898f52a123012c0a3508f83da19ac30f508d83ce060c1ba80850456422e3fa876ea11309d4335806b047528ee13d82bc941b28ec50686e9141128ee37586ed1475421e04387a18f4221c43b847cb90ce1f2a842c6790452420e3fa88488f8f21bc3e3508188b6124483fc087100621bc3b7507d849e099c685507b8e22316283cc29305e141de634833917fd41d620c9054a0e71ba455a50718a8621e4413c86d104d41be23084cf0082121a36fc61f0e5a1b7c2e2506d884e1112435c8790e4e1d963b2886a88e71164239506b90de200a834c1e503f93fc603480a49c1f063c0c181991c1d1d1619c8629006a07fa37ac6f90e85037e092814681b7036c00480de8de310e47f845b38dea1bc430f44f188261a6c39b44ed89da16cc278445583a2075c541414f8bce1d120a4c1490016053a229c1eb007e191c1aa827b043102b622a83eb08a502ae05680070155419e0258482a0cb14d401080130b0a160c336849ca0c71a242715061910220e282fc63b090141760f6838904ee08f22aec62903f9153e2a7855d0b89416e19683fe9d9f3b3c38b8ed69ddf1c8c38c8eee8fc721843f150598a5e171282bc4b92095415614982bc90b721bc42d505397c61712828c649009a12123ffc8370ffd413e43887a0a09b12fc825c66320911ea6092804906b2052a3b1c7630f514126231849ca08f19a433882f2a08b118c8224fed8406008a40fcfed103d4116338849ca08719bc11e504183da08fa09fc139027e008a81fc29305ed40f62f18564a07707b4338823ea07314bc2b5477d90ce1df281bc41b08a11e1e430878690ab219c42a50358dba1bea819c72b0e891fee43887faa06319c411e47678ece207a3ddc8770f7540be3ff88370f4d40b62f3850ca0571064806482d8ff621c441650298fae21b43c9502782ce06e2812c7fb10e2212a811c6eb081e1cd2810c7d710da21e280fc29305e54076301870ea0371da443e50198cce1c3a80bc88110e5405620c844aa0131034804501387aa112a808c3d11fbd403e0f781f107fd403614982c2a0171cac21086ad0e8d1db63b687dd06f140262ed86eb0e691e4643b8790a00f3fe422250058402107415e500381f207323eac8770fa9400623284670b893ffe18e83449ffb0c947fdc293083a0ffa7fcc8750fe13fde0e981d713893fd61e681b89fe7176c39a4ff182ca072a7f7c645090d21063cf87f590de1eaa3b5c76b0fe91f163b587c48ebf1d7c42086009fdb21944444feb8e9e3fa61718fe791121f0e43287c28f7f220c3df4fe5824a008a7f1c52f0acd21d643b88749103220c4404fe1879e3f7e20b844a9fbb107415f4fdb9102220c3f747698ed21e5a7ecc0a10375) (ReplayFast.packedGroup 6 0xa040d58ef91f7a394c03086530c52047c8d78f9d094e21c28d7d1d710ce46ba8ebd1a91f0620fc3018364a3ab1c8c8e9cfbd239f1b547e851bf84f23be23c3ce711f6246fc70491cf23a61e1c3d2c27b04fe46aa3c3d1cd23a6090403380bb1e763aec1608031054e279c8d48f83008202943c38f610356471a3c3c17900821e1c7f787211f991e1e1ce8ebb1ca6047c19c89e103f20d843d286450f0e121c29b8134a05f18d4834902f08e9474e03380bb1e76029c020803f1f063aec16082a72352474608789e6a35312b425091a91f79473e8e5848b0b0d467679d826504b646728e6c10f1e75472e2608f9ca3933ef48e28ef8a38f06f472951c58cca18f47fed11d047608647fe8216a387192410c51c185023d828dfc0e1039146f620c844b23770fd416151b98082132c05351b78c92085a8dac069034a028a8d9c03f042546c641f8dd6a35f45ac7e4513f806e116408f8005227d46b682781fea357467c7de513180da44c28d0d1a11ca546a68268f9ca1a3434473851a78f0e1e928d2c04109a2029a8d1c7231f79468639181ab1ec1467e3918f60a33b3aec7b0845323371c747e651998ca6095411443378ee21dbc82787f503fe41a4114822b08160cdc148842b07d21f7c1bc515780ae09548ab51978cba01948cad06b22b9464e32e806523231fd4890d12104513bbe177866b208115561778eee8a9b15542a6518f80c645728c6c3cb0895435e02f849105ae435a8c5c66f047546260948022a30f3a1438c8e92a30b158424440eb80b603aa8c1c24b1069460621a8450a2ff158c0a5517d823e4382894c061225145ee2ee8564827704ec09451798c6211d28b9c2d1045145a6020913b8c761212846c2d12119443e3308680a21b071c21c843b046d440e21a81c6a1df09e403580a6a007400c74b8e77049e3a12875d10322b943a624284830c8a159a7f7c5611fdd436e61185c4a1b3432c313803710961fec23a50d580ba0b443298228a197189c33c50a1a1fe444a849c7590159423607490d90451421640687b50451400e8018e8d049639ea801c25304ca39d2777c66b047500163c380049d9f19bc850488380aa423243bc067209121c603190ea90df017486d486d80ae4352433c65321092196311916890c3195488648478826432a422ceef1d9d20fe2309172907b015c887483780ca43a241ac065227520ce38890928abb07942ae46f58e561bd20fdc1e503f507e60f281f883ff07940ff446f88b211ba238c45908e111de22c8476845b079c116422583ce0892114c1e70451089e0f38226906310ec801449588b612523fbc4ad21dd1e663fb87988fa320fc3e84819907e20f23f6c83f10311f3e3f687ce8eef1fb43bb480b906e202a3c2c8370f091dfe41b877e902f219440b47b990ca1ee23ebc86d0fad1d8643b876087d321dc1f4481390ee204a3f3c8830fcd1f7644187dc86472184191479d90ce1e723bdc8710ef51d76437875c8c03211c300482f908a18022dbc8330b6d1f9e41785b68fa320d42db4761906216da1f4c7e707d10c8e3e88322800b1d84002475d8eba0012248c05f092143360d890cca227019488951778952447a1b2c46306c9431e0f590c683fb18bc0fe509580ca4252831c46520c5053e395814e8e8b097c3a2506788c2419a8bac4332029417e230905e847707b411d423983da08e2271c46509c5086e0f5821a843307ac10c421583d6085210bc1eb042d08de0f6823689071184241448988c21222346c72f0d191d0e39587428e831cac3a0473f8e561cfa198c1f10661084e0f582128e8f1cac3a34ff3882a3fca242c461090912062308480a08701d4821505d80ea417281dc079207541462309050a017179c80551738a0212128b8c3db082e0f72880c52f0b01434e0ae8022a19f09d48aa42c7824a4402160c2c107de0b1a175c5b707d20bac41a415780c2079c0ab90cf21a543be01b90eea10b093c842516f898645b6036916b8cd24122844c06d2089142e320850a9ffb10dc7fe47e98f960c5a3cbc79707d20bae41f87e8847b09d403581ed211219ac17582ed0479446e035827522351ed63f687b4a2d3099433c512984a644a28b3c5b90b0108f611e916586fe0ffa8b1c66721fa4062842c1e705a64212841d0830cf1458602084cf21c9200e05b80fa8927116c424886f1006124a8afc00901f5410e0f6838f208508fe0f6823f038d446e0f6911a904b21dc41250ef88b2189c877515d88b6124a2afc1270b8915462af8550a2b7079c16d822888eb116423a422b83ce08aa894c1e70ca644a28acc41f07fd44360f3849105b644328aac1ed22a9455e0148197011143e60f390f8a06307b41c59030a2ab0e2481851538c4e193433c5151821a021a88dc66f223521463bb88510cf1055e08f818102ad44460d59110a29f422c042514d8f6a18043f68846a297060c042454d8a9a1712868c06121a11276231806d0939214e43888528f0321bc3c0485f90ce217a8a4c2ab0c5a139c34f5147831e02128a2c7ab06251f1e0f387c6a28706b4888c03d0151218e35d87b50fda218a0a9c63b2221000e0018152a283110c18b51118ab244423f2c8830fca0fa23c1c1870f0544fe08f81810a7e00dc09a510f83ce0934887513d8222022a248c6550a1e124289dc36b222544e60d69137807a)) (q (ReplayFast.packedGroup 6 0x48c0c68f9d01223aec0ac8fb1038212847c1852320a1070665380911d760b1c77c81e504fe00fc31e8219083a06340ac8f3b05aa3824033811301520b0c1fa901103823d84221824b158107066eb809103823aea16acf9d194e024475d82c71df219740f2827f007e18f410c841d031a056407e8fb11e760b4408c900d15561e0c1258e711ec20b3603481a501510b1e13f803f00d6471211ec63d042d07960488ebb1f621e940488ebb007e3ec410b863d0c8e466c7de41bfa3363ec20c6cf9d01223aec01f81591f62127c04f809d031a046426b8fbd037e085c323919a837f19447c18dd70066024475d803f1f6206fc10c86471f9a43dc3fc906b231e39c40de87031ca506fe6eb80911d763ec420e82c307ea06fc0e0c353238d06fe79d8f61089609940ce84431481063626881239f7a024475d8fb10e3a3f3439184531ec102460ac81170121039e827917c812302440ac80fd1e7638240738e7100d221c408c8dd700620a9c0c68f9d037e3ef42ae879f0f461fd43e590d506323be42218122837f132c825418d9c12056408c8dd7015e3cec15380310122132c0738e7110e201a402080fd1f62017c0c68fbd22d2139406287790efe1fd43d3906903f217fc8449173237e02a20c6c55d0ca2129c8ca879e8247433c7b040e782a20722048c1e502b23ec479d8f83047a39c4048824104b6090c12b8fbd1df23d840358665022e046426b8e091bae444486f805b015e394c7e6833f227d000e02d87810f12000c07240919f063ec40ac8091011e46a47c18fb101ce394c29f815900723cec81782a72241039e04881ab01cd024611e8e711f0607cc0ac8fb11e7604646eb82c1054e061c51f809f01220b1c52640e7847a39c47c180390c6a11640f2815901fa3ec479d8f61031a045c08c8e091bae016c05782a7088641a43cf87a30f021d743be879d01ce03940918121018a078c26e82d5059a07040df85f305d508f67c18159047a448608c8dd6847b3cec438823d00d200e431a8fb1054e41a43d387ff058e472c23a8e530a6e43be0d080de858f46a47d8423d83e605647d88f3b007a00ec04b80951ca6375c16082a7032628fa0accfb11e76056411e8f9d224244cc75d82c7004a010401e803b1f06394c6eb84a10a7e0a9c81742c79f62056411e8f9d22660b1c7de806921de127c25080a51f06068431d8e53107e06f46eb50ef9f62056411e8f9d22660b1c7de8ebb224201a479d91a30bfe188431a86331f063f3426891a11fde43bc7298ef9006a01948d281f90f3e1fd48b98e09037a464c0588dd6a34b0a9c8d851a3858e3ef475d912100d246948d791a31f06049401c8e53239620043b181ff21120ce48e080a2a34b0b1c7de8ebb22423cec19991a50342394c01a81ff0f3e1e9c3fa87ff1fa2472c7c1912d0d923be47e491d580ca197487c51cb8a7e11d28d2c06909ae02928d1d12100d2469440291af1f0600e48d188010ec607fc84480a304f23be48e4c0650cba4572844c1a1034a42228d7cf3b09a218ec8d08a05021e46c28d2d12100d21fec82791a31f0613448d080a503fe068401a8e52a34700e423a85370a7e394c0d0814aa34301a426891a5014a0a040d090899ec20ce472942c79d764224163919ea1133cec0128041007a00ec7c18e531bae14fc1539088858f06942538651224201a4052871d1f9a0b1c2658f82858f468429b853f058e394a8d0c0390c5211d48cec7fb22fb212c33c513382b23ec401f91331f7a1c8c7b0827b236944ce01f815900d209fc26b80a6a24301a479d8ca7048221c475d803f236a3d84132824b239121c612d824304ae3ef477c905d1ec108f60ac80691f623cec11e8025008200fc01e803b1f063aec7298dd70a7e0a9c43882a71012422612d84ad205d21c679d849f098a40bc12d8fbc9013412c7de423d82b23ec42608069014a06947b0823d23451e1e02e82d10ca61f1a11ec0692095056679d8e710f0e375c01d88711c12016c4048f9d00da08f47de84c521de02940538ef902f2090414082d11ec20dac11287b10f1a056211ecfb110e242243298ef90c9a3f248cf8ca7047a0fac0e3508990123e740368e7110e2382402d87871bae00ec7d88f3b21123be4168824f04521eb43d887fb0f1a1304052817922423e0c8be81ab1fde3d5a890c7f7234142264048f9d098220248448f9c901339c44388e090f0e375c01d8fb12266202477c806b21de029c8908fbc9013016c01d8f3b05a219748ce8fbd235e2024406878d0f6a45cc8c182411ec202ac0bc81ab22fb45f472951afa2ba12848d5cf830c7620fa8cec65d094e093c842d08522b944ce7388e0900b63cec24f84d71f7a19448ae880d0f6a44cc77c824f22e544ce26b8fbd00d64434890c275233d21c63c38dd7007639c479d80672242029c051849f02f244cc77c806109823e7432e915d101a1ed48c18f610356394c08f8870a267019c3c38dd70076448405391cb00ce44842aa8fc90f0e375c01d80a7093e39c47d88ca700c619548ae880510161fec427919d1f7a13448e28f831d7618d401c913308e54676033919d219646e47c151218f0e375c7388fb1235e448477c827504f246aa890c49f2396018412080b100ce19748ae880d0f6a44828d7cfb11ce21e1c6eb87a51d76019c01d8f3b014a05e48ea8f6104ea) (ReplayFast.packedGroup 6 0x189c2498678837f3f2402d8d5100b203a47de864d037e45723bcc55920cd06fe02d8d5100b202444068777037e021c2b0c1111e7506fe0748fbd00b63544015802d00523aec7c18e530c92140441f8489098e15840df40e980b6354479d811101d1063631d84c9107d03a60748f3b01223f2402d8d51194e29047ce80591546127c0c684a9094a375c7d88f83004e054c729902f0ee21dbc82787f501d63be433280710ef23aec15385f303f218cc19c8fcd0f063d82817c1531ca6016c6a88dd7004e451a551cfc914823e7432a805b1aa2016479d8091205e3e0c31d8aa31df20b4c11487b309921dd441f8087004e375a551d02f1f0629047ce805b1aa201640748091194e01c45518779809a1de2551c63b099220fc6eb8f3b00b6354475d802b010e1dc482782c1054e17cc0fc8aa30c6609dc7e68f610672394c7f7c04b1fdd20fe023883ea05f3f245208f9d0caa016c6a88059012200b404391950edd3fc640b85b694831e14074478384ee437a3bcc273238903ae32b90f881d33cec7e4805b1aa2382416b810701d23d843bc87f50f02290477c905d1ce203ac2878f9d00f241323bcc0e91ec23fc402d8d511e76041c02980911f921dbc3bc8087010a40bc6eb80af208a394c3c1817d1f3a39c432a850f20ba423477c5045a05e375c24f805b1aa241147c184a5095e130c7ce50459fe218ec0258a4d090a3aec27282a7018940be24f818d1f3a1e0c7298043235606347ce805b1aa212bc261cfb10aea130a7f8c05b1aa2009401580291d76394c526c27d0c7a12fe1a9821881d3016c6a88f3b020e02447e480e91bae12fc012802b005a00a475d8f831ca618f40a98fb1033e29343b7808b093e20fa526c05b1aa21fd48358a41149a3be47ce807920ad29360c684909483195c41e4871867621c225fcf3b1f92024416b805b1aa2041c0298a4d0ee61f2c8a040e980b6354479d81071f920b5c0298091004e02bc526876f0f0203a428784bf1481293602d8d51010e02140cf8189032a3ec47388e530aea054c7ce84a51f05290602d8d511e76041c02980911f92143c5208f9d1ce2412c0c48079010a3be43b786570fea20f2520c50f1f3a28fe03b904a8f0b198c3c248718c6607fa404c325072912fe25f8f9c8fd3469c09a47cd83363ec20c6c05b1aa2063425280471f05133631d84cd0d011e9684582288f3b18f43404785897e0d923c1c05b1aa205f40cb8e710eff15d47d844c3830639c2175c6710475063602d8d51093e12948d5409180b6354479d826723a5016e04884d505d6090402d8091031a3d840d8811901550bae02d803b012206347b081b105d63e7403684c30bfd0bae02d803b012206347b081b105d6194432e8fbd1df21364140875d80d602a2175c05b012206347b082eb1f7a046486642eb80b600ec048818d1ec206c479d82eb002201ac0338ef91c1243543d6904f09aa0464055827b1d761d742518f830a02120c06c8559053e394c01a855c8ebb3cec175806b1df2019c70490d50f66202c028915c85d7016c01d8091031a3d840d882eb0bff046405242eb89aa024202dc18d1ec2024479d8dd700b6090413d828104ea3aec7de8ef9054e00c42ae879f05d6127c26191971f390bae02d8241031a3d8413a8ef91e760bac738806105023ef4329827b1d76375c01882a70aba1e7c3fa91731c12019c11482c9012206c418ac11722be029202dc2eb1ce2375c048818d1ec206c479d84d5015603f408b8e09015e016c2ff800700da01ac7ce8ef905a21974072886f0f0a090c12787b30f9a3aec7de822d0c7a0d9c10b83dd053e10f418a45ff812206347b084d50bfe375a175c09109aa375c1758069031a3d842ffd111238d0bae0c68f611e76090413d828104ea3aec7de8ef90c52194c2f9879f0fea4354704809109aa045c17585751f39069e0d38ff0831b473c0488fbd0e3e3f348378f830bfe3e74251818c8bff1d7477c806b01221354822418d8eba3be40358fbd1fa202442fd871f1f9a41bc7c18f3b04ca17fc0c681170efd0636704875d1df201ac7de8fd1012217ec38f8fcd20de3e0c0c68f3b04ca17fc3bf80fd08861b3433c8fc9109a0b5c3f4477f812213540c691390a5a394c27280370efb4674239475d9f7a3f44048871f1f9a41bc7c18f3b04ca1dfc3ae805100da019c7ce8e09094621843be477f9e76099407e81171c12110c3c3475d9f7a3f4404884d50e3e3f348378f83031a3cec89c8e530eba3e74251806510ce1df63668fc882b301740ac475d81223cec13285ff0aea43422ffc091239e3ef432686511f9245bc7ce45f380620a9c83444d189b200fc13f90e485d701940348091034e3cec0528009004a00fc01d8ebb1bae0a9c83482c7a3221e7a0f2c06106d608aa0c6c0910c4e18947c1906f1f99056605781032119048e32382188123048c260818d024601b40488ebb007e056410c81c18c0641220accf3b024601b40f28fbd031a024475d803f015207040ac82c7209219c43348ef91f920b4c08c8aab05aa180c10b42d5883a4032163c265049e3d8477c83c7225d079689881228383048c036849f1012048c036818d01223aec01f849f0152118c0ac8fb1095a3e0c32484870232086410b8141083a0b0c29783f9213a05860b08128831b024475d827f1f7a3ec413d919e8247))) (q (q (ReplayFast.packedGroup 6 0x106c3ab8450889f105c1e8844ea45b01c411b4347881607d41db8346a457190c10b451585c61f1428a522988664042909c41122961bbc3cc887f2425489e3ab9032a1531c2c18e90a90e99489620b916ea2f321ac7f947278e4e45e43a65223843e0b72910d017233d406e909901b0385487e3ac91338bba44ca90ec22f05e5486e18e83a5068548663aa80aca42f1c3c799521587a202b20a7c6a5029d484e34d85d70e7148462eb84f089df137427746a18d461a8430f520f88521d328c6c43123194836100832706b5482e44092098bda4562903c70b0e4d481606680c70045480e1008282a00f401c39a5201863a47fe37791e6a3fb174c39391310e69455622287ef110245528fdc4451ff21cda8fcc7ed09d147de26e84e8a3db10848f651e7881e479a8f6c5e123d947d63228484a3e714c409451f1848e3b128f7c119058547b63a991cea3d721cc81151e9857a190c10c51e7868a1f5c43c8734a3cb08041ae51e3883245ba8f0c52f0b05477e10f83768fb7176c3ed51dd8b4e17f28edc4dd0a29476620a8736a3af01c401151d385960dda8e7c6a72065473643e88190be945f6385917d22b143e613d90f8a38f174c81151c5883645ba8e0c43b228146fe2f784dd103d46c634784ee8fb70c7420786ef02660d143ed87d70ed221e40e1873901761a3c16151af8d721d3a8c8d1910a2140868108344a357221443a9022903f1d3c40f8514a3530d8c8d3c3f9057d4696234905109d602ec16051a38176070a8d0c70b0dd217bc216874d202e3fca8cfc5d30dd21cd27f2c69b1fc9466e3748ff2a323207c3a8517d8e4e45e63b288868fa31f44445516f886611428b4c88122b1457e2f79159885a4556385874ca297102c2e880c3228f04cc0e1514181ea073289fc5dd0bf944e61ea80aca24344840e151338b3e17f2410c0f505ed1f163e28820a2631d9443c5121902e1e5287cc03f0151437e04d811aa1a319b424e47ed8fda21f2867c6470429423627185c4a05f1a6c817508b837a38ea844c431078a3f7a843c55b0dfd415e0248212a08b08bc178502f89e221ec40b8fe5818613ba7e8c63d04293f3621883cb089d3f2631a85f29f7b18f47dbc03f042d3ec60378fe49f3b19741144f838e021bec19291589ddf01c47774f618056043484387889e77042c0454ef980e645aa75dc54122f139c631286788aab01c42aa4e538fca1f4c1a24e09808a085a6ebc2d1061d1dfe324877e949b01245264d51800e0862653c07507124472551c0490c8e0d6410c47e9808e120a3e6c501098e41423c4c6290be51226324804d0911130e218901080b7016c3668fd082ab1f2c18940e98ca212ac01586290ac10246016808880b73f2404880e91f7a05546eb84c300b63aec79d87838c52193407385f28aa704941a9814a80b7016c7d885530eea213c3c1405b8aa61dbc3fa8fc90122016c6a887891df2015c0758f3a8f13154c3ba884f09863f240748fbd0c9a024486586791f0618843128723009a3f347b0835504de08623b9c26f22a9154e2a98e71098605546eb809100b635443b9810b00b2022c7ce805b1aa215d43e647738986016c6a881551bae009c048810b010d154e261805b1aa205546eb8027012201543b98775109e1dbc3fa85531d76016c6a8805509863f240748fbd0c9a02443c48fb10cf2432c31086250e463e0c7e68f61009a0d5410c826f1e7603ac77c47898eea213c2a98ebb0f07130c7e480e91f7a19340488679219618843128f831f9a131c2ab877f809a121a3b9c1830111158642880868aa7016c6a881551bae042c0748fbd0c52016c6a88055098605546eb80270122021c3b8904f0be63cea261c0e91f7a154c73885611d7618a4261456180b6354424f80e91f7a12ac7ce84b31f6212c47c18ca720a213cc27e81be8aa703a47de805b1aa212ac7ce84b30efd130e0aa8dd700b635448e68027012201548a5805b1aa203a47de84b11f0612cc7d884ab1f3a127c0aa8dd7004e024465387710ede413c3fa81ff0986154c0df84f32092180c3068fb68aa713f42a9848120ce1914729833f1f99130e0748fbd1f92016c6a8807900e63be45208e08837f15bc2e2415581d23ef4048805b1aa2055424f84ab096612c47ce8fb11f06011c280849320a2120c31086451d7614dc2ac85751f9a00ac7298e71067e05f408f87e903fd05567e480e91f7a1934048805b1aa2055475d8629037e3cec33c884f0eea44f20dfc1bf1f3a016c6a8819b098505563c1809100b635440aa8e0900a6158408280868ac306fc7ce8fc901d23ef432680910eea213c86586791f06188424941558ac2394c02281eb0f0606fc7ce84630122016c6a880b100e6008c08e8773154602243b7878902de05547384aa380b6354402a816f1ce11dce02d818f1aa115863b98e09022a016c6a88045037e3e7423181eb0ee6382403980b10046049473880550f0602442b080870ede1e243fa811d01d23ef407d82c902aa46640ad81891df20d9c7b0826f225d158602d85611aa11dce02287831e76016c6a880531f9203a47de864d01220b5c08380870ee61dd43e5884f0626432c33c829f1f06189486383591f99290616d91988f0706fc7ce805b1aa200ac0168ebb1f061924249c4b7107d06fe02d8d5100b23f240748fbd0c9a02440df80471f06) (ReplayFast.packedGroup 6 0x4d968d78afea6c710d4808425f84be3b129b0d343072933b66808ced04be34129aec5c10b7a15929acc5ef16e947c69ac8e8d23e2345a9acd35d04aa098473a481f8bde207a1ddc3bb26b22b129a0c1f326810d361fc834d057d4bfe97f8ac507822a0a971d2e3158a0c0c58d50ada15a11329afcd1f1d9a091c74a535d99de092467f535b883a08349995359875e0f0453b535782ea073a9aac26304ce093476853539a9a096c67e53519a1a347c1278d4ca69f0c941c852a9a5520af29a6c1cb00de073299ec42f26794d2e9a48ba504ca2eb29a4cba3189209a4628533b885e4cea9a3c6fb06b94d1601d80a4a68719bc038823aa68304ac1ad533f8cc21c3a0dbc5a3036d4ce699c8750a67b1ae42f793271fce1d4299dd3271fce46ba99cc6b916e94cde1d88a82a66b1f841bd533380760af2998c43508954cbe035911ca65b10d47f0532b851a0a1403590b0a65310ec7fd52cd8d464b32993c6b901c60b92992c17503910eee99283bb07522afa992ca77074e291a991c4090e690b6616c874aa643059c0db531f84020b0298ec0bb05894c6e11792baa63304f41ad53178d520afa8d7c5ef235d4c56033806f03694c4e354909ea6231cbc14b83fe86e30dc416f50d382c6434a987c067014d0dde0ae91f285bb1f743df821f074e0b7216cc3e705b20dda986c3271ff54be607c92f8a3fb1ba42ca91fca5ab48443f692d485bb477c1f382dca617083484f5309839a02c497353078df60d7a982c15106f5141e33f850689df205c2775303877e0eac53b5301877a0eac55f52d78cfe4b5a97fc3bd077e291a96ac5d70d364b5297ed25903954bee10f83a71d814be607b8022a5ef04dc01152f5861a0c2c55252ef85e64bbc17b52f3860a0c2c56e52f1808a4312977c07122394bb61ee92eb84020a1a194c32907fd4b3e9678362a5d321543d152dd883a4b72973c1cb039a4b9603780faa5c70c341828aaca5c301ac11b52df841a0b0296ec2bf25b70d241ff52d986a60b0296bc22f01420a2a96ac0c109dd4b4e21c83fea5a3107410092b906c54b3e1fc82c48a0f028428352cd883a083c965c293057d4ac635e86bf0c3d0df6251837ca1ff197487f514f849a453a94cc653253149ee02b927aa4f312a493c507f895241fa7b0c25b1ec11e1e12787868c6718cc95852478bde491a8f2c41d23c9455e25991568f07096c3c140e984c203a2520c0571481472e01b91caa2e701748b9432383d20c8a959c06d25653e760328f9ca4c3191c93052c9895e445a75dc0371d75435612790d4a217018c88552c7886a07327abc50f0caa0b5c34186ba9eab3d5c38887190e2e3d5227bc64309ed46163229184a36f01348db52278836489a7dec27f1f79431e02690c6a58b10d492452c38b5617f2960d0510a160af295fc22f21754af65e485c486e322043a583710fc900be1fa83eb057d0016057802f000940de3aa9036a08b10dc82252bb82ca10e41c852b987f20fb410082bea3af0bcc17b80b123ad469e20e91a706b94ade204919ea56b1aa4161450784020a3227bc0450576086a1f1c4f70a0e17121bec02d0ca20df4044928b0edd0df6328802d0c4e1654875847486f70df41f1837aa333015c8cc52b389824a6a8c2c04b230943fe8c790ff03c94ac619f81fea107420c11452af8c4e12b443352ad87aa0a0a0aac10902a921860328860a55700e431a9068a5531aa406b52a7826604bc4df480190021ddc04552a589ca4a8e3138472a54312dc94fc4ff20a14a7602286430576085a428c49f10a1220e32d888293c327840618a06a50f1914943529b823200ec05352998c46095433c51d98bb64762175c07905d54a5e3c4927106254a562738ad8a5270b4c8a280ea826b0e44125836b154d00160028134a5230f3c055528f8da6114293ec6410082132c93e528d813a1a020ccc1990115453e02b914f01d54a1e2639286a47f012491f507f80b241fc8bb528ba0d64a0a944c0c313bd4a1e2ab8480a4d300b493440e980b203a286bc06510cd040e05781030a1e435a3c4c25b0f114a160258702a50701648ae46858d0a423a940c38b0e1d49fe32084c724fb13fc242527980b2097493c527b84a249e60cf8088a4ef1834357527586da2aba3d0c7a10109031605781030189158602c862304ce12ac3288560a4e7139c258847290af215c3ff8472a4e3413c3e4512380aa05f4891526f85a6195c02b83130f5608a2936c5730729414e1699052a4d71b2c14352698c4e1582933c25b01ce1572932c0650946219a931c75106e20b7a37ac5e5083e1bd2930c3550429497e11783cd0515497623384630b05496e39786890b8949660b781750045495e2f685cf0ec1495629785a10ac948fe1ac923ea4a7172c27746f78de61bdc30f52478522038c9235251887205dc0e5524f8c1e180c380524d887205940e3524b82ce0722924c1670395491e17f8feb885e1ae47f55245887205cc0e3524383b22292920c68709c50ace20282fd05653ac667b8eb104aa39f291fc64704350be6118828285eb0be41fa82f489e3172c8e684f0a47b0bec159c29105650e5e1178396a4771c141c942e38d720b8a5c3c6eb0dda2e1a913c5e1244d3fa635c8fe90ea148e621982f2908f0a4417f8846a46f1d6489c52358dde0d12919c535025148c620d9032a45f)) (q (ReplayFast.packedGroup 6 0x3bb621690a89c0b10b45854deb86ba3fbc1ad4de39dda378c70282d31bd53bb67768f291d85058609b81609a4719c430f429d853a1a32690cd210946348aa1ecf17094a3c7aa1dcf49094a3d3a023c047090550e67838d379a5e34dc69f543780ee0722a1acd171a22128c689542d87e60fac1ae4127824e051a9a5c1eb28594c2e20e82bf26160b0a9a4c2551865340e9a593489363340c4d845318b2e50d209dc531027550d62cc89c4a8671a9c9c4534ba696098c1338c62912f241c47f8305112d39e6233861b0c221c3c2c04cff9cf233faa18c4670c361844a17c70f0b113c1e7838f71094a3e32a16c1ef057d34de2518d369e0f12ac2588f6693633c1c68a825d1d1517262e685c9136150ae32186ae82c314d40b04ad9860a2b62a14d0510902419c3228360a84f18e431e835ca84b18ec2435423879e1d6a023c04d008d0d3620e834ca84323e41858904a6ab0fd40e54e79a6aa39e412782651a0139e69aa8d0504963492681ce791a06090c6794e7984b2093473c541f83d607b41444fd987a605047ec541583d65052a0ec485001a187a44ed41d113a0bf444c541d86160c1448b40cf819e008a09dc3270275506e30586190d5d3ede3218fb682c30c9c0b052778c0649daa0cc1db03b2285aa0bc1db03b22752a0ac1ed050546a620e91a88c83190424052f7807a4bdc0545413807a0d8a027c13d009d50462738af6a31306ac0d29188a81f01b401f80a6a5b700fc987434f869e4b6aa05c1b506a606e274bc1a1039533b674b940f281609241308ceca81f3a5c134825319d9502e67882551ced3a5e74b940b048a0974676540b9da2091c6924e979d2e39ec1288cf4a59f17c40ed845503aa270a023c41d008e012c967540387f20fbc1b14e5fa5720f4c8f24cff9cbe3b04762826919fd397e72f8d1704a6343a72fc25504a23c22554c63d221d01c60378071269d2a864fd82fd13d127464e88aa92806397c5504aa995ae2aa418489f69ddb0b5c1688eec93a3502c4e84f2985b63ca2a06c60f0c061bea9a3c1eb03e218743059346a6db367c1568e8aa60f009c086856096cf165c2c78b66a3bf10ac8ef4e5f85f60bfc4ea4e2ba6da4c1a4e9ce5f1a2a05f471549d193a2277c18389d2a8170c2c182830d153950261d589c0a80f101420489f0a80b0ec450749d185fa0c044e8540386060bec4f254018026001c0a653ff8c36182438042df85f60a4416f51e78dd6479a9fec31d27b94fee37f8abf1e814fa60fa8e9aa79f191c37e4abf957e4f3c5a34abf8dd64fa21d3c3a7157e2adc1cf8ac4a77f4efc5a353f983ae261a9fbc1d71315337e377813319bd4fd601d909ea6e700249b953f3834a072a198c2190026181c19853f183ae2ce265dcd8d197609546d051db8bde038c8ed53ef8bca40ca8a3c40d228d47ae0fa8ac4a28f17548a3440f881e47aa9d1c1d716f93fe68c9879e82bf057c9d14fe79ff241b2170cfe705c14fb60b4806703714fae12a8ecca7d31ba45a253e78026052a9f2c2db1d994f8e2018344a29b079c8a68226a7c3102439b440f881e4f029edd1350dba4e72810d02127b51b7e33686dea7bf0f5490c53dd8522102c1f451db8d72476a9edc40f0e7143f630790fca7b317945bc4fd98b5a3f629ebc42107fd4f5611783cd25754f4e10282c08033006400980faa7a30e8c1bc44f98bc6171427c856aa79f1bb45ca53cd8d4e4e4c3a053aba79a4eac59c53cd876a0e945a74343863a0d0a9e5c22f086e407a9e4c4c101490cbe396832f07fd4f1e00c800b01ad4f163588748a7872d749e0c31d27654efe1cf8b60a77b07ac0f68284a72f04cc9cb53bb8076035a809c43520254ee618e9009276621ca9dbc435276b106422853b38e160b629d8c04501a94ebe09986ed06894eb6331861e85cb1b8c17253ab87562cc29b4c43926d14ea636e924f0e1d4e9e21a9036a74b41141fc92bea7470cac95f433587ce0cd41575361a49a05949b092ba87cb0af432183e4a7430cac1ff43e5807e0862172c1f306850b8617283e505c148d60999234a73f45a480451ff8bb604cc8ff539d8c061bf29cdd09f0579470e02691c2a7331e4c3eb8340876718e437e43a7874e2cc41d98b4e874f0e841d38b38a72f40a41a253958016004c05151e78bb6479a9c9c2c3057e4e460228122a71f119c2308562a71b10cc81b531b87a64c6a9c5c01d001e035298cc20726314e2620f86f90bca1d1a0a1c47f028640f29c1c5e30a1a16fc2b55337a66e4e0a9c3d0bb007e0d6a9c2d3850b3616545c25385952e16445445337a6064cda276c4ed0fda48429c1d303169d4e0620b9096a6ff2dd496a8b6ea6fb0c24562537b83de07b417953799e163a141568d98a1770d6c9b6821685d30ba485d44798a5e16842f184790ac505ce0b9816d00454dde9ba807505e14c6e192931aa2d321cc2f7916886531cb4194537585ee0bc4335911ca0b3178c82c5373800e03ea9b8c6dd203a1bea9b7c5350b8938269b68e0906b54db61ad864706bd145621780e30d7217bc26e8514a5a70c9496952f3a5e64db458d4fe98bde3fa2352c5e70d494db618282ff15e91a96352874686e310bc3df8370a6d7028433f828aa6cb10bc9b242d9885622043ee82d90fc90b8e21780e305c54d069a082aea6d305dc0e74fdf886a3f7a9b3c66d0e1d) (q (ReplayFast.packedGroup 6 0xb248938c4505a632b4a32c6690d81449e13d8575210b1c6438b8c609b2f1fd46198c492252301c38c8c590e4615dc627449784f609fc39587f9092e3144624871f18ae191c38c8c590e46313c8378c4b206a189c29b84750ab600dc5f7449790921fe413d827104fe09043128c63187a125c6408065224e09fc138824104f621243128c3d0ff2125c640865d00ca365c84254639796318c1f883f70896043c22189f69b2f09fc64f8271187a1cbc16482d319362c8633386c08c431cbc39681eb08c2192430f449784fe09c461e827b0e5e0ff42e183f70b7a17040f584631b2e31cc24b8c9f0dbe15cc3108647040a32342b18c9d0a7a43dc237803309ca2f2c87184c105e22f841688b20892f09fc138827b08c6318c397872d07ee0fec0f587050726125c30f86470e2a3272a30c2c90d81125e61e836d07fa0fdc33482f319360b4c24b8b0c9b2f118c61e8c630e5e0ff42e1872d07ee16f41fd81eb0c9212ec36f861f193e0e4c334836d05e6326c1698b0c8c4b1cbc2e185bd03d6189423192690c921b7c6cb5269a4d230d462e8653219549a6231872f0b861cb42de81eb24d21b7c30f866928c21c6463d5461a2a6517e38c8caca5af328c8a98c74a4d3190c32392690ca61c7c621526990ca1c7c65246258c4a49a496b545d99061b4c64552d7a8b64b5c8658c5ca8b719443298c38a5af21948658c750d8a31f2934c72f0e5a07ac23086490c3e199c6cb523f8e3231126cbcd9722db1c8c38b8c6a9b2f365c6308c6b20de1c446344d978e3e365c890c7191929365e8378719196118963128c5f190a454c38f872318de321c8378c7e8c4b19443128c6710ca328c3698cae8c4b19448a986790c4618946cb8dcd98ea1b4c63e4d979b2e019407587b31b8b202c8e44db7a4fa323a6cbcc3518861c8c8378c3a9b2336445ee8bd721ae2f8a6c8d06b0fea435462084911871363e6408c73094a2eb257bc6270c4a31e23ccc65d048645cc35fc841255516ae20d92d68aab147c29586cd0d96036c2aa8dd0858f0b1c95545558aaa14ac28f80db0d9a3324295851f01b61afc36386cd0a4a45b42d58af71bb2036c3cc86231b8a365c12786510cf2362e8cb88488f33019c3cc8d809b0b49c41884d6d855241a26b5cd6b0946129c6d94d6b9b6212b46de47998082120c3cc913e95ef16ac292916d0a56147c06d86bf0d8e1b3457b8d6b1bb245b46c090511ada362a6c0cdc5094636ea6b9c1090f0d35b68b6825b0552371425184a71ada363c86a82d102ab05543d74d6d8082121424186050bba2f546e687990a96171400884e295ef14ac28f80db0a4a35cc12d86291b02194c6b686791ace212c154904f15ed3606314825b1b2a3644154865101ce2bda6b9c51f0a4a35cc6ca8d671b0e35b482886271b6d35ce3118d731b22358c6b6c05d1ad935ce6b5862300be365c6b6c24f05a2420a2d5c52522da14ac28f80db0d7e1b1c3668a050b5637146c5865101b6096c31486791096413c57b82a91bb12bde57b8af903f641a495584dd0bb2103401a912109d516ae2d584a71b8916ae6e284a30b563732511c2a91b092816035803f04e2029a4fcc25b0552206c95545ab8b5601046dd49e7a0d2206e93883188b5701ac05285ab090636ea3ccc041014a16ac24146bf8d9a369a2aac52b0a3e036c3668da70aaa14ac28f80db0d961b1c36685250d7e27e450281110ca2099c02c807b01b6279c5128a2313ae1374208828720a249a42ec84eb1b6e206c2b087990052070a502c51f0a561b3436580db1ba127e62558dd08d7f14ac28f80db0d961b3429286bf1b8a45ac008800720c628145e58d6d1b8e12bc4fc8db49adb17dc0df4a05896212cc50285f70b3e120c5e281be940b36cc5e489f9890612142a888ab8c8a3f8a35fc55500f614ac28f80db0d961b1c3668525022222ac45689e71446376434d8a2b0bc240cc913873f07d60fbc20f8a17140a0c1c17e89d713f20a1c35e86bf05e248fc2d98ef91ae604cc51345558a56147c06d86cd0a4a43d46e2851f0a561b3406d8da70a4a147c29586cd0d8e1b2c06d85551ba2044425580e913ae279c511945b04de361c2b0869b005a00a45158d811ada17847f7873ea8b701ec14690511bb215840168dba8aab19ac12085551ba2090413382691b32329c0e450838ca6420aa2cc4350395515e016862d08e9515626a929a878706141e154518a6e05229c8c3552721439e01682690ca2439c86550ff848a43fa2b6c069007a15b2a27d44f28a234f2a29cf2d1e46128478d54519ede12bc7ca544fa89e35142528f7aa89f12842548d348f57019416980eb0f560c4208fc11f000951361228ecca897019c0525151804e09348a8544980ae0934043485789ce00cc42b9148a88f3d442508f4aa88b3e142508f9ea88717742b154419dce12847704d27a88233dc69382451a0d5106a20825d04a239f2a20ce99048e3b4aa1fc5e30ac542b620c90ac9d433aa42508ea0a87b106c3a052fd886a4bf296bc7570e853f8e2ee859f1fc521ae4359322a58710648c6414f88361d540a74d51a87a12c42558f12847308e411b86031aa108561098215000e180c88e5279879a4b5a1bec05906f9475e015927882bf0f340af437782720dda8d7c42f235d42a62ee92c28c6700d43194337806a0cda794d37b23ad) (ReplayFast.packedGroup 6 0x327c1ba8b0f0e0e1acc650914d0c5a1b4c64c54878e5e0ff41fb86691df20bc43605483893e24d413e805f175a19243bf9483190212a46468559107e52165fc81bd1795520e310893504fa30f402f8bad18a251ac33490c719360d4c0888bf90052063c8a7547f8f9a49fc161512582225122430cc3d00ae31441fe83f705e6326c07588610f662f843ba806f22a2021c8928bcaa8d71924a358493179551ae1fe83f101764a8416150e38e5a1c3c1b390a0926b24d402f828a926b19ec0f5863d275a51ac49a90e30e5e1cb4310861f28fe520636a8c8aa8ff0fdc1fd947f005a1294a40839329060fec1fb83930cfe1c2c4af548398b2311432e867f12be0ec44368cb505a61b246565481a8fe1294120872d0e1e15dc0b58367214230ec0cf867f11b5428685091c8a8ff1b5463e546ba8d6017c5d6947d8daa2eda9d6c72f0e5a118c9d6547b8e5e170c2de8c7b18de118c36f54798e461c7c6495477833e06545fb54758c921cb43959462a8e71c7c5d954718cce2ec2a37c719176951b63958711210a31a42ab940c926b24d462e862128d619ec631493580be0a2c02f8ba528da317c25281eb0c7a19ec6248c350e5e0ff439683f70c3e51bc1798c6705a619fc49a546f8d9231b2a36c72f0e5a07ac231946b18c618f49d6546b80be19d41455273804e188c93954678e2a1c6c64e8c8d28c7155c37d523f98fe31c464886690c4102462588090908b015c231872f0e5a07ac310861f0c8e48fc42285730e5a17043878584a47f48fc6088c9f18e632740c4802d011215cc3b89461991a1fec964523fa47e327c63984af0ae6323291fc4b3096231ec2b98c70a2ff12ac2588c6ea24f32342558baaa1c7017c145867b21c5448663e84a5176d438e0f583fb07ee0e4402f828b0c7a2f94397872d0c3e170423185889b2f365c5d58c7f094a31c26cbcd97174e12a46374d97894212bc5d44be58e5a4cfa586cc3518ce2c340754b518ab61bea422c71f1961017e02f809e83cb31b438c8cb480bf017c2ba81e48e1b45b438641e584f6017c2bf81e50e1a017c13d857f22da079241ac51f21661b5a02fc03f00be079441a849f0c921214034852302ce029241ac49f0c4a069c3f1c3f70f0f045c0e6470da2423182312c6250946129c638462598fe12b463744978e4631fa24ac4430f0d0f0e2908484862f20fc16141e580be09ec138827f04820ff41fb8c63187a31440f28c8100ca19741e1831706da327c24b86030cce0bcc64d82d301d61ecc4058c51093e15dc24a8c8d0a1e12845f08c73022e20fca3143178c4a32843668c51187a0ff41fb82f319360b4c18b462599020fdc1fd83930e1a125e3108c730aee128464643c384fe09c461e81e5190209ec631824107ee0fec1c88c11106a0dac3d887e318a2318c39683f107ee1cac225844307862d4419986eb279e32720f2c27f18a209c461e805f093e09ec0f2849705a60b4464d8ef917c1125e61e8c6318220dac1fd83f70722127c1fe84971df20bcc18b4497987a318c608836b07f60fdc1c883fd0c49079613f8271187a09ec63183fd07ee0fec2bf8c9f07260db40f284970c4b0bc418bcc5118c60fc41fb8316892f079413f8271187a09ec631857f193e0db41fd83f7072631441fe83f128ce0bcc18bc44b08862c2a0f2c27f18a209c461e82d305a2326ca338be080bf09fc02f831703ca320218bc05f04fe125c13891971879079602f827f0482125c3fa827b18c609c461e8c5103ca304418b8be100ba02342bf8c9e862f09fc138827b00be314412084970fea318c61e81e5182200fc1fb912683cb1cbc03081e506d603ac325822528c2326a02fc05f013f0fdc0e5405f848209c413d84971b2e189442587fb00be192c329809f28b5017e138827b092e365c3fa805f062e4354422857f20d609043fa80eb04520b24397915d21c5211612084970fea03ac835827b108a2f6c63394672392317a422c241092e1fd4075906b011a2f9465694672392322218bc05f04e2125c835831722ba30e218bc27104f630d42bf923e813f09c4231803f0e5e1cb42de85c103d6188430f8c370c8e08246218ebb17da0684092857522fd017e422857f108a0004120827104f6125c6cb862510961fec397805f00ca027c18b82d321c72c84642431780ca2c341f883f70896110ca35819d0aee31fa04fc3fd07ee0bcc333862118de15dc313847518fe14dc3fb90f717ea321c0d087a880bf09c413d8b0d108a000412084971b2e189442687cb10961fec01f83fd07ee07ac61c805f17ae027c16482f30cce188461b92a309ca110c18b8311021e0a7c8718bbe813f30e402f8bd7161a0fc41fb844b088651b4a388a7b013e51bc4e1547187ee028404d8a1728df043c9848bbea8d72c4c0508a58908b09c413d8845161a51ac91f546d80d205e40ce819118762fb4a368973014a03b492c546d8b42037aa35c06528d31c646444b0d98be019461a484584e209ec4228b0c8e671b8c3478732908b15d4422857528d2421463554698aea0db43918c94a24f01a408b84c124920292586c3fb07ee09c413d8393092e365c3fa872f07fa449c1788b0d28d24354169946517c551a63978bd705ae5194620512787f60fdc138827b07260ff48938b0d05e6519e2608ef8961b1304586512784e209ec24b8d970e5e))))) (q (q (q (ReplayFast.packedGroup 6 0x192c32c8655193e326c387822f0d810496026827304de041c6318059048204943238649193a31cc38a8721005a327c6468577250644146084125809a09cc137810718c6016424582410e5a17040928c73005a081c64e8715193e4a0c406877701123b3c2bb81891821081e016804d04e609bc63182410e5e1cb439593cf0df608041ac853717f2065404487710ff6515c2388c9909ca1aba092c04d04e609bc631872d0e5618843379467193d041e02681070c4219bc092871f0e461c6464a94751961049602681070c4219bc137946d18d5041e255865100b201341378241024a08946248c5d18d213dc1038201219600b4425884f0ff61dd4951808709ca03f40868107178642dc5ed4225824a0904112837d0f52324c4058189182e1c642bb8cb0901712ac02c90e68f530164120872d0e56191c27b83590f5202443b887fb0df614dc41a47a986fa06540c48bf717d215dc38c8c0089ef1cb439593ce844b049463c822502f2067c0ca818918e22fcc605855b0f5108960928c79189612ac328805904824a0c406880b0eee213c0448f3b10ca00a45e28c7517e60d6427b4125809a09bc092871f18b90496120804d04de12ac02c802d024a213c3ba80870e3e044462441258ca2432a026c05f048224d4112804d1742303461b84b11b8a516c865884b0ff60134112805f1742303461b84b1126a09046e28c3906fa30ec2498c431d762fb402488350a6e06bc1a9814b024a301402c884f0eea060c04845538092154a6e2cdc51876124c62185730e2231126e2c4630e5e170c2de81eb0e2e311436f86471b8930360268935044a303461c846103d619242de872f0b861b7c62284931b171c446214c0d809a0894619805f1742303461d8d8b004e00a45df8bed0a0246146e2c71d1885362e0268c3300be2e84088804d126a0894619805f1742303461d862104fa1cb43958561187e13fc38e927718864bac9e74c0d8c92131c41f929f177e4c1c61f46b38e5a4d9a045c4a31d75013604588490fea017c49a804d17460894120849317661c4438e8bb517561acc1b3838d21ba2e72359c72d0ae640645d491d51761022e02f8935009a0894395808b174e124c5d9871d17562edc2fd942317b1022e02f804d044a194c0458bb30e3a2eac3888bb50d66128c2b98ba88d670904865408b892624d2026c22501161ecc02684ab1b89013604587f51092089449a8241009a1acc249865317c612c48654be398f21c7463848358c4e12c488c46b38e5a1cac35988352542321c41ec71d18fd20d641a849f096e4a6464148358c920ff41f885bd0b821dfc41f8567058642d2026c225126a09f4249883d009a18845ec84c724fe0f3c8288835290e199c892483d926a124c04587f510921ecc3ba87ad0ff6015c112872f0e5620f424f84bd189a31bc8a89299005a4a8c5e38c8309ca190c15d86ae907b2bdc120883d005a12c488c8091010e14dc0bc85af0bf6044462d483d98de31e4388822b8ae631ea045c057044a24d4120808b093e12cc25884ab107a124c60682090456312c63780eb17c508ae230865300ae08ac1b3872d03d6362c075907b290e4064892cc870e22322283dc72f0b8616f46558c850dbe39c63888cac9b171cbc2e185bd189a315c36f907a981b30345ec8c4a981b03ac5ec8c6f17c7521c63b4bd9a18e2c3e02683fd07e251fa41ecc4f01d648fa045c9350e5a1cac3598241126a08940458673107a213c3ba948300ae090449a8225011619cc424906b01d646641648c77148247246374a418e5e519241ecaf70482194c33c46738ca6015c625849318ae39c4313884b109e1fec3ba91191d76024429b8bef02f201241a9814b024a060c60344938e5a1cac359408b844a24d412086730116194c396872b1ce21acc62b408b8c4221240458c550cd2465c626408b94822f6442787751092194c02b808b01fa124c0858bc0892741ac3248493016231348c7919300de301a045c0870116009c5e087cd0336313a41bd1970edd1ace1aa93ce8ce7090402b80eb044a435431091990592194c3398849109e1dd48a886b30cd2199c41b8bdd19122f1c876811501624b9460648379b1619ca359d06b0c922f8c5e78493022a02c46429193231e01bc60a46738482015c07586210c920134112893504fa017c397872d0e564a643398667194649fc27f8c910d5e1c7497593cf195519ce94c805701d6188433986690d6519ce31086732542328a359c6210ce61b3436392991951089649a827d00be09040f58c51175a30f43599489224a118402686210c9619a43338c81193e20dc608948b0f6620f45f08b0f0449522e02b8775101645448bb8bcb0f9a3232892c93504fa017c5d68c73005a52243598c3d18a2090411287b30eea4492112c0570e5e089464f865b04520b24360866919024724406877722490896397872d0cce4064360836705920892a44c6b3126a09f402f8bad187a015c6288241193603ac3d9877510c231cca41c02d2249218661e805718a2326c07587b30eea45445e580451016195c0f584610c92124c64090950a1e463c5f08c11161e218285ac353218d2c3e037802700522f2c85a8bf88d6724d413e805f175a30f4628824107fa0fdc24f948318e6363c2578c8d290e0bcc64d82d3187a195c22c83f707f615d42b98c110736) (ReplayFast.packedGroup 6 0x2ffa45ad4570da22c7a44bc23d09a61f3405c889709161cb42e08c4b18f61984767890f186d225e11e84d30b8216f431e822b0ac61f3424580b9009a1cbc1fe872d07e20fdc0f58b7f0cc21c3c767861f24ba1b2c36a838d05e6113444b88b51886315c487c24d21c5225e6278c3b049a225a45ac53d116a243c49b872106063c425bfc6d519692c7e6528c8f0e26016a115c04d0e5a1cac551822a961b32ac5518bfc95f331ec02d84e717a51e7663e8c97222e32ca11ec7cd047a013431e86cb01721cbc1fe872d07ee07ac36a879d1212187c62d866505e62e64623479d8daa1e743328c47049a316a11ec7cd009a18f4365823d017207ac62a872f0e5a04444eb88ad049a187c3328c40847b1b2c3e68059091602e4105811517b21994330823d18aa31046568bcf049a45443b781bd0fea2ff40468a4d161908f6368820b017201343e6811507fa195407e85c307e216f4395850d058608f40128bc5163e42045c18b7f17b62be25e2c3f107ee1ae45e24bdb85f61a6c6294bd98c7a013439783fd0e5a0fc40f5861f0da2003c1618216978b03d436a852b08a22c8c0ed8b12963f082c05c80f5163d2e661698aaa8f9b1b44a3e849b809a00fc26b8fbd0aae4b6c05380690935155e1fe83f123dd08ae9ae86fa8173127c11585570f9a41445cc80b88f3b01343ce40b9817252042ab47cd8aae2f140c687cc978b155c05c94810456155c5ccc6d522412c3e5d48c85189a015c126811125251f3602685c30b7a1f348db86d10a191f361fe83f12569155e2ab822b0172127c6c78bad19021dfc25491270f9a1564a424557845602e424f87e30efe155c58784ab0966168c63f4b0f9752129c2d18baa8aaf02e411587e3093e41442ab8b0f1752129c5d585fb176d2c3e25584b318fe17ec64547e3a2fe2ea42518ba68aaf155c36c87e307ee072c02683fd07e207ac35493b50586112c366804501964c241798ca70c224bf23f1c5570db201342e183f70b7a46dc3f1850d25e207323f1c3f107ee4a3a36cc455259e27340e98a1e8aaf02e4115849f009a0ff41f885571b2e46dc82880d1253e0b0a2abc22b0aae12ac25184f7174d155e05c822b175212c427b8c6e84570fdc115806700d2073a27bc04d161e46da24dc3f7039d04d66088c3d07ee0fec09a8c62845700fc026849f0fc6029a105c3f70399041e1b58443157502e624f81070416013401f806d0152503c23183fd0b8607ac95981170172008c0b0804d07fa0fc410982190c860b0a083c107033208ac6398199009a51ac8db422b820e12cc026822b236e188424d87190e2251b42498b0f1925126e23181eb0b7a1cbc2e186490dbe01348db8b0f192908ae638822b07371c643888c5d092631e216dc7111955082e0838ba7093e082a137c7111765082e02691b70c920ff41f892a1062d041e231872f0e5a07ac105861f0936041c25881eb04161ddc24f84ad04de2e84396872f08c6187c33485bd0b861b7c5da8bab009a0fdc1fd8575173a0e6c1ba8bb117420ff41fb82f31746093c092426f83d61cb439784630c3e19a43bb804d07fa170c1fd85c1007e503c10b829f045a43948a181290046481408b80b8845b03f4648811717be313c61d824f00ba4a4a105c107095a12c424f80518c8e190c301862708b20d940e0805100ee01e40368b9d17422eac5d78bb31732194ca438bb10d060b6c10585731769082e0f386d906ea18043da822c8413118c02683fd0b860fc40f592b3015202e4161802302c2084a083c199093e041c5d6806d038201340cc8107175a127c036803f281e118c0f58777043230f4002c1e7066602a40bc845907fa170c1fd85c1022e04645f08bcb0172017401192f7023a04a45fc800521ca14fc646419983d618f49d64107895e127c02683fd07ee32342b98c9f0aea3044083912f187a0dd4a438c9b18a20bcc126812585a62a9a083c57307ee0fec87a839a80bf49b4897404d809a066424f90f50332041c026827300be2ea464084b3096231fc0928c6e8333082c2ab804d04e6041c1048c8104de317c27b8241101632140cc915290171b34645480192e614a4454420b8412041c626811109ed082627b804d04de09cc0f587770c8e082c10447a980aa0624048420b84160444628420b8222312438f8c5684130904026827304de13dc0f587770c8e1ea42ab820b0412027c2de85c10aea158c49a802d18c63274646880b100243da49ad47910cb31a438e8c60901705e485c94768aaf1ea4083804d04de09cc0f58c6f18ba31cc3bb86470aad1ea6083804d04de09cc0f586490c421ddc3378c5f28d232020ccc84f0eea06623bbc72f0e5a118c69145578e3e31e227bc107009a09bc139805f0e5e1cb40f58bad174a2ea423186710eee187a083c10700be155c5d384f7009a09cc5d6865104de2e94120872d0e561ea438f8bb3279e1bec1ac853721b22e6a3d4c04d04e6017c0838bad04de2e943bbc64728e5155e026827300be041c5d6826f174a1884337946e824b013413783f107f6131c09244f7809a09cc02f8107175a09bc1f883fb093e128c2538ba71756049627b877e820f122c026826f04e6017c1f883fb020e049424f84a91b1e1dfc64684f78aae15641af8bd888e30fc41fb82258bf6112c85942078d9a3282092c04d04e6041c397872d024a)) (q (ReplayFast.packedGroup 6 0x3152107c20f18a61b4c62d420f90921fd442587fb08c602e4026872f0b8616f40f5820f19464a743218bcf0eee1b7c0198c41195a43b460a857519221fdc87b8b0c841f212c3fd862708c602e4026872f07fa170c39683f10b7a1cac0f582110cda1b7c3508647041e0b0c65292b3175e1c7488c8c8f0a6e12f4377421190921fd41be8463009a0ff439683f107ee17040f582eb0ce244bc3bb86a1042243d41618f29097a05c42c2437d809a0ff41f883f705e60df436982c3187e4acc1699199175d0df605c804d188e0b4c8cc8aab09822eda11ec72f0e5650aa115c6e9159900de01b858b0456158401b858b17c600dc2c585c10b7a158c2b08553047a122c05c804d06fa18c43fe8ac909b6052c38e865121b22ffa3fec53d0a7e2ecc0a58bfe8c631ff42b045578e3a155a2b0c553006e162c11e848b017201342de85c118e620142b18c9d0a7a2b2426d8561118618c42c148c398c632741f883fb17f20d7c19e8ab4900b00dc2c5822a8aa708f44028c73006e162c245855309b602e42de872b0b8208ac2b18c9d170e1c8429e8713167a318c64f8353173120162a980370b16122c39685c10e3a1c5c1158bb3196209547678c428ff32ebc1338c528aa700dc2c5822b006e08f42a98c9d0ac21c846314631807e43ba2b0c58b091617042c1803f009a0fdc3c391b48aa700dc2c585c10b7a158c01f80b9009a0ff41fb865115ee158463c87f9231e305c3fe85530c62310a3fec5610aae00da3fcc0b9100a1fec8e58bff0296155e3918c688297013425f83530296190c2ab90568ac31c7401b455380d646d41c4808b822e4dd49704037811600dc2a985610e3e31822b0c553006e022c2b0808b08e1158638f8c6c8aa7154c11e8c9f191a0fdc0cac577039505fe48485a9118500de045823d02fe3234526817f047a022c6468c9d0e56191c3968553193e1bec0ca8c99279e01345518c73017200dc6284491a2623fca01bc53717f200dc31684750ffa1f2c3fc906b07e20fec65085fb21661b3421e8c9b10ae12445e58be11c120a7c18882c905a64d0c61e41958da632820bfc17f0c4e188c6e6417f817201341fb85611096212442787fb20d61dd458f817f032a24dc5d941958ca24a0a0bfd06b0116154c05c804d03d6191c551817f121e31ec62e8bf316fe13545d38059005206540444b7fa0d61fd4397872d1212187c3378667186e31dc84a86b91f39243e323865101721cb439586fb0a6e11d4000915c8ac32c7c328808b0172158433c817f809a2a8c32386510116154c05c872d0e5605fc6358c5d17e200dc37d853708ea1fe48358577231e30220bfc04d07ee09a4129817f126e2e820bfc04d1546191c05c872f0e5a1cac0f58659176a2e6c2bb866f0df62e7430f85a10b4605fc46d4561817231a433c826518ad022e2a9823d0172124c0458c9d1962194457b863d1886158442486790c63093c62b45618c7a310c03286512329022e3188553047a022c64f8c7b0cb22ed40168cb50da631642b0805a8cb301341fb8936811718c411e80b9009a18f40458c3d0cb22fe425f8353035e415c3018643112e438c4878bac8cb32dfc639408b8c7a124c24580b9009a194457b808b186e19645f685411d7643643fc8c470da61b3461f8c331882215c1338d91177e2e8408a84d522111966045863d186e013425f8353035e415c3218897187e2e84619802d0ac118f6396866f2501022e2498af70172013431e86d30d9a1f3432c824f21ae438c63b8603011612fc5fe465981720134625808b17de12fc1a981af20ae180c44b865917451f368cb87f88c7b124c05c87cd239220143fd863c973331cc5fc8b7f9d761fe48358b990cde2dfa5ccc72d0e1e0e2c5bfd1c918791f3611e80b9009a12fc1a981af20ae180c32183db0716225c3e68bad187a438c487c24d18a1225e26a855701551f365db8c470cb3095487146318aa608f42458c8d192a19442498c9318e2323405c86590c621f345fb8897175518c639685c10c623b3c61d4897817201342de872b0b822a8c1a9856319262dfc377cacd15921bbc55947cd98e202e402685bd0b8200fc229911b0ac6324c61d863117ee44441a981ab27cd19666388c8d017201342de85c10a52136c229911b0ac6324c61d814b17ee18c62a090d9049e313a0a5c03f06a606ac9ca814a8ac304442b045538f9a08f45cc890f0926196405c804d013e225c2a986270e222ecc318884920d6447a318c0b90cf2099c5e24553847a027c0d4804d112e124c32c80b9193a2eb42a9928b0ff1154e31880b91d7644645fc85370aa52f163888c5697331c142458b838b8216025bfc267189d1f3611e87cd210a323258fcc930457191c11547cd8f9a08f42388ca0949b01341fb8d03126f225c0e547cd926e08f452687190f9a189c05c86d30d9a31946248d0318ce215c86b84d5178630d408c8a04949b196405c804d21962124835910b0e32302444b9283174924de11e890f873631ca45ac11725b5225e01f84d521c91f3638284d30926079231eccb318fa022c60144bf809212fa269cca10e2232ca11ec23d0a5208f426987cd0c7a02e444b822b116a31c4649890f17ee293438a8c60921f196402c90eb1d7522d644b87130f9a225c11e84d30e0a18f4115871b22ee20143fd80b918f231a445a8a4d0a7e) (ReplayFast.packedGroup 6 0x51dc014826900b202243ba884f0cf2188c64786d3192d052e1fe83f10a0213fc161411d80f2013400086490b7a170408e84bf0ace1dfc28e8488823b01e4000814b099204744328c62823b00040a584c900f2056c03c811c82b71c7c2ab8c92823b047464e414b809a00041f88649236e0ff409ad29f062d04763908c8c80f313dc000405f991e1c8c632405180a230cc1298c4880a3093c1328c34806f0794650400585922902000c037000a1a3c000805100be32040a58bac80bf066424d8ba880a3000401b8051190200dca4040518332000402f8c9b18e600b4002862d08c602e402683fd07ee07ac628885717960114028813505d619c489780790eee3ca41b390490c8e04740b884bd193a3044646805502b644ac964413598c6314464d83fd07ee30f4179865705a604d44368575033e3232028c001040e0664628805f193631cc05c804d07fa0fdc2498051193a30f4179805705a603ac55587ad097a5182103c19918a201ec681824d00a230f202fc0010332081a000c00100be31dc3668c7c80bf000402f80370412083c5d48c5f0cb2125a104c209041f052c5d886cd176d082624980371752321c32c883c80bf000402f80371016321202fc001000a188c05c804d00be124c1048cab0e56083c620825525321c744258c910ff612f41159456841f44bc1c58e7084131cbc33486c10592014410482672691082605c8dc500ae420a02fc001041212f411e84bd0cea02e402683f707f6319c134820f0aea017c1c88c1518822af41b78844841f19b4a2f420988c60004397872d03d60824325861f0c8e155c630871f163d082633a807b1a06001431180b9233a19d403d8d0308c6001431180b90e5e1cb40f582090cf2213c3ba820f192219a430f86470d9a1e72107c0b925920c4c0cf913c8413118c397872d03d6315462786692592187c3238c56800300143118675017219340008209041e08446258ba31892340c01682db0cf21fec42787750f52301c2ba8c4f0e3a1fdc93d8c57009a07ac3238aa307350c4e0268c5d18c231a43fb8aa317e10b6e3268623017207ac4258679253209a461a87770c8e31a438e90f5097a3182108c20f041202e45d1805118660954339420f806e3132104c037189a052e02683f7041d0006002868f009a052c000803f00da1304a078117041100060a5864d000a188c05c81eb00022e9c133867910921fd41088c370ce201e43bb90490c8e12f45f1421185a64662028c04d0b8219c489780790ee60e2c82484bd0b0900060a580050c4602e4026885706260b6c5cb9391176600043fd884b22a60844388863d1769000605c804d1d762e6c25f805121ee1c440008bb510ce40c45d04051975612f402842db8172188c42b86b10d1e0134395802d04ce454c425884d109e1fec3e5877525460b6c05c804d07fa0fc4161926117a23aec5dc835320ad0c4e00280b90c46215c0a58675009a340c8a9884b1092213c3fd87f50eea0df41898b97178600b43d492a3177611bc16482d305d62efa237c0050d1e01340f59199177e1ddc82185750c8e2be45e4871317a10df605c86751a06454c42687cb1092216c42587fb0296193400286830d62188c02683fd07ee16f439585c108de515c86c855317361aec551853d06fa12f42b1453d8d1e2b4c564869b0dae1494188843d0eb50c4e05c86751a06454c424885b10961fec0a5864d000a1a0c02683fd07ee0c4c2a986bb06fa12f45d587f70a7a2e6c5518bb28aa70b2416982eb17410c4e395804d017200148a9884d0f96212c3fd802d25461ac40a5884f0eea0b6e16d811106250e6e3bb8bec86fb1ac435c90f505e62aaa189c9dd0d36276435c831285b70ff41fb80fd022a512404382f700a60bac5eb414b800a1ac43118037017231bc42b8bc705b6454c4258849109e1fec3ba814b175200b4a2b839b06fa03f408a808700a62f721cdc0b9009a4e44643871d1d7631fc5fa81af06a651421bec04d07e20fdc62f844b088604444ea414b806e31bc0028623017201340a5837d28aa31fc1cd87f715462fd21cdcc7f18be31bc1f883f70b7a17046438563089614f42218ac286fb019c0358d90829700dc63780050d1e02e402685bd0b82114c6438ebb17ea052c0d583530ac6225c82b42db806e0994127826718be30e416d8ba8800b00dc002945c85b7446c2299124804b1c44643400581720134397872d03d6118c0cc802518e6326494e864317961ddc30f8c51006630f4325866919360b4c16d8bad007e01b4260940f000a086216dc24d021a015c3d29448804b118c397872d03d60094334861f0c861b34654423da1ea521a012c1eb004a08f43bb864321ea13043fc423d809a0fdc1088c3304aa083c5d14211809a0fdc12782671742083e2608787281d009616d820f047a314c1089025004908f605c804d06fa328c94e8fb7047a2f3c5d8851d0a4604344eb437d817201348a9884b109e1fec3ba802506fa00b40198baf25662f321bec0250c4e02e4026847506fa085c1098647194a3aec87b8bfb191e0d4c25e857518ca01443d48c1286fb02e401f8049008a2ebc5fd8bcd025e3cea012c0b9009a48ac11e802525490b6e01b81eb18ea190c1cd947a841f118c05c872f0b8616f40f5820f04224b5c8a986430eee1b7c9348cad09260b6a108c0b922a6))) (q (q (ReplayFast.packedGroup 6 0x8fc032821102aa000c0268453048211847bd8fb3023e1e7c3fa80eb0d963ed211fc1550912000c02682791de1084679681558daa013208fc2a9255501362298103000609042448461023e05547b88e011f4e18b410886cd1f523c9432a86830a1e0b5c7ab839b08ae2174774846d209e09d41388f53009a3aaa0aac11f08a6040c23084a31bee3dcc78a82ef08c2040c25180030912194408f8df708a63dcc1888e9f0716055476e82751e8e118c120849f002e003c3d181fd0e8a35ac71d85ff0c22005c0d0823e82ab000c12084611e2a0b440aa91728717040c25184610912000c08f8df708a63dcc1888e9f05523c52188c651048209c478a8edd22e61ebc177c85f1eae0e2c7ba42298876492208fc00f093e005c2448117014a114c08180030482118400e811f09ca147c07d82c905de128c78a8f730c460e2c36b8f75045209d41388f471d3e0aa434f88590ec61f3c0fd83b5062108a67ba86830c461944164843b04823b74179806504520fbc3d6901310a61a74398875a87171b347bd42ef803a005c244811701f6040c1c586550cba3ea41778ee88717114c00e80170912045c08f80fb07161b347d7438b88c23dc47d3862d1e4a0b2421d84e5001e127c2448103000609047d48457091e0e2c5028ee9203e08a43d68853218a45246e3438b9f4e18b4755853d07164aaa22bcfa70d0609041cd86bb1dd2217413888530a7a1a7a08fc49f0912045c08f821108de14b21cdc6550735114e36886d304233ebc08184a308c23dea08fc46308c21894646410388c611847b384890006040c77182791f1a09c4751863500723c7413a8f4d0482003c00e8453023e1e242ae804d1b7a0a7c108411f88c63e54231848908c23d9c00181031dc609d47a68f1d04e23a8c13c8f8d093e090422987a310aa18d463f86cd0da611bc7c88f8f0552047a229c0fd023236f4221830f854e206c3c4410388c6000c1208489093e005c00781031d460c3c7a682811e3a3e343298453014a045c08c8dfb1b7a079e0f3917288a7118c78e84611ece09040d28e6700c23e5436686d31f22125c7c7430f88c6040c0018f1d073a118c751821d08c23d9c1208285088618d401c86cb0da23e447c782d305523614026421181b214147c7420fa4e20c3a0f3c8410f11040e2318003091209fc7c68f1d04f63d34120849f0206118c7c68f1d1e9a1824007820f1bf6079c10d84631e9a3c742218c7f1f2a11bc00b801d01f64e0445481d91315079e2318f4d1e3a3e3422184611ece189c63f829f1f2a1b34369846f1f223e3c16983110f92214c08fc69f09ca14b2081c117041e37ea001c49f0c22182434084bf000600040078017093e122405386110c1211847fe8553023e3dc476e824f0205047e244800f002e127c0538553022e4a6c00180010c1218447fe84bf01520864199817901fa115c2518ee91b8e38040f380650cba08441258f53034a114c1a98e6b1f56391c2a0811e842308447004553801e000c00080170c1218442318ffd097e122424f80a701fa3e34771824f0ca64a6c08b8dbd042237ea25fc46308c212fc2ab8f1c8007127c308860908c6154c00186811f19000e23185531d46003c00b8489093e02a40bc80a701fa184494d81171b7a3c746fd87890f3e1fd486a8ee3037a447411d8e3f06ce0b240d080031ccd154e2308553097e155e79284a31e29154e24f86110c121a0400780170912127c0548179014e03f4308846308c24a6c08b8553094635ac74f8df70f121e7c3fa90d51dba422c88e823b03420d9c16480031cc9154e308801708c23dc47558dc71c020a9c3cc8ee9249a447229eceab05523e9a27bc2a71b9112fe24f86110c121a0224bc2a90d7e03aa244c46108c6122424a86d5289d125678384a9096612bc7b4448989121b5424b846308c2125424dc4a1094e34c224bc46308c234da24acd2d092712b469c448988c61184a27447588760732237c46508ce17e42e2439b80ca0b4c43180ea87174ba434f4383910246ba1bec5db23f247621b7c43b03950c5e8d789a88627178c9c742eb89ba47e216dc41708a109a6231846108ce15a437187250e0a1602132c46108ce510a12ac6d10581094e1c1916484570db41698226841f110c6b940ff80d64442042c0ff0109062602a81888207194407e803f041e040c24f8119022e36cc78a8df704223b74129822b1e8d094e03582cd221908ae035910d20861c647bc4211815e21ba107cf1504f63d1c1388edd01fa045c24a8df68207194407e8119022e36cc78a8df7015e040c138886f1db9040e78a81191b66045c6fb81031eea02bc328803f01fa14a46fb886f1dba19ac035932f0152059411f42098c5219e20c4c02b03120974044420786661bf20cfcd3f19e6096c68a41999aa250d20b8c63f0e76430a0a5c5051f2d04d61559292823b15948fa8566817300e423a40798bc216aa026c2a904ae41a2000c04d000219248db83fd07e204d4000811d00f201348e183551546188405c84cb099212dc0b880010992132c03c804d238604741aa86210172052c38d87230d9a327c5d68d030cde21820b8cbf118c62e9462f916d0cde30d441b915682b731b40a5c723194101e60268001236e052c026811d154601e45fb800123860d5463086210c9602e482884cb099212dc5d58c8d18fe) (ReplayFast.packedGroup 6 0x754463869b11ed0b364db869b125109c6187800f003a0bbc16680dd03aa09c46bc430f9342075446f42ef85de23c40e993b713150bbe0ed81d5276e235a166c929001e00744d080dd018635e2138c0c3118d09964d6812f11e1084646d81d51329083e0ec889283cf41842fa40af8a4a079c05786d50bf9079e30480030bba264c2f089970dd2186c37d85df132216f4007801d08de14ac45680d7017e376a0cfc19f021604446d1419f9a32043c662419d820204146624155999a042c6b340af8a4a000c29588ad015e075c4b940af815e02b4057815508960fdc237415587e211ba057c525015d047e18e91fe815f4b140018611002e186c46d80af0a5622b408f890900fa0554844911d12be1c3c3858d4b20fa34720aac00311b6047c484807d0c12003c10c819f0006236c304861b07b616542188993245e1bf4132411f8006236c010800f079e25240a2812d04224ffc4c985950dda392a057c017001e0294026c117258d000e08f80af00060b348494003800601342508461094e047c639846f05dd047e001811f0297165c2cd88f0823f4b14057c0af0006079c05780030912127c2318017001e119c2c1852b014a06841088591130503967908e89055a3672026c489009a127c30486110d0209e413f82410d961b4436a80e5015e000c23184611d42514ca228fa128820aa408f82d31b090396026846308c21b547b7404d815e118423180e518de01340a5898b08de3dba0a5c59700050136072846308c2003c24f80170912000c057814b014a029c7b483d50099052e23084631ed231bc24f86110c12005c007811702323c4c6fa8db1029602a40aa8e9d04323ff476d824f05a2241c91488fe82ab11842318f130c22005c12d8789054e241c3cf88fb0fea106486a918d223a3b6a0a5c46308c204646d88f1301fa3da4120814b061e3a720a5c46108c63da413d804d8e460132072c0af0006122424f860908c6005c00784ad01ca029405480fd022e04641208f1f1bfa36fc0a58ee505a20554752827b1e9e067446b88cb22ea4e0410d4155854e083c7e4414b88c636fc78f827504e23d3c752819d054e235c463841908960fd415e40e588c6000c2568c810c22182400b800f02aa3d3c07282411e3e095c1258ea51ffa3b92072c463000612b464080af091218443048017001e0394752814b022e026c78f8dfd120e08647fe92291dca0b4447f414b800612b40578489093e1824231800f140a052c10d839b115224849c580bd1b7d0e6e0078017014e0e2e20b90128297118c00184ad1e3e3b940078017093e1224053814b06231064809423f886641e20a5c463000612b405788a90296043c6df414b815e118c00184ad02aa3d3c244846108ce052c11f8e41207a14fc4c1423f88c60684734836b0de2256a0a5c00f003a035a072c463000612b40aa8f4f190202bc244800f003a0394772823f029622a41888dbf01ae140c800414b88c6000c256848902aa3d3c0728ee5001e02bc11f8f1f0c6a00741c5839b053e0aa40a580d88737003c01c863508c612b4640801d25561e9c3ff80ad08de0e6c49480d90b1a139423b439b8c22005c8ba92c320810e2e2318f1f015e36fc15385f30f461f2c18c831188c6043c78f423f8c22118c00b811901363c7c6df890704760a9c8ba88fa82ab000c2568489093e118c00b800f0356390429f823f02aa029a11fc489035602bc00183d5130608440f3c5971315055608c809b0715039610e81f3000612b40578489093e118c00b800f073a03943d187cb1e3e0a14053929b01fa045c6df8dfd054e375a072c39d043a118c00184ad0912127c78f81f308c6005c7e48285253636fa057c00303ce129c072823f08c202bc1cd8c7308de0554188804c87371b5411f40af8006079c25380e5047e118405786d50623110c78b40af8912046408b80fd0006079c25380e5047e1184188824107360b3413a8f171bf236d476f80af0cba21ba188c23f00060c441cdc6d500990c4600b8489093e046400181e7094e039423082cd222236d40de8e3c83cf0394244849f08c6005c23081e72536114c6d88f45222206f471c41e788c2039423183111ed208fc637846f091209041cd8f4504f609d47898e9d1db6194c0aa8117023237d40f38db082ab000c244849f002e003c05281a50b2e16440aa439b88c20394231839a88a7118c230839b88863c4a188c0e508c611841668f1308863d12072c0e50622003c24f80170912029400184ad094208fc23186d5009a32040d281ab08de390429f859702a90c4611f8003094212b4231831081cb08fc00184a1095a118c072831188861b5478f40e581ca000c25684a108c63c141668f1e81cb122408c811701fa000c25684a1047e127c2318311059a36fc6fe80af0716090413d82751d4a3b947e4805d05a21e7c3c080e48717118c6df8017222206f472042cd89120a041664311895a128423186d51e9d08fe188800305de08fc166c49f0912003c166860908c6443c2c3431180061224188828105df11841774311800608fe2318461047e110ca2942ef85de12842538f8085df118c2308f6f095a3e6a11fc46308c2511a108c46108ce45ea0aac46323c226b2081c62f1ad90136230804d0942129c7a4404d88c611847a784ad1e89000e0aa80030912013413f8eaf0206)) (q (ReplayFast.packedGroup 6 0x186c37e800f015a0f5410c861107961c3c21e817908c2005c18b817f12e10c5e23086eb128605fe38581d900b63e2c7a18fc713f23afa00bc611002e447430d870f08c611847e28f891f463f5c7808ebd09461c5c124817f1f71007636586cd09221ac4304861b003a0c5c37e81db128e263c2f690230dd621cc43e8fc5110220643a487170be9007622b81db001e007406e846308c225e449081d9018620046c08dd08a070c240fa8d7c897f34d425f8d3c892307640ea852309224b1444944c38c4e00e412d877c897f128c6a644979152074446b449183b2076c454448f80020afa237c7e31b1d119600083fd07e20afa22bc42104ca1a9c9f793fe88a716642c788e8862f17342e589a486273af47a082431e010c3e2f1856a81a30c3c068898a861f119415bc46302ce4944a18426588421a9c3a0423b8842473a10bc505287634920ddc2cb0fc906be96c91bc81a30c3c20c82b701a218242318021001e11840dd814d028a06ac0d783d500060f0410c8995062614a426d86d1214506ee18782b7042e24f406889530376184400b823b12da410418e826507aa0f044898317043e389211dc953037618443048017001e0f24489821904760c5c1e08e2f1c4a090c70e43c18c12186c37e87010bca1d54353923084cb0c3c17782b7073a03444a981bb04c90c3e15b839d042e24f40688953081a06ec010800f12520a4418783d5079205144b6831d08560c5c729438b854e070a18bc46108ce1b8c37586ed136e130c4d6430f8c12003c10d8929127a254c0dd86110042005c489823b03ea0bec73a8e17043e05141e5896c856f0adc90c89b6856f03444a985db042e24f4811887311020c5a10bc21701a2254c0dd86090042003c30d82b7136e1bf437590091cb221e40a287d723c624a41a3913912250ade10b91c484d31a9c96542178c12003c06882170432244c4a9840d03761d544db85db0dd6402443c887d0fae1da41a381c3125202ec83a4265a3ce1d544db421781a2085c068896d0866184430d870f0e1609941ea88f103a20adc45d42658896106c22942178866182400783c9045e112c8ba83ef04360bcc364828481a3105c0688913079e425c06889130a7a03444898265079e184400b9089208212fc04d86d50515034610b89ad048206ec3088021002e003c132826911e2051c2ca80d1078a25b488e82b7127a087c7118611002e44740dd8435039615dc2478e26856f03d496340d184d223c41e08241082e06ec308801701a225b488e8e21043e425c49e40d1837611847198bf1082e1824007861b064a10c41878f831c560d6c85d82b5056e03446b88e3509ce2682134c417231a090400b8611245208ec49e83d10c3625b410f870f075e1c2c76b4265882e22ec0e888f107a24cc210bc2171176074496288f0842f085c20b843508960f144b682410c22186c387870b0a1d085e1208017001e085c4ca80a9014e000c0a085030715085e2d0908908c639e20ddc1bb11e204b44a9846f042e099425f891284cb14a433b8994842f04ac23081bb04ca085c2b486e308ae244c47883c1025a254c28189b7092209a210bc1bb001e005c10b8457092e02a222bc1bb11e2115c0dd84be842f06ec4788217122604b425f89528a7b0f3c05644bf91e2074c996898a842f085c237c8bb037607444784217842e000c29e4217837623c40c78241097e06ec47883c11a4a14a44ca8bad0c2218242318017001e1184096895308de262c1e2896d223a341410f893d086606641218cf506923fec10b44bf8c12090430886810376125e2d0826488df06ec232c1d311e1115e0968952837706ec237846512a6115c0d883c707a6125c48984bf0a1f143c29ec5291329143e308860908c6118424f86770d02352c7bf84a51f3112fe308861b0e1d115e22b812b08de262c25f83ab077a25b44898165013606ca25fc12b08de06f4308860902ce06cc04e809b132a244c3408677023236aa232c457025606ec4c5858b026626b41da846508ce12fc39585e50b89141669084ab09623d12281c46108ce1be4261c5e50ad512fe4db83330c12186c23084670dfa1bac24b886b0b8e174c2b589ac892f1bc4247c70b12d91226374839a88df22ec9fb84578376115c237908908ae26dc4a986eb0c12186c37e812b037611bc1e5838b001e463420c938b043606f46c483391b5d11be308861b12da4d8c237870f0e16114a1c5c6110c3611bc244809b036605944b6870f0e160e2c2294489936e1824007861b122612248c684c30832254c37e821912521bac1db93e88913244c30880170c3625b4387911d0e160ebc2298ed72452087c49e446f936e18443048017001e186c0d883d107960f544a986fd12da244c88e82190dd611b4387870b1e7e09646ab446d9d2239fc1268cf888af06ec3088609002e003c30d841b0eaa4e347e6893d12da410489c9215015a244c10c870f0362087c3858ecb1d0209646854453936e182430d89530dfa1bac1d28f6481a3119423086ad01a240b21cdc409200d06ee0018995037614a445d812b0c12186c23093f707a20e6c4a941bb82564b140dd439b826626b42b4839b0df906ee001899527ee06ec04e88ba8737118423385e50ac90c3e19283c506bd0b36218839084e3185c304800f003a0c3c13881bd05de03743578dd9059a) (q (ReplayFast.packedGroup 6 0x316a12ec6b9158d07962e081e4845747248ae8c4700c6417460c408d81ce02320f2d05d0c7a16220c4c0eb0d9632ba073c189192e039c002863d188e00dc64581e5195e062464b84a7000230c431483c083cb00dc6458189192e1cb42e081e5188e3b3c0c480e7192d07960738001186209242538456831300dc6458001186218a433a800507fa1cb41f8872b0456079431e8c4704ba2edc22684a318fa41bc93e8cb318b632a415f82a90dae40641b391130f5a413c0c481fb18061bac37685591605113600281e50c7a311c1158001186218a401b8c8b21c6199c65783c1a1ae316a0f2c1e5176e0976115825c871f1c2c575425d806e322c2558651000230c410484ab0ca24a2c42441e5996a00141fe83f70362097403481e504ea0e24045c08b0155079601b8c8b188e0194034800503620004618862918b60e3c4338caf03ca056c36383c083cb19d40f2438f806e322c33a84a303ca31f212ec0370b821622115c0011862096c62d41e5a0de134a0c4c001186200d4396872b03fe18cc19990bf196500de01b8c97031215d460c418987ee05440e5415b82324d1201bc0370b82162c2c28037196a1c5c51f8ca081cf1c5c65a403787ee15fc0e54005800a31b401b8be5196a1c5438d8cb308a6325a01bcc6d00021cb41f8872b07f632840ad871f03ca325c659870f26e2180c115400581ce322c0028ca102b607942b98c96800b00dc0f680e719161ddc6368001186200145db825d00560fdc1fd86390c7632cc63e88710f4e1ffc9648c970ae615d41ca40e7800600dc0f6800518da0004618872f07fa1cb41f883fb01ce3284332861f0c7218ec31b9427196644846548c5b057e0cec1548ae281cf122c01b8c6d000230c40028bb704ba00ac39683f707f617042558629071e30641ca81890ee2413c76780e703fd0e3e01b838f03c900de1b38c6d000230c40028bb704ba0fdc1fd8c4707260e442bf8c8b22261ecc3ba91d70aee325a002cc6d000230c41fe83f707f6170462d8257000a019c035806d00d22f9c1788c4718320e44168836b09221622002cc6d000a00dc233844d000230c462d825707e216f439583fb0b82114c659835d092e44b413c9143157215ac839449787ee0fec1c985770721114e000872d07e21cac1fd845288cf0004618872d0e560ccc19d83b31965113601b800500020fc4396872b07f61134229c63908a60eca226cbe5196a31b438a8cb2806f31b400280e7006d08ae861855b06b5039e0008c310e560ccc19d83391966421c60140379942001401b8573191619440008c310c5231b462d8257045641bc63e80390946039c0ff422b994231b438f8cb2800b00146238227a1ea1cb42e08ecf0b01001664b8001186231b462d8257000a30641138c8b230643fc3d6904f092d089e1fb83fb043a0e4435985c10b09001664b8c6d000a15fc115400598da316c64b80050f5a413c10e80011862095c1f883f7089a0ff46458467044e32bc17982d3092e110c5894497800230c425384a1194231f40c6927d17aa07f4654449180021cb4553933f2655119e64b8c6d04571c6c65a4227800230c462d82570cce438c253808d8d963282002c0011862095c3978005191601947ce80eb011a0b246578b21196900160008c3104ae15fc65a865b06da08ac1138005195d118601e80690342029222bc66721c50f0663e8ca9000230c41fe85c307e216f45ea82c50a1a0ab4a0842ef8a5e167c2b142b780060b0c15f80b11fd909c620a80c32035033e12d82a7252d032600180c9019d08467078cd502f6338a107c0030c861a120a5c43902ca0f1c4044003856e000a068c0f524990086413881480070344010800303ae125a068c021000622a40e98892815f10ec41040218a5603440018270803b37c49f28f3c802f10cc80f4003a58a000c107400f83ce4822001c00f05de02bc06884f10922106429486d30b9e17b410880030296115c2fa88391102005c2b0400f89e212441e080af01a20084007814508c210d406885ed0042003c0a2801d2282079c2b0446188c2119c2e3856b0b910bbe05782ef092113c624880af0eaa0bba248c491258a083a248c0af01a217b42948523258a10d481b82110006162c0ea88df118e13c447b425fa006097c12b825b04863b4212fc491048a097a2d0c1b1034a161a107c0af01a2083c05781d501a1005e21a80170c2203d417b910305ea0fbc653844a8ac3075447191af1195157626e842f0d72038c40f455789461df2247c3fd091d154e0de8e5488c7405c908401788c6005c06880af8eb202bc2fb900107ee0fc4228453d84b2090c12d8d048a1f1ba46ea4463802e0344231850f092e169c057446388c6143e30b861123821b02282ce771d0a093467844919d8209247844463802e03440eb80af03a6169c44944578c12186c95c8201079e4794229cb5106b5005e2f680170b9e1ac4231925108a61d3c44588190bea162c73c4453885210b44ad4317882e460200bc017082e114a00ec461062d005e00b801d04e307540ed88d6803b005c3668491015a00741ed8453083609c2229c6cd0c2e18448b786c084e302b42f88021001e0fac84d8270862f162c2b48452803b17c4010800f086240dc0a28270802f1b1c36586cd003a005ca1e92310bca4ffa0bfce951d6e093c74140178c12) (ReplayFast.packedGroup 6 0x2eb407f8be1018a042462840c5804a02340028037175a03fc5f0823d1936000461383fd07ee314487a82f308ae124461e80c5023206544fa86b30e16327a062cc510cae45cc3d6904f0ef601740008c2707fa0fc43958bcb057a00c40ac82a7018a04d47e484dd06fa2b7a07fc5c106ca19b40d18585036203fa0d1c1a501ff081c0d1403798a20004613802b04b200dc31e8c9f21ea320407f8c8d0bf61b4c8598111193210f4154862f13cd03fe0008c2704b200ac088907e81d32f2c2858c98806f30f402b807b00020a1c613825900560ff41fb81110d9a0bcc64d82d30cae453c555859b191a17ec859843d0f8d00960468005000203fc01280e900f60a1c01b86cd01160ff41fb82f31556079412e8c4083cb000402b844d05a630ac7b08111179e04544eb403780f612ac25881f90bf61b3436990b3087a00dc61c8337161d00de1fe83f705e6022c2b9803703ca311201bc00107fa0fc415f865304120b4c6568c2b0aea00ac0888883006d082602b81110f8d07e625584b3011600046128c3b18fe015c088823d19224a4c15486d3191d03a60748005011a03fc012823d03f20ff41fb82f3011600041f88ba1050e2ec416986d3057e0f0454e41f9804a170486881f9034a06c42c241f987fa0fdc11e82f307ee07340d1c06d0629065603692b3079a056a074c00501fe068c1c7802501160ff41fb80e9032a129c36682f303f22ed46228c95195a06c41c4806505a617ec9498add03c21eaa0fcc00501d2068c07f8025071e065425386cd011a027c2bb91270c4a09bc1168069034a0104052419597523224366833718720ff41fb85c105e632141698195149206940d88582832b0fdc2cd819518fd03a600280ff03460e3c012945b011600041fe83f701d207e41048c230c520cdc36686d305e63214641868305a62464385870722990cde0008c2305521b4c64142098e0a03fc00285c1094e082413781b1066d09be0008c25055209ba1c7c3f10da6123a1c4c5c1066f1b4c086858900d2056a137cdb70c49082625184a7000a03fc01281f901161c4410485fb0d9a42cc21e87ab1956125c63b42098b8616f42e08625192619147f7883f17ee06f495e41f99872129c2518c3b03cb30dc24b8d8a834703fc012808b000a00041fe83f107ee068c0f2826f03f2306c0e581cd00d2069408b815b057a08245df426f80020ff41f883f71846072c0e68069034a045c0ad82bd178e082615391d083f31c2c07f8025011642820f2cba117521c2c85041a3811600040d18ba1173e2ed45d4862921c6435ca3841a3811600040d181f903ca18a43138623184249f461441f980021cb41fb8c1b039601a40d2838d02b640645df87831881079600085c30b7a17040f290db21c6435c3338c2a83cb1cb41fb81e5039601a40d2838d02b640645e38783190907961fb90e321ae184c33381cb039a01a40d2811703f202945e780091ff217ca0d1c001188a30bc64480650c52219c3668cac8117000412d824f1835009607f863d011643d40128bb501d218f45da8001173e0fdc0e581cd07123bbc5d88783172e068c0f2850b174d068e00083fd07e20afc1e0838e81d3068c5d44025a1ea022c31e802507ee4924002863d07ee072c1c480ff02222e0c2fd86d301d208243858a7084130fdc0e6800107fa0fc415f838f021a04540ea8a2881d3000461780e91911009625984ab0fc631fc64484970049068e3f184a71756125c137408b87ee072c035827507fa0fdc04540ff811a00140d18c33041203fc5d1408b8712069404540ff84ea03fc5f7806b253606f45e042098c7a316432784cd08ce08242558336841309841fb81cb04122124835857525063132233cc590e2e313a19bd0f51899068e000821d08ce0a1c2668467174600ac02b82490ca6130c1ce83f709a6313c259819b03960224521871702a2068c19b8bee89a713342338ba3049217ec2698c4d07ee15d40e544d387ee12ac0748acb0396077c0d48a4288cf119c1fb81cd00ce045c0ad80a5178200f40de8bee899b000460e44c3800218a460e44978e5a1cac322946289230b5c2268bd688cf0fdc9f9445784b6090c61e44538b7a1704874444d8b8616f42e082d120a50f060008b9f05522eba086c0010782043461443c185520a9c5e6422b80020ff41f882bd0a16123a103c3fd07ee3be4179867110ed07e6001803b07f6170408980b1231202920f2cbb100022e7c12d80390c4e1cbc395864d22a6130c42584e50ff6413c05c92ab03fe0a7c357863f0dda2eca0c4c62d00720aa4933410d85562ef201bc243182a00dc60940e7800230cc60e82471745023636a8004806f0b4c1548a9c800b039c6508005011a00dc0008c3118b6090c0f28c46811b02340738ca1006e322c00280011862170408686610c7a2f946238367071a444c2c187ad0312413c88784cd0c6e448465490cd03fa04645ea410d811a039c6508037191600141fb85c103ca16042c48c470312043489087872199043603284cd22c2197c5db8caf0da2063462d8ca917aa043409a4189806e322c032808d01ce3284002800118620a045db912118b600ac31d8153107e300c5ea82a703f21e7c3fa818883f30004618872d0e5618cc0fc8207196502360738ca1006e322c002808d195e1954115880d0f6a0794623806501d6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4ef201cc00d003603f406a941b0aae0404272861303da07bc00a81eb00361b4436384ff0a3a0bcc82480fb1bd2379c6ef8de11bda19742518635007209243be455789ca184c0f6801503d635f46c686d109fe14746d08d9b209218a432982490072155c6ce4567a01e105c2b3800d003603f406a810f021216aca0d861303da07bc00a81eb00361b4436384ff0a3a0bcc82480fb1abe35946b18d5d1ac235a431492648b57043c2d581ed021e36540f782f31ba60b4c0ec89388b571b346ec4567801a006c07e80d503da07bc00a85ab0ace043c0848d670aaa0bcc07d45ab8a3e506a2b3c60b0c3a1bf4006801b01fa03546d18f39017a0f022b0c1ef03e210641ff450d92a21bac4d9450b917a1bac45044f18d5a10849a543fd83da07aca0f83fc89a709641218d08898707540e98986892f064466844918922125c0c1818f1c21125e2488cd902f6339a248c1930336061c668448f883200340f781eb00364aa49a54471a35e3f6c836446f83a62292233c015003607240e5843b01f506760e881d711a505560ce815488a7026ca0a42cd83da07c4166444d8c260054292904887fb33b448043c192361bac4954395919a1bac4794393923604b4462438f92020e26375891486fb1b0c179436d92aa1bb44d7436b8dd2253a19bc0bd11f10c5605e88c485ef0c749e842c78e162852162c49b1a590a2617b937b03c909f6142825f11f1068e00083fd091e0af436281a284df004400380d684bb10d49174257887603d40e3423d85fa41b2116c0bb236108ae31c9034841f0a4c1074227852640fc107c2f1201a083c15e42258ace4a142b141318d7246fa001c0b10086000a05cc0350cf2436442581312359021631a853f0171009e02980270109082e34380b309c5000e0018fb08413000c97e4207800650720b9c00302e507e600190d283cb000c97c41a380063ca20cac0030d41062600192b0827f000c92c4135800604fa092c0030ded04360019204820f000c84e40ff8006423a075c0030b6503a6001861e8047000c011409f84fa2aa201bd0490c1a138a012cff714f6074450b4005800a00942388036811b0104241405fa3160e5411b4051870621ca01bc227006e19d4012800500020ff41f883fb00a2027c144805f01d203ac0468107173e2eac5d984ad174e19147f786d3107e0d6c5cd8baf172e0b1407f410780020ff42e183f10b7a0fec2e084b3096230946498c710c8a3fbc369883f06b62fdc64782c5257a03fe19c82ad153d03ae63084b3174903a65d084b31875023600083fb07e21b8c1ae8675051201441fb808d173e2eac19d84a7020e2ea42bf8391173a0dac557408d80020fec1f886e306ba014425984ab184a31fc015810d10e202343cf857f0fea44a4607405f806e0094000809f0e5600141f883fb0e1a24d402f8fef06b6430202fc00101d21c8c6278c25187631c432981890da6017a074c00118c2307c6248ba5186a31743298057255e062463386c500bd027e0128001006e19d414280eb013e15b403483f707e2112c028813501d203fc2218723189d03a600083fb07e20d6c1fb85bd0e56170455d8ab107260494074413587e200041fd802506b60fdc2258037032a04d45584195875603fe6308c49095a03fc02091b90a46114a075c3f7004a000401b8675050a0144075802500020fc41fd835b156604d609a80e882b317043598582826b1cb42de872b0b821bf437f86450ac9049637f90c10ac90436630833b192502361fd83f70726318461d808d1929041e5da8001173e2e941fb83fb17420e4c046c24524e900de046803681ff110c62e40e9800203a460f8c2d067a2faa074d07706760cfc5f840c58002043460e8bc1055a314a01bc025000a031401b80e901fe000c5fc800107f60fc41ad93bd18a2318c1fb844b0886064453381bd013602645e58a0302122f8405890d3039503fe0628001006e0a141fb8e9707ee00f40358787014903a60008c2718c60314199833917f200f41fb81cb03421c0a01bc0c50002309c6318c5104ae0fdc0748c73006e03fc559833901d62fe207fc0c500020fc41fb83fb06b603ae2b681ca81d300046138c6318a2095c1f883fb01d637ac07440eb8002309c19d8339193a3fbc5fc4037806e32041f883f7094208946464037818a00046138c6318a2095c1f883f707f603ac01b833917f215b460890f5089630f41c8810681d701b40008c2718c6314412b83f107ee0fec1ad803d0ada02a4608901121ea30f49a78106806f00046138c6318a2095c39683f707f643d401b8c3d18c60fdc1fd8c9f072649d2062c001184e318c628825707e20fec5d6828d005603141ae8c9d067621c4559879f0fea03ac07490f508dd03a66288001184e08ac54f82a9054e03a2075cbad0002309c6318257187a015c07586cd193503160628001184e0a346318c5104ae0fc41fb81250896110c56040c587ee0fec07f90f5018a0e4a07fc001051a318c89780c5187a327c1b680fe824b2eb4640846f0952125c64640ff80020a346138c6318a2095c1fe83f7043a1b3464d82f30249031639683f707f600de2bf866d07221c3a012c005011a00940628c81006e2eb41fb8c5104164fcc08b80670002309c055815b014a090413a8bcb0012010461e82a718e6197403282c6818b00940468005006e) (ReplayFast.packedGroup 6 0x7544ce437d899613542b4436b801a00540548529014501360e8804d1179081e08080dd201e105c189827d00721864309860b0c3a06c437e837d059a15a41b584cb040d0df6305861d0dfa00340f5801b06db0cdc08c80d486d703741ea8101002a148c8dc427d83de07c413e841707fd09f606e81ef03e20ffc305861d08921bf41e0827d11f20f54462860903a214ac44c4313801a007c0d5814484fb07b40f5831281bb112c06e8417123624ac1b581ed03d609f21b5c1ed03de07c405690930d92249c80482f310e617b448b8881085e48243a6923b1239037622581ed03d603742d5825e81bb040401c81ed03e2100420b80ad06d60db406e890086db18749de83b303da07bc84986c905e60db44a881d91142026c2d9436d801a07ac00d836d08a6035419b850b03b214321b6c00d003e05141b6850d11da0ee40968e3686db07542f681ed03e20e544648ff3052210bc4398eed1102233c91d874c86d7245484989b303b2075445e809b11e50cde19b82ad05563a4219bcd8905523692080c03902020db4056841706d60df430581ed0c3a07ac37e833711f23d041548ebc86fb07b40f583c1071e4d7c1548cfd049a3a0a1b5c60b001a007c30e81eb0172426c37e836b07820e541be8e1f055238c21bec37d0552063c67e437d831e347a1b5c1eb1e823af41b58e5886db0404228436b85520e4a080c03903de07c41ff8449282a04041b5891511f21a6c485851f03b224421b5c1ed03d61b5412f41018892105c0f6861d03d6040412f83b303d607b419b825f282a184c30586810a52142a166c2cd06d90ce60f681eb13610b36375836a82031124a0a841703da07c4480891501bb424c48890090bda21cc0ea88811182456495d89028073403c20b80390202037422494150672505413882cd06f909c60f681eb04e2097a1bec1ed03d60ff448082718d9e349a06ec417080207b40f580ad01ba02e41e58271123624041c4935f03da07bc121853d04b20bec683837d12590e264a089010c2607b40f7861d03d60e2c17d846d125909c605683cb017209c41c483c103ea184c0f681ef0c3a07ac375896f07160bec49f846d85e611b4387870b19f511b60f681eb049a099c73d86c31cf90e2e0f681eb26bd09c6305861d0dfa02e40f681eb04e223e419bc46d09a63b241238d1a84e3182c30e86fd015a0f2c05c8611122a240c2ed873910e622048af890c81bb105c2e4801f001a0514056839d080207b40f58271050e0f2419b80dd0ace0e2c4798395119e176c39c831d10f21f5c91a913311c90e2e368812d0c16187437e800d00363944716850b07160a9c2ab40dd8c16187437e801f001a051430c801b1142255448d85210d5e03744a58fe30186143c4a74337803e00340a286190c1607ac00d85f3066e228448d85210d5e03744a580c31b0d17ce0f5860b0c3a1bf41ca8ebc866f182c30e86fd03d604b470e8e1b0a160e2ca0d4271882e182c056861304e20cdc2928680866f07b40f583370a7a47c2138c901122a23e444a827111810cde20b860b0c3a1bf400f800d028a07ac19b8901122a230409686eb1c390cde20b860b0c3a1bf400f800d028a07b40f585f308da142c1ca812d066d172600f800d082e05140f681eb0c12185c14385c912a223b42ff89108b9307b40f582870c3e17242d9461b81ea0bc230bc0ad073a105c200860b0c3a1bf430b83c90c42186c0ea81ed03d635647a08fcf1d7a3c04015914f0d863f4a310c95111da14344d98969025a176c18e90208c2f02b430e860b082e1bf430484170c2e187c31083371141188630d86108c3f0754460461183da07ac308461b83aa0e5230bc1ed03d6254428689110c2307d42364609924e07544624271825a176c37582710a42242a2ffc1f5025a17ce0f681eb1c2e38541278e188b9307d40bfc1ed03d605fa2d9c1d511990cde20b84490c32184c30588cd03aa25448e08521129a24b436086af0d723f2a080d00f082e00e420081010892013419b456792560e4c48e85db063a1bac810455781ba35d21c5c1d50a42143219bc60b001a007c30e81eb003603544508899066e0e2c1ea909b111e1bf4285812d1aee38741538e2e8717228430581ed0c3a07ac44a81f50dfa142c74a8eb3049e39fa19bc8a10c1618740f582810dfa22540fa850b1d790406006801b015a040406a88a1066e22541db8338866f22f48ec887d0ed2176c44c88a10c3a07ac9de86cf07660cec285833686773a6478582a71b590406056800d003e07ac0808339277a026c36781451d323c2c71a8393054e36b408992c6867302b419c81ed03d6097c3678e991da6090c7854339815a182c0f681ef0c3a240448a86fd0dd63b547868f5f0d8a0bcc7b182d311f904060f681eb02024ef412f8901059b0ee41d288c1120605ac16643379e723ae419c838a820302b4309860b0c3a1b3c1d9810101364a32080c00d003e07ac0a28337020223340ea909312a10cde0f58191119a0ce419e8eb8862b14140cfcd0f048e3b02080ce351ca20cec70d40b983da07ac9564039801a006c07e80d503da005400f81eb0ace00e40cf8da31d1e3b1c0808def0aae3c6431a85b31e5e194c1248337277a0f5484d80a5062a38b424f80b88b67003426b930f050216ae36a80ac8aaf003400a84cb237202941ea80ad0daa)) (q (ReplayFast.packedGroup 6 0x6040cb8ce0810b38c400f81ed03d64d7c0bf8ecd1d2a0904309860b0d02426424f84d9098a3c6c7968f230f9a0212080c6eb1289007e26181e1003e0e2c1c78039123e2294208819d08a60f341e98957128a081c4c3810112620a442f68eec840f0e3c01c838b0a5622920cec38b071e00e4452852b04f9007e26181e1040e007c2478038803f11bc0ce924311a6255c4c382c903da07ac1418285131a182c30e82cd12fe1bec374801f06fa50b474b8360803f003400f8333074a04cc0a68e368593490c4c3846f11a622944c6860b001a007c30e83d3128a1bf437582c905020b344bf814d19be04cc0888e2e859b1b5485442c983da07ac14381a508cd081e26181ed03d6081c01c85b3086a10049db8465258e1b3c0898286840f0784261852b131a1054080893104fa114c1e9839d079a25149dc895683c30784261843d067e081c1b681db04fa26cc080845307a6176c164850d073a0e6c17e81a2840f4944261833f02020e3c29581db080e10f44b48939040e1c2c13e8453073a0f4c166906d063a0b643f7433f83ae0ff20f0c33f0072134c2e4819d03c20f022e4c33f007203f41e0419d914a1bc40ce44d38072134a1e0c429114a10bc1b9c10112610cfe26183c1071e0a7c21186130c1607b4006801f0c3a10047f0841908960f2484d86fd03461c3c5f78c57099a30cc62c833f06e625021e0c4290b920f0421789308b931bc4269c429085a255a261c4c309a60db448244d389860e2401c44c389a6130c48885c903b222522e4c1150b65130e26192c7120916ce0f781eb100e00e2123ceb10b663bcc1238d468b6709841248d068b57263434d89748acf17348e691c689130ef424441e186da0782282c3b50735112621d82ce833f07b40f585050892067a2b0c2052595156e8db80490ad1155e2f387468a1f011484f44cf8082133c0d8875c89db1a6c27644fb89fa13cc2a585c489e30d540914227886e0a4c17882330e56108411393a10219089e210872b086e0a4c82d822685bb10ac16e446f83a211ba24dc4a9093511b62cf910085df1774177420b89f6082a16ec30105b9011e32080468883105491a433587c20cd221fc42f264d0d3e2178fe8859700041a741bb87a64c620d1c1bb0596068c1f58419059249241e043fd86da076c45b43c184fa0674080836d1149068e9a586a903de07ac15e800d0036035c05c8101059102e6006801f017245bc21981a3078102e605c88c903aa24e41c4c759276d02e69a581ef03d60af4006801b0d52035c05c838911f90b2649881db06da24e20ddc2cb059213c4236860b03da1874287827d071e0ff421f84410602076c26989b308a60f4c1e6837d0dfa14344b490091e020c740dd887287fb0b2c1c7846d0a1e09f44c683fd0a7b0fac92443fda6961a3c1fe438f88420e3a287c2cb0a560b2627882c90c32184c0f68015003603ec360830c89e311b42788421083a0df43ad836d131a25ec285c051201113c6236934b071e1a3c3ad836d131a0ff68ec887311020ff2269c9050987076c488446d88324d2c22bc435251d0c360628e0b05a23bfa167c72b27ad0b2e01c891f059623e418683011132040448b42cb8072247c1678039123e10fc2208457122e227422983cd07a6246c0f6891d063a1864309861d12461c3c360870b235e1ae477e888d05961faa22bc039123e04040eb889882ff07b40bf84571d9a092479a44578486096c77b444d822e072213ec27d0986234a224c1ed03d6141412182591a0110062b0803887fb46bc4bd43c3873e0c749f1438f8d4e4d2a1c5c38f071607869fc80fd03c2490a134c42104d10f062198560872b07b40f58d7d1b1a09146cc430da8420c34184891e8727169c990438f8bc203f4395861900361d4c23385fd0a3e138c87d438b871607bc0f5841b057a00e21c5c0fd001a006c06a84f101ad0df61be8944871307bc0f88419086a4edc1ff804da6961b3c026437d859a0db61b681d303ae14ac447436d8b4e184c30e86f102ce1c3c2268586862707c40f5831286d7182c00685dd0a5e159429383c286270d6c0a09346859f074c46242cd83b6254213ec4c303b623b2103c92705fa24e2080c1ed03de10ec30d40e78bda1d3a06ec1ed03d63a54a268f1081b322043f282cf0e9d02e604d80b8818b1ac400e82d705a63792045c797229500e621a800d003600e4045800501ba031428e852901b1037601c83f1251d022e045860b0c3a00e439586fd078232cc3ac81eb0116182c30e80390e561bf41e08c2d18ae07b4621824311f224ac002891b124e17342f6867f20464ef443983c91102456448e408b9fc200e41f8844b01ba00e41e883c5011600e430e86130e1e07b40f580e70202311c1218c30820307b40f781eb0d921b3c17981011856306c61782d30e1624ba080c1ed0486311461f870b05522472073c1ed06d6039a045c3c50115037608080dd007104061e793bc81bb013484483f10e56184c30e81f103d61c3c481870b0116327c1ae835b268e156c386408b92061874309870f0e160f444608cb50eb20754488404d83da07ac0268c51183a0924619404d83da07ac0458457184d00e601c81ef03e2106c1ff40398c16187401c810101ba09f48078417040e1bf400681eb00360db4189800d002a0e54166804d0d360df405285230a56) (ReplayFast.packedGroup 6 0x17640d1437380420dac0d185db029e26d21b5c021117200840e892c511dd068e010845b08ba4b1c8e080e1134e24ec2f786b903450d7609683b91ffd057e04c815f0126006a166c085039d09f605881b5262a00ec00d424984120722122c5ef134d068e0d1881d0a31090e90882fd1fcd089e1bb820901ba071a104c0f101da006a103c0f1248907c610f837a80f31ae43a840218a4a116422d82070b3e07c403c84e528b2494410485750aee4edc0108965124a1c2c0618f6d0fd2370a010c20700f217642d3858b08b2117c0108227025e1514411845f08ba1f9c2f782431355089e12188f48043008403cc227040e167c03c88b30b4e224409781f108b2116ca2c92510aea15dc0b788a30e163db48488e44844f081c2d3859f0b16116422f845d0a42266c46e85d5025e1514411835d133108263ac81f080f3081c2d3859f0b16089c03c820913362374166880f104a0912104c079040e169c2cf858b0412239c166880f1026116422e80bf0bb213aa104c2070b1617441048829048b092413e420988b2117440b820880f3081c2d3852503a22362010c5d103e2081c2c5845908be117491380790d1e1b8c0104227840e167c12285a7044d0916103858b0486081c2d38245029e07c213ec5d503e2081c2d3858b08b2117c2a28543025e1b8c03c88f483e309f40f8897c84b70654943873e83e309f410385a711aa167c4c0858b24a225642f7827d08b2117c22d845d04b607340708513103a20940f8425b88b61174211843b12661c2c35c919082af0dd40ab42078a3e09f422c845f08ba0dac1b9820712ee02fc27588110fce17bc4be420786e6147c1b581d106fa02fc22c845f08ba081c2f7825a86fb4b1446e437384fa0dcc29588a686e7147c1b5845908be116c22e852b115e22c416c85ef117e068c2db881d102e144427484eb0d721a3c34d80bb113e40ac44d436d8bc21d5c2fe436b8b8e17f413e836b0eae17644bb436b8bb617644d1427d8a3e09f21aec5ef0fcd09f613e852b03ae22ba0f7c6ed03dd0d4600285c486131214177427d861209f416c433fa496059c879852f0673160c189c66d06c90c2629581d7116222fc2f785d724a2228c8af81a31109094622f845d04a10b662f082d88383120c240800703810b663a985fc859b116422d807f09690b2630284e284fb169c0eb852b04f90ade020806d0149008627480210a850a0e004848484ff11ec92a427d83a62242138c6e31fc5096e96288e084a346bc2f787d08493176c22c845f0dd2150a122c1d111e9090e2ed845908be466c3749070844f07444734209817e13aa103cff109d507e604e81b483e31754097854483df151c2d8854883db081433e828c83d703540e741e585260fb419582bf201a011400d41e183c23e042528f9a83c312c42558f6e8347117422f8760833f0eac1d883a514cd067607481ca832b13fc32041898b9a46ac904417f88624afc1cb822f07f21c149e282f282e70a4417f8514827f347c1288ecc826b04649fa412584fe22d2006c00d044d000e0068002821b003415b40c9801a0322080c00d041103ae00693ac81d300340b940dd801a07e206ac00d03c902e60068194814700340c44085801a04fa030c00d026901360068124807300340864023801a03aa00fc00d01d1006e0068022802b018488a400da4a20054026800d003e09041ee4015803e07b40f5825f0daa0212006c01f001a0ef400d81ed003e07ac00a825f0482184c305928d033d006e19f800d83da007c0f5801504be0214051800d00721b3c9a5400d8036028c00681ed003e07ac00a825f010a0904309860b0c3a07c41ad835d02821bec34087550ea602744bf89870b1e16a419c40a3801a07b400f81eb002a097c04282410c26182c1f583f10802028c20e841f123e1a0404e82710a3a16aa051c3eb07e2100400dc945001a07b400f81eb002a097c12086130c161a0404e83b7033d003600a800d0036123c452401b802a00342478015001a0e2c00d841d0625006e1c5898d002a003414f81a303da007c0f5825f0c3a25141d98101076e067474d400d803e003400d8039123e03544528309017a0e5200ac0850daa007c0f681eb02fe028c8f88015013a0cfa00ac01f03d607b40bf80a323e206940d581b101720f1c10380151d160924761401581720f1c0f5801f03da05fc05191f1036206ac00a800d0482029c0f781a5040e184c30e80dd0e1e078206ec01f0c2618740f582491cb60dd438780dc840f0054006801f048207ac0f691f1014e184c30e8ec51e4a39840f78375242d07be4ae85970b2225a41b5896282ff013405c83c702fd078600f81ed03d647c47658ec503621c5c761417f92ae007c30981ed0c3a1c3c38580dd02fe3ccc1248eca82ff037400f81ed0486096c77a40dd803e07b40f58e931d6a093c74040b9803e02e4026c085003e00e420c804d010a111c20040b984821bc41eb40a3803e0c1c0d1408583c200e420c934b053e16cc00f824103da003400a81eb034605fc06e935f010a06ac051811301721b0c00e41e183c2007c0d1830706120bec1b988a483c3007c12086130c1607b40f781eb010a078410383df07ba0d4462d817f26be0e041a5868109b213141c28586840f021400f81ed03d606ac9af41e181ba007a0cec01f03da3b241228f0c832f))) (q (q (ReplayFast.packedGroup 6 0x3772176c4210e8e4e249c94231852608c4176832f007118be21086ab0ac11176149843708b90b16a1c8495058918b6540813314cd189633490f505e9067e0cf83d91e2117c605f80c3137510c62188a7c8b972c548d78b6a8a8b0a6400d42e5857e0b943a343b98772280a1a0c3e706810cd619a93dc802f08d400b436b81ea4ddc12b416f83aa0dac0b791c103b2271a218c5cb14fd0dae0b7854503e607541b584308b97270c96a8a8486d717c436c938d08de0dac0ec89c88537131414d84e282ff0f240bf4545a38205ba16fc03908bd0a6e14d82f281df03bc079801a83cb00040f24253852641542a2800104a5077e21582de82df05bc0ef81d514b9077e0ef93a703be05bc0ea8a8b152246bc44387e1110a494453984350396054443a843520121c2c53484171fc2112c522839d03e10b7e10f82de8b2f020c677416f82de165c0ea81d91379165e0b781d524a2295c2e5800f0a52165a2c6c1d9137d159e2c6856682df077c9d3816e886307644dd416f82de077c0ea9251258e0384098843088df07644e7436ba4221a6c061836a8863293c54a8463086105be0ef93b724a207cc0ef8419086a4d340e592c7089605bc10480390b320f6c106846e8c47087c6c643ad875a07c2310c42f27f91666101846e8b2f16642cb8a5a8c3f02fc944427f8bca09fa2c7c5990b2e163c5434131885e04c21aec40d06b912ee20e920c833b10e40ce445f8842117a15bc4bb056d049626b81248c3b0a4c82244cf84ea133a2e8c3cf0dfd10ce8ba8293086610642e8446588ca4b7230dc4210d4e1d1a30cc295052e138a30bc2910115184e1688ed88c2304bc59b460b810a072a238c40908e108f6202823c83bf076c0ef42438812090a304c0392009022e208831d0115077e92881de83cf10bc35c81e70e9d077e0ef81d514fa29bc2e5800f0b2e14a453d41df83e618240ef8a7d14b2292c0b98a7e8c13270c5078a190b32172c00746018e1629ba270ca2d0d3627aa14ec4e1053917fe2068ae086630a14145803f0149079614981e484c70cc49ba424b9eaa3eaa09fc13f1e223b641268d2a827f04fc131824a8be7098474a45e7a0a24b0415f430d84ce093477b425984ce096475b401d861a00722b2c5650b0d007e33e801e8863482453a437f84f642ac15e423388620e3a0f2c23303ca0ffa11fd0af047e0dfc2f3450f8526106428745e788660a4c20c83ff0d8a11920f2c32d046a07922eac233047d174616582bc8b930fe409481068b8f02dc92045b78c0e40722d9c20326651596299870e80d314bc2b28069014916c633691348acb010401e856480d301a403691e0821b041c08643858f9e0e12287d02b0a1e0afa2d5ca3f0b01156e9b984350396040405b90fa8a9340ec85885868a8f09bc9a2424f9986093c65c424b849634322a2c2c30c860af22a1c6612269011e2408645008d01de297858100ee43c2289c5eb09ba144a28cc3f525cd14563bf82c08673059c19c8ae888930a4c2244511a54e272c0968a088a0f0f4c283450d8daa33fa282d409138513ae1df940489b30b0c1608049020d131634484c3816e138a0cfc4c5033e130a269c58f163113160cf83bf076a2992261ca6f07722cb225fcb7b16761ba459b44b58b721612247c58f0b32272a23dc429085e38120f5c43b03d507860f084be88df1b4c1604467a1ea3be480f42f987a6080404982f888bf1a9c806445d86560b3a22dc06d2791116627186150c1a1c3a229c3f5269a041a223c43b039a072c0b780d486ab40dc353875504ca0fd415f9139015a0d549c943fda35e286a1d9c073003507ce92881f3087620c492481cd039603dc0b7808503b217c436c917508320a4c0ea89c113920ff41ed82cb07663f721fec4190526043410183b38d1e0af405d80d3138e494c905881083e749441d981f3258a106421a81cb1fc2112c0a8839d03b20ff2200c76307090ff60ea89bf138226f418e842b0e16429c90441f383b20ecc0ed9251141e482444588190bda173c0f9858b0be907ce96781db24a2283c90488850faa1e442e7924907ea0fac0b383fd036a06e4095839d07a6280c0c4840d063a0d0451081c303e61a9c98e43fda59e076c9288a0f2412222c40c85ed0b9e0284a0c83ed8b2e17d21efd0d121e10b8635c82e1235d0ece0ec83b3259e505c0ed924b01c249242119251141e27dc3859209075e087c44388890fc21f0c8ef83e705ce1ae450d43b3a4a24b1421a81cb02a210640ec844b073a07544e089b9137a1c2c904821f0765094e129838f01460bca1e0c4372439003e2f6800e87674cd44434397843e4cf20afc67d02be497a1cac0e108e90e3e396905a871708047ee40218042210a1c2c0210c010e06010882e85ab00843af428988761aa420e8293259a0b54194846501a6028c986828886fb03840a8910286f71bac2824373864a4d821b5c7ed24a5079605c81e484a304b41a342138426433c2ad424581c2492a0d1c6450901008601085cf08be11740ed81d9048a229c92b91c1034622144998439241209444b04245886a068e924802108be117492b88852412075492888d0804300840d18989048a074c477424580420914010836b0de225aa1b5c0210346262422f845d0e16483c44287610bb2267c01081a31312075c29188b883470dac0108373133e) (ReplayFast.packedGroup 6 0xbe40bc852315ea008457e419fa74e067c2918b3905f205e40108b40833f4e9c92893ab03d22d3c18e840b085a4d64385836d1636095c0a8819f06f10db63859359085a1884442933882730cac09c91f282bb0c740ae41e985f249441b68523045207a21b6d25127560e0c1b641e9963607a45924371958a008456742f9a74e0dc417c8af486e30dc41be8b3886e30dc45419251169e0e6c8e08b1a87371c2c216812d063a0e8c20582910c421f943ef878f0fa60de40b9835d02a22dbc37181cb07d61a921b8d25103a60dc21c1c40b0c7e08f21b8d1c106e10df60e98a6a860f0c1c17e8aac82e705cc2ec81c286e3298453b8a9306d70a442f7863286430f843b6431f8bde1ae444087bf24c61f9217cc1d314a10b9637c847882db0ed40b642dd8672492a16ac08b0042108435382d484671f5411983e885670fd4924428f8566033406380dd051d0b56925924907ea0454161428f8b4647842d890f084670a3c11942b3858616641fc83f5052a089a13fd14b02664e620f8c6d32711008604582290041067e3ef87e107d2221c14787510d6202ba010c08b00422b74172819e83d32b740cfcb11080a10a4385819f1612107c0b0924924960fcc1048b27037617bc556920f1fb608fa0cfc0c304b62ca4924924b0a5e168c1f980f101da0ce41bb80358036018413f402181160b9417c802115ce107c57684070756067c1808aa502c200d2010c2e505f20dac1d58020806b492492583f303760822010c2fd01860a4420385d90e1608f43f787f10fba4ecc1b887910f7607a4190831f0d6e1ad40e182b3055e1a6401a802105aa1e2c3cf81ff05ba43840f8436b9662107c061829105fa101c2ec842706da0e745ae91af110a1e443dd836b07d10db611e87ef110246bc5ae436b8636192217cc2e505f22bb41cf831d0806109c9d987ef20da156c57f42f985ca100c1da823d0fde22048d793c285cb1bc4045427181da026c11681b2833f41b43f7888126c9034614980d0826f0f4c0cf81370975058e20693ae82bb10348a386ed272d034612b80d1087603d40ae816306d600e486f425b844640a48a3423388420b920cfc293033d088e0998222845b04dc09e801a84471bb41e1419f85f218220b9c0c315e905b61de8ab6811705b40b9834524a21d64899808b14e62a34545822323422a42045c38901b61d648999251086a17c4111808b045a1d640cf916f2126369c1f791710222332413a855505e5067e0cf8a5f108e293a116c5f113961ba411693711bb5022e2f88a9514f2294c54c85d9085a191c8b78417029229b40999147011635bc3ca82a109dd08b631889c084474b1c395938d0bc20db20f1c3a5081d067e2ae92d5149105ce0b6819f14fa0d144e1817324a229bc8f68a850bae02fc20a8a7f22be22143c888750386466c7f9812b04e22a020b9ca4b01b649444e18a7d0182180421885e10ea60b64292913314fe29ec540825b02e611ac6dc8a590aee0dba0cfc16d068a078c11185d7045a177492891330a5e08cc29286d3033e00148af85c5110a21d4908932306fa1b8c30c8fe305de41442f3804b0582427c1c3437d83ae26ea111c22d04461d4c899422d86fa08b495b887311024944119915f033d0df611185e10ea647b416c852504b608b406d85f1004a11ac6dd437b85220bf47f543458a5605b2028c051242108fe18383bd088908ce0eb89c0845b075c4e5422383ae273a0f1c1d7138d067e0eb89c882db2a3c0b68435068a2a6c2eb837b08324edc225819f139a18d453082931526137400b8a7722be22144098875204629ac219822d08c9005e1498419047e08cc28786c5002e02e20cfc4350832112c1ce85d7087a23ac07e91c103c62a4c530879b09ba17bc21786b9235e2214443888910ea1d843f087c3204647647f986db14d61a3c34a8691004242240cf84650e1229dc523828f044607c41be82e686f72a4c528834515362a3c9288a7708c6457a1a2d3a702d907ee8ed87c5087d067e10083cf1fc200bc399942c82db1b64547816d1536175c1a2819f15362a0c1c18409060218dc52388850f2221d49f0932320461a3c3718a6b25a24c7c09591a2833f0d14547816d1536175c9288a83153629dc212829f081223ac3ad93370e160dec788819f073611141ee86e70dca1fbc12082011102470474a874b14c207ec35b86b508010d160b68a9b151e29441a28383a38229821a2c69b1506175c20487370c7221ca0b6c64b0db22a0c31e823b238229842f28a9704ca1b8c541840708421a9c0b68a7709b2110c1808a470c9a29ac18e8133068a2a4c1c187d28c9b1a9c32744d994ee0994353819f0e161bcc7a1870f22c6198436b416da382298421c8207039a072c076816d01d200e426c82c1041a080c5358a4702660c04718463d8c7a298414986cd015d18f621486a70c7a0c04523925114ee1934535864f87164c7c1fa8295019a182a326ca930ab717bc8d790a50ab518f6214840724a24c0c31e84448c971b648e08a8f14a229845498a8305fa0a4420291af110a22343c887bb0ed641b41ce83b5266e29ac20f83250bb2030c324d3410385156e38583a50c660c748e9436d8ab60db2323c9cf14c605cc54a46438cee0204661463fa7821fba31ec7ef0c73220431bd1af152518d62ae8a928c67103477646318e16)) (q (ReplayFast.packedGroup 6 0x17b492580e1249208a421182490e9a221444488750ece1cdc27085170d72144c4fd403581ce08ec01a40238b4614bc0b3858321e619b4395905909be008c23c943f06720f8c0e783eb0aad00d60b390f30b4614bc2c1872b0bca15e4126936902720ce403980b7006909360b390f30b4614bc2c185e50e5615e4336870f0c2a138c05b924a83f3039c030d24b01e203b403081670b4607e419f4249946e28040988a3281cf08ec07381db258a08c65b6924b0452038458c813116e5039e11d85cf03b64b14114823124a20934118824f01ce2bc41248ad681cf11ec8a5878f1102039c12b8b4d0c2e2c5a12bc6b909a5093e5b58b4b15de0dac58a424d8bda17d4127883b162a093456b424f8bea079c41d8b6b15e209363c8914a84930914098423b8a46076c0ec800f24a24b141148a0f13ca280c4fb8621110a0ff2007c5cf001e092411d92ce84930ccc8e08084847f06f46e8423b866608c611480848287101411f400f866602148e0833304620214928844702de07540a1800f03b22702118c41706660f4484b8084845b50e416284950936124a113c43b26ee071a107c20f04b24d4a107cf350be6347a106c03f2825081e9a8830d27d63cd20f8c54526e907a62b285828287162c09081d9091d0486297814281ff0e04090832281eb0a4417d922281d3026c901408583b602140f480f501d24b1458340e9a6c603a45859209111620642e780af0b522c5c07f8b1281eb02140ed81e901ea07644f940f5a6c603d20f4c08503d207c40ea8a5483e305bc9d3908903aa297c5318a570b9a4824445881901fe147452d41e9810a076c0ea8a5881eb07644fb40f38c1e4e72042c0f5258a07a407a808503b6148c599924b01e62cd207ac0f503d307640f4808503b64b1450141eb817e02f457241e9810a062a0cbd3732895062e0ea858c825305441d6408583b6021409493630315013e066820d009d062e07480af0b16173c2f681e7001e2d32094c08503b64d8c0f981d90b9e2794148842f14361ae48d7888911161f0c40c80ff142e492c07090c905ce274410e83d326d5044e1d8920681ff17ac1f640f58a4605ba042c16f0a4603d40b780850bd6173c0ec91af111620642fa848f05ca14c2042c16f0bd6173c0ec91af110a222c43a881903aa273c20a87350dc6466c4e580850be903d60ec81d5139103ce0708130809f011c02740e988720c9492683c702ca4d84103827081bf162c057c079027a01e40b38095036900ee01d90c4810b11e42984075849e09341338d92804346140da401380961212006c52300421084395800d00260a4c05780f508760ca410782f1261a033401c807503d5004e9d3801280bf274c0cb8e0d0316334a009c2270042003407981790842004c37a86a704ca08ec1a685b9009a017c06f83f50586031c04281290491037e16780df052a021206fc1290412073a02fcaa301be4d5415f404d819a4b7a009c22701e605e4010800d0d4e50cc02683dd00261cf41a6805f041a2a8c0068021069a108407483f50586031c0429233049103a601082cf052a182a02fc021001a03cc0bc84210e560afc160835b0c32033409385c4802703cc010822702f2003402683dd0d4e10848d3820d00260d7c1f983f9064e0b0c10480c70599004e006802101e605e411392ff286607a402683dd0d4e469c10680ff0842051c06f8013046e072c1fa82c3045a39740c181c902263402026c00d01e605e401084210e560c9421c92d326220a5402f804d03e2083427880e9101219bc1c841f1801a10e401084210e564b4c14a86a7058203340748115038d017e395842125a60a5421c832528661a9c30d85b903e2083407481cf01e217241a9805f072107c616091a9019a07c2116c21f03a62b12113c0210c9a00320f8c0df039507a60e98b1a81ff074c5a7400da74e07a4010845f04d201140068293084202bc07a843b08921af41788263046218bc07f41e9a4a207a458d8b39169e103401086a7063a10ac07983a30e162dd42f786b90ea222143ea823302c64f620f4c1d301e7148c079415d87ea0fe41e6839081e70084210834506aa00841a280f30d4e10840ae80cd00f1057616082c3041a0fd414a80dd039503ce010834501a20572006c00d01e6117416f415d80421a9c0f4815d033e0a541fa83f9068a10841bb822703e2001c01c41e9804205742f2861b047607a41a286a708420a3a0aec22d017607a49d5815d04ae2d045848b3116862d142ec8407235e17bc26e8885110e1e443b08765038614e429d920684af0b545ad825b171908b61a280210d4e10840f8c2b3058507a63788344833f1794176415d969e2de49d5815d167101e692581610411008629193a700f22bd40e9807915fa067c1a2817300422bd20b9c755242901e69d3819f045a2dbc0f481f10dea2de49288b4f085a1c2c208812f02e61e3c44091c116362dd42f7807883e308b40cf81e916de49445a7842d0e16104412b8173025e07c212bc78f11024d643a641e9845a067c20f834503d22d3c3858161249208a492583f3163603841048b7505220d3c0dd82fb06e108b60e9819f083e0d1401081e916b60eac1168229164908b6214840505220bf411e87ef063e2e2a0f4c325249a059410383c701da08b40f441f183e22de20f4c1b301364e1a0cfd3a7033e) (q (ReplayFast.packedGroup 6 0xd0a097c12f0721137e0e8837c892f07441c0448983a20d0a183c53f060d1166278848f09a60c04197443787860bc497d8452881b103414880bd0fca1e3c8a342f785ee0544a2c43bd8ba612221d7c59502250d3e0e8808a865b0f840e9837c864b15f422c85c48643190428a41138762044a170c5a7015d08ee29589e4845f1ba42e9886a82271c2c21686e9022647f4190886883df1e543c987bd0fae08ea0ddc2111c1e125a029c05300b237fa0afc49b05aa491c26f415d88324c5a098c523011503de07b813107560b7c26c41318db203dc09881d703dd04c607b8131077a0cbc192839d0886493495d931b01c2087426982e1062104c60eb80f78a7a0fa407b833b075e1bc421940f78a7a0fa407b850d0262123c0dd82e506aa491c01a41318a7a08a41f440f78a7a0fa41ce8131014710dc117816527aa4e940ae832d01ee48740af80a2826314f41f4848f069e0e3c00582e5085e123c1aa8235017a0a4409887c105c600d21a7c1bb249a052c98d835501c21c14172823505220d3c01a454588aa123a29ec17909ef494427b453b891e101c12085ef241e221444688750ed6111418084d305260a24113930b0d1e1a9c8ec82f88a73075c19d4531875e10ca28bc2e5043e10ca289c40923f50c1e25687f7105a11ba007c00f060d0036007800c8117003c04542c7801e0b1a1d3c00f074d143e0078abe8a1b003c9d544f7801e4cda1ddc00f077513c600792e289df003c98044e1801e259a26fc00f14a113660078a1489a7003c4ff44bb801e2b7224dc00f14c112560078b2a8927003c5c7448f801e287a23dc00f171511e60078a3088df003c2ce4463801e2c4222ec00f1661114e0078b5a8897003c5ab4433801e2d3a218c00f16c1108e0078b848823003c51c440f801e2e32202c00f152d10060078b5e87ff003c5bc43fd801e2ca21f6c00f17290fa60078a8287c7003c4c243e1801e2df21e1c00f16dd0ede0078b68876b003c57343a1801e2d021cdc00f14150e5e0078a6a8723003c5a2438f801e2ce21c1c00f168d0e060078a7686fb003c54d4379801e2a221bbc00f13dd0dce0078aec86e3003c582436d801e2bfa1afc00f15f90d560078af4868b003c5804343801e291a1a0c00f15590cfe0078aa48677003c5624339801e2b5219ac00f159d0cbe00789da8657003c5654329801e2e4a193c00f17210c8e0078b5c863f003c5684311801e28d2186c00f13990be60078a3c85e3003c59242ed801e2c9a172c00f16350b560078a928573003c5c442b3801e2e02102c00f145106760078b3e8317003c59140b9a7961b1c30e80f701720b04101819c81af1a8c9e940b9a79602e415c861d016208bc06b93bb24d503be00781d30115035e08a861c8173187405893cb052610dc05c82bf0ac2011405180d7065e03ba05cc6a301710626007852b16f904361f591ba8047003c0eb8b1a8017003c18881bb057a494416f822900161a3c35382cf081a176c375873910e622048af8189164d002e925800b04520b9401180110a7a0432011c3110016492c0dd822905ca494407e80dd0036024c039818b08420b5484f900b05660afc102802327521c04299858885ab062c21084530585062e16f870b057a1d6c167818b0dd616dc86182d51e810b9607e801885bf003c0eb8b4e857b003c9f8400b801e080c04c800b249606ec188924902ce0fac1fa82bd057e010c13e86a70b461d6c55f86ff03aa0b560888d58859f003c9d141bb883a49241f981bb07ea03f4925838b26264012162c33b05520aac6bf428fa44246ba125c28f04950abe38b8f2a8497092c7aa8f5b0e363f0a147c6e310663d547d687211eb909fe0078af526fe2df2138c5010fd1096600792f4849b003c57a91eb167107ce0f98235801e4bca118c00f15ea4df450f416d801e05b459c83b7158907ce0078a1f13de0bf44ff41ef801e282c1da8a1e83cf079c56986eb1569079e37486ed1571079600792e316362d3c5ba83971589076e00793be83b32d94589855d16c5075600793fa83171d6c6ad81111e8506261d293c08113127c04441318f760cd2042c291069d00d65ba800f826200d404281d503b2494400789c10312062a042c0350262075423793a7259d00d601a808503e503563aa80d382e6076a065c4370526106481583ff01a6032c19580d50baa006a05cc293086e0e3c0518293086e0e3c80f823503ca02e415f41dba76a44e41fa825882df102c0fa831d074209fa09fc62d025a1842098c52302de0216294808481a3143409f4085806a0344962808503b6173c2f68b1316ca079c0308b66810b00d4068813103b6148c9628061249617b40708084826300d429180d1006a09340ed85cf274e17b41278b670bea20e441d8881104a172c118813303dd021613881310ace0212098cb1916e604c45b6427196ee2c740988b7083df11ac0f740d9885e0362133c3b5070509962e9920084af10e412b40e987a603a207ac42b01e9098e2c7938484b70214584425988424f3212bc3c706e5093e2d1833e849b0344042424984924db41558a2284933ab427b8f2683f3102c0fa81f882d705ac7fa423b86820aba0fcc3a1068506ce0dc81b30b5a053209cc0c313c5039e2af814c806b4b140ec823b01ce07e401a85cf001e17fc0b390f30e0a168c29785830916) (ReplayFast.packedGroup 6 0x50340bf40df826605dc378812b01be067e2d382d8826704cc0cf92510255067e00680de8267075c10240df81be10f4012840703ae28ac099824f144d04ce8cf88731102067a06fc52b01be074c1bc40df85720eac06f819d00c2108c099826481bf1c2c1d580610572108c06f822e833f457c512417f833e3f140bf8fd6833f067c388871d1f75067e7e387131f5d05fe38b8fb882ef074c04585231fed05ce0f589e082c73c546f18249252a3c9a05fc0bf017a2bea0aec4910115053e1088185037504ce0ce8133084504be097839702661012097c12d025d050e0a883ae825704ac295844a825704ac5a4844b14220744538825d16b210d43ac83890a3e113c8548aeb16a62cbc9098b548257075c5084129890a22ac2414123944e16544e2411f941e2874510811f140503de006875a81ab4024439888124a20bb48af846281a7045c88140cba3d20432027c45d0a160c8a00bd2510196005c36c804f091e0964163920f110a21d480492b7073610440a08167036d032e928801701960f5c197848f09b2109420380f7058e09649078023110a223443a876b23b211140a1868f08b20ddc14482268197494400b848f058e096490786d9110a0f4c43a839b2012034a00bc435002e032c80a83768197048c1cd80cb0bb6408c375887310f222043eb825922b2136406a832f068e04b4962830c81ab0354269825902ee05fa065c01724320be200bc123073610d481b82f90bb6408c375887310f222043eb812906ee10649da825901aa456426984d90526094c00b815d057600040654129825213641ae81f9061a0f54197412987920f2c19782510619048e844812b082e425c027825909b24564442887523b21a3c20a85db0e6a1b8c8cd8411111a10b40958129082e048c1b191a906360fec1bb852f0fd6484415182a5054211e427c8d7c82470f3c8ec868f082a176c39a86e323361044094843500020b2c091829906ee46dc908847927624e0a095c43509a610bc06a888711121f843e18fdf073a0f441e283cf061a1364163832f043e0eb48ef815107ce073c07083110d720b9a094cfdf04b204ac1e883c5079e0d4c18684d9058e013c197842d0e9a176c20a88850f2221d40e191d901761a3c0d7837706120ab4155851d040a02ac2cb4123a6520d249c040d5a35e0c42060c5a7036901e63858432808b10242098354804704a402780790046022c0a781d707d1008e03c804f01a6088c06080d5009e03f403c80d304460304011845908be09a413793c7008a427c21d81f08047034c027853901a6013c03c822300460e9c07e80c10d4e048c160845f02c6470c11c83d71e163c0c273843682470e9c353842104de4f1c0918269057e08dc14a93bb07ae0c52091c3a70d4e470c02282b5024608640cf86070c06053438783d71c523c3c7818f0d0a82076a0b1c3d71b31030601180fd01824e9c118816301b603640ea850323663f4410a8cba8183008c19f8335274e03020b1c3a101820ed2011c17301fa0b7c01186a70e16058c113c2932616089a011c0fd01b6036407e82310a720b7c114924b004648b4311422381a601e4111804e810302046944223829e079616f870b03ae08a40f241f583ae0ffa0edc70b080107560eb835482df0b7c385816383ae021206cc0fd05ed034e03c804f03ae4f7c16f870b0452021203cc04f02520df496282ce809f034c0b7875b01a605bc17c812906fa03641148061092a0ca42f783e1249602bc03c80e10b5202541bd83710a46013a06cc0d302de0f8417c843102520df41c181db08060c74114849500c20fb419481630bde075406c87d282df034c09492c506f9034e094800d061a088c3aa80d3001a0c340b9800d06ee053c23c841b0eaa13641cd840b06124f7c19781f502de10442f292310e861a3c371921b0fb21ef491e938d09a5088e00684d902520c34247842501ee0b1c2038259241e22343b58445044608a40f94223801a123c26c82c7080e03dc2128259241e22143ea86a705620e6c18e82230466179420842b18d4e003424784d9058e101c07b842504b2483c446876b088a0ac472f832f0a760c42158c00d2866104435382590dc60d3439384490b2211642838204825304a4158800d02f21b6212cc5ef062108c612c823085ef02fc184835e81e303c499242b1825205e4196412985621d54218842d0e160dac19485ef0e9a221c3f0812905ee0e0a094c431085a1c2c19485ef0e9a221c3f084351fc20ce48e09459025212521b5c17909be0be2158c2b1086205e418b838309be4edc17c837106520dac8e084948563106c8c041f7882607dc34b82b085d30fe41744235887649242a240e38de21152042c03505ca0794071800b06aa08d404245618c4a12722a6d04720910b160c18cdc849b05242a6913e84270ed490883a083df0b149bc40c1857a075c272829f01fa036c2b080c10676093411885d903de04cc1ff8565042646cc7e885ad0c860eda2b2c0fd01820a7c126823109ca036c6be41ef881607bc0e1456181fa03da184c0bd018611e2177c2ef0611157e32b915a8abb074c4fb455b83a62872177c2ef00963f8a2abc0c313d90d6e1e7835a822728ac5088113144d007e33d801e8aab459c2fe453f8dfe05242888a0d1c6d1456214842f05c90e46040839089e31c2c225439180fe))))) (q (q (q (ReplayFast.packedGroup 6 0x8bc743806b0a0235f40c183430a42042c4dc406b84863a340198cef045e3a1c045877902f901061218e8d006633bc11282928067090c74680411d0a00cc73a84cf05323a1a019c2431d1a00cc72d85750aee3a2474982171d0e41bc3888e90806706140198e87099a15640358e168067090c74682171d1215cc0368e9302b635f40c285371d2a00cc313820b002a1b4c3d68e8f0ff6139c23b418584d216ba035c4fb02f6022a020c191073a090c74680411d0e085c744829b21ea097a020c26d03220e7412180410542396c0c2825f00d6148c052425f84be0a141a142a189fa13cc26690fa84db090c746808b05363a2410b8e870ef209b214dc18504ff15d472d4191873a090c746827f011606140c88e5b1c2e1de42b68e87050a0a6610b8293a1ea3a2213fce8d0a4202ac142806b21ea02947448041042e3a1a136c1911c2d09ae7428e171d220d8419e83b5017a148c00b42698bf63a52132c7fb046505f60be8e1684b315cc74942438daa3a52001ce170006396a0dbc1d30116023c0db823f8a4a093a0dbc1d301161bc40eb81b7142628bc95b88731102457c51641b783a6022c170808f836e4944229847b047e023c207423f83ae005c110c1d300c2022a0dbc221092606dc12942218442075c4f442218a560d7a0fbc29105c504ee277813b067506ae1fe91af064d058623191af064504ee2778530823b0fd41f2810c820f12d48ee40ffa3ba03d62dc84b521a2160a069c0410906032e2ee811c815f16ec2fe409d9e2e3c7c10a8f24812b3c5410d8f12811f45a495b4085834a003c22681c9010a14949874085834a11340e5843b26e6072201cc3f507d6032a007d251010a005c00781a501a5003e1eb8161010a005c04e80af0416021400b8095011e003c20e810700720b0c0078085002e023c01c81ab0da21b4c11f8e4e801f021400b91c1010a005c04e80af073a01ec970800f08660d54172851705f6082c13587b70f7e03d40ef80e10d620034064c75b0039003e0d280af010a005c04e808f07ae0e7403d8429001e04ec07f80c88277003425d84950bb6144c34d852305e103fe007821f0852008c20484450fe61ee4105826a81930ccc00684e108620dcc2318409077a0a441058445048610043f787f10fe6114c09d87bb10ea1ee406481f71fe64764136826b0dca0ab434982210fca03fc6bd4085a58a03f4129825900f20212131c0fd046909660d2836e84a7075c00b40af83624b141eb833b015e10f429c801684a33c0473983751fad021e24f80868477127c33c4239893e11ba119c49f08e508c624f915c804b12bc012422f89620092116c4ad0049089e2c88024844b12ac01242238952009210dc4a7004908662528024842f128c012421589420092108c48d0049083e2598024841719dc012420584760d520e1c1c3154107e63f4832080bb01742af4189831228820f8c0b7053507ae31d8012801f003c25d8301067d0786878852f0b55076e2c9802483b3136c28d918480ff01fc012407181fa01c49b181d704fd075697683d883870c2c56c41bb877e0ee20dbd1ed001905760da815c8333082c27180b7023504be9279048824300340384001800241443bf84f320b103e60cc802481ab035424a40e58876411c2a6836526ad00ee01d851d004900ee28f803a810303940408d8305523702040c2a705563a9a01dc0230e62470400b803b08ea03e424f843b0376048482590f508ce0d94336812f258a02041e783910912489433b81b70385020630180f307b6020414385e30a5e086c86380490ad50486090812fa382005c1148454824306ec01191c1002e00ec24f843b025e40441e78391091248940db8677088e072c0e185b70aee443c09082631a7d070e36a8d4a825f0e749628731093e02042f1849f0e62020400b812f0b1606dc8bc86eb03a20e5a0ddc0230e6200ec23a80f9093e470421d81d9037616dc9f980ab014a44dc0e18041079e020486181d483b303e48e0843b06ca15341fc83ef27e643e40559137056e070c1ad80f301020756297830e8387470436c41bb804600ec23a80f9238210ec0dd80170b4211520ddc49f0376404494841bb8e620e7424f85a10102029489b85e308fe04bc81c858b0dc645e40dbc0170e16125a01dc43b249200ec28f91c1002e13dc9c08497074a0ec41cb412f8a5e47842c093db0449020613185af0dfe0524287812f1c9500ee23a80f9093e470421d851f002e008c39881b70d9a1b54369803b0eb64e048ba909707de153417982170a02431c14681ef25de0dcc19f866f0e16020201dc1b70da61b3428f8475093e008c39891c108761d6c9c09175212e00ec1f782f3140a07bc1b68373273e0ed20dbc51f2382005c11480ad08a906be0e989e4833b13ac282418b804a0784828820e8107020c012417f83a60d0a051c3cd014505de116802480e31cc4011807121121b62038c41f0e5605dc1e3843925a649340b280b500e20ba407d41778e62008a095c46b0049044e05b83b281bf166c012c11301be0edc0958a17004a08a428f81d88257037c089852b076d048e28f808a8227044c962837903a2081400682b90bb647040c59251056610d40e58151025613c40f1915f033a221c7f087e1075a0caa089c51f243e4b1404581d104ba10d40e5815124a214ac09181128267) (ReplayFast.packedGroup 6 0x34cc1168d46835b06b47b9820f1ef906b611780251f4d06460c88d3b1a820854699419183223dcc1118f6a8323009410c8f8e8293056c7be413f827e052425f8e36830f0eac8aa41858c0a11f4271417b830a063c0bd8ce8830b0b147094133a09604cc8244181843234aa0bed1a50ad105c636686cb040e44bc0c5415b845a08547cb414d9e363c8c10c8d1e810309241118080826336d410a8dc68247345410c8f14813b088c10a8d10812b027404a8217045a3c72071c52d01b305c406c81230a52149428e814d002e14e407182630a2e04c2071c0e3002d0536292852904a5023e04783c281b31494294851d029a05c403880d90e62008c36c80a124f20f340ad924c80e3005c03886d881b3053428e85250a52005c06c80db02e2048c3ad8da682e314942948170829b14a4292814d02e3147400b92c5069d05360a685250a521b620adc16500324dcc0d9414d8a521494005801682630f0c01a81fb05c9048e28e85290a4a005c014834e824300a407e86d90052074409141138f0a1b2c17a40d583b60352088c06b1b7d0416012820f1b6903d66a6822d1a6903560958d2e816732f465f8215198102c60588df71bf6085c70040b1816237d41168dfc8163085410d8df8812335146a6821b1a7902260358dc71b7e08546da406b80d636cc10b8dbc80d7086c1168db080cb50341254057997e085c65e402181660082014c0290b4e00a4032822901fa492c9b9806700ae1494053405780520194035806d0726059c11486f12496019c2a480fd003249241fb937300aa147c09a92c5014200cc07f86d5050a0d6402b808906160c1456d408995e60bfc58c4057821e089c02b406d87a60212035c02902ce492c11480fd003249241fb937300aa019428f8135258a0b640a68393010a01ac13d803301fe1bfc369806d021e075c25f82271b9501b637f80bf03ae12fc57983371ba90196014822901fa0194044806d07a649240b3924b07ee06d49b9801900aa0532044c5a7005101b603280290de208a407e851f00da1d644e883d7083a49240b3924b07ea502c9b9939a80db00a429285fd0b720b72032c0290b4e409a02ec111021e330202bcdcf1b5100ce2d3924902ce492c9b9801907d60fd41fb803307a601540a681b504fa28ea02ac5dd0a5e478408985c4806749241fb83f52496059c2d393ed072606e400d8087014202dc80280f5049e039a014c22900524b1407e800b08b100b606a825a805308a407e92c503e5008627a84e28007000c0148281004100a606f8021010a04c405540218042088c36a8f228007198c00184b9093a008401286d51e35000e001828100431b5468f4003848209dc36a802501be000c78d8ecd031a1e1436586d11b4e37c401387710ede413c3fa81fd00ba3cda001c0031d1601946778021041e0222010c02900ca33bc0018e8b03360082014c06519de000c745805500ae016472d8e751d1200a4742905d1d1a1c5c090402980ca33bc02c8e8900aa396c0018e8b0e360482010ce9500421b54746402180ca000c74586750e461c5c7428e93004200a40018e8b0e3a3a4438b8e930e463a14010857f1cb63a540328cef096e3a1c01686270162024470b877106ae1fec0b8883504663a3c29b84e524e61bfc6be80430066003400b81050932021c6ef40338086149c9e3814c8043000c74587171d261c74748867500ca33bc74484db004201b40194029848200a2090c57f1d2502c60c08306810f02c422380fa80cb000c745808709ae3a340c28121048209d473a808709823a2403284d71d1a132c74386270ca208ec0ad88488243021c03581210116135c74680031d1605f438b8e93071a061c72d417d810e01ac090808b09ae3a340018e8b0e3a0f6c74883570326385a090c51d010f000c74580871d12086c044c2431d19021e24e80031d16198c3368e8d0e2e3a4a03ec603093901ae0508084805340c48f8402180063a2c11180290482021c0358e8700f6000c745812100fa3a348f8871d0a36410c0108e9080fb01ac2648e86805301ac7438059091601ec0bc800309923a34090865100fa076470b802902fa022203ec06b00fa3a1a0c2c7231d0904860bc805900d63a1c043803300fb3a440018e8b0e3a01f2019c0031d1619140198537047220ac83582310ca201f2019c6dd006640d2043c06b1d0e000c7458e930e2e01f62648e8c80d7000c245807b08d2090c26d403382421c02001c2431d1a00cc26a84bd098e33bc7448e870ca20164313806b000605e442880908007090c746803309aa33bc2638e87097a3a2402c806b00fa00b43288003010e05f63b7815ba0d608c203ec02d0c4e0244045877109ca0992001c03309aa33bc0858105031e060c6be80031bbd01b628d808a80d700cc26a8cef00d601f428e85a9011501ae019852904d2005a020c0fb00de5162019c26900d63a1c02084ff0a020b046be803304863a340368e89044a33bc0d881ad20de09aa036c04100d63a1c27e84f3099a06fa035c03304863a34117821719de3a240d8806c808300cc0208cef0362090c746806b1d0e085c744806d8ae6461a035c033008233bc0d88e8504863a34837871f1d2101061218e8d044a08bc7448e87250e3a441218e8d0e220962019c2431d1a00cc67782251d1209fc019824300820a1c8f88e8d19de)) (q (ReplayFast.packedGroup 6 0xbc0078039258a045c00980d90da601341cc91028073003c20c92c5005e0464009811d202a49441ed400f8a5600bc08b91c1002600340278039001e05b43ad802d1e22184c6f94039809e004c291808b005e046408b91c10a56036402c803f073200e40e3405985821b1c3698164809f00bc08b804f26b60fd40e6404f809e00bc00980d901e202a2027c02f022e492a017c523009e00bc02c92510116018403180d90106087c105852b064610648c086b90d9a1b546a4406381b2148c027802f0116020c68686d504163412030c52b2382013c01780d90a46022c041801324a20eec0e9851707ba340202cc52b23820034016804f083a01640689181086a1b4c02680f708c9016629591c10a4600bc0a5808a805f14ac962800d0eb600ba027d1c1002614ac2918335063e0d0426e8059258a0cec213804e80b3148c2958013066a0c7c26e91c1068210bc35c881f01c205fc963833a805f470429592c5001a148c14f808f0026036428a9251004604ec2ec841500b205c401782ed005a118c26e820b22be1c2c4428887102621d43b2919f23b23fcc39483fd0d1e1b8c2c5814102f900be06c802f21ea081c3c280c880b30c7c1a0805389ba013e35c8245103d00be06c818b0da21b2c0179051031a0b02017c14d04720c0406b402ba0a205da009c0130d9a4edc29580d900261b1c01584f70a46022c14f808f0d9a090400680fd01be074c01a83e307c217bc92891c101e210cc03c916322d645f47d28f4300b618ac372821106321a441c2402b8a56026c00986cb00560a2c1e6802301d21b34006806123821bfc287802d22c6059c128804e8057036487a809b00261b2c36686c70a56148c01585a302ee05ac82882c1019a031c41f80dd0b6e161a015c00d0cd643d404d81f9238243f43608605052e1bec1c58114802700ac0098097017a14ac006875b005e148c06c839d00a6094c01a82390d720b9405c81370a19014e0f680d920a220fc12a828c8057004c04b80bd0a5600343ad802f0a46036408d802b1a56014c0fc90510b4602440c6825480a7347c69e8241053e036407e81011a6a06a410b8ceb1a9a018c13b9293046100ae29580d90a4600bc05e800d0eb6025c009811b04820a7c01580590432014c11780e280b3090407e814d01da3dbc93782251dc209dc7c0402b8a560364291802f017a00343ad80970026046c120829f01fa07e40158f511e46168c9378f951dce083c13b816e80570364111802b0b463d62015c05901b2088c112852320a205e412080fd0b463cb47d78eaf24de1b4413b802b1df5046e7d08d550466088c7c38fb50b4607e2009c0970a5602f4006875b0a460364045818103a6046c92880791f0e35547ea818f0b6e004c72b41818a5602f4291808b012e00343ad802f01b208cc08dc1d32382035e01a86b905c9025e29580bd001a1d6c291802f01b2026c08b8119012e022c27b80d7090a037c08d800d0eb6074c92891c100f200d417281c90d7215dc7ea411b9ef63d647ca821705023eba08ac50f03f9040606c81631ef605dc0298d4481db3d440c08f4a817b4b1c20c91810da6045407682c104060402017c52b001a036487a80bd023600bc901828b0f0a0bd400e802c82cb00740a5402f8236036487a816525d608043688785147e00bc0e74165a4a20594295800d07b24704016852b01b2001408d80bd21ea003429180c90f0a0d9436b82870c1a0664101824f041217a49b74165817a4eda08dc0bd01b214ac08b8119023610641bf80ac8237158404b90f5001a0324016900507ea0a5416640bd8a56003436980bd02320b04086827b202a1d6a05ec0d921ea1b541438203017a059408d80c70201059620c811508ae05920b7c0e31a99059620c82c301ef0a5408040bd8a5603da029c29f0482036410c822f004a02f4295800d0a461b4436a80530f0a43d417a801d005a03a41c5808b2156052e0e982e480a71b54368829f0482036410c822f004a02f403d852b01fa08cc7918f9f24de3b9c13b82731ea242b41608ea90a7a0454029802a81c703f47e08f351f3649bc87a8ef6817b036407e86cd0d963ebc79a8f9b0aea15cc87a8ef91cde3f1c77b8e07002a0b448a240a382560fb434d834480e30bc409583fc80171b64038801703ea494400b800b0a72075c15e802900460b7c1d3831d046a110417285170fa61efc21f80348017005c0eb82bd00160d5405e91470f1e1efc05182df085a0c7411a840d05c9028e0eb800b06aa00a4051803503ee0b92038c0170db2075c014825707a601c421c814b263605949a7870505ca00d410e933c80e3038c038803b0db205bc00b42578db2005c0f2c6f103c9038e36c801700160964071825684b3005c36c800b03c9038e14480e284a7110c0a6410382c63dec0818d44849717ec0a44243945a28cc23889fa847713cc02585512849056e13c82f2829308ec0ad814904363daa11dcf731f4e085c7c742399f0e08ce7d082191aa907f60fe8d5884633b9c10c8d0c83fb3e2410c8fa282c7058c11180251edd058e69e82151a69040e10c8f94805700ac3d081028247048c78e40038006058c6cf41fb8bf20d420f9c0130aa206163018185002241220ecc1d903e6086c1128d4083e734ec1078f8e83b3351c7d382231f2d06ce6a98f9f04323e120d8c1ad1a82) (ReplayFast.packedGroup 6 0x1dd489180271c92380c025807106c9044607a81018186022a07ac09709e615bc1a840d78cea06b404e8f8480bf017c7be8d33044a3daa02fc05f045e085c69d407d80fa49fa02cc0bd01221fa2014c0590051032e04e81b280bf3e5c10c8d46802f005c51f805e8143120c04240598142088c02c40a19a26086c68b409999960b5c6a14093817a14bc1a8408f812e0024026c00521190116022804d1f5e08bc7bd4085810a3e6c7b7822f1a7902160428217044a34d2042cd4d04323e0203ec009248101b60e989d480d307240e580730876200c0df405383b604ac029406583a200fa029cedd05a63dd2014cf251a2a089478e400f801e00a2012c08f1e2e3c940128d16807b07442ae4033817a01a2007c00f1ea608547a4400f8916085c08b400b8152002c01e80a10132030c242848300fa003a014c0d71e9d002e005803d0142021486880a90186040403281a501ee09ec036839d001a03d4050809324a2026406e86d30dfe111c9258033010e00a401a811f141a0924029822705fa27f2014c02900a6032c85e4065818603d405080dd00c903d605080c30a5e03d40d083de810b002c061803d0142025401481670186160c2dc80a30016030c01e80a1012a024c04c800d0da60524223924b0066021c01a82ab0221002e01e80a10daa059c005403d807a021406193ed2495035e7a2822d1e9900f6042811b007a035a08dc00d01b2029a08cc119042a08b472041199c7a086c71c41179e8e086c7a241158a5e03d2065c0bf0dda05ca032c49d21a20192007d1e10a5e0684065400b801e002a083c1fb00150416125800a8183030400540ff81fe002a080d237001503de083800a8197032c00540d381a6002a07ad17b0015015602a800a806700cc00540af815e002a078c555001503be094800a81d30bbc00540e3849a002a070c3890015037616c800a81af0e4c00540d188da002a066d13300150326849800a818f167c00540c38b4e002a05ec5dd001502e63ac800a8153147c00540a38bfa002a04ec5fb0015026e2fc800a812f17dc00540918bbe002a047c08f1e2a08bc68a408f841e08b468840798cc643d41b282f480e3180c2434063824200fc061803480c3064c0c78d408077002c2e185c10b7a00b42fe80d903f500b600585a50009008e26d8176802f048c00b809d1e25005e091809d004a344a005c00b001a005a005c00b03a24b1401d400b88aa03f4005802303ca3f64127402383ae0e3c07e9251004610cc39885db046a00b202cc20f1e3d00b60f1802c807749441c0802305aa00ec9cf8396807700ec22a82d5086a49441c0808b1fc20a241a1849b043e0c0c99d403ba4a2022c01d815e80a73cfc1578f3080a33ddc7c982171f55013e6e58105198d013610780251f01011607a8d44807f00fc9288a12807f0134503804501160e8c18e803f143204b400b825d23ce28ca026c03f1432005c8448a13008a022c12e8a3328b205441d7921f145d011601f92c5143100fe0268a07002e4944509839f007e28cc0e9808b2492492c0b385a7045201141f583f507ee4dcc00c80550fb628ba01fd25114260134503803f13f608a4077404d802e074c045819f1466074c04586f114260eac0db829f008b08a40e18242807f005c13391ed13d100e616080358072279401a803f137601144f68017045227ac4ef91af110a1d4c43a92b713e1011600b803f047e26ea01fc039035d00d600b8035226627b201ac03913ca00d44f89407233e21cc440925113c6457c4f540358072279401a80170bc2477201cc03f007227c201fc03f13da4944962945913c6050c4dd403fa43e005a01cc25d002d00d60e989ba805f27ac4f48017246e279401786b90452187a017c9e909ba1bc409c8425005e207c1ca861e805f17bc2128407235e207c44380e1030e0eac38587e103920b44982400f8b4e03fa006c52b00a600d40078523005e003407e8221040900d6295800d2382148c01c8035078601441724039805e148c110400da38200e4006852b001e00fc1b684bb09ba10ac026403f8a5600e400683670046484443d881710e622042eb8fe50b6a456201cc00d0a56003c92885d900460c8c1b984dd205d00368e0852b0a4611ec00782f1001a4944229400da35e22243e1888510ea1ae4006849306be18840ef8213265a0cd2017c52b0a46003c9288023005e0d7c207847b08264704022402fa382036400785230a564944011802f007210b401f84bb00e2013a01fc03f09ba013635c881f01c24b1a01fc327007e0db2022c28f05e100fe095804e8073148c01c803f011500be191802f06e500e68e08038805f100422985d3025600ba01cd2510a56003c07e80530a460364022803903a6081201cc039242204ac02c404585e20d7c1e1845308f60bf41d48470807f470401f40398bae1a6c01c403f8a56003c0068053008a148c06c803f24a201342eb80a302561cdc02cd0170355014e9288022807f494401f404f818613b201fc04d0bae00fa026c0450a2a0bc41af83c308a611ec2f782fd030d00fe28a80390d360db402984ba8073011428a873710e621ec43f8881102e1dac0b091f709d20bb401a836d0b6a1d34148823d06d21faa017d2110d360baa015d0f50055004e0488d4520be058a007c00f002649448e080f1046d003e00784192302))) (q (q (ReplayFast.packedGroup 6 0x364001800d001600cc014800f000b494405480d9017a024c06891e10b860012007c64103f21fa400080490556043c01a400ba4a2000c054808b01b200340118069012a02ac2a3806501be0224087819d0ab6003c095827b04ea3a7c7b8800b019e1b1c02940138012037400b80030152022c06c800d0d961b5405185b9017a4944008858301e205d4330822b0b6e1c3c34086e1003e07140168013024a0a0489b815b2806006a016c1970025007e05180bd01160e1c00980a50502083400d401181b228fc3c281c8801300b404b8009002243ec0e44011812e0364004809d005a005c001800d0032007c008819726e649fc0df80848023025c0168010803f025c004802d0022036404e80170012006436b8ef90006025c1a880a9001a065c9b980a10a96021200cc00301b2025c1a88535005a02a4045800d0d961b4400c801f018e15c4928836f07ba4dcc0a3814e803f14cc008801f0d1a0a7428c40198006065c008d0fb06dd002602185bf012e027400b80a901b2000c0068019039211d42ba80510012496c83186c1011e004430180a5090a0212004c00d01b202a400b809d0032014423a800301161b5c9208009002202940264051801a005c00181cd087206741fa838708ea0724054808b01b21b2c368804d0a8e43340d384d103de00d42d980aa809b02740068d1f199e355416b803c803316fc00180b70986131492086150c0a183436b83650d02006407d92e700de10e4a17401989861a2c262843b03e20f040ad8277033a34aa00bc0a901b2003405c80ad258e10d422883ef07e2005c00c804f016e130c26292e72482181430692390dae09dc3404019807e10d405c845107e20fbc16d80e101b64e9c96380ad0006022c05180af0b7202f4071851100324dcc072804d0156034c14085d1141a0464028404d99b232dc0ed8556803300fc045944b090632dc06a8556802f10d405c845107e20fbc16d934d0152003407080db258e516405680030116036402686cb147e417491c80fb032e00649b980b7028a44ec0278017021e02ca027c03128b1013621a80b908a20fc41f782db0152003407080db258e516405680d90006013404b857500b6013c055819704ea07c487d404f809e015c661405b886a02e422883f1258e5164054803100fa131436b404f821e03e2026c0db0116028c05785b9017a038c0268049017e076c02e8d14809b065c06980e5012a043c0444049998633045cb821b045a32fc0038cbc8087000c054834e80670234017c0c70065006e00d81d10375006e37f813f03ba14fa005c2c10035000e054800301b2002c0619067011a059c0da401b849200d2005c0d9049d00162db82830649000e06180dd00c2000ca0680d924a2030c0b3924b06ca07a2001c00301860364005802501b2002c00280010da6036400180c30089001606c80c30006002c01190f501520184006868f005e492c77c836500e61b5c306809b0172130c002936f020e15ec06081b90086013c03a80490036039c05a83d306964c2c21d89d0809304f4024828703cd010e0218086805f1a3c15580bb001a043c01a810d2491002e00180a901860364006800b091601ac3698105012a016c0b38229249604d40339373009a072c08680a7055600ba026c48b009901ae06180d900d5000e06c80c30daa000c035c16701fd000e06180d90daa040c06180d9001a1b5436586d10152018487a8785209a28fc03c826f01ee03040dc809f28020f441e982c113a2000a030c0c3017a14bc2b180d924a201842a181e080c3030c06c806901ba0182034c115001a4784230802280c3030c08a8141017a14bc2b180f301b24944824801102d201dc054815921860b242bc405f83121a6c102405b8916043c08480b1026a01360358130809715d40344037806e08641128e3c806f336c10b8cd6804f39a4672822f1cc500562ba808480030004013803703b2017c00a80a90201005604b8179031e012c3bc855909e600541a8404b9c9a08947214037800200dc0658190806f02a401b4039810200d201bc04b0002009c01b818d001a414408580810071012e0a9809d0002009c2a98037831a37041118dc9013a3762013c027000206440ec818d175e00dc66281bd19b900de11d81ea8063025c87d4027813a354a00ec0970906120400486050ae2013200ac04b024d00060008469002a06c404e8d53045e02747df40158daa005407e866306ca412c0aa80a904dd0056000800d019a198c1b290f501521b2c01f8113025600744fe40018152000400a80071efa1b547c2400780e203bc0048007209200dc30184810a9e03a200acc9918ea18ec07540018cea009c6998baf002a35040188d4f1fde337406b809109e6018487a805b1a0e00042e282470af6055c67440d78c8a068c2428009000e00dc2a74061812213cc2bc4031802a1c746a040158aea00543bc817b02010056063877f19ee18a42ba8ce90ae6016c2b78baf0cea142466290f50062341c12380150f5a413c0ff83330e22353c883812e804f035c03080270aea03d43bc817a80c3035c1078027191e02a4030807183e6419a030c0611c91009e1078111191e00047568261004e02f429785c509e606142428009000e00da013c1c121ea3bac1388dc9191e024427985c50af215ec02d8e6d06ea00543d887b30f1a) (ReplayFast.packedGroup 4 0x1405c8316800b003406c80a90012003c01d8003011601fc03d8011000e1b4c005802320a2001413880470071002e00180a901160024008807b001a036401d800f000e43d436980010016037403f803f24a207540e9805e800f01ec0518045017a000c045807f20a2001c02c80470c8200e2008c0d90152002403d86d50022028c05e905f0205002e00680d9015200240078003011601fc041807b019201b400580a3017a50a402280110205002e004807b0152036436a800a801f037401d80d9000602a4045800900fe003400780a3015e038c05e86ff0a2228340cd8e4a801f036400180a90116002403f808300f6003405c86d5001e002c036400fa4a20f62005c28d00560a2a004c00901ba02a406c800b002e15ec0ba857f001e41241c3860d0025005e01d80a901b2000c00681c906de4194189819726e601542c2812702b9003e00580d90152002406e857b02ea15fc824860d001e004e2618107012604ca007c00b01b205d4824860d015200ec00392510026002400b8003001a07341fa800f005e033404980250da6008402482c300c5003e0e683f308ea0364824800f015200ec00390f50026002406e80170006022c006940d003602ac22d8331041a0f6200dc02501be026401e400f81b23be4a1b916a8017004c00480170152)) (q (ReplayFast.packedGroup 3 0x7249b98013000a036405480c70b12120c2df800e8027001404b803b001a012a008c6d1001610ec002809d01520364004807b032a003c2e380150391003e002800301b2025c01d800900f602a4045800d06a243ec0df81c926e6060c0c78127006e009a005c0a9039a002c2e38005039600ec018400b801600140e581cd013a00ec05486d7098a00c2005c0d9000a072c2ba934d039a001c04e80030152022c004807f00f600343658019098602dc302860d0d1603ec34082f3078209dc27580c720be03b2003c005013a00ec054800d015a51649638435009e114426284c3016e0fbc34380410dae417491c4005801e) (q (ReplayFast.packedGroup 2 0x2403f843909d610ec009809d00f61b2c00780c720bd003e076823920ba031401e4001801610ec1f58013000e001404b809d001a02a406c80030116002403f803f00f607249b9909f001e1b4489d80012066043401a805f029a0bf401e400f801610ec21c8005013a003c8b180c700221b5a007c00d0876) (ReplayFast.packedGroup 1 0x26001404e80d9001201ec00180850002001405480d9018e0072001c00b000207140068005000602a4045800701b2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31709 : (runProg 6 (evenMask 217) (s31709,get4 s31709 0) p31709).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H4_R1.H2 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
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
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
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
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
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
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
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
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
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
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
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
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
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
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h14 h16 h60 h63 h64 h78 h79 h80 h88 h103 h104 h107 h120 h124 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u29 := Z1466
  have u93 := Z1467
  have u40 := (R u104 Z2030 104)
  have u43 := (R u107 Z2189 107)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u109 (R u107 (R u79 Z2421 79) 107) 109)
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have good : Claims4 f s31709 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3641,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z920,Z4824,Z920,Z920⟩,⟨Z1500,Z6228,Z1500,Z1500⟩,⟨(R u49 Z2505 49),Z7152,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z160,Z3880,Z160,Z160⟩,⟨Z1035,Z5005,Z1035,Z1035⟩,⟨Z1759,Z6580,Z1759,Z1759⟩,⟨(R Z2678 u124 124),Z7499,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u16 Z355 16),Z4262,(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1206,Z5489,Z1206,Z1206⟩,⟨(R u104 Z1963 104),Z6807,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R Z2996 u124 124),(R Z7631 u64 64),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z569,Z4527,Z569,Z569⟩,⟨Z1390,(R Z5763 u103 103),Z1390,Z1390⟩,⟨(R (R u107 Z2236 107) u111 111),Z6949,(R (R u107 Z2236 107) u111 111),(R (R u107 Z2236 107) u111 111)⟩,⟨Z3382,(R Z7758 u64 64),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3688,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z943,Z4857,Z943,Z943⟩,⟨(R u93 Z1535 93),Z6364,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨Z2522,Z7216,Z2522,Z2522⟩⟩,⟨⟨Z187,Z3998,Z187,Z187⟩,⟨Z1099,Z5316,Z1099,Z1099⟩,⟨Z1820,(R Z6672 u64 64),Z1820,Z1820⟩,⟨(R u120 Z2764 120),(R Z7530 u64 64),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R u1 Z420 1),Z4328,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u29 Z1267 29),Z5544,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u104 Z2071 104),Z6829,(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R u60 Z3068 60),(R Z7655 u88 88),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨Z593,Z4604,Z593,Z593⟩,⟨Z1415,Z5980,Z1415,Z1415⟩,⟨(R u107 Z2270 107),(R Z6976 u88 88),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3489,(R Z7793 u64 64),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3765,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z989,Z4941,Z989,Z989⟩,⟨(R u16 Z1620 16),Z6436,(R u16 Z1620 16),(R u16 Z1620 16)⟩,⟨(R u113 Z2554 113),Z7259,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z263,Z4058,Z263,Z263⟩,⟨(R Z1144 u88 88),Z5363,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u104 Z1851 104),Z6724,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R (R Z2839 u103 103) u127 127),(R Z7567 u88 88),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z501,Z4422,Z501,Z501⟩,⟨Z1328,Z5620,Z1328,Z1328⟩,⟨Z2156,Z6864,Z2156,Z2156⟩,⟨Z3206,(R (R Z7686 u64 64) u88 88),Z3206,Z3206⟩⟩,⟨⟨(R u16 (R u14 Z686 14) 16),Z4739,(R u16 (R u14 Z686 14) 16),(R u16 (R u14 Z686 14) 16)⟩,⟨(R u60 Z1433 60),(R Z6056 u88 88),(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u109 Z2323 109),Z7004,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3538,(R Z7839 u64 64),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3823,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1005,Z4974,Z1005,Z1005⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6508,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2603 113),(R Z7337 u88 88),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z300,(R Z4091 u103 103),Z300,Z300⟩,⟨Z1171,Z5432,Z1171,Z1171⟩,⟨(R u109 Z1917 109),(R Z6767 u88 88),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u113 Z2934 113),(R Z7596 u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u107 Z542 107),(R Z4483 u103 103),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1357,Z5700,Z1357,Z1357⟩,⟨Z2182,Z6891,Z2182,Z2182⟩,⟨Z3323,Z7725,Z3323,Z3323⟩⟩,⟨⟨(R u16 Z797 16),Z4800,(R u16 Z797 16),(R u16 Z797 16)⟩,⟨(R u29 Z1469 29),Z6148,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2358 109),(R Z7095 u88 88),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3647,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z924,Z4831,Z924,Z924⟩,⟨(R u29 Z1504 29),Z6252,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2509 113),Z7165,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z165,Z3884,Z165,Z165⟩,⟨Z1039,Z5016,Z1039,Z1039⟩,⟨Z1763,Z6596,Z1763,Z1763⟩,⟨(R u113 Z2719 113),(R Z7503 u88 88),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u16 Z361 16),Z4276,(R u16 Z361 16),(R u16 Z361 16)⟩,⟨Z1213,Z5516,Z1213,Z1213⟩,⟨Z1968,Z6815,Z1968,Z1968⟩,⟨(R u63 (R u60 Z3004 60) 63),(R Z7637 u88 88),(R u63 (R u60 Z3004 60) 63),(R u63 (R u60 Z3004 60) 63)⟩⟩,⟨⟨Z573,Z4535,Z573,Z573⟩,⟨Z1394,Z5781,Z1394,Z1394⟩,⟨(R (R u107 Z2241 107) u111 111),Z6956,(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,⟨Z3422,(R Z7767 u64 64),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3712,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z959,Z4863,Z959,Z959⟩,⟨(R u63 (R u29 Z1557 29) 63),Z6384,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u49 Z2526 49),(R Z7227 u88 88),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z191,Z4008,Z191,Z191⟩,⟨Z1108,Z5329,Z1108,Z1108⟩,⟨Z1827,(R Z6688 u64 64),Z1827,Z1827⟩,⟨(R u120 Z2776 120),(R Z7538 u64 64),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R Z455 u77 77),Z4352,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u93 Z1287 93),Z5567,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u120 (R u104 Z2075 104) 120),Z6837,(R u120 (R u104 Z2075 104) 120),(R u120 (R u104 Z2075 104) 120)⟩,⟨(R (R u60 Z3077 60) u64 64),(R Z7669 u88 88),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨Z601,(R Z4632 u103 103),Z601,Z601⟩,⟨Z1419,Z5996,Z1419,Z1419⟩,⟨(R u107 Z2277 107),Z6985,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3496,Z7819,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3793,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z993,Z4952,Z993,Z993⟩,⟨Z1645,(R Z6452 u88 88),Z1645,Z1645⟩,⟨(R u113 Z2558 113),Z7273,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z277,Z4066,Z277,Z277⟩,⟨Z1148,Z5375,Z1148,Z1148⟩,⟨(R u104 Z1856 104),(R Z6730 u64 64),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u120 Z2871 120),(R Z7575 u88 88),(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨(R Z508 u78 78),Z4432,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1335,Z5653,Z1335,Z1335⟩,⟨Z2162,Z6870,Z2162,Z2162⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7691,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R (R u79 (R Z772 u77 77) 79) u80 80) u111 111),(R Z4743 u103 103),(R (R (R u79 (R Z772 u77 77) 79) u80 80) u111 111),(R (R (R u79 (R Z772 u77 77) 79) u80 80) u111 111)⟩,⟨Z1444,Z6076,Z1444,Z1444⟩,⟨(R u45 Z2330 45),Z7017,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3546,Z7844,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3858,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1009,Z4982,Z1009,Z1009⟩,⟨Z1712,Z6524,Z1712,Z1712⟩,⟨(R u113 Z2613 113),Z7364,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z323,Z4096,Z323,Z323⟩,⟨Z1186,Z5441,Z1186,Z1186⟩,⟨(R Z1945 u40 40),Z6774,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u60 Z2958 60),Z7612,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R u107 Z547 107),Z4494,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1364,Z5712,Z1364,Z1364⟩,⟨Z2186,Z6897,Z2186,Z2186⟩,⟨Z3337,Z7735,Z3337,Z3337⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4804,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),Z6172,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨(R Z2381 u78 78),(R Z7109 u88 88),(R Z2381 u78 78),(R Z2381 u78 78)⟩,Z3595⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3671,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z928,Z4839,Z928,Z928⟩,⟨(R u29 (R u14 Z1508 14) 29),Z6272,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u113 Z2513 113),Z7181,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z173,Z3975,Z173,Z173⟩,⟨(R u29 Z1044 29),Z5027,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1788,Z6640,Z1788,Z1788⟩,⟨Z2742,(R Z7509 u88 88),Z2742,Z2742⟩⟩,⟨⟨(R u16 Z370 16),Z4294,(R u16 Z370 16),(R u16 Z370 16)⟩,⟨(R Z1223 u56 56),Z5527,(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨(R Z1998 u40 40),(R Z6819 u88 88),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u60 Z3054 60),(R (R Z7642 u64 64) u88 88),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R u16 Z577 16),Z4556,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1407,(R Z5818 u103 103),Z1407,Z1407⟩,⟨(R u60 Z2256 60),Z6962,(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨Z3452,Z7778,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3735,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z968,Z4871,Z968,Z968⟩,⟨(R u93 Z1580 93),(R Z6400 u64 64),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2530 49),(R (R Z7237 u64 64) u88 88),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4019 u103 103),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1117,Z5341,Z1117,Z1117⟩,⟨Z1834,Z6704,Z1834,Z1834⟩,⟨Z2787,Z7552,Z2787,Z2787⟩⟩,⟨⟨Z475,Z4378,Z475,Z475⟩,⟨Z1304,Z5593,Z1304,Z1304⟩,⟨(R u109 Z2116 109),Z6842,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z3158,(R Z7675 u88 88),Z3158,Z3158⟩⟩,⟨⟨Z611,Z4668,Z611,Z611⟩,⟨(R u60 Z1423 60),Z6016,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u45 Z2298 45),Z6992,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3503,Z7825,Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z88,Z3800,Z88,Z88⟩,⟨Z997,Z4961,Z997,Z997⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z6472 u88 88),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u49 Z2578 49),Z7284,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z289,Z4075,Z289,Z289⟩,⟨Z1154,(R Z5392 u103 103),Z1154,Z1154⟩,⟨Z1860,Z6748,Z1860,Z1860⟩,⟨(R u120 (R u104 Z2878 104) 120),Z7582,(R u120 (R u104 Z2878 104) 120),(R u120 (R u104 Z2878 104) 120)⟩⟩,⟨⟨Z512,Z4450,Z512,Z512⟩,⟨Z1345,Z5661,Z1345,Z1345⟩,⟨Z2171,Z6876,Z2171,Z2171⟩,⟨(R u63 (R Z3237 u61 61) 63),(R Z7704 u64 64),(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨(R u16 (R u14 Z788 14) 16),Z4784,(R u16 (R u14 Z788 14) 16),(R u16 (R u14 Z788 14) 16)⟩,⟨Z1451,Z6092,Z1451,Z1451⟩,⟨(R u45 Z2334 45),(R Z7026 u64 64),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3559,(R Z7848 u64 64),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3868,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1018,Z4992,Z1018,Z1018⟩,⟨Z1734,Z6544,Z1734,Z1734⟩,⟨(R u113 Z2617 113),Z7390,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u79 Z331 79),Z4104,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R Z1195 u88 88),(R Z5456 u103 103),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R Z1950 u40 40),Z6795,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨Z2978,(R Z7617 u64 64),Z2978,Z2978⟩⟩,⟨⟨(R u107 Z554 107),Z4508,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1375,Z5723,Z1375,Z1375⟩,⟨(R u107 Z2219 107),Z6906,(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨Z3352,Z7748,Z3352,Z3352⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4811,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1488 93),Z6192,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2435,(R (R Z7117 u64 64) u88 88),Z2435,Z2435⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3677,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z933,Z4850,Z933,Z933⟩,⟨(R u93 Z1528 93),(R Z6292 u64 64),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2517 113),Z7209,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z181,Z3990,Z181,Z181⟩,⟨(R u93 Z1082 93),Z5040,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u107 Z1800 107),Z6656,(R u107 Z1800 107),(R u107 Z1800 107)⟩,⟨Z2753,Z7517,Z2753,Z2753⟩⟩,⟨⟨(R u104 Z392 104),Z4315,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨(R Z1227 u56 56),Z5535,(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨Z2003,(R Z6824 u88 88),Z2003,Z2003⟩,⟨(R u60 Z3061 60),(R Z7647 u88 88),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R u16 Z582 16),(R Z4591 u103 103),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1411,Z5960,Z1411,Z1411⟩,⟨(R u60 Z2261 60),(R Z6971 u88 88),(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨Z3458,Z7785,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3758,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z984,Z4884,Z984,Z984⟩,⟨(R u93 (R u79 Z1591 79) 93),Z6416,(R u93 (R u79 Z1591 79) 93),(R u93 (R u79 Z1591 79) 93)⟩,⟨(R u113 Z2550 113),Z7248,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z244 u77 77),Z4031,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1138,Z5350,Z1138,Z1138⟩,⟨Z1847,Z6718,Z1847,Z1847⟩,⟨(R u63 Z2807 63),Z7558,(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨Z489,Z4402,Z489,Z489⟩,⟨Z1321,Z5603,Z1321,Z1321⟩,⟨Z2140,Z6850,Z2140,Z2140⟩,⟨(R Z3183 u61 61),(R Z7679 u88 88),(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩,⟨⟨(R Z616 u80 80),Z4735,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u60 Z1429 60),Z6036,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u109 Z2314 109),Z6999,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3512,(R Z7831 u64 64),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3817,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1001,Z4968,Z1001,Z1001⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6488 u88 88),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2589 49),(R Z7291 u64 64),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z296,Z4083,Z296,Z296⟩,⟨Z1161,Z5422,Z1161,Z1161⟩,⟨Z1864,Z6757,Z1864,Z1864⟩,⟨(R u49 Z2895 49),(R Z7587 u64 64),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R (R Z537 u15 15) u43 43),Z4471,(R (R Z537 u15 15) u43 43),(R (R Z537 u15 15) u43 43)⟩,⟨Z1353,Z5670,Z1353,Z1353⟩,⟨Z2177,(R Z6882 u64 64),Z2177,Z2177⟩,⟨(R u120 Z3310 120),(R Z7717 u64 64),(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩,⟨⟨(R u16 (R u14 Z792 14) 16),(R Z4791 u103 103),(R u16 (R u14 Z792 14) 16),(R u16 (R u14 Z792 14) 16)⟩,⟨(R Z1462 u124 124),(R Z6124 u88 88),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u45 (R u14 Z2338 14) 45),(R Z7030 u64 64),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,Z3568⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3876,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1025,Z5000,Z1025,Z1025⟩,⟨Z1749,Z6560,Z1749,Z1749⟩,⟨(R Z2651 u56 56),Z7494,(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨(R u79 Z343 79),Z4254,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R Z1199 u88 88),(R Z5465 u103 103),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1957,Z6803,Z1957,Z1957⟩,⟨Z2991,Z7625,Z2991,Z2991⟩⟩,⟨⟨Z565,Z4520,Z565,Z565⟩,⟨Z1383,Z5733,Z1383,Z1383⟩,⟨(R u107 Z2229 107),(R Z6916 u64 64),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z3372,Z7752,Z3372,Z3372⟩⟩,⟨⟨Z904,Z4816,Z904,Z904⟩,⟨(R u93 Z1493 93),Z6212,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u104 Z2475 104),Z7131,(R u104 Z2475 104),(R u104 Z2475 104)⟩,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3642,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z921,Z4827,Z921,Z921⟩,⟨(R u29 Z1501 29),(R Z6232 u64 64),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2506 113),Z7153,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z161,Z3881,Z161,Z161⟩,⟨(R Z1036 u88 88),Z5007,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1760,Z6584,Z1760,Z1760⟩,⟨(R u49 Z2682 49),(R Z7500 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z356,Z4266,Z356,Z356⟩,⟨Z1207,Z5492,Z1207,Z1207⟩,⟨(R u104 Z1965 104),Z6811,(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R Z2998 u124 124),(R Z7633 u88 88),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u16 Z570 16),Z4528,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨Z1391,(R Z5766 u103 103),Z1391,Z1391⟩,⟨(R (R u107 Z2237 107) u111 111),Z6950,(R (R u107 Z2237 107) u111 111),(R (R u107 Z2237 107) u111 111)⟩,⟨Z3385,Z7761,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3707,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z954,Z4859,Z954,Z954⟩,⟨Z1553,Z6368,Z1553,Z1553⟩,⟨(R u49 Z2523 49),Z7220,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z188,Z4003,Z188,Z188⟩,⟨Z1102,Z5317,Z1102,Z1102⟩,⟨Z1821,Z6676,Z1821,Z1821⟩,⟨(R u120 Z2773 120),Z7532,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R u1 Z421 1),(R Z4338 u103 103),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1278,Z5546,Z1278,Z1278⟩,⟨(R u120 (R u104 Z2072 104) 120),Z6830,(R u120 (R u104 Z2072 104) 120),(R u120 (R u104 Z2072 104) 120)⟩,⟨(R u60 Z3072 60),(R (R Z7659 u64 64) u88 88),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨Z594,Z4615,Z594,Z594⟩,⟨Z1416,(R Z5984 u88 88),Z1416,Z1416⟩,⟨(R u107 Z2272 107),(R Z6977 u88 88),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3491,(R Z7795 u64 64),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3767,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z990,Z4942,Z990,Z990⟩,⟨(R u16 Z1623 16),Z6440,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u113 Z2555 113),Z7260,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u14 Z267 14),Z4060,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R Z1145 u88 88),Z5366,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1853,Z6725,Z1853,Z1853⟩,⟨(R u120 Z2867 120),(R Z7571 u88 88),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z505,Z4424,Z505,Z505⟩,⟨Z1329,(R Z5627 u103 103),Z1329,Z1329⟩,⟨Z2157,Z6865,Z2157,Z2157⟩,⟨Z3207,(R (R Z7687 u64 64) u88 88),Z3207,Z3207⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),Z4740,(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨Z1434,Z6060,Z1434,Z1434⟩,⟨(R u109 Z2325 109),Z7007,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3540,Z7840,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3825,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1006,Z4977,Z1006,Z1006⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6512,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2604 113),Z7353,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z310,(R Z4092 u103 103),Z310,Z310⟩,⟨Z1172,Z5433,Z1172,Z1172⟩,⟨(R Z1920 u103 103),Z6768,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2946,Z7598,Z2946,Z2946⟩⟩,⟨⟨(R u79 Z543 79),Z4486,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1358,Z5708,Z1358,Z1358⟩,⟨Z2183,Z6892,Z2183,Z2183⟩,⟨Z3328,Z7727,Z3328,Z3328⟩⟩,⟨⟨(R u16 (R Z802 u15 15) 16),Z4801,(R u16 (R Z802 u15 15) 16),(R u16 (R Z802 u15 15) 16)⟩,⟨(R u29 Z1473 29),Z6156,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2360 109),Z7100,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3585⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3649,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z925,Z4833,Z925,Z925⟩,⟨(R u29 Z1505 29),Z6256,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2510 113),(R Z7169 u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z166,Z3885,Z166,Z166⟩,⟨(R Z1040 u88 88),(R Z5021 u103 103),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1765,(R Z6600 u64 64),Z1765,Z1765⟩,⟨(R u113 Z2726 113),(R Z7505 u88 88),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u16 Z364 16),Z4278,(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1215,Z5521,Z1215,Z1215⟩,⟨Z1969,Z6816,Z1969,Z1969⟩,⟨(R u63 (R u60 Z3006 60) 63),(R Z7638 u88 88),(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨Z574,Z4536,Z574,Z574⟩,⟨Z1395,(R Z5791 u103 103),Z1395,Z1395⟩,⟨Z2242,(R Z6958 u64 64),Z2242,Z2242⟩,⟨Z3424,(R Z7768 u64 64),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3725,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z960,Z4866,Z960,Z960⟩,⟨(R u29 Z1564 29),Z6388,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2527 49),(R Z7231 u88 88),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z192,Z4010,Z192,Z192⟩,⟨Z1111,Z5330,Z1111,Z1111⟩,⟨Z1828,Z6692,Z1828,Z1828⟩,⟨Z2778,Z7546,Z2778,Z2778⟩⟩,⟨⟨Z459,Z4362,Z459,Z459⟩,⟨(R u93 Z1292 93),Z5579,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u120 (R u104 Z2076 104) 120),(R Z6838 u64 64),(R u120 (R u104 Z2076 104) 120),(R u120 (R u104 Z2076 104) 120)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7670 u88 88),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z605,(R Z4643 u103 103),Z605,Z605⟩,⟨(R u60 Z1420 60),Z6004,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2281,Z6986,Z2281,Z2281⟩,⟨Z3498,Z7820,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3794,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z994,Z4955,Z994,Z994⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z6456 u88 88),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨Z2575,Z7275,Z2575,Z2575⟩⟩,⟨⟨Z283,Z4068,Z283,Z283⟩,⟨Z1149,Z5377,Z1149,Z1149⟩,⟨(R u104 Z1857 104),Z6741,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u120 (R u104 Z2872 104) 120),(R Z7576 u88 88),(R u120 (R u104 Z2872 104) 120),(R u120 (R u104 Z2872 104) 120)⟩⟩,⟨⟨Z509,Z4434,Z509,Z509⟩,⟨Z1336,Z5654,Z1336,Z1336⟩,⟨Z2164,Z6872,Z2164,Z2164⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z7696 u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R (R u79 (R Z773 u77 77) 79) u80 80) u111 111),Z4744,(R (R (R u79 (R Z773 u77 77) 79) u80 80) u111 111),(R (R (R u79 (R Z773 u77 77) 79) u80 80) u111 111)⟩,⟨Z1445,Z6080,Z1445,Z1445⟩,⟨(R u45 Z2331 45),Z7019,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3547,(R Z7845 u64 64),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3860,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1014,Z4986,Z1014,Z1014⟩,⟨Z1723,Z6528,Z1723,Z1723⟩,⟨(R u113 Z2614 113),Z7377,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z325 u15 15),Z4101,(R Z325 u15 15),(R Z325 u15 15)⟩,⟨Z1187,Z5444,Z1187,Z1187⟩,⟨(R Z1946 u40 40),(R Z6778 u64 64),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u60 Z2959 60),Z7613,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R u107 Z548 107),Z4495,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1368,(R Z5717 u103 103),Z1368,Z1368⟩,⟨Z2187,(R Z6900 u64 64),Z2187,Z2187⟩,⟨Z3339,Z7736,Z3339,Z3339⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4805 u103 103),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1484 93),Z6180,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2384 45),(R Z7111 u88 88),(R u45 Z2384 45),(R u45 Z2384 45)⟩,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3672,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z930,Z4840,Z930,Z930⟩,⟨(R u29 Z1509 29),Z6276,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2514 113),Z7183,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z175,Z3976,Z175,Z175⟩,⟨(R u93 Z1070 93),(R Z5031 u103 103),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1789 u43 43),Z6644,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2743,(R Z7510 u88 88),Z2743,Z2743⟩⟩,⟨⟨Z380,Z4296,Z380,Z380⟩,⟨(R Z1224 u56 56),Z5532,(R Z1224 u56 56),(R Z1224 u56 56)⟩,⟨(R Z1999 u40 40),(R Z6820 u88 88),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u60 Z3055 60),(R Z7643 u88 88),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨(R u16 Z578 16),Z4564,(R u16 Z578 16),(R u16 Z578 16)⟩,⟨Z1408,(R Z5830 u103 103),Z1408,Z1408⟩,⟨Z2257,Z6965,Z2257,Z2257⟩,⟨Z3454,Z7779,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3738,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z979,Z4874,Z979,Z979⟩,⟨(R u93 Z1581 93),(R Z6404 u88 88),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2531 49),Z7238,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u65 Z227 65),Z4023,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1119,Z5342,Z1119,Z1119⟩,⟨Z1838,(R Z6708 u64 64),Z1838,Z1838⟩,⟨(R u63 Z2801 63),Z7554,(R u63 Z2801 63),(R u63 Z2801 63)⟩⟩,⟨⟨(R u14 Z478 14),Z4379,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨Z1307,Z5599,Z1307,Z1307⟩,⟨(R u109 (R u107 Z2121 107) 109),Z6843,(R u109 (R u107 Z2121 107) 109),(R u109 (R u107 Z2121 107) 109)⟩,⟨(R (R Z3179 u61 61) u64 64),(R Z7676 u88 88),(R (R Z3179 u61 61) u64 64),(R (R Z3179 u61 61) u64 64)⟩⟩,⟨⟨(R Z612 u80 80),Z4702,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1424,Z6020,Z1424,Z1424⟩,⟨(R u45 Z2299 45),Z6994,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3505,(R Z7826 u64 64),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3811,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z998,Z4964,Z998,Z998⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z6476 u88 88),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u49 Z2579 49),Z7285,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z292,Z4078,Z292,Z292⟩,⟨Z1155,Z5401,Z1155,Z1155⟩,⟨(R u104 Z1861 104),(R Z6752 u88 88),(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨(R u120 (R u104 Z2880 104) 120),Z7583,(R u120 (R u104 Z2880 104) 120),(R u120 (R u104 Z2880 104) 120)⟩⟩,⟨⟨(R Z533 u15 15),Z4452,(R Z533 u15 15),(R Z533 u15 15)⟩,⟨Z1347,Z5663,Z1347,Z1347⟩,⟨Z2173,(R Z6877 u64 64),Z2173,Z2173⟩,⟨(R u120 Z3304 120),Z7712,(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩,⟨⟨(R u16 (R u14 Z789 14) 16),Z4785,(R u16 (R u14 Z789 14) 16),(R u16 (R u14 Z789 14) 16)⟩,⟨Z1453,Z6096,Z1453,Z1453⟩,⟨(R u45 Z2335 45),Z7027,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3563,(R Z7850 u64 64),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3873,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1019,Z4993,Z1019,Z1019⟩,⟨Z1735,Z6548,Z1735,Z1735⟩,⟨Z2626,(R Z7396 u64 64),Z2626,Z2626⟩⟩,⟨⟨Z332,Z4114,Z332,Z332⟩,⟨(R Z1196 u88 88),Z5457,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u104 Z1951 104),Z6799,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨Z2979,Z7618,Z2979,Z2979⟩⟩,⟨⟨(R u79 Z555 79),Z4516,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1378,(R Z5725 u103 103),Z1378,Z1378⟩,⟨(R u107 Z2223 107),Z6908,(R u107 Z2223 107),(R u107 Z2223 107)⟩,⟨Z3353,Z7749,Z3353,Z3353⟩⟩,⟨⟨Z883,Z4813,Z883,Z883⟩,⟨(R u93 Z1489 93),Z6196,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u16 Z2442 16),(R Z7127 u64 64),(R u16 Z2442 16),(R u16 Z2442 16)⟩,Z3617⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3679,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z934,(R Z4851 u103 103),Z934,Z934⟩,⟨(R u93 Z1530 93),Z6352,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2518 113),Z7210,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z184,Z3991,Z184,Z184⟩,⟨(R u93 Z1083 93),Z5049,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u107 Z1811 107),Z6660,(R u107 Z1811 107),(R u107 Z1811 107)⟩,⟨Z2754,Z7519,Z2754,Z2754⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4318,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1254,Z5537,Z1254,Z1254⟩,⟨(R u104 Z2067 104),(R Z6826 u88 88),(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨(R u60 Z3062 60),(R (R Z7651 u64 64) u88 88),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨(R u16 Z583 16),Z4595,(R u16 Z583 16),(R u16 Z583 16)⟩,⟨Z1412,Z5964,Z1412,Z1412⟩,⟨(R u60 Z2262 60),(R Z6972 u88 88),(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨Z3470,(R Z7786 u64 64),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3759,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z985,Z4887,Z985,Z985⟩,⟨(R u93 (R u79 Z1593 79) 93),Z6424,(R u93 (R u79 Z1593 79) 93),(R u93 (R u79 Z1593 79) 93)⟩,⟨(R u113 Z2551 113),Z7250,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z247,Z4032,Z247,Z247⟩,⟨Z1140,Z5352,Z1140,Z1140⟩,⟨Z1848,(R Z6719 u88 88),Z1848,Z1848⟩,⟨(R Z2810 u56 56),Z7559,(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨Z495,Z4403,Z495,Z495⟩,⟨Z1322,Z5606,Z1322,Z1322⟩,⟨Z2146,Z6851,Z2146,Z2146⟩,⟨Z3195,(R Z7680 u88 88),Z3195,Z3195⟩⟩,⟨⟨(R Z617 u80 80),Z4736,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1430,Z6040,Z1430,Z1430⟩,⟨(R u109 Z2315 109),(R Z7000 u64 64),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3528,(R Z7832 u64 64),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3818,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1002,Z4969,Z1002,Z1002⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6492 u64 64) u88 88),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2590 49),(R Z7308 u88 88),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R Z297 u78 78),Z4084,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1167,Z5424,Z1167,Z1167⟩,⟨Z1868,Z6758,Z1868,Z1868⟩,⟨(R u49 Z2901 49),Z7588,(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨(R (R Z538 u15 15) u43 43),Z4472,(R (R Z538 u15 15) u43 43),(R (R Z538 u15 15) u43 43)⟩,⟨Z1354,Z5675,Z1354,Z1354⟩,⟨Z2178,(R Z6883 u64 64),Z2178,Z2178⟩,⟨(R (R Z3313 u124 124) u127 127),Z7720,(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩,⟨⟨(R u16 (R u14 Z793 14) 16),Z4794,(R u16 (R u14 Z793 14) 16),(R u16 (R u14 Z793 14) 16)⟩,⟨(R Z1463 u124 124),Z6128,(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R u45 (R u14 Z2339 14) 45),(R Z7035 u64 64),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,Z3569⟩⟩,⟨⟨⟨Z141,Z3877,Z141,Z141⟩,⟨Z1029,Z5002,Z1029,Z1029⟩,⟨Z1753,Z6564,Z1753,Z1753⟩,⟨(R u120 Z2661 120),Z7495,(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨(R Z349 u103 103),Z4256,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1202,Z5474,Z1202,Z1202⟩,⟨Z1960,Z6804,Z1960,Z1960⟩,⟨(R Z2993 u124 124),(R Z7626 u64 64),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u16 Z566 16),(R Z4522 u103 103),(R u16 Z566 16),(R u16 Z566 16)⟩,⟨Z1384,Z5736,Z1384,Z1384⟩,⟨(R u107 Z2230 107),(R Z6920 u88 88),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3373,(R Z7753 u64 64),Z3373,Z3373⟩⟩,⟨⟨Z905,Z4817,Z905,Z905⟩,⟨(R u93 Z1495 93),Z6216,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u104 Z2478 104),Z7138,(R u104 Z2478 104),(R u104 Z2478 104)⟩,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3644,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z922,Z4828,Z922,Z922⟩,⟨(R u29 Z1502 29),Z6244,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2507 113),Z7154,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z162,Z3882,Z162,Z162⟩,⟨(R Z1037 u88 88),Z5010,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1761,Z6588,Z1761,Z1761⟩,⟨(R u113 Z2708 113),(R Z7501 u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u16 Z358 16),Z4270,(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1209,Z5501,Z1209,Z1209⟩,⟨(R u104 Z1966 104),Z6812,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨Z2999,(R Z7634 u88 88),Z2999,Z2999⟩⟩,⟨⟨(R u16 Z571 16),Z4533,(R u16 Z571 16),(R u16 Z571 16)⟩,⟨Z1392,Z5769,Z1392,Z1392⟩,⟨(R (R u107 Z2238 107) u111 111),Z6952,(R (R u107 Z2238 107) u111 111),(R (R u107 Z2238 107) u111 111)⟩,⟨Z3388,(R Z7762 u64 64),Z3388,Z3388⟩⟩⟩,⟨⟨⟨Z35,Z3708,Z35,Z35⟩,⟨Z957,(R Z4860 u103 103),Z957,Z957⟩,⟨(R u29 Z1554 29),Z6376,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2524 49),Z7224,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z189,Z4006,Z189,Z189⟩,⟨Z1105,Z5322,Z1105,Z1105⟩,⟨Z1822,Z6680,Z1822,Z1822⟩,⟨(R u120 Z2774 120),Z7533,(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨(R u65 Z434 65),Z4343,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1281 93),Z5554,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u120 (R u104 Z2073 104) 120),Z6833,(R u120 (R u104 Z2073 104) 120),(R u120 (R u104 Z2073 104) 120)⟩,⟨(R (R u60 Z3074 60) u64 64),(R Z7667 u88 88),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨Z599,Z4616,Z599,Z599⟩,⟨(R u60 Z1417 60),Z5988,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u107 Z2273 107),(R Z6979 u88 88),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3493,(R Z7796 u64 64),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3771,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z991,Z4943,Z991,Z991⟩,⟨(R Z1628 u64 64),Z6444,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u113 Z2556 113),Z7263,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z270,Z4062,Z270,Z270⟩,⟨Z1146,Z5368,Z1146,Z1146⟩,⟨Z1854,Z6726,Z1854,Z1854⟩,⟨(R u120 Z2868 120),(R Z7572 u88 88),(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨(R Z506 u78 78),Z4426,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1330,Z5633,Z1330,Z1330⟩,⟨Z2158,(R Z6868 u64 64),Z2158,Z2158⟩,⟨Z3208,Z7688,Z3208,Z3208⟩⟩,⟨⟨(R u79 Z767 79),Z4741,(R u79 Z767 79),(R u79 Z767 79)⟩,⟨Z1440,Z6064,Z1440,Z1440⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u111 111),(R Z7008 u64 64),(R (R u109 (R Z2328 u77 77) 109) u111 111),(R (R u109 (R Z2328 u77 77) 109) u111 111)⟩,⟨Z3543,(R Z7841 u64 64),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3830,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1007,Z4979,Z1007,Z1007⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6516,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2605 113),Z7355,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z321 u15 15),Z4094,(R Z321 u15 15),(R Z321 u15 15)⟩,⟨Z1173,Z5434,Z1173,Z1173⟩,⟨Z1924,Z6770,Z1924,Z1924⟩,⟨(R u60 Z2947 60),Z7599,(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨(R u79 Z544 79),Z4487,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1359,(R Z5709 u103 103),Z1359,Z1359⟩,⟨Z2184,Z6895,Z2184,Z2184⟩,⟨Z3333,Z7730,Z3333,Z3333⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4802,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1474 29),Z6164,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2361 109),(R Z7106 u64 64),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3651,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z926,Z4836,Z926,Z926⟩,⟨(R u29 (R u14 Z1506 14) 29),Z6260,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u113 Z2511 113),(R Z7176 u88 88),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z167,Z3886,Z167,Z167⟩,⟨(R Z1041 u88 88),Z5022,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1771,Z6632,Z1771,Z1771⟩,⟨Z2731,(R Z7506 u88 88),Z2731,Z2731⟩⟩,⟨⟨Z365,(R Z4282 u103 103),Z365,Z365⟩,⟨Z1218,Z5522,Z1218,Z1218⟩,⟨Z1975,(R Z6817 u64 64),Z1975,Z1975⟩,⟨(R u107 Z3045 107),(R Z7640 u88 88),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z575,Z4546,Z575,Z575⟩,⟨Z1396,Z5797,Z1396,Z1396⟩,⟨Z2253,(R Z6959 u88 88),Z2253,Z2253⟩,⟨Z3427,Z7776,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3726,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z962,(R Z4868 u103 103),Z962,Z962⟩,⟨(R u63 (R u29 Z1566 29) 63),Z6392,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u49 Z2528 49),(R Z7233 u88 88),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z193,Z4012,Z193,Z193⟩,⟨Z1114,Z5335,Z1114,Z1114⟩,⟨Z1832,Z6696,Z1832,Z1832⟩,⟨Z2780,Z7547,Z2780,Z2780⟩⟩,⟨⟨(R u14 Z471 14),Z4370,(R u14 Z471 14),(R u14 Z471 14)⟩,⟨(R u93 Z1293 93),Z5587,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u104 (R Z2078 u103 103) 104),Z6839,(R u104 (R Z2078 u103 103) 104),(R u104 (R Z2078 u103 103) 104)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7672 u64 64) u88 88),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z606,Z4656,Z606,Z606⟩,⟨Z1421,Z6008,Z1421,Z1421⟩,⟨Z2283,Z6987,Z2283,Z2283⟩,⟨Z3500,Z7821,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3795,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z995,Z4956,Z995,Z995⟩,⟨(R Z1654 u88 88),(R Z6460 u88 88),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2576 49),Z7278,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z285,Z4070,Z285,Z285⟩,⟨Z1151,Z5380,Z1151,Z1151⟩,⟨Z1858,Z6743,Z1858,Z1858⟩,⟨(R u120 (R u104 Z2874 104) 120),(R (R Z7577 u64 64) u88 88),(R u120 (R u104 Z2874 104) 120),(R u120 (R u104 Z2874 104) 120)⟩⟩,⟨⟨(R Z510 u78 78),(R Z4438 u103 103),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1342,(R Z5655 u103 103),Z1342,Z1342⟩,⟨Z2166,(R Z6873 u64 64),Z2166,Z2166⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7698,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R (R u79 (R Z774 u77 77) 79) u80 80) u111 111),Z4746,(R (R (R u79 (R Z774 u77 77) 79) u80 80) u111 111),(R (R (R u79 (R Z774 u77 77) 79) u80 80) u111 111)⟩,⟨Z1447,Z6084,Z1447,Z1447⟩,⟨(R u45 Z2332 45),(R Z7021 u64 64),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3550,Z7846,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3861,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1015,Z4989,Z1015,Z1015⟩,⟨Z1725,(R Z6532 u64 64),Z1725,Z1725⟩,⟨(R u113 Z2615 113),Z7378,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u79 Z328 79),Z4102,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1192,Z5449,Z1192,Z1192⟩,⟨(R Z1947 u40 40),Z6793,(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R u60 Z2962 60),Z7614,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R u79 Z550 79),Z4496,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1369,Z5718,Z1369,Z1369⟩,⟨Z2188,Z6903,Z2188,Z2188⟩,⟨Z3341,Z7739,Z3341,Z3341⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4806,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1485 93),Z6184,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u63 (R u45 Z2385 45) 63),(R Z7112 u88 88),(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3674,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z931,Z4844,Z931,Z931⟩,⟨(R u29 (R u14 Z1510 14) 29),Z6280,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u113 Z2515 113),Z7202,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z178,Z3986,Z178,Z178⟩,⟨(R u93 Z1076 93),(R Z5034 u103 103),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1791 u43 43),Z6648,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2751,(R (R Z7511 u64 64) u88 88),Z2751,Z2751⟩⟩,⟨⟨(R u104 Z383 104),Z4306,(R u104 Z383 104),(R u104 Z383 104)⟩,⟨(R Z1225 u56 56),Z5533,(R Z1225 u56 56),(R Z1225 u56 56)⟩,⟨(R Z2001 u40 40),(R Z6822 u88 88),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u60 Z3056 60),(R Z7645 u88 88),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z579,Z4572,Z579,Z579⟩,⟨Z1409,Z5845,Z1409,Z1409⟩,⟨(R u60 Z2258 60),Z6966,(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨Z3455,(R Z7781 u64 64),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3739,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z980,(R Z4878 u103 103),Z980,Z980⟩,⟨(R u93 (R u79 Z1582 79) 93),Z6408,(R u93 (R u79 Z1582 79) 93),(R u93 (R u79 Z1582 79) 93)⟩,⟨(R u49 Z2532 49),Z7243,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u65 Z232 65),Z4024,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1127,Z5345,Z1127,Z1127⟩,⟨(R Z1840 u40 40),(R Z6712 u64 64),(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨(R u63 Z2802 63),Z7555,(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨Z483,Z4384,Z483,Z483⟩,⟨Z1309,(R Z5600 u103 103),Z1309,Z1309⟩,⟨(R u109 (R u107 Z2122 107) 109),(R Z6847 u64 64),(R u109 (R u107 Z2122 107) 109),(R u109 (R u107 Z2122 107) 109)⟩,⟨(R (R Z3181 u61 61) u64 64),(R (R Z7677 u64 64) u88 88),(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨(R Z613 u80 80),Z4703,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u60 Z1426 60),Z6024,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u45 Z2303 45),Z6995,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3506,(R Z7829 u64 64),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3813,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z999,Z4966,Z999,Z999⟩,⟨(R (R Z1658 u80 80) u88 88),(R Z6480 u88 88),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u49 Z2587 49),(R Z7286 u64 64),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R Z294 u78 78),Z4079,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1156,Z5410,Z1156,Z1156⟩,⟨(R u104 Z1862 104),Z6753,(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R u120 (R u104 Z2883 104) 120),Z7585,(R u120 (R u104 Z2883 104) 120),(R u120 (R u104 Z2883 104) 120)⟩⟩,⟨⟨(R (R Z534 u15 15) u43 43),Z4462,(R (R Z534 u15 15) u43 43),(R (R Z534 u15 15) u43 43)⟩,⟨Z1348,Z5665,Z1348,Z1348⟩,⟨Z2175,(R Z6880 u64 64),Z2175,Z2175⟩,⟨(R u120 Z3305 120),Z7715,(R u120 Z3305 120),(R u120 Z3305 120)⟩⟩,⟨⟨(R u16 (R u14 Z790 14) 16),Z4788,(R u16 (R u14 Z790 14) 16),(R u16 (R u14 Z790 14) 16)⟩,⟨Z1456,(R Z6100 u64 64),Z1456,Z1456⟩,⟨(R u45 (R u14 Z2336 14) 45),Z7028,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨Z3564,(R Z7851 u64 64),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3874,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1023,(R Z4994 u103 103),Z1023,Z1023⟩,⟨Z1736,Z6552,Z1736,Z1736⟩,⟨Z2628,(R Z7489 u88 88),Z2628,Z2628⟩⟩,⟨⟨(R u79 Z334 79),Z4115,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R Z1197 u88 88),Z5459,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u104 Z1954 104),Z6800,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨Z2989,Z7621,Z2989,Z2989⟩⟩,⟨⟨(R u107 (R u79 Z556 79) 107),Z4518,(R u107 (R u79 Z556 79) 107),(R u107 (R u79 Z556 79) 107)⟩,⟨Z1380,(R Z5727 u103 103),Z1380,Z1380⟩,⟨(R u107 Z2224 107),Z6912,(R u107 Z2224 107),(R u107 Z2224 107)⟩,⟨Z3357,Z7750,Z3357,Z3357⟩⟩,⟨⟨Z894,Z4814,Z894,Z894⟩,⟨(R u93 Z1490 93),Z6200,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R Z2456 u40 40) u64 64),Z7128,(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3682,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z936,Z4852,Z936,Z936⟩,⟨(R u93 Z1531 93),(R Z6356 u88 88),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2519 113),Z7212,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z185,Z3994,Z185,Z185⟩,⟨(R u93 Z1088 93),Z5313,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R Z1814 u103 103),Z6664,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R Z2755 u56 56),Z7522,(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨Z406,Z4322,Z406,Z406⟩,⟨(R u29 Z1255 29),Z5540,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u120 (R u104 Z2068 104) 120),(R Z6827 u88 88),(R u120 (R u104 Z2068 104) 120),(R u120 (R u104 Z2068 104) 120)⟩,⟨(R u60 Z3066 60),(R Z7653 u88 88),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨(R u16 Z584 16),Z4602,(R u16 Z584 16),(R u16 Z584 16)⟩,⟨Z1413,Z5968,Z1413,Z1413⟩,⟨(R Z2264 u43 43),(R Z6973 u88 88),(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨Z3471,Z7789,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3762,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z986,Z4896,Z986,Z986⟩,⟨Z1606,Z6428,Z1606,Z1606⟩,⟨(R u113 Z2552 113),Z7251,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u14 Z261 14),Z4042,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨(R Z1142 u88 88),Z5353,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u104 Z1849 104),Z6721,(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R u120 Z2817 120),(R Z7565 u64 64),(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨Z499,Z4404,Z499,Z499⟩,⟨Z1323,Z5610,Z1323,Z1323⟩,⟨Z2150,(R Z6855 u64 64),Z2150,Z2150⟩,⟨Z3196,(R (R Z7684 u64 64) u88 88),Z3196,Z3196⟩⟩,⟨⟨(R u16 (R u14 Z682 14) 16),Z4737,(R u16 (R u14 Z682 14) 16),(R u16 (R u14 Z682 14) 16)⟩,⟨(R u60 Z1431 60),Z6048,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u109 Z2316 109),Z7002,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3531,Z7835,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3820,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1003,Z4970,Z1003,Z1003⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6496,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2591 49),Z7321,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z298 u78 78),Z4087,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1169,Z5426,Z1169,Z1169⟩,⟨(R u45 Z1873 45),Z6759,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2921 113),Z7590,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u79 Z539 79),Z4474,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1355,(R Z5682 u103 103),Z1355,Z1355⟩,⟨Z2179,Z6887,Z2179,Z2179⟩,⟨Z3317,Z7721,Z3317,Z3317⟩⟩,⟨⟨(R u16 Z794 16),Z4797,(R u16 Z794 16),(R u16 Z794 16)⟩,⟨(R Z1464 u124 124),Z6136,(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u109 Z2356 109),(R Z7036 u64 64),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3572⟩⟩,⟨⟨⟨Z158,Z3878,Z158,Z158⟩,⟨Z1030,Z5003,Z1030,Z1030⟩,⟨Z1755,(R Z6568 u64 64),Z1755,Z1755⟩,⟨(R u120 Z2667 120),Z7496,(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨Z353,Z4258,Z353,Z353⟩,⟨Z1203,Z5476,Z1203,Z1203⟩,⟨(R u104 Z1961 104),(R Z6805 u64 64),(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R Z2994 u124 124),Z7628,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z567,(R Z4523 u103 103),Z567,Z567⟩,⟨Z1385,Z5745,Z1385,Z1385⟩,⟨(R u107 Z2231 107),(R Z6947 u88 88),(R u107 Z2231 107),(R u107 Z2231 107)⟩,⟨Z3375,Z7754,Z3375,Z3375⟩⟩,⟨⟨Z906,Z4819,Z906,Z906⟩,⟨(R u93 Z1497 93),Z6220,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R (R Z2484 u80 80) u111 111),Z7139,(R (R Z2484 u80 80) u111 111),(R (R Z2484 u80 80) u111 111)⟩,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3645,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z923,Z4829,Z923,Z923⟩,⟨(R u29 (R u14 Z1503 14) 29),(R Z6248 u88 88),(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u113 Z2508 113),(R Z7162 u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z164,Z3883,Z164,Z164⟩,⟨(R Z1038 u88 88),Z5014,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1762,Z6592,Z1762,Z1762⟩,⟨(R u113 Z2713 113),(R Z7502 u88 88),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z359,Z4272,Z359,Z359⟩,⟨Z1212,Z5510,Z1212,Z1212⟩,⟨Z1967,Z6813,Z1967,Z1967⟩,⟨(R u63 (R u60 Z3000 60) 63),(R Z7636 u88 88),(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩,⟨⟨(R u16 Z572 16),Z4534,(R u16 Z572 16),(R u16 Z572 16)⟩,⟨Z1393,Z5772,Z1393,Z1393⟩,⟨(R (R u107 Z2240 107) u111 111),Z6954,(R (R u107 Z2240 107) u111 111),(R (R u107 Z2240 107) u111 111)⟩,⟨Z3417,(R Z7765 u64 64),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3710,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z958,Z4861,Z958,Z958⟩,⟨(R u29 Z1555 29),Z6380,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2525 49),Z7225,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z190,Z4007,Z190,Z190⟩,⟨Z1107,Z5328,Z1107,Z1107⟩,⟨Z1826,Z6684,Z1826,Z1826⟩,⟨(R u120 Z2775 120),Z7534,(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨(R u65 Z441 65),Z4350,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1286 93),(R Z5561 u103 103),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u104 Z2074 104),Z6834,(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R (R u60 Z3075 60) u64 64),(R Z7668 u88 88),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨Z600,(R Z4631 u103 103),Z600,Z600⟩,⟨Z1418,Z5992,Z1418,Z1418⟩,⟨(R u107 Z2275 107),(R (R Z6981 u64 64) u88 88),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3495,Z7818,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3774,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z992,Z4947,Z992,Z992⟩,⟨Z1639,(R Z6448 u64 64),Z1639,Z1639⟩,⟨(R u113 Z2557 113),Z7272,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z276,Z4064,Z276,Z276⟩,⟨(R Z1147 u88 88),(R Z5374 u103 103),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u104 Z1855 104),Z6728,(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R u120 (R u104 Z2869 104) 120),(R Z7573 u88 88),(R u120 (R u104 Z2869 104) 120),(R u120 (R u104 Z2869 104) 120)⟩⟩,⟨⟨(R Z507 u78 78),Z4428,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1333,Z5645,Z1333,Z1333⟩,⟨Z2160,Z6869,Z2160,Z2160⟩,⟨Z3209,Z7690,Z3209,Z3209⟩⟩,⟨⟨(R (R u79 (R Z771 u77 77) 79) u80 80),Z4742,(R (R u79 (R Z771 u77 77) 79) u80 80),(R (R u79 (R Z771 u77 77) 79) u80 80)⟩,⟨Z1442,Z6068,Z1442,Z1442⟩,⟨Z2329,Z7016,Z2329,Z2329⟩,⟨Z3545,(R Z7842 u64 64),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3854,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1008,Z4980,Z1008,Z1008⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6520,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2612 113),Z7363,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z322 u15 15),Z4095,(R Z322 u15 15),(R Z322 u15 15)⟩,⟨Z1174,Z5438,Z1174,Z1174⟩,⟨Z1943,Z6772,Z1943,Z1943⟩,⟨(R u60 Z2957 60),(R Z7604 u64 64),(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩,⟨⟨(R u107 (R u79 Z545 79) 107),Z4493,(R u107 (R u79 Z545 79) 107),(R u107 (R u79 Z545 79) 107)⟩,⟨Z1360,Z5710,Z1360,Z1360⟩,⟨Z2185,Z6896,Z2185,Z2185⟩,⟨Z3335,Z7734,Z3335,Z3335⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4803,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1477 29),(R Z6168 u64 64),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2363 109),(R Z7108 u88 88),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3653,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z927,Z4838,Z927,Z927⟩,⟨(R u29 Z1507 29),Z6268,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2512 113),Z7177,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z172,Z3974,Z172,Z172⟩,⟨Z1042,Z5024,Z1042,Z1042⟩,⟨Z1772,Z6636,Z1772,Z1772⟩,⟨Z2734,(R Z7507 u88 88),Z2734,Z2734⟩⟩,⟨⟨(R u16 Z367 16),Z4288,(R u16 Z367 16),(R u16 Z367 16)⟩,⟨Z1222,(R Z5524 u103 103),Z1222,Z1222⟩,⟨Z1996,(R Z6818 u88 88),Z1996,Z1996⟩,⟨(R (R Z3047 u124 124) u127 127),(R Z7641 u88 88),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨(R u16 Z576 16),Z4548,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1406,Z5809,Z1406,Z1406⟩,⟨(R u60 Z2254 60),Z6961,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨Z3451,Z7777,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3733,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z967,Z4869,Z967,Z967⟩,⟨(R u63 (R u29 Z1568 29) 63),Z6396,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u49 Z2529 49),(R Z7235 u88 88),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u1 Z195 1),Z4015,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1116,Z5340,Z1116,Z1116⟩,⟨Z1833,(R Z6700 u64 64),Z1833,Z1833⟩,⟨Z2785,(R Z7551 u64 64),Z2785,Z2785⟩⟩,⟨⟨(R u14 Z472 14),Z4374,(R u14 Z472 14),(R u14 Z472 14)⟩,⟨(R u93 Z1299 93),Z5588,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 (R u107 Z2110 107) 109),Z6841,(R u109 (R u107 Z2110 107) 109),(R u109 (R u107 Z2110 107) 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7673 u88 88),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z607,Z4666,Z607,Z607⟩,⟨(R u60 Z1422 60),Z6012,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R Z2294 u124 124),Z6989,(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨Z3501,(R Z7822 u64 64),Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z87,Z3799,Z87,Z87⟩,⟨Z996,(R Z4958 u103 103),Z996,Z996⟩,⟨(R Z1655 u80 80),(R Z6468 u88 88),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2577 49),(R Z7282 u64 64),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z286,Z4074,Z286,Z286⟩,⟨Z1152,Z5385,Z1152,Z1152⟩,⟨Z1859,(R Z6747 u64 64),Z1859,Z1859⟩,⟨(R u120 Z2877 120),Z7581,(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨(R Z511 u78 78),Z4442,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1344,Z5658,Z1344,Z1344⟩,⟨Z2170,Z6875,Z2170,Z2170⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z7699,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R u79 (R Z776 u77 77) 79) u111 111),Z4749,(R (R u79 (R Z776 u77 77) 79) u111 111),(R (R u79 (R Z776 u77 77) 79) u111 111)⟩,⟨Z1450,Z6088,Z1450,Z1450⟩,⟨(R u45 (R u14 Z2333 14) 45),Z7024,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z3551,(R Z7847 u64 64),Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3866,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1017,Z4991,Z1017,Z1017⟩,⟨Z1733,Z6536,Z1733,Z1733⟩,⟨(R u113 Z2616 113),(R Z7387 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z329,Z4103,Z329,Z329⟩,⟨Z1193,Z5455,Z1193,Z1193⟩,⟨(R Z1948 u40 40),(R Z6794 u88 88),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2965,Z7616,Z2965,Z2965⟩⟩,⟨⟨(R u107 (R u79 Z551 79) 107),Z4506,(R u107 (R u79 Z551 79) 107),(R u107 (R u79 Z551 79) 107)⟩,⟨Z1370,Z5720,Z1370,Z1370⟩,⟨(R u107 Z2217 107),(R Z6905 u88 88),(R u107 Z2217 107),(R u107 Z2217 107)⟩,⟨Z3351,(R Z7740 u64 64),Z3351,Z3351⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4808,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1486 93),(R Z6188 u88 88),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u63 (R u45 Z2396 45) 63),(R Z7113 u88 88),(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3675,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z932,Z4849,Z932,Z932⟩,⟨(R u93 Z1527 93),Z6284,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2516 113),(R Z7203 u88 88),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z179,Z3988,Z179,Z179⟩,⟨(R u93 Z1077 93),Z5037,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u107 Z1799 107),(R Z6652 u64 64),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2752,Z7516,Z2752,Z2752⟩⟩,⟨⟨(R u104 Z386 104),Z4314,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨(R Z1226 u56 56),(R Z5534 u103 103),(R Z1226 u56 56),(R Z1226 u56 56)⟩,⟨(R Z2002 u40 40),(R Z6823 u88 88),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u60 Z3060 60),(R Z7646 u88 88),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨Z580,Z4584,Z580,Z580⟩,⟨Z1410,Z5956,Z1410,Z1410⟩,⟨(R u60 Z2259 60),(R Z6970 u64 64),(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨Z3456,Z7782,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3756,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z983,(R Z4881 u103 103),Z983,Z983⟩,⟨(R u93 Z1590 93),Z6412,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2549 113),Z7245,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u65 Z233 65),Z4030,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1128,Z5347,Z1128,Z1128⟩,⟨(R u104 Z1845 104),Z6714,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u63 Z2805 63),(R Z7556 u64 64),(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨Z488,Z4396,Z488,Z488⟩,⟨Z1315,Z5601,Z1315,Z1315⟩,⟨Z2136,Z6849,Z2136,Z2136⟩,⟨(R (R Z3182 u61 61) u64 64),(R Z7678 u88 88),(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨(R Z614 u80 80),Z4704,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u60 Z1428 60),(R Z6028 u64 64),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u61 61),Z6996,(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R u45 (R Z2312 u13 13) 45) u61 61)⟩,⟨Z3508,Z7830,Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3816,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1000,Z4967,Z1000,Z1000⟩,⟨Z1659,(R Z6484 u88 88),Z1659,Z1659⟩,⟨(R u49 Z2588 49),(R Z7289 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z295 u78 78),Z4080,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1158,Z5420,Z1158,Z1158⟩,⟨(R u104 Z1863 104),Z6754,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u120 (R Z2888 u88 88) 120),Z7586,(R u120 (R Z2888 u88 88) 120),(R u120 (R Z2888 u88 88) 120)⟩⟩,⟨⟨(R Z536 u43 43),Z4470,(R Z536 u43 43),(R Z536 u43 43)⟩,⟨Z1349,Z5667,Z1349,Z1349⟩,⟨Z2176,Z6881,Z2176,Z2176⟩,⟨Z3306,Z7716,Z3306,Z3306⟩⟩,⟨⟨(R u16 (R u14 Z791 14) 16),Z4789,(R u16 (R u14 Z791 14) 16),(R u16 (R u14 Z791 14) 16)⟩,⟨(R Z1461 u124 124),Z6120,(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u45 Z2337 45),Z7029,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3566,(R Z7852 u64 64),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3875,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1024,Z4997,Z1024,Z1024⟩,⟨Z1737,Z6556,Z1737,Z1737⟩,⟨(R u60 Z2648 60),Z7490,(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨(R u79 Z340 79),Z4116,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R Z1198 u88 88),Z5464,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1956,Z6801,Z1956,Z1956⟩,⟨Z2990,(R Z7622 u64 64),Z2990,Z2990⟩⟩,⟨⟨(R u107 (R u79 Z557 79) 107),Z4519,(R u107 (R u79 Z557 79) 107),(R u107 (R u79 Z557 79) 107)⟩,⟨Z1382,(R Z5730 u103 103),Z1382,Z1382⟩,⟨(R u107 Z2225 107),Z6914,(R u107 Z2225 107),(R u107 Z2225 107)⟩,⟨Z3359,Z7751,Z3359,Z3359⟩⟩,⟨⟨Z896,Z4815,Z896,Z896⟩,⟨(R u93 Z1492 93),Z6208,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u104 Z2472 104),Z7130,(R u104 Z2472 104),(R u104 Z2472 104)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3684,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z941,Z4854,Z941,Z941⟩,⟨(R u93 Z1533 93),Z6360,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2521 113),(R Z7214 u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z186,Z3995,Z186,Z186⟩,⟨Z1095,Z5314,Z1095,Z1095⟩,⟨Z1818,Z6668,Z1818,Z1818⟩,⟨(R Z2757 u56 56),Z7524,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R u1 Z408 1),Z4326,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 Z1266 29),(R Z5543 u103 103),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u120 (R u104 Z2070 104) 120),(R (R Z6828 u64 64) u88 88),(R u120 (R u104 Z2070 104) 120),(R u120 (R u104 Z2070 104) 120)⟩,⟨(R u60 Z3067 60),(R Z7654 u88 88),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z585,Z4603,Z585,Z585⟩,⟨Z1414,Z5976,Z1414,Z1414⟩,⟨(R u107 Z2269 107),(R Z6975 u88 88),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3488,(R Z7790 u64 64),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3763,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z988,Z4937,Z988,Z988⟩,⟨(R u16 Z1614 16),Z6432,(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨(R u113 Z2553 113),Z7258,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u14 Z262 14),Z4043,(R u14 Z262 14),(R u14 Z262 14)⟩,⟨(R Z1143 u88 88),Z5358,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u104 Z1850 104),Z6722,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u120 Z2820 120),(R Z7566 u64 64),(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨Z500,Z4414,Z500,Z500⟩,⟨Z1327,Z5612,Z1327,Z1327⟩,⟨Z2151,Z6863,Z2151,Z2151⟩,⟨Z3205,(R Z7685 u88 88),Z3205,Z3205⟩⟩,⟨⟨(R u16 (R u14 Z685 14) 16),Z4738,(R u16 (R u14 Z685 14) 16),(R u16 (R u14 Z685 14) 16)⟩,⟨(R u60 Z1432 60),Z6052,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u109 Z2322 109),Z7003,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3536,(R Z7836 u64 64),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3821,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1004,(R Z4971 u103 103),Z1004,Z1004⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6500,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2602 113),(R Z7336 u88 88),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z299 u78 78),Z4088,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1170,Z5429,Z1170,Z1170⟩,⟨(R u109 Z1905 109),Z6761,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2933 113),Z7591,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z541,Z4476,Z541,Z541⟩,⟨Z1356,Z5688,Z1356,Z1356⟩,⟨Z2180,Z6888,Z2180,Z2180⟩,⟨Z3318,Z7724,Z3318,Z3318⟩⟩,⟨⟨(R u16 Z795 16),Z4799,(R u16 Z795 16),(R u16 Z795 16)⟩,⟨(R Z1465 u124 124),Z6144,(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u109 Z2357 109),(R Z7083 u88 88),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3574⟩⟩,⟨⟨⟨Z159,Z3879,Z159,Z159⟩,⟨Z1031,(R Z5004 u103 103),Z1031,Z1031⟩,⟨Z1756,Z6576,Z1756,Z1756⟩,⟨(R u120 Z2673 120),Z7498,(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨Z354,Z4260,Z354,Z354⟩,⟨Z1204,(R Z5483 u103 103),Z1204,Z1204⟩,⟨(R u104 Z1962 104),(R Z6806 u88 88),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R Z2995 u124 124),(R Z7629 u64 64),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z568,Z4526,Z568,Z568⟩,⟨Z1388,(R Z5753 u103 103),Z1388,Z1388⟩,⟨(R u107 Z2235 107),Z6948,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3378,Z7757,Z3378,Z3378⟩⟩,⟨⟨Z907,Z4821,Z907,Z907⟩,⟨(R u93 (R Z1499 u77 77) 93),Z6224,(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u49 Z2490 49),(R Z7144 u64 64),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3639⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31709 ok31709)
