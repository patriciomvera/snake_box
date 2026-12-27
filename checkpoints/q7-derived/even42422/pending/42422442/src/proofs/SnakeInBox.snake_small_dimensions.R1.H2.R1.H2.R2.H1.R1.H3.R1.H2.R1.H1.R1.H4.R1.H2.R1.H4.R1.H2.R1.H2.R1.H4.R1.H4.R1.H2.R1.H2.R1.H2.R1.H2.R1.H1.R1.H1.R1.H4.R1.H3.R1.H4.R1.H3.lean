import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H4_R1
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
private def s19918 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 83565971079192) (lf 57349) (lf 57349)) (node (lf 25841409253391) (lf 1153030365385375752) (lf 25841409253391) (lf 25841409253391)) (lf 65426780905495) (lf 3359007)) (node (node (lf 9740205143287027277830) (lf 8265105201110486532124) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 516157) (lf 8560172037099036901396) (lf 516157) (lf 516157)) (lf 1663131) (lf 3162467)) (node (node (lf 99516071190661) (lf 8264961099116549947444) (lf 99516071190661) (lf 99516071190661)) (node (lf 1026930679425286276) (lf 130855843250256) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 15906676933) (lf 819740898585133084)) (node (node (lf 10478020865789331144716) (lf 16510050422) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 44535388872717) (lf 8560262136579375169606) (lf 44535388872717) (lf 44535388872717)) (lf 16443654324) (lf 85764994203664))) (node (node (node (lf 7158066364012550996100) (lf 8264952076524132401176) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 16308953267) (lf 81373255860236) (lf 16308953267) (lf 16308953267)) (lf 9076798002144061571270) (lf 3359023)) (node (node (lf 1155085) (lf 7896026205547059920926) (lf 1155085) (lf 1155085)) (node (lf 2056383) (lf 129752439291926) (lf 2056383) (lf 2056383)) (lf 14967038111) (lf 3449251)) (node (node (lf 100615985504407) (lf 1008906379606097974) (lf 100615985504407) (lf 100615985504407)) (node (lf 48933703852103) (lf 17181802604) (lf 48933703852103) (lf 48933703852103)) (lf 16577847527) (lf 900806791725080606)) (node (node (lf 855771350710796430) (lf 1044949473161969744) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 8707800064226900869260) (lf 9076843033735778336848) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 7986815033) (lf 86868935032848))) (node (node (node (lf 10000375941) (lf 7895918118056491204636) (lf 10000375941) (lf 10000375941)) (node (lf 9002839869819446395028) (lf 8560172032700990390284) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 6510288921) (lf 3195205)) (node (node (lf 9961448974183116652550) (lf 117653515911212) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 12685058205) (lf 129753513033766) (lf 12685058205) (lf 12685058205)) (lf 1153045214564942040) (lf 3539327)) (node (node (lf 13745439023113) (lf 140747891343368) (lf 13745439023113) (lf 13745439023113)) (node (lf 99135164195684672269221896) (lf 1099005864776106040) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 15772246187) (lf 918841538447507508)) (node (node (lf 12148056197) (lf 1153002877594271752) (lf 12148056197) (lf 12148056197)) (node (lf 1071978771065159822) (lf 140753864851564) (lf 1071978771065159822) (lf 1071978771065159822)) (lf 210014103650366) (lf 918833285130780688))) (node (node (node (lf 4765048839) (lf 7379508363183486566428) (lf 4765048839) (lf 4765048839)) (node (lf 9076653869361651925142) (lf 7969822180245194080270) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 778323) (lf 3359063)) (node (node (lf 14161191059) (lf 117655261069356) (lf 14161191059) (lf 14161191059)) (node (lf 2105529) (lf 127556503011396) (lf 2105529) (lf 2105529)) (lf 1990891) (lf 702645109250031640)) (node (node (lf 119309428007063) (lf 13288824902) (lf 119309428007063) (lf 119309428007063)) (node (lf 128107668971721) (lf 9076734940747651481668) (lf 128107668971721) (lf 128107668971721)) (lf 62129856946281) (lf 963882483530252364)) (node (node (lf 1351817) (lf 7305739390291907379208) (lf 1351817) (lf 1351817)) (lf 15101206729) (lf 3244303) (lf 5829873772398985314328)))) (node (node (node (node (lf 1204357) (lf 963853888912719896) (lf 1204357) (lf 1204357)) (node (lf 11142112669538808283150) (lf 1098992667415150600) (lf 11142112669538808283150) (lf 11142112669538808283150)) (lf 119311441748167) (lf 3490079)) (node (node (lf 10268778629) (lf 900806791724892190) (lf 10268778629) (lf 10268778629)) (node (lf 516147) (lf 1098987170662236180) (lf 516147) (lf 516147)) (lf 14832738461) (lf 3342697)) (node (node (lf 810731505810817156) (lf 900818889037381684) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 98531217821732469624815622) (lf 127557845188696) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 7449944167) (lf 918820090991370268)) (node (node (lf 121506572181645) (lf 138005085192228) (lf 121506572181645) (lf 121506572181645)) (node (lf 12248998395249496195084) (lf 8707908146763358076998) (lf 12248998395249496195084) (lf 12248998395249496195084)) (lf 2023543) (lf 918820090991050768))) (node (node (node (lf 2483101701) (lf 819738702581776408) (lf 2483101701) (lf 2483101701)) (node (lf 33538930286629) (lf 107761535320076) (lf 33538930286629) (lf 33538930286629)) (lf 9076798002144061472918) (lf 3195187)) (node (node (lf 42334217805837) (lf 7896107270340352737310) (lf 42334217805837) (lf 42334217805837)) (node (lf 2056363) (lf 8560226081394077073430) (lf 2056363) (lf 2056363)) (lf 193520556818520) (lf 3391869)) (node (node (lf 100615985488019) (lf 8265105225299742343240) (lf 100615985488019) (lf 100615985488019)) (node (lf 48933166964745) (lf 16510779510) (lf 48933166964745) (lf 48933166964745)) (lf 16577781927) (lf 1008893184392585246)) (node (node (lf 8191210140077751713934) (lf 140751448268880) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 14027415695) (lf 9076843038133824847960) (lf 14027415695) (lf 14027415695)) (lf 206716105588792) (lf 109955994976272))) (node (node (node (lf 13221666949) (lf 810733698323677212) (lf 13221666949) (lf 13221666949)) (node (lf 31339772698647) (lf 8560262104693537964044) (lf 31339772698647) (lf 31339772698647)) (lf 53332287234073) (lf 3342663)) (node (node (lf 9346855575561) (lf 918833285130780716) (lf 9346855575561) (lf 9346855575561)) (node (lf 516151) (lf 108863999754296) (lf 516151) (lf 516151)) (lf 843877) (lf 89620801110032)) (node (node (lf 48929945346057) (lf 16845488142) (lf 48929945346057) (lf 48929945346057)) (node (lf 110514274869385) (lf 140753864425528) (lf 110514274869385) (lf 110514274869385)) (lf 7584194605) (lf 100066497790006)) (node (node (lf 10847144907794593103878) (lf 91268592222216) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 53331750395977) (lf 3219847) (lf 918834384642424848))) (node (node (node (lf 10134610055) (lf 7379517370382741323804) (lf 10134610055) (lf 10134610055)) (node (lf 31339772813337) (lf 9076770939857856561166) (lf 31339772813337) (lf 31339772813337)) (lf 1827037) (lf 3359067)) (node (node (lf 1220629) (lf 963870381587218478) (lf 1220629) (lf 1220629)) (node (lf 614467) (lf 135253084520516) (lf 614467) (lf 614467)) (lf 1990819) (lf 900827138058944536)) (node (node (lf 972861642219094152) (lf 14496784472) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 7969930299079227113608) (lf 1098997069488259140) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 1657386792662138960) (lf 702645106632753168)) (node (node (lf 1908921) (lf 7305793433487435923464) (lf 1908921) (lf 1908921)) (lf 942163) (lf 3522833) (lf 7379400274593406222360)))) (node (node (node (node (lf 1204359) (lf 819738698689396760) (lf 1204359) (lf 1204359)) (node (lf 11142328850567594819598) (lf 1098997065461727240) (lf 11142328850567594819598) (lf 11142328850567594819598)) (lf 135804250415303) (lf 3309861)) (node (node (lf 900803497552822404) (lf 86868935147550) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 11584834534455200006170) (lf 8560262109091584475156) (lf 11584834534455200006170) (lf 11584834534455200006170)) (lf 6510338079) (lf 3457393)) (node (node (lf 30238650343447) (lf 7527172402059630149686) (lf 30238650343447) (lf 30238650343447)) (node (lf 15503909063) (lf 135254426697816) (lf 15503909063) (lf 15503909063)) (lf 7449927751) (lf 1008895937198424092)) (node (node (lf 990895282651873420) (lf 1130512371275055172) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 114912724082829) (lf 1153056757825585222) (lf 114912724082829) (lf 114912724082829)) (lf 7986667575) (lf 86864371630096))) (node (node (node (lf 4630618117) (lf 918817894384107544) (lf 4630618117) (lf 4630618117)) (node (lf 134702322573461) (lf 129751768203276) (lf 134702322573461) (lf 134702322573461)) (lf 729175) (lf 3359035)) (node (node (lf 918820095354028164) (lf 8265060166213724373022) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 4094074925) (lf 101166076067876) (lf 4094074925) (lf 4094074925)) (lf 141302345490649) (lf 3506557)) (node (node (lf 118208171532423) (lf 1008918474234003532) (lf 118208171532423) (lf 118208171532423)) (node (lf 44535120437257) (lf 1153052357631524902) (lf 44535120437257) (lf 44535120437257)) (lf 7584161865) (lf 98966985670700)) (node (node (lf 417827) (lf 1130538762373087342) (lf 417827) (lf 417827)) (node (lf 14966988943) (lf 140753864687704) (lf 14966988943) (lf 14966988943)) (lf 3113068) (lf 7516553232))) (node (node (node (lf 1006706695) (lf 963856087935975452) (lf 1006706695) (lf 1006706695)) (node (lf 93696104730989123407855654) (lf 91268994875406) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 123709622509721) (lf 3391821)) (node (node (lf 10035389073414974177288) (lf 100063074762796) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 1564855) (lf 129754720993336) (lf 1564855) (lf 1564855)) (lf 1925349) (lf 100066497314832)) (node (node (lf 48932092846101) (lf 11007123492) (lf 48932092846101) (lf 48932092846101)) (node (lf 128107668906183) (lf 8560181070686570725444) (lf 128107668906183) (lf 128107668906183)) (lf 130307833233612) (lf 963880277192015939)) (node (node (lf 1368229) (lf 114358336749576) (lf 1368229) (lf 1368229)) (lf 53331750395921) (lf 3482023) (lf 1008916274136809488))) (node (node (node (lf 13355901063) (lf 819740901605031964) (lf 13355901063) (lf 13355901063)) (node (lf 12416639157) (lf 101165002326036) (lf 12416639157) (lf 12416639157)) (lf 1810587) (lf 3318163)) (node (node (lf 29139004465157) (lf 963880277192015918) (lf 29139004465157) (lf 29139004465157)) (node (lf 1663171) (lf 127556637229126) (lf 1663171) (lf 1663171)) (lf 7047258149) (lf 83570400190488)) (node (node (lf 972878684850651272) (lf 15838576667) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 8560262142083443753096) (lf 1153051260133146692) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 16577896691) (lf 810731499300257808)) (node (node (lf 3154485291) (lf 8707745983091911983112) (lf 3154485291) (lf 3154485291)) (lf 186922882973764) (lf 3408153) (lf 702645112269930520)))) (node (node (node (node (lf 1335435) (lf 1008889885857529880) (lf 1335435) (lf 1335435)) (node (lf 92487031301390908245950482) (lf 1153049057083326472) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (lf 118211661586583) (lf 3309863)) (node (node (lf 13624254603) (lf 86868935163934) (lf 13624254603) (lf 13624254603)) (node (lf 1548443) (lf 101165136543766) (lf 1548443) (lf 1548443)) (lf 15101321431) (lf 3252619)) (node (node (lf 84023517546404981246148614) (lf 7896125297933001785398) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 44535120453701) (lf 135255500439656) (lf 44535120453701) (lf 44535120453701)) (lf 16040927463) (lf 107212853608476)) (node (node (lf 10551960965571011592206) (lf 1130533261996294212) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 121509793800333) (lf 9076770976141740277840) (lf 121509793800333) (lf 121509793800333)) (lf 135805928128694) (lf 900806791724777488))) (node (node (node (lf 9463472261) (lf 711654505984540700) (lf 9463472261) (lf 9463472261)) (node (lf 134702322458773) (lf 17181016076) (lf 134702322458773) (lf 134702322458773)) (lf 5973401673) (lf 3506491)) (node (node (lf 1171471) (lf 98959536537644) (lf 1171471) (lf 1171471)) (node (lf 499757) (lf 17181212708) (lf 499757) (lf 499757)) (lf 141302345474257) (lf 3408255)) (node (node (lf 7895918115861830975622) (lf 1130512367248523272) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 57730333810761) (lf 8560226100085774745656) (lf 57730333810761) (lf 57730333810761)) (lf 128108541542600) (lf 7516741676)) (node (node (lf 1466531) (lf 7305577260705321746440) (lf 1466531) (lf 1466531)) (node (lf 16040648847) (lf 1108019664321953896) (lf 16040648847) (lf 16040648847)) (lf 25502253116) (lf 112155286683664))) (node (node (node (lf 1543626759) (lf 918820090991198236) (lf 1543626759) (lf 1543626759)) (node (lf 135802505322663) (lf 127552879132686) (lf 135802505322663) (lf 135802505322663)) (lf 123159866687640) (lf 3391829)) (node (node (lf 1543675923) (lf 963882476215304236) (lf 1543675923) (lf 1543675923)) (node (lf 17248542905) (lf 17181376568) (lf 17248542905) (lf 17248542905)) (lf 1925351) (lf 123151745310736)) (node (node (lf 10330573028832560971784) (lf 12349300792) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 128107132035269) (lf 7969930296323065118788) (lf 128107132035269) (lf 128107132035269)) (lf 15906668748) (lf 109962102440008)) (node (node (lf 1368201) (lf 130851011411976) (lf 1368201) (lf 1368201)) (lf 62127843385361) (lf 3178761) (lf 112157702848528))) (node (node (node (lf 9739988966106397196292) (lf 900805694897848348) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 12416639129) (lf 135249863294996) (lf 12416639129) (lf 12416639129)) (lf 1728715) (lf 3473761)) (node (node (lf 99516071190675) (lf 112157702848558) (lf 99516071190675) (lf 99516071190675)) (node (lf 112713432342661) (lf 17181491270) (lf 112713432342661) (lf 112713432342661)) (lf 16443580645) (lf 711654507528044572)) (node (node (lf 1302683) (lf 16846274670) (lf 1302683) (lf 1302683)) (node (lf 1925323) (lf 8560226107782356140102) (lf 1925323) (lf 1925323)) (lf 16577880243) (lf 1008889885857349648)) (node (node (lf 59926403915789) (lf 7969885227341442498568) (lf 59926403915789) (lf 59926403915789)) (lf 1761367) (lf 3440925) (lf 7526983234382605828120))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 810731499300421656) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 61026049810471) (lf 7969930263337716285448) (lf 61026049810471) (lf 61026049810471)) (lf 103367511432038939215151174) (lf 3408159)) (node (node (lf 9740205143287027277828) (lf 963856089681149980) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 499763) (lf 7674737328758622568468) (lf 499763) (lf 499763)) (lf 9224371956932425629850) (lf 3178857)) (node (node (lf 99516339626117) (lf 819754095744565300) (lf 99516339626117) (lf 99516339626117)) (node (lf 1026932878448541828) (lf 16376266832) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 16443547845) (lf 900805692213452828)) (node (node (lf 1279038238836817932) (lf 16846340214) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 59928820162573) (lf 8707836089169320017990) (lf 59928820162573) (lf 59928820162573)) (lf 134706416615604) (lf 810733698323546128))) (node (node (node (lf 1089541) (lf 810731503327019032) (lf 1089541) (lf 1089541)) (node (lf 8929043885775664726162) (lf 8707529812508821061644) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 8191327264458147414166) (lf 3408175)) (node (node (lf 24740957921293) (lf 8264961087021922041886) (lf 24740957921293) (lf 24740957921293)) (node (lf 1466539) (lf 135249997512726) (lf 1466539) (lf 1466539)) (lf 1826975) (lf 3187075)) (node (node (lf 118208171548823) (lf 7896125307828606435400) (lf 118208171548823) (lf 118208171548823)) (node (lf 57729796874311) (lf 16376512622) (lf 57729796874311) (lf 57729796874311)) (lf 16040911047) (lf 918821190502998046)) (node (node (lf 999886538786652302) (lf 1130531063778312272) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 8707854109071898132620) (lf 1153049061915164752) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 7986683961) (lf 3087368208))) (node (node (node (lf 11074117765) (lf 8264852999531353325596) (lf 11074117765) (lf 11074117765)) (node (lf 9002857885867424645268) (lf 7969885229540465754124) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 729161) (lf 3162439)) (node (node (lf 10671480971) (lf 123151745138732) (lf 10671480971) (lf 10671480971)) (node (lf 1564735) (lf 130853024677926) (lf 1564735) (lf 1564735)) (lf 1153045214564942032) (lf 83567380201488)) (node (node (lf 31337759301653) (lf 10403020812) (lf 31337759301653) (lf 31337759301653)) (node (lf 114912455614661) (lf 1099008063799394360) (lf 114912455614661) (lf 114912455614661)) (lf 1941613) (lf 1008905279020490804)) (node (node (lf 1026919682161262724) (lf 82472499068936) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1071978771065127054) (lf 140753999134838) (lf 1071978771065127054) (lf 1071978771065127054)) (lf 2105568) (lf 1008905279020367888))) (node (node (node (lf 9597689991) (lf 7527082315773431414812) (lf 9597689991) (lf 9597689991)) (node (lf 9076626847213796245654) (lf 8560117990604973473806) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 778315) (lf 3408215)) (node (node (lf 12013723795) (lf 123152819290156) (lf 12013723795) (lf 12013723795)) (node (lf 140750240579768) (lf 129755526299716) (lf 140750240579768) (lf 140750240579768)) (lf 1925315) (lf 711652308504789016)) (node (node (lf 119307280490633) (lf 16845946950) (lf 119307280490633) (lf 119307280490633)) (node (lf 119311039013001) (lf 1153035866970128452) (lf 119311039013001) (lf 119311039013001)) (lf 62129856913489) (lf 112157702848579)) (node (node (lf 1908901) (lf 7674674271766769500168) (lf 1908901) (lf 1908901)) (lf 123709085556937) (lf 3375377) (lf 702645107706527768)))) (node (node (node (node (lf 1335429) (lf 1008889885857513496) (lf 1335429) (lf 1335429)) (node (lf 11142328850567594852390) (lf 1153035862943596552) (lf 11142328850567594852390) (lf 11142328850567594852390)) (lf 119311441748119) (lf 3522847)) (node (node (lf 110511187370117) (lf 918821190502809630) (lf 110511187370117) (lf 110511187370117)) (node (lf 516139) (lf 1153030366190682132) (lf 516139) (lf 516139)) (lf 1826911) (lf 3285391)) (node (node (lf 810733704834072708) (lf 918833287546896436) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 12027736550504384708614) (lf 129756868477016) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 7047274567) (lf 918841536836894748)) (node (node (lf 846763051944411276) (lf 1130511270958104632) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12249124497688531386380) (lf 1099005865715630150) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 974963) (lf 963856087935844368))) (node (node (node (lf 4630585349) (lf 900803495874592792) (lf 4630585349) (lf 4630585349)) (node (lf 31339638464533) (lf 114358605185036) (lf 31339638464533) (lf 31339638464533)) (lf 9076798001593970114710) (lf 3424565)) (node (node (lf 112710479093899) (lf 8265042151815214858270) (lf 112710479093899) (lf 112710479093899)) (node (lf 2056347) (lf 1153035863883120662) (lf 2056347) (lf 2056347)) (lf 193520556818512) (lf 3416479)) (node (node (lf 118208171532435) (lf 963880278936961096) (lf 118208171532435) (lf 118208171532435)) (node (lf 57729259986953) (lf 2097396) (lf 57729259986953) (lf 57729259986953)) (lf 15503777959) (lf 89620801781790)) (node (node (lf 303139) (lf 1130533264412213352) (lf 303139) (lf 303139)) (node (lf 14966988999) (lf 1153049062452035672) (lf 14966988999) (lf 14966988999)) (lf 1693418338057388088) (lf 112155286667280))) (node (node (node (lf 13221798021) (lf 819740897712635932) (lf 13221798021) (lf 13221798021)) (node (lf 65424767508519) (lf 8707836057283482812428) (lf 65424767508519) (lf 65424767508519)) (lf 6510288921) (lf 3408201)) (node (node (lf 44531361898509) (lf 98963563118636) (lf 44531361898509) (lf 44531361898509)) (node (lf 4228243487) (lf 114361557975096) (lf 4228243487) (lf 4228243487)) (lf 843843) (lf 86865915133968)) (node (node (lf 48932092846103) (lf 16845537300) (lf 48932092846103) (lf 48932092846103)) (node (lf 119311039013063) (lf 1153056756886061112) (lf 119311039013063) (lf 119311039013063)) (lf 62129722466349) (lf 918844280247222307)) (node (node (lf 10847144912192639614982) (lf 101164197019656) (lf 10847144912192639614982) (lf 10847144912192639614982)) (lf 62127843418185) (lf 3227907) (lf 1008906378532012048))) (node (node (node (lf 11208351879) (lf 7527091322972686172188) (lf 11208351879) (lf 11208351879)) (node (lf 3825655861) (lf 9076842997451894620174) (lf 3825655861) (lf 3825655861)) (lf 1810643) (lf 3391835)) (node (node (lf 29139004497941) (lf 1008906378532012078) (lf 29139004497941) (lf 29139004497941)) (node (lf 680003) (lf 17181474884) (lf 680003) (lf 680003)) (lf 8929278100447367282850) (lf 918817891968114712)) (node (node (lf 972878684850667668) (lf 16846094424) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 8560226109437932765320) (lf 1153040265016705092) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 1657386792527921232) (lf 711652306021711888)) (node (node (lf 1908873) (lf 7674728314962298044424) (lf 1908873) (lf 1908873)) (lf 14430134419) (lf 3162391) (lf 7526974227183351070744)))) (node (node (node (node (lf 1335431) (lf 900803493190025240) (lf 1335431) (lf 1335431)) (node (lf 1466419) (lf 1153040260990173192) (lf 1466419) (lf 1466419)) (lf 119311441649815) (lf 3162407)) (node (node (lf 1006739467) (lf 810734797835321374) (lf 1006739467) (lf 1006739467)) (node (lf 1564861) (lf 1098997066267033620) (lf 1564861) (lf 1564861)) (lf 778327) (lf 3482023)) (node (node (lf 47830836387863) (lf 7896107283534492270646) (lf 47830836387863) (lf 47830836387863)) (node (lf 14430036103) (lf 17181638744) (lf 14430036103) (lf 14430036103)) (lf 7449927719) (lf 1008892084880957468)) (node (node (lf 8117414155484147122316) (lf 936856485035114564) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 121510062301381) (lf 8560262142076933308496) (lf 121510062301381) (lf 121510062301381)) (lf 7986667575) (lf 86864505847824))) (node (node (node (lf 2483200005) (lf 8265105198911463276568) (lf 2483200005) (lf 2483200005)) (node (lf 134702591025301) (lf 130851279847436) (lf 134702591025301) (lf 134702591025301)) (lf 5973401625) (lf 3391803)) (node (node (lf 112159649513604) (lf 918821192918990878) (lf 112159649513604) (lf 112159649513604)) (node (lf 4094074909) (lf 118758262374436) (lf 4094074909) (lf 4094074909)) (lf 141302345490641) (lf 3539325)) (node (node (lf 118209782210711) (lf 1008923971792142422) (lf 118209782210711) (lf 118209782210711)) (node (lf 57730333745221) (lf 7674737348549831868472) (lf 57730333745221) (lf 57730333745221)) (lf 13282160193960349040712) (lf 109955995164716)) (node (node (lf 1351843) (lf 138005220065398) (lf 1351843) (lf 1351843)) (node (lf 16040730767) (lf 1153056759033544792) (lf 16040730767) (lf 16040730767)) (lf 25502253116) (lf 98959536537616))) (node (node (node (lf 1543577607) (lf 1008892084880769052) (lf 1543577607) (lf 1543577607)) (node (lf 93696104730989123407855638) (lf 101164599672846) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 119311441666201) (lf 3457357)) (node (node (lf 10035389073414974177288) (lf 918844280247222316) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 1564831) (lf 130854232637496) (lf 1564831) (lf 1564831)) (lf 1990885) (lf 109955995164688)) (node (node (lf 48932092846089) (lf 16845668388) (lf 48932092846089) (lf 48932092846089)) (node (lf 119310502125705) (lf 8707755023276515573828) (lf 119310502125705) (lf 119310502125705)) (lf 15906717924) (lf 963880284506996808)) (node (node (lf 12416508069) (lf 118756383326216) (lf 12416508069) (lf 12416508069)) (lf 62127843418129) (lf 3514795) (lf 109958679560208))) (node (node (node (lf 13356032135) (lf 7527172387765978988572) (lf 13356032135) (lf 13356032135)) (node (lf 101717107974297) (lf 118757188632596) (lf 101717107974297) (lf 101717107974297)) (lf 1827027) (lf 3375457)) (node (node (lf 1946329093) (lf 1008916274136809518) (lf 1946329093) (lf 1946329093)) (node (lf 1728707) (lf 130855172161606) (lf 1728707) (lf 1728707)) (lf 7315693605) (lf 89620399128600)) (node (node (lf 237595) (lf 15838961772) (lf 237595) (lf 237595)) (node (lf 1679563) (lf 140753864523844) (lf 1679563) (lf 1679563)) (lf 16443662547) (lf 819738698689216528)) (node (node (lf 128654337392778) (lf 1098986070345285640) (lf 128654337392778) (lf 128654337392778)) (lf 1531272257321074708) (lf 3424537) (lf 711652306961285144)))) (node (node (node (node (lf 1597579) (lf 83570400280600) (lf 1597579) (lf 1597579)) (node (lf 12282405043) (lf 1099008060578168840) (lf 12282405043) (lf 12282405043)) (lf 135804116164759) (lf 3326247)) (node (node (lf 11476787339) (lf 8264952079822667284510) (lf 11476787339) (lf 11476787339)) (node (lf 2056381) (lf 108861718052886) (lf 2056381) (lf 2056381)) (lf 1843423) (lf 3375481)) (node (node (lf 87421443301523) (lf 918834387058524214) (lf 87421443301523) (lf 87421443301523)) (node (lf 48933166964805) (lf 17181769832) (lf 48933166964805) (lf 48933166964805)) (lf 16577798375) (lf 89620801224734)) (node (node (lf 10551960982613777399830) (lf 1130538759554515012) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 130305886822541) (lf 1153040265822011472) (lf 130305886822541) (lf 130305886822541)) (lf 1112522164304265398) (lf 918821190502694928))) (node (node (node (lf 10000343173) (lf 6641539521041959993372) (lf 10000343173) (lf 10000343173)) (node (lf 6936804533563976614036) (lf 8707691942095406694412) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 5973401625) (lf 3522875)) (node (node (lf 25840603766799) (lf 100059182383148) (lf 25840603766799) (lf 25840603766799)) (node (lf 499741) (lf 108862791794726) (lf 499741) (lf 499741)) (lf 141302345441489) (lf 3441023)) (node (node (lf 7896026202252887867526) (lf 936833943771676680) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 48933703852041) (lf 9076734934150581715000) (lf 48933703852041) (lf 48933703852041)) (lf 7449976939) (lf 112161125400622)) (node (node (lf 1351717) (lf 7674512142180183867400) (lf 1351717) (lf 1351717)) (node (lf 1071978771065159878) (lf 140753864818792) (lf 1071978771065159878) (lf 1071978771065159878)) (lf 210014640652382) (lf 117653515911184))) (node (node (node (lf 2617368583) (lf 963856087935991836) (lf 2617368583) (lf 2617368583)) (node (lf 135801968320663) (lf 129751902421006) (lf 135801968320663) (lf 135801968320663)) (lf 119311374549144) (lf 3424597)) (node (node (lf 3422740499) (lf 1008918473160097836) (lf 3422740499) (lf 3422740499)) (node (lf 2105535) (lf 108864805060676) (lf 2105535) (lf 2105535)) (lf 1990887) (lf 123158389325840)) (node (node (lf 84122774184073) (lf 16845832248) (lf 84122774184073) (lf 84122774184073)) (node (lf 128107668906181) (lf 8560226106682844512324) (lf 128107668906181) (lf 128107668906181)) (lf 1957999) (lf 109958679560259)) (node (node (lf 1908903) (lf 16375676936) (lf 1908903) (lf 1908903)) (lf 62128917192721) (lf 3211529) (lf 1008923970718318608))) (node (node (node (lf 79791760533807327459983364) (lf 7896125283639350624284) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1515701) (lf 17181081620) (lf 1515701) (lf 1515701)) (lf 2056403) (lf 3490145)) (node (node (lf 99516339626131) (lf 1008923970718318638) (lf 99516339626131) (lf 99516339626131)) (node (lf 1026932878649893058) (lf 118761215164496) (lf 1026932878649893058) (lf 1026932878649893058)) (lf 15638241477) (lf 89620667007004)) (node (node (lf 1269907) (lf 1999003) (lf 1269907) (lf 1269907)) (node (lf 1663115) (lf 8707800060372300988486) (lf 1663115) (lf 1663115)) (lf 16309182643) (lf 83570400100368)) (node (node (lf 11068316684945203691532) (lf 8560181037701221892104) (lf 11068316684945203691532) (lf 11068316684945203691532)) (lf 65426915254343) (lf 3473693) (lf 7895918115857467949080))))) (node (node (node (node (node (lf 1106053) (lf 900803493190008856) (lf 1106053) (lf 1106053)) (node (lf 34637770711055) (lf 8560226073697495678984) (lf 34637770711055) (lf 34637770711055)) (lf 103367511432038939215151126) (lf 3440927)) (node (node (lf 10268778631) (lf 86864505962526) (lf 10268778631) (lf 10268778631)) (node (lf 499755) (lf 7969885233938512265236) (lf 499755) (lf 499755)) (lf 15101305037) (lf 3211625)) (node (node (lf 702645114753925252) (lf 7527172400960118521908) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 1630279) (lf 135253889826896) (lf 1630279) (lf 1630279)) (lf 16443547813) (lf 900827138327379996)) (node (node (lf 1279055281468424212) (lf 2097307) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 59928551661581) (lf 1098997069622476870) (lf 59928551661581) (lf 59928551661581)) (lf 134706416615604) (lf 819740897712504848))) (node (node (node (lf 872488965) (lf 7379517368183718068248) (lf 872488965) (lf 872488965)) (node (lf 1482805) (lf 8707538819708075819020) (lf 1482805) (lf 1482805)) (lf 9076798002144061571222) (lf 3457327)) (node (node (lf 42333143965709) (lf 819742001116659742) (lf 42333143965709) (lf 42333143965709)) (node (lf 1466523) (lf 17181098006) (lf 1466523) (lf 1466523)) (lf 1843297) (lf 3219847)) (node (node (lf 118207768879239) (lf 8265060189303468556360) (lf 118207768879239) (lf 118207768879239)) (node (lf 44535120453641) (lf 135255903092846) (lf 44535120453641) (lf 44535120453641)) (lf 16040911015) (lf 918841536971112478)) (node (node (lf 999903581552459926) (lf 1130533262801600592) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 8707854109071898083468) (lf 8707908156658962727000) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 7047159865) (lf 98959536521232))) (node (node (node (lf 13221601413) (lf 711654510547943452) (lf 13221601413) (lf 13221601413)) (node (lf 1499191) (lf 8560181039900245147660) (lf 1499191) (lf 1499191)) (lf 5973286937) (lf 3211591)) (node (node (lf 10671480967) (lf 7516569644) (lf 10671480967) (lf 10671480967)) (node (lf 4228309039) (lf 135251071254566) (lf 4228309039) (lf 4228309039)) (lf 1153045214564909264) (lf 85766403489808)) (node (node (lf 48929945346069) (lf 1130533258238197772) (lf 48929945346069) (lf 48929945346069)) (node (lf 119310502125765) (lf 1153052358839484472) (lf 119310502125765) (lf 119310502125765)) (lf 59930564993069) (lf 1008913530995081268)) (node (node (lf 1368103) (lf 7969669054559328321544) (lf 1368103) (lf 1368103)) (lf 1071978770662473870) (lf 3187075) (lf 98963563118608))) (node (node (node (lf 10134560903) (lf 8264952078723155656732) (lf 10134560903) (lf 10134560903)) (node (lf 9076653869361651826838) (lf 9076626824669780443150) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 778267) (lf 3424599)) (node (node (lf 14161207443) (lf 98963563118638) (lf 14161207443) (lf 14161207443)) (node (lf 565315) (lf 130855037943876) (lf 565315) (lf 565315)) (lf 1925283) (lf 89620398571544)) (node (node (lf 119309428007049) (lf 13959913552) (lf 119309428007049) (lf 119309428007049)) (node (lf 128107132035209) (lf 8560262135479863541828) (lf 128107132035209) (lf 128107132035209)) (lf 62129722695761) (lf 1008923970718318659)) (node (node (lf 15637717129) (lf 7969822176946659196936) (lf 15637717129) (lf 15637717129)) (lf 123159329734856) (lf 3408145) (lf 702645107840745496)))) (node (node (node (node (lf 1597573) (lf 83570400264216) (lf 1597573) (lf 1597573)) (node (lf 11142328842320922066958) (lf 8560262102494514708488) (lf 11142328842320922066958) (lf 11142328842320922066958)) (lf 122610110881991) (lf 3178789)) (node (node (lf 13490004101) (lf 963857187447603230) (lf 13490004101) (lf 13490004101)) (node (lf 516123) (lf 8560226080294565445652) (lf 516123) (lf 516123)) (lf 6510338135) (lf 3375473)) (node (node (lf 810733705035423876) (lf 963869283820683316) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 14430052551) (lf 130856380121176) (lf 14430052551) (lf 14430052551)) (lf 7047274535) (lf 963859940924637212)) (node (node (lf 990878240020267148) (lf 1130517868027969592) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12249124497688531337228) (lf 1153049061244076102) (lf 12249124497688531337228) (lf 12249124497688531337228)) (lf 974935) (lf 1008892084880637968))) (node (node (node (lf 1409392645) (lf 7896125281440327368728) (lf 1409392645) (lf 1409392645)) (node (lf 11363464596172608782356) (lf 118756651761676) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 1777753) (lf 3359031)) (node (node (lf 112710479093893) (lf 900806794409476126) (lf 112710479093893) (lf 112710479093893)) (node (lf 9224227824150015983770) (lf 1153040261929697302) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 193520556769360) (lf 3441021)) (node (node (lf 118209782145171) (lf 8265105227498765598796) (lf 118209782145171) (lf 118209782145171)) (node (lf 48933703852101) (lf 17181884534) (lf 48933703852101) (lf 48933703852101)) (lf 1908841) (lf 86868935335966)) (node (node (lf 319523) (lf 140753058881640) (lf 319523) (lf 319523)) (node (lf 16040730823) (lf 1099008065946878040) (lf 16040730823) (lf 16040730823)) (lf 2056435) (lf 117653515894800))) (node (node (node (lf 7231862348606289805445) (lf 900805692213264412) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 30239992635415) (lf 82472901722126) (lf 30239992635415) (lf 30239992635415)) (lf 5973286937) (lf 3457353)) (node (node (lf 44531361898505) (lf 918834384642424876) (lf 44531361898505) (lf 44531361898505)) (node (lf 516143) (lf 118759604551736) (lf 516143) (lf 516143)) (lf 106994141370981130044981282) (lf 10939105296)) (node (node (lf 31337759285257) (lf 138005085061140) (lf 31337759285257) (lf 31337759285257)) (node (lf 128107132035271) (lf 7674737355146901635140) (lf 128107132035271) (lf 128107132035271)) (lf 59930162339885) (lf 918844280247222339)) (node (node (lf 12282290311) (lf 107761266884616) (lf 12282290311) (lf 12282290311)) (lf 44535388905489) (lf 3260675) (lf 100063074762768))) (node (node (node (lf 13355835527) (lf 7896026204447548293148) (lf 13355835527) (lf 13355835527)) (node (lf 3825655833) (lf 1153052356020912142) (lf 3825655833) (lf 3825655833)) (lf 1810635) (lf 3440987)) (node (node (lf 1946361877) (lf 100063074762798) (lf 1946361877) (lf 1946361877)) (node (lf 1614019) (lf 114362497499206) (lf 1614019) (lf 1614019)) (lf 7315726437) (lf 918841536568459288)) (node (node (lf 7969822186296669536392) (lf 15570526312) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 8560262138234951729288) (lf 8707908145663846449220) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 1990771) (lf 83565836697616)) (node (node (lf 15637880969) (lf 7969876220142187741192) (lf 15637880969) (lf 15637880969)) (lf 1089988771729391762) (lf 3211543) (lf 7895909108658213191704)))) (node (node (node (node (lf 1597575) (lf 918817891967942680) (lf 1597575) (lf 1597575)) (node (lf 3691421747) (lf 8707908112678497615880) (lf 3691421747) (lf 3691421747)) (lf 135804250415255) (lf 3211559)) (node (node (lf 9597722763) (lf 963857187447619614) (lf 9597722763) (lf 9597722763)) (node (lf 1548467) (lf 1099005862360186900) (lf 1548467) (lf 1548467)) (lf 6376054815) (lf 3539313)) (node (node (lf 47832447049751) (lf 8265042165009354391606) (lf 47832447049751) (lf 47832447049751)) (node (lf 8486466154191170060422) (lf 129757942218856) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 7986798663) (lf 89620667564060)) (node (node (lf 1302559) (lf 1130517868833275972) (lf 1302559) (lf 1302559)) (node (lf 130306155323589) (lf 8707836094666878156880) (lf 130306155323589) (lf 130306155323589)) (lf 135805928259798) (lf 810734797835190288))) (node (node (node (lf 4630683653) (lf 963853890657894424) (lf 4630683653) (lf 4630683653)) (node (lf 103915996881045) (lf 16375709708) (lf 103915996881045) (lf 103915996881045)) (lf 6510288983) (lf 3440955)) (node (node (lf 112160656171146) (lf 963857189192777758) (lf 112160656171146) (lf 112160656171146)) (node (lf 499765) (lf 16375906340) (lf 499765) (lf 499765)) (lf 123709890961617) (lf 3359103)) (node (node (lf 118209782145159) (lf 10402988040) (lf 118209782145159) (lf 118209782145159)) (node (lf 48933166948361) (lf 8560181064089500958776) (lf 48933166948361) (lf 48933166948361)) (lf 15638257865) (lf 112161125400620)) (node (node (lf 1368227) (lf 8707493781512778776584) (lf 1368227) (lf 1368227)) (node (lf 13624729743) (lf 1099008067020619880) (lf 13624729743) (lf 13624729743)) (lf 3113020) (lf 100059182383120))) (node (node (node (lf 2617319431) (lf 85769423519772) (lf 2617319431) (lf 2617319431)) (node (lf 135801968418983) (lf 114358739402766) (lf 135801968418983) (lf 135801968418983)) (lf 123709622395033) (lf 3490125)) (node (node (lf 1225023080250851340) (lf 1008916274136809516) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 12819292319) (lf 16376070200) (lf 12819292319) (lf 12819292319)) (lf 1876163) (lf 117653516083216)) (node (node (lf 10330573028832560988180) (lf 11141341222) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 128106595147913) (lf 1098987173883461700) (lf 128106595147913) (lf 128106595147913)) (lf 130307833233612) (lf 1008916280780783688)) (node (node (lf 11208532105) (lf 127552476479496) (lf 11208532105) (lf 11208532105)) (lf 62128917192777) (lf 3547567) (lf 963882476215304208))) (node (node (node (lf 1122313) (lf 7896107269240841109532) (lf 1122313) (lf 1122313)) (node (lf 1515703) (lf 129752305074196) (lf 1515703) (lf 1515703)) (lf 1827019) (lf 3408225)) (node (node (lf 3557007381) (lf 109958679560238) (lf 3557007381) (lf 3557007381)) (node (lf 5167980613) (lf 16376184902) (lf 5167980613) (lf 5167980613)) (lf 6778560549) (lf 83570400452632)) (node (node (lf 253979) (lf 16846258284) (lf 253979) (lf 253979)) (node (lf 15772262603) (lf 1153056757691367492) (lf 15772262603) (lf 15772262603)) (lf 16443662515) (lf 900803493189845008)) (node (node (lf 59926403964965) (lf 1153029265873731592) (lf 59926403964965) (lf 59926403964965)) (lf 186922882973716) (lf 3375389) (lf 711652307095502872)))) (node (node (node (node (lf 1335443) (lf 7379508360984463310872) (lf 1335443) (lf 1335443)) (node (lf 12148170899) (lf 1153051256106614792) (lf 12148170899) (lf 12148170899)) (lf 135804653068487) (lf 3375405)) (node (node (lf 13624270987) (lf 810734801861902366) (lf 13624270987) (lf 13624270987)) (node (lf 1564851) (lf 114359276273686) (lf 1564851) (lf 1564851)) (lf 15101321375) (lf 3408249)) (node (node (lf 100615582834835) (lf 8265105215404137693238) (lf 100615582834835) (lf 100615582834835)) (node (lf 57729259987013) (lf 16376496236) (lf 57729259987013) (lf 57729259987013)) (lf 15638257863) (lf 89620801241118)) (node (node (lf 10551960982613777399822) (lf 1130517868967493702) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 8707854109071898132676) (lf 8707908152260916215888) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 135805122822326) (lf 963857187447488528))) (node (node (node (lf 11074084997) (lf 7379409283991684235292) (lf 11074084997) (lf 11074084997)) (node (lf 9002857885867424759972) (lf 7305793435686459179020) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 6510288969) (lf 3350935)) (node (node (lf 25840603750411) (lf 109955994992684) (lf 25840603750411) (lf 25840603750411)) (node (lf 1548469) (lf 114360350015526) (lf 1548469) (lf 1548469)) (lf 9445746397716005191888) (lf 3473791)) (node (node (lf 7896026205551422750854) (lf 1130517864806744072) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 57729796874249) (lf 1153035866164822072) (lf 57729796874249) (lf 57729796874249)) (lf 16040960235) (lf 123156241842222)) (node (node (lf 10773348923200854310916) (lf 8559955857719852957704) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 999913480043151502) (lf 1153056760107286632) (lf 999913480043151502) (lf 999913480043151502)) (lf 210014640652350) (lf 123151745138704))) (node (node (node (lf 4764852231) (lf 1008892084880785436) (lf 4764852231) (lf 4764852231)) (node (lf 7010591510958326464662) (lf 135249460641806) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 1008925627905540248) (lf 3473749)) (node (node (lf 10134659219) (lf 112157702848556) (lf 10134659219) (lf 10134659219)) (node (lf 1548473) (lf 114362363281476) (lf 1548473) (lf 1548473)) (lf 1892547) (lf 10939662352)) (node (node (lf 101715094462613) (lf 13154607172) (lf 101715094462613) (lf 101715094462613)) (node (lf 119310502109321) (lf 8707800059272789360708) (lf 119310502109321) (lf 119310502109321)) (lf 7584210991) (lf 109964249923656)) (node (node (lf 15637733513) (lf 135249057988616) (lf 15637733513) (lf 15637733513)) (lf 14027432137) (lf 3293449) (lf 117655261069328))) (node (node (node (lf 9740205138888510980100) (lf 8265060165114212745244) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12416622745) (lf 7305793440084505690132) (lf 12416622745) (lf 12416622745)) (lf 1728667) (lf 3514795)) (node (node (lf 86321931657349) (lf 117655261069358) (lf 86321931657349) (lf 86321931657349)) (node (lf 918844288368394372) (lf 127557308317776) (lf 918844288368394372) (lf 918844288368394372)) (lf 15638241445) (lf 89620667023388)) (node (node (lf 1269899) (lf 2056436) (lf 1269899) (lf 1269899)) (node (lf 1679437) (lf 1098992671575900230) (lf 1679437) (lf 1679437)) (lf 16443654372) (lf 711654505045000208)) (node (node (lf 11068532865973856059428) (lf 8707754990291166740488) (lf 11068532865973856059428) (lf 11068532865973856059428)) (lf 48934106488855) (lf 3490077) (lf 8264852997332330070040))))) (node (node (node (node (node (lf 1138821) (lf 918817891967926296) (lf 1138821) (lf 1138821)) (node (lf 61026049777679) (lf 8707800026287440527368) (lf 61026049777679) (lf 61026049777679)) (lf 103367511432038389123694614) (lf 3473695)) (node (node (lf 13490004103) (lf 819741997224263710) (lf 13490004103) (lf 13490004103)) (node (lf 499739) (lf 8560181044298291658772) (lf 499739) (lf 499739)) (lf 15101304989) (lf 3309929)) (node (node (lf 810733705035423890) (lf 8265042163909842763828) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 12027736542807803314182) (lf 17181573200) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 15369543845) (lf 918823944650850332)) (node (node (lf 1279055281468424204) (lf 2097403) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 12249124497688531386436) (lf 1153040265150922822) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 16443539636) (lf 900805692213133328))) (node (node (node (lf 1409359877) (lf 7896026202248525037592) (lf 1409359877) (lf 1409359877)) (node (lf 31339638579237) (lf 101164465455116) (lf 31339638579237) (lf 31339638579237)) (lf 9076770979996205891734) (lf 3506479)) (node (node (lf 42334217707533) (lf 7527172388865490616350) (lf 42334217707533) (lf 42334217707533)) (node (lf 2056371) (lf 1153030366324899862) (lf 2056371) (lf 2056371)) (lf 1585320401457315920) (lf 3375485)) (node (node (lf 118209782161559) (lf 918844282663174216) (lf 118209782161559) (lf 118209782161559)) (node (lf 57730333745223) (lf 17181818990) (lf 57730333745223) (lf 57730333745223)) (lf 16577781959) (lf 963857187447791646)) (node (node (lf 999903581552459918) (lf 1130538760359821392) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 14027415751) (lf 1099005866923589720) (lf 14027415751) (lf 14027415751)) (lf 206716105719896) (lf 100059182366736))) (node (node (node (lf 11074183301) (lf 85764994334748) (lf 11074183301) (lf 11074183301)) (node (lf 31339772796967) (lf 8707800028486463782924) (lf 31339772796967) (lf 31339772796967)) (lf 729113) (lf 3293511)) (node (node (lf 86871016292486) (lf 900818886352863276) (lf 86871016292486) (lf 86871016292486)) (node (lf 4228309023) (lf 17181229094) (lf 4228309023) (lf 4228309023)) (lf 1153045214430691536) (lf 107212852920336)) (node (node (lf 31337759301641) (lf 10403037198) (lf 31337759301641) (lf 31337759301641)) (node (lf 128106595147973) (lf 1108019661100728376) (lf 128106595147973) (lf 128106595147973)) (lf 7584194637) (lf 1008906378532118582)) (node (node (lf 10846928735012479320070) (lf 90169080578056) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 1712209) (lf 3195139) (lf 900819985864507408))) (node (node (node (lf 13355786375) (lf 810733702350274588) (lf 13355786375) (lf 13355786375)) (node (lf 1515577) (lf 8560262105793049591822) (lf 1515577) (lf 1515577)) (lf 1558297153620230170) (lf 3490135)) (node (node (lf 14161436819) (lf 900819985864507438) (lf 14161436819) (lf 14161436819)) (node (lf 581699) (lf 16376168516) (lf 581699) (lf 581699)) (lf 1990851) (lf 900803493190197272)) (node (node (lf 828746454143238280) (lf 16846028880) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 8560262142083443769540) (lf 8707836088069808390212) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 1657386792662171728) (lf 117655261069379)) (node (node (lf 1515657) (lf 8560117987306438590472) (lf 1515657) (lf 1515657)) (lf 712787) (lf 3457297) (lf 6641530511643681980440)))) (node (node (node (node (lf 1138823) (lf 810731499300438040) (lf 1138823) (lf 1138823)) (node (lf 11142328850567594852366) (lf 8707836055084459556872) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 122610110881943) (lf 3195173)) (node (node (lf 13490135177) (lf 1008893184392396830) (lf 13490135177) (lf 13490135177)) (node (lf 417835) (lf 1153035863748902932) (lf 417835) (lf 417835)) (lf 794719) (lf 3408241)) (node (node (lf 1237015) (lf 1008905280094470196) (lf 1237015) (lf 1237015)) (node (lf 13490512007) (lf 16376332376) (lf 13490512007) (lf 13490512007)) (lf 7986864231) (lf 963856087936163868)) (node (node (lf 990895282651873428) (lf 138005085356088) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 114912724082885) (lf 1153051260267364422) (lf 114912724082885) (lf 114912724082885)) (lf 974903) (lf 85769423388688))) (node (node (node (lf 2483134469) (lf 8265060162915189489688) (lf 2483134469) (lf 2483134469)) (node (lf 99517816152213) (lf 127552744914956) (lf 99517816152213) (lf 99517816152213)) (lf 6510288983) (lf 3424567)) (node (node (lf 85771370446980) (lf 7896125284738862252062) (lf 85771370446980) (lf 85771370446980)) (node (lf 1548349) (lf 1153049058022850582) (lf 1548349) (lf 1548349)) (lf 123710025179345) (lf 3473789)) (node (node (lf 100615985488007) (lf 963882477960216652) (lf 100615985488007) (lf 100615985488007)) (node (lf 57729796874309) (lf 7674728331454972461094) (lf 57729796874309) (lf 57729796874309)) (lf 7584161895) (lf 10939121708)) (node (node (lf 352291) (lf 1130534364192292972) (lf 352291) (lf 352291)) (node (lf 14027382927) (lf 1108019663248212056) (lf 14027382927) (lf 14027382927)) (lf 2056427) (lf 123151745122320))) (node (node (node (lf 1105927) (lf 918820090991181852) (lf 1105927) (lf 1105927)) (node (lf 65424633258023) (lf 90169483231246) (lf 65424633258023) (lf 65424633258023)) (lf 123709622509769) (lf 3375437)) (node (node (lf 44531361882121) (lf 1008906378532012076) (lf 44531361882121) (lf 44531361882121)) (node (lf 516127) (lf 127555697705016) (lf 516127) (lf 516127)) (lf 1892581) (lf 10939121680)) (node (node (lf 48929945329673) (lf 16845553686) (lf 48929945329673) (lf 48929945329673)) (node (lf 114912455614601) (lf 7969885260326791331908) (lf 114912455614601) (lf 114912455614601)) (lf 7315497005) (lf 918844288233209928)) (node (node (lf 1035927981061849222) (lf 108860778528776) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 62128917192781) (lf 3449251) (lf 918844280247222288))) (node (node (node (lf 11208417415) (lf 8264961085922410414108) (lf 11208417415) (lf 11208417415)) (node (lf 3825639449) (lf 82473304375316) (lf 3825639449) (lf 3825639449)) (lf 2056413) (lf 3473755)) (node (node (lf 3556974613) (lf 918844280247222318) (lf 3556974613) (lf 3556974613)) (node (lf 1630403) (lf 118760544075846) (lf 1630403) (lf 1630403)) (lf 7047258181) (lf 1008889885857701912)) (node (node (lf 972878684850667656) (lf 16846225512) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 8560262142083443769480) (lf 1153049061109858372) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 1666396741031313458) (lf 83565970915344)) (node (node (lf 1044936279761125512) (lf 8560172030501967134728) (lf 1044936279761125512) (lf 1044936279761125512)) (lf 5973254165) (lf 3277079) (lf 8264843990133075312664)))) (node (node (node (node (lf 1204363) (lf 963853888912736280) (lf 1204363) (lf 1204363)) (node (lf 7717953587) (lf 1099005861554880520) (lf 7717953587) (lf 7717953587)) (lf 135804116164807) (lf 3260711)) (node (node (lf 11476770955) (lf 1008893184392413214) (lf 11476770955) (lf 11476770955)) (node (lf 1548459) (lf 1153049057888632852) (lf 1548459) (lf 1548459)) (lf 778271) (lf 3539315)) (node (node (lf 84022336846697872777953286) (lf 900819988549009462) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1646665) (lf 16376463464) (lf 1646665) (lf 1646665)) (lf 6912794663) (lf 85769423708188)) (node (node (lf 10551816850382935736334) (lf 1130531062973005892) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 114912724033677) (lf 1098997070293565520) (lf 114912724033677) (lf 114912724033677)) (lf 135805928259766) (lf 819741997224149008))) (node (node (node (lf 4630814725) (lf 1008889886931681304) (lf 4630814725) (lf 4630814725)) (node (lf 134702859460757) (lf 135249326424076) (lf 134702859460757) (lf 134702859460757)) (lf 53332287348761) (lf 3473723)) (node (node (lf 112160656171140) (lf 1008893185466564638) (lf 112160656171140) (lf 112160656171140)) (node (lf 4094009373) (lf 135250937036836) (lf 4094009373) (lf 4094009373)) (lf 141302345474265) (lf 3383707)) (node (node (lf 6715326495144419672198) (lf 16845438984) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 57729259970569) (lf 7969930289725995352120) (lf 57729259970569) (lf 57729259970569)) (lf 15638241481) (lf 10939662380)) (node (node (lf 1400995) (lf 81372987424776) (lf 1400995) (lf 1400995)) (node (lf 14966907023) (lf 1153051262549065832) (lf 14966907023) (lf 14966907023)) (lf 25502253116) (lf 109955994992656))) (node (node (node (lf 4764803079) (lf 900805692213280796) (lf 4764803079) (lf 4764803079)) (node (lf 135801968418967) (lf 118756785979406) (lf 135801968418967) (lf 135801968418967)) (lf 123159866687688) (lf 3375445)) (node (node (lf 1225023080250834952) (lf 109958679560236) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 1564857) (lf 135252279214136) (lf 1564857) (lf 1564857)) (lf 1876131) (lf 123151745048592)) (node (node (lf 10330573028832560988168) (lf 16845684774) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 119311039013061) (lf 1153030369411907652) (lf 119311039013061) (lf 119311039013061)) (lf 15906717900) (lf 109958679560227)) (node (node (lf 1515687) (lf 129751499767816) (lf 1515687) (lf 1515687)) (lf 53331750363153) (lf 3383707) (lf 1008918473160097808))) (node (node (node (lf 40133852274697) (lf 8265042150715703230492) (lf 40133852274697) (lf 40133852274697)) (node (lf 12416639129) (lf 16375775252) (lf 12416639129) (lf 12416639129)) (lf 2056415) (lf 3440993)) (node (node (lf 86321931657363) (lf 963882476215304238) (lf 86321931657363) (lf 86321931657363)) (node (lf 97926681079912863791333380) (lf 135253218738246) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 15906709733) (lf 734173611149213724)) (node (node (lf 1286299) (lf 15973179502) (lf 1286299) (lf 1286299)) (node (lf 13758980235) (lf 7969930297422576746566) (lf 13758980235) (lf 13758980235)) (lf 16577880275) (lf 918817891967762448)) (node (node (lf 59927477723173) (lf 7674737322161552801800) (lf 59927477723173) (lf 59927477723173)) (lf 186922480205844) (lf 3391773) (lf 7379409281792660979736)))) (node (node (node (node (lf 1597587) (lf 7896017195049270280216) (lf 1597587) (lf 1597587)) (node (lf 12282388627) (lf 1153056753664835592) (lf 12282388627) (lf 12282388627)) (lf 135804116066455) (lf 3457325)) (node (node (lf 13624500363) (lf 7379517371482252951582) (lf 13624500363) (lf 13624500363)) (node (lf 1564827) (lf 118757322850326) (lf 1564827) (lf 1564827)) (lf 1827031) (lf 3424633)) (node (node (lf 118207768879251) (lf 963870383332311094) (lf 118207768879251) (lf 118207768879251)) (node (lf 40136939708425) (lf 135255768875116) (lf 40136939708425) (lf 40136939708425)) (lf 15638257831) (lf 810734798842003486)) (node (node (lf 105014031999119) (lf 1130531063107223622) (lf 105014031999119) (lf 105014031999119)) (node (lf 8117504253868195217548) (lf 1099005866386718800) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 7986815065) (lf 1008893184392282128))) (node (node (node (lf 13221568645) (lf 7526983236581629083676) (lf 13221568645) (lf 13221568645)) (node (lf 9002857885867424759956) (lf 7969876222341210996748) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 794713) (lf 3547567)) (node (node (lf 25840603750407) (lf 112155286683692) (lf 25840603750407) (lf 25840603750407)) (node (lf 1548445) (lf 118758396592166) (lf 1548445) (lf 1548445)) (lf 1013431976714764496) (lf 3506559)) (node (node (lf 1253401) (lf 1130533257969762312) (lf 1253401) (lf 1253401)) (node (lf 57730333745161) (lf 1098997068682952760) (lf 57730333745161) (lf 57730333745161)) (lf 16040943787) (lf 10939662382)) (node (node (lf 10773348927598900822020) (lf 1098959682065825800) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1071971074081079438) (lf 1153052362329145452) (lf 1071971074081079438) (lf 1071971074081079438)) (lf 210014640521278) (lf 7516569616))) (node (node (node (lf 2617434119) (lf 85769423536156) (lf 2617434119) (lf 2617434119)) (node (lf 9076653869361651925158) (lf 17181032462) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 123159866572952) (lf 3539285)) (node (node (lf 12013707411) (lf 1008923970718318636) (lf 12013707411) (lf 12013707411)) (node (lf 2105533) (lf 118760409858116) (lf 2105533) (lf 2105533)) (lf 1892515) (lf 7516741648)) (node (node (lf 119307280507017) (lf 16845930564) (lf 119307280507017) (lf 119307280507017)) (node (lf 128106595131529) (lf 1098992671441682500) (lf 128106595131529) (lf 128106595131529)) (lf 16040935654) (lf 963882476215304259)) (node (node (lf 1515685) (lf 17180983304) (lf 1515685) (lf 1515685)) (lf 15101206733) (lf 3326217) (lf 123152819290128))) (node (node (node (lf 9740205143286557491204) (lf 918820093407363100) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1515673) (lf 7969876226739257507860) (lf 1515673) (lf 1515673)) (lf 2056395) (lf 3539297)) (node (node (lf 99516339658901) (lf 123152819290158) (lf 99516339658901) (lf 99516339658901)) (node (lf 8412634141899923931268) (lf 129756331606096) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 16443613413) (lf 810737553593761820)) (node (node (lf 1286173) (lf 16509747227) (lf 1286173) (lf 1286173)) (node (lf 59928820162629) (lf 1153035867104346182) (lf 59928820162629) (lf 59928820162629)) (lf 134706416615604) (lf 85764859985936)) (node (node (lf 11068532865973856059404) (lf 1098987169856929800) (lf 11068532865973856059404) (lf 11068532865973856059404)) (lf 65426915254295) (lf 3522845) (lf 711652311524687896))))))
set_option maxRecDepth 524288 in
private def p19918 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x8c611882ac996711b41e04cb1802e02ba657c35305de10441324cad88da0ef2655c2250211186e31e861a995311ac2104ca786e60e8a624cc490a6529ae2478a6a990f321c2994ca588f210aa651c3730775156624485588cb31aac32c45738ae6120c07283ec9943322c2ca41cb835a072a647c1ad0a1a323a2e2c50b0b891a2628583068ccb100c23386650d4219b220ec5df0d1214ca12ac41d04a90d460388350876f0edc24145ef85de01c420f831488eb017c2f743c385a209821dfc3bf08ea0f0a625c4fb18950c061768045060118c635b86310521096628e8258993f15c42ca4c9d89ee020264cc16300760242649c0611936324c30d4c9585da0c02351c47908ea10822f5c6a30bd5323e12481ca98f3015c64a807e834b069462f43518a3a0bbc1a88c788aab323c323425989f6326212ac4170905020e12a82590559020629e855480030204000808299330d1c29c4a6382ba298a625c2ed193110a621485508c83312c3204c998092326264dc1ad0a2e072a64cc35b0601325e17381ad0a2e072c184824507f2166a64ac5df192718f43248bae99230b9c28a83fb0611323e3388618991b14845ff8c8b89c2157a644c39b0165103e207840b0905321e61d8682990b154c214c4e10af9109e21384730851320e22f830d08b132062818c3e97b70bb45ed4c7f80fe177633885dc84cb149c033831484c7098c14e826498fb00e42ce4b9983562e6234cc13b001202422f0c6990bc131ee27384db18f3104c18a468b8012001409b4617800a04e22f7c1ad01b2050c12481cb0232185c121c68b0bdd09061218295048131de24f830d084131d624c84be98e7126c2614c7186b213ec29c4a7198e229c40a78acc98e305340a98a728b0f0dcc1de45818b0e134c2c04559802e02ac0c645578ab213442ab4c6f814e2af42a781ff0d5e187e349861e98db02540574c6b818600820e7c2d5039d31a606e813898cf133c268855e97b32f6410746898c7a1a22632c501181506f60d5802f03f206f2631c57117fd318606e810898bf02540634c5d893e120a2cec095016516662cc84db0b392fbe0bc8bef090531662348c5898b7126c25f8c5988da0eea263c2ed090a0c0a0d2c4a303491316263846909891b06360863b852218fc31d462f8d4218ba0c8c1770321311e24e84be8c87015c62345c58bb21714321830698af004c2754baf8a2e0c1e173830685f70bb417d4b47968e16945d74c5585ce01841844c5384360ab2628c0490209313e30985d8989b039420583ec8c1f183c625c6a50bb531263098682988f0b9c183807d188b190c35185d88d6b1ad435b865692730cf41918938929b263c115894c98870fc4620c6ad0cb71a8432d4c3f85da0d7401f8300987b13fc2a945758aea15f234fc6750951173e2e7869e85ef0b9417b4c3b8d46190a61cc1ab037930ae03280908ae716b42b94bdd85ca13bc19782f69743126c25f45738ae6120a5ccc22b09e200cc0df40b781ba041205ac0b5000e02da59dc3d101a92cde16a8bdc959305d41638111033516ee2c685ba957b0ae455dc54f0b6d2a6e0bc81a4821b151c5e84107820e002408645c980920bf22e3c0030b92171a1c8c099072202ca535c4ab14b31704526cbc70ce517ce35085f284b713ec17d404f80a6015402b804f149a2a6c55d81db15e2096c2948af70b42075c564425b83b62bc40da81d7039e2b2412d85a115ed295e27881bc949b033c029805114ae2a741d78a4c94af033c02a804f14ae2af40ed8c2303ae2bf412d8acb0b422c1252bc05500a2013c61c852b14d6075c1d781db14b2295c2d28a5294d70bbc6154a6984420ab2533c21b04bd29965328b371672167c59d4a6594ca2e4c2d18ba094cb16942d08b9894c7037409d4a6194c229ac53485a514c929865318a670b422982531c5a30b3e298a61cc3af14a130de1c9848287570e9c1d58419090530d6283804b05fd30ce352860e9857104c1a583148cff10442cd460b890a0dcc1ef839e8bab182c25585d50cfd18066158600986306d40e74c2f81ba04da616c3e3097d30ae35b8672985313842bf4c2787660ee45764c25983212aa609c1771825308e0da852b039d308624283e3073d30460bb8c10983f15c42be4c1d8d4a1902330c6b70cc1306e2fb867498332f3433a4c178cc21adc35346678cfa199a60ac5cf0cc9304e2448c11857e0642607c6410d4a1a12606c2b50b69302e29e855298131a442b34c078a3614e2602c4cf0b2d300e56a8b0f0b4a2c5a600c5d30d612ffe29085968d231ad435b868c8ba317443484bfd856e2f8a5fdcbc70d4d2fe635c8bcd17ef0acc2da4bf5815a06425f9c1b703720ab25f8c3770905175e2eb862d04a517de35585f697df03940d24bed85e20bcc2414beb88622fa61f383f497cf2f3c2b54be58a9207fa5f1c5490b6d1aa635486ab0be106160b9818497c30b0407f818e831b06440c682c102112f7e13c816e97bb05e409081a497b7140c18046818c1a184e3518612899b171434084cc97b3170435e86258d2618925ebc20f0d1a188635b862097ab037401041a782f2069a5e9c1c103dd2f462b385b7179f1a3c5e6c6ab0d512f2e35b860097931afc304c67d0c112f1e35b86b4978b0a5412f45fd899a1a0c35186808ba7174c2fe418f82ee063a1bcc3790775) (ReplayFast.packedGroup 6 0xe722fec48f1ae22934254454d8a9a15142fe4da385aa12840998a9a8b07136c26785829b4312840918a9a83430b5409781a09b3f366460d84a89b3b0674300c6010951366e5e38bcb059e361c0ce855b01720f12652c49f194a0f126ccc2b70146061a6cbcb5b140a0c7c5bc45fd8bfa14ca1decd05077930a627f8c290aa5070e28281c29b0b0b046c24d958b1a1012331cd4f0cc5364e2438be09b2307c43384d8f87be12fa6c6c2bd04fa0b8a6c5c1f10a9602a40ff4d759aea1ab26c4c55d1b0f0b3c24b85c09b0b03fc0c54c8b89b6322a2bbc57707d9360e15e82e2957716a469885be8c4f18243134181957630040c04d818aba16f26bfc2bf05c535f622385a89af707c40ff4d7986e60e72202c3e7086210126bbc499098535d632d83f49abb124c6ae44638d6632e21c5cc090ace118c1c5868e9ae715740864d71891e34aa35ac3e7086216341fa86b50b7d349e24a82cf0b1a349c65c4d6f8aba17026b6c21b047d35ae5fd85b29abf16246af4d698a0232526b3c4971a5534962d48d250b69359631e83869ac7151c1c3422d856a08b26b0c487031d357e09384248cbf17fc32f4d5d8b1a16fa315c6a7181908b6116862b1ab71ab42da4d5997ce16c26abc0ff047d3556074818e9227163c4894d53893211442604d518d72353e5e68cb89a9b11445d04d4b8aba30226a4c26d0b1e34ac2238d329a8f2f342d84c09981217021c5c6510715351624e8b369a8710d42564d41859e16fc5e4819c9a7f03ac0c24d3d8226247a69dc6b91a732f346064d3788c60e2a69acbfb0b6934ce2d48d318b9e1aea697c65b07e134b62438cc68b27164c2df4d2b8592163c2df4d239a460e22694c0f50301349e5fd85be9a4b173c3564d238ca617ea333c6670d7d18f631e86b09a43043c2c482609823121c6084d1f890e064268ec2d104ee0b8a59dc0a70176067459d8d1b8bce181a68cc0550652145c03f8c45061133160ad8c6886ab0d546624d17808204222b9c46b0ae53456020810b02ee06242414bd580d22f5232bc51703910fde31b865707ed32fe06f82228d3301ac65f43a589e200a42ed85d91866184c33481bf074a0ac40f884ca8c53128454d404f80fe013c00044cb8a1a01541d281cb042a0b1410786250c51071e1ad8c94822f17642f586130bb606b4677824901b2132c0e38699022d32ae27a8caa9a2712840d343998732141e02282fc8097141c02583029a2307cc156453f8a7e07ca687c02b00fd34361ab8c949a17104c1a286a4883b009428480cf0ac6107403e4d098a0e012c64a4d07874e341620684090905340e1c7848299b7011466d4d01840e0e92643c509190d19ae27d83590cd52f6e0248bda8cd7011433546398716194c31c43b7868e32521dac3b5076d33fe27c853899fb13d417b4cc189ea3302288c511004a033c3214cfb8436098267cc0dd153533de28981c8989f144c02a80cd040e01f462781c899eb057c6154cf385ee303c2994cf1806a08ac0df4cef80be09240e54ced88d21092675cc970c1933a628c853899cf1b042de4ce5807e0bf2671cc3304d606fa670c4a31535337e07f82c119bb12240c74cdb872e0bf266cc03709e214cc3428c1d05ee0df463e4cab806e32ac0df43a58a1a07221d0c3a108da0e9265fc525186100c665f8030822f03640a1811699af12a431a867499ab086c11d4cd38a7e334604b81f28d570b4c3554ccf8912331a5eec37f17b9323e02f8c8e990f0c1c2b18c86992f30ec5d745cb890a0e72018c031192d03062e580c0999b00fc665c4fb05fd33262678c3e998f0afc0c745e18a36327a2e5c5e10b95171e04985c6995b00fc0338cac998b019c3504cc389f632520d1c4a3034533061c082f6997f303c6594cbd8936117265bc37b078132ce2778532995b0c542678c949943155464d4c9787022f72637c0dd0d6d30f6239847907792fd624e81a697cb2e8424d8cb294af126c2c346b7827204ec16a86ab8946069a352c52b06291a8628e83148d3302f42e346979742126c656469380c2325a2b9cbed0ae519f60348698831b05dc0c6467b8a423282338c2b918dd19be29e8c3c8cdb0ae45f2466b85da32da334c1ab14ad16ee24985ba832f05d40cb419d82ea067231fc48917e906fe0d581be830f05cc0c3418182e606020c1c1730305066e0ba819a833305d40cc41c7835a071a184c2e7061107260d681c886170b9c18545ff8c7e17fa2f4c63f0bd1195633e867a8c7b19f432a45df8c7a177a323c6710c8d194e34986528c9b1a4c32645e78d26179a315c6a10c5518d635586348b9b1aac2e646518d56194231bc6b70c6d18b635b862c84331a9410c456f8d2e15ba233c66d08cd18e633784668c6f19a423346358cd6119a148c639052118ce31a82908c5318dc14845cd8c660a4210cc6290431000e2e680028b97172c0014c8589fe321265dc4e10aa531ee0388c7a9937018464d426585de09920e7c1b5039d06f627981bc989b0bcc6264baf80c22eba2e4c2ed0b91096e176825a83e706dc0f9418b82ee062a0c9c1770325070e0d981c285fb0bb417e430385da0c0a18ac2ef0629088e0dc822287db0bcc1f641a382f2068a0d4c179035106860bc81a099730aec2da42ff85da0bfa2f7c5270bdd308e0398c22986b0bb461a4cb7872e0bfa65ac58f0f09)) (q (ReplayFast.packedGroup 6 0xa4630482909d2f0ae42da4d579aae0a746c64e2b857238aa2dcc61f0d5e16e274ac37705593a4e05d8d409d2300ec0824e8f8d7e18246f145fb8bf607fa746c1c504bd39ae71586229bcb0b343108de49c9701a409b462d84da0aec7354251858a2f1c31682510c6131b60228c6c9c83317c0028c6c9c6b0dfc67e4e33859a15741074e3185a6069a713c5310ad5032e06585669c432f342da485d99721ac42e98df28c4f128c59b43c384360f0a126c2bd049a0b4c2e182e288c7223c73088e2849b118c1668e33049a0b4442e81f11c260b344218e3f1c160714313485d90a63884725424d88c60b34713885d1c820ae40f8824d1baf1a9c2da48cf8c06181c2e686251bad217672586090d7e233a231c85d08c638c2719ce350176118c71946278c4e0822713ce27114617d4745c2cd1796382a744c4610cb20fd21c5c3d3059a15741c54e8781da0612742cbc71acd1ff63fe88189d07163c2d44d81858a3602740c2d305c539fe292855e9cfb0a741714e3f892e0b3c10d825f1ce616240878e3e830702940c14e7b8576376a738ce710c0939e663581a29cef23ac44b8dbf103138f616784971c7a361a48ec58d123939d618e89f69ce7086c12e4e718be6055a737c4a31cdb2a6c03481a69cd7163c69245938d4e2f1c2c9424780ca04da100c247040139a6186849f0775399e01c80909ccb0f6429885689793399447547fd906e2f243fe4115892a0b3c2c981151c7939964908e611145398e1668d5c99cf2c2c5868561161108be11782ac84030b14125820119cd391e2518a9b1c8e069a730c2cb1791397e032813a8d2b17a434a4e5d8cb217c272dc0090275396601d8240979315747058bc91b0d395e08882529cab01dc22681589ca7125c5644c3d987a108a728c58f0b79393e09d821d843a037411d4e4d8c3e181a725c88f1c16230a724cc6b034d36062c78d8084a309442de4e47823631aa722c3d31259390e1868368849b02ec1264e41911e22dc6fe88429c730c341df48cf9c72233a1c6c3cd05ea0e3271fcdef1c7b2f240cd4d219bde34840cd4e3b9802374a126c1751796188412686309c73359c4474e0b892e382a6f2cde5041538de45b866d111d07f62a481f103f938d642180bb10b938ce4478d99108538c64618d9910b9389e71388ce98d703146354251851e080c1284e2f85960672716c6031c572f342db4e298576118c0c24d25888e34922fdc61f0bf5389e6cc886e9c4b317c002859c9c4715f411e4e219a9e180a70fc57d047d040e07d810300413876282857c9c37369c54d4e19838a299a70bc4891c010a5e15182970479385654d8bef0275236e2a488da849b082412681969c273664231c5ff08c5384615c8d99180216da6e3c0fb00410dde1ba837703e50e8e23884811b8e0e8a707c18f032201040594e0d8322063c020859c9c1702ec0ce459b89a6133c2cd4e09802e04ea703c57d1655381604d81f29beb153c6fa4e0387ba0e82700c3dd194d2f9e2a383d317ce37fe2a385b69bfb2ff46008d989bf715245904df5814e07fa6eac2c1031d045e24f83c080bf017c08b4b3b85962cea6a5c2cd1a9515ce23c85729ba30c746ea4dc3864637426d7c50d1b85013e02a8dae805f00bc0274c878646321a018c32f0061156600385589adf0b346b7430780ae0c1a6abc2c11aad34fe1598d3e9a0301546804cc1805e3302644c045191108660d882189b530adc6d44def892e37d22c9c2c90b25379e24d8dee9bbf126c6f34dd38576061a6e4c4851bbd33f601b8cfc8caf018432b4cc580ca3312685c0711a152d1e1698bf4967f2d1c2d0859f167d18fe0bb863e999b140c6e946a585de37221afc35f199901ce03986a49bef0b3c5e58bc71bed37e61698da09bef125c6fa819b0b12043c2124df5859e16fa6f9c0ed1be30aec0c245938926164a6f7c37307be0f022a6c54b0a9937b62938417062937ae24784a89bd312342544de7890a0f7c25e4de5978e17042de8465049e18c26f1c4950226066a6f0c4a9149a16fa090c12105aa09726efc37307be0e8a6eccdd9078137762ea819c9bb702940c34dd998be01b41dd4dd7848e08226eac02b0a16111c03f85d9187610c41844cab986632aa6e9c049060510a627f84289b6712ec2e145018a0236ca6e8c061190d312662481c899e30f742c34c7f90e6028c4694c5792ba25a418d8960987300dc27a8c38802b005462b461199e2053463f861099e313d46784dcf9b9e1dc407687829b9f03d407787689b6318342f5811887371404022839b06050bde27782f686870d0c6d84c25984a16da6dac0491b693736093816a8c1f183c5cc4dcb8f4a02a43e04db98a0636e2340c68118710c1e18f83069b9305ec0be81b500e600826e3c48102ee11c40be80b5015e01141ce4001828e00026e2c4970339370e27685329b830aec2db441d867a13c420e4dbf892e359c5e48ac88a230c942884d1982920ff468c4dbd8076042a6ddc7cf0f0e02a43d44d41892e35026dcc35705f5070e02381c29b6f14046db4db386ae36ca6dbc39501010c2602b83089b6b05ec0bb81049b6314046d84db3872a0bea6d8c39505fd36be0a9807e9b5b326c30c86470615013e0de86110bba013a6cec4911b3936ae28586429b5302a40c34da7825604c401041c38472070a6d2c2ed05e2) (q (ReplayFast.packedGroup 6 0x3c6e1f78e289e330bb45754f17819201e278ac051019a0cf403e4f1380a600a40a3807e97c70ae45f14ea19a8a3a82786cf0d16122bec1918aee9e2329dc787c3ef15cd3c367868afd064e2bb2786c33906422bc2785cdb3130d3c2602a8c4880bb01743444c0f97ba303c28585651965387670e897c9e0f142c1834f0580ae009c0a6807e9cff16bc73f499f98760c1a4cec54712e924e649c893d065626724cbc99f132e0c644d1467f8b5a149c33f4f0380a6051c6874f0180562f7277fc4151df938762d68e1c9dfb16b477dc5290b2932862d685950b2e0fe41228ca118a938fe2d785ad05de38fa021c0430b39009601280cf00f9343e19b8d0e93671634474498f936616844c7498d8b4226324c5c5a11315264677d8323065e264277dc99d063a265233ec3530826057c33e47d98a92153c3ec4ef9857e062a624c50d189129ae2ae8a6a9bbb0f6c05d8ddc984b0ae42a48c249bbb12446ee4ef7893a0b4c54d42a5854a0a7c12e4ef580c60242779c02900f9315628b8c54905720ac3e983c90fb120ae1eb83d1124d10f641b843d10550f561ea83db0f9d371e0088dc6853b0af414e82e29de3112c25648c385a6230a777c48703253bb660c8cb89dd70f845d04ee9859e3572360c1f10d8235ba6bacd7518193b9e1668de09aaf09f46ab4dd180ae37422acc1770ab13b9615f8e80877b127c1de4d9b892e366a35ac4930d6929662478a5909513b8e2098ed493db27b41978a0c9dc32f3474b4edf847a2f6c11d4edd802e04120c3c2b7030d144e05d85129db7300455e4ed980de31a2717c0bb1c5d108e24f84229daf333414b4e8f88e63a3a76ac07106293b4e0078005015d3b1676189ed1d8a2832768c4cf06290a7614e829304793b3e00b8009016528ae1c28a2a9d9b03840824ecb80960daa764c47708fe0eea763c33716b13b0e7618b65063e2e02762c31d13f13b0e1958337169d3b0661a82fb0b92140c1204ebf89f213f411e4ebd891e12aa6f0c48f1bc13aee244839c9d7306cc0da81ee9d6f029441c4007800e00140634eb596ee2e4c1958a0295a3333411e4ab1956207e45684601892218040cd4eb3814e028c41f4eb18a0615f2229c31509b60fb2091c12308a6108a757c06900d639ca22bc41308ad3ab626d84cf0af93aae5e68abc8a270b2c6ce44758a2611d2747c4790789387e32a84ac849b093470f4e09801e3822746c2b91a4939de1e58e269c6f38dc6bd4e57856e3a1a71bce370c39392e6b78bfb1bfd2a661648a9882af09b40ab461180561842698c37307ba0e7200acea7002a13aa12bcd291c95038e12b80e29a53005c00880c6802b005400d80c681c7038c2bcc57904450ace1598d288b57360469885aa9c37189435e8d809b0709ec6c148b79826028445b48c38942386a0cbc8c3032d394e1698ce09c170b347054c298a922cac6148b2084a32f1c12884651a5538ae6e28e669bab032c605c58116552a6672986050c5e163c10a82691cad238e1678e8f1ab9045e24f8dd5022d181e168827505c517362a48e2a8427302c29e8e768413180c30385cd0c4a084c746820891b7238c2a388da91c72a644714ea9894605dc5f984890c7e0dcc5f785b29d4f006400980c684a709a41294e1985763862752c57b07d6088a110c22104bd3a8e1a780909d4336842cc4e9f802e02c274ec0ef0459094610a8250851f0c341b7420b851e084c1054e9b807202c274cc547071539de267855e9cb7087c13042518b1e0942724c5710b2d38fe28e84ea9c6f2f1c6b7421197ee1ac42e98e2c8417097c0e2820a83f70a3c11381fa841b0844145820c9a7f34fc5fb4e2d856603d40c24e199cf630046ff4d3b9a76359a69fc6b10ba634fa48ec58f123930262ad8c089bcb371472d80b29a67163c6994dd5878a0c341f24dc7800a0412023c23f008e08f26e2c00f000a02ca6c6c497059e066a690c2cf1b8930f674286a69793155c5904ac9816e39ca54cc54f126126be0f1824091ff0c34475c49f1879230e2f98604916f0ae42a485b90cd9225e26c85528a7f156c6c3409b813614fa065c27b019520662b88c050af91ff633384028b6f0fac24145b389462fb472445058c0a17cc0aa42c1858205dc2448cdf0c7e15646e38dd48197170c06544638a920f0e2ae89ae8523125c1678bcb178e3482126c23b0a0a08fa107c2d504bd07f62c38e0e83770a4470540cb849a0b04740846301960ae410781f1078622dc2a4855d037607f435385b683fb0b345e386211bca16f41058bc90b1238620ddc55d03e20ae414e82d1047a228c0dd8de50c3a07f21e1c24d05823a040658d57041e0b343fe8a9908c5083e12682c11d02118c15c80cb1aae225c40c88ff092e15241078e77043638fc0e8823c841f0b444758e2d1591032e12682c11d02118c1e18897116e07c416682b90a9215742d986a70d5e188430f85d1041e032c71b43c3918609341608e8108c60f0c54cc2e31d020b341688e0b017607c40ba813f05722f2408888cf14a62a640348c5f185e062a1e1c8ff0572125c16785490b661a9c5e58bc71ca6066c6f788eb021e16241e148c3849a0b0474088c310320b343fe48c3849a0b0474080ff1a3a337c6c28d8d1c4a0a7411d850503820784059816702e2003c00b813d0826114c2be83e519160efa231c4631185) (ReplayFast.packedGroup 6 0x17d435389639ba6370405085431b91257e1678bcb178e34842e080b90ab6379a006c00d17a9230e00688c282070034081494f801a39e2160c00d058125360068e46929700346354939801a369a275c00d09d5008600680208cff0cc471a46198a1a01540148619039619fc136807e8cff13c467185da8c33015427880290c2a186461985dd037e09bc03f467d80aa0e9470146438b863752295c0cd0c8505860b083571b72116c1c9838f081d145602b831f09ea1454014852b00fe09bc0df899f0c1914ae4cf85d88a4314844e7831b1399148619a832915b50a9e4c38deb12de25ac29585211b6614b470e847f08ee0a8415389390cfe17bc771825f0a460f0433e81ee8cff24e415082a704ba19fc4a58997129a269c197899a929b2534197898c929b265c4c5494b92720a84153825d0cfe263a49cc2a7127214b44c88c81007e0a8467a825d131e16b466485968a4314ac4b5896f0a5a37ac4c38e1d03de170c70e84bb12ce255c4a9895b09e216844c18caf12c6370c2908ca08a5707646f58c0f1982261c4b7896b0a5625344a58eff131d252e70e82a7053608ec0b3894f103a24dc0a0894a8a573874153829b047614ac2d68db30afe265c4af4c0f9982261c6f5896f12d614ac70e85ad05360a9c0ec8ddd047a2f6c6d9857d12bf13fc70e896312a624dc4af896712ea00a46074ddd8b0225f2660c9871bd625bc4b5852b03b236cc49c452b854e01cc20882a10a563b8c1308c2297f700a4029807e93132fec6f7496b92de37ac4b585a512b5242e48588c90a8e232a485c54f0a92242a4b7c96f1bba25f23acc5490eb1253670e894d1311190666086410049380e02a8ef292f3024401d81928a4314844bc445f8976117a624c27b0b01016e103805b189137ae1708986932f16b475849919322265a6d6c51700c236b26eec5ad09f215f26d2c52b1dc535ae01d806502b602426a3c4cf0b292fbe0708bef0526063a188c3111949060615d80a90301185e0048616844315c4110401b85a2006a533c27114cd350e2478d6e9a670f6c535c2cd14d533ee5628b25040e2972385c48f0e151c163828d70803709c467d400d801a006c2e18b2a8d830b343604d238afa28aa0ddc175059e06ea689cd470ce9315e22584a897f30c8c19e89e897db2fec55e4b7387ce03bc6ba4ae39ad6361a526c38106fe28c2515cb49178616845dd499d95ba28ac57f482b85023a1a1eac82b079e0f524c2c32b13d525ee70f86b092d309c417149619c5a197c1fa495d85ea2b723b0cf1114e51d7615e874e8ea716345fc8dee8e9f086c138823e8e8b086c13882d104b91c661668a588e170f442554705949a129a1e1c55f07851ba624283df17411b1e0538a3089cf2d0c5da85a51759138e1698d1289bb121c26044d596120c7456f42f39d860ca419f833516a10bc618d832713dd0bbe19989fa85db2b7c577831f13a507966998d2a80371354273857c801b003427184d50036079424284870aa21c2c38c854715fe0f4c36341e585da0bbc26a84e705e207942be897c85e3006c5d042ef89aa139c703401b87c2006c00682ed0e0a121c17882f305de0e7e24d848285df0f8400d875d09c613541ef874f0aa22672176c4d509ce15f44bd401b85de0bb41cf400d85de0bb4006801b073f0e7c26e874518ae258418c86e889bb0bbc4b1831d09ba25ba3a2c74505e20bcc3a98761096212dc241476185de1374786475385e20bcc25984b909051d161cf82ef15f21d1418d86e916250e7e1cf82ef05da257c5758adb12ba0c840f28ade8037003417782ed0ea613743b08adb15c20c9c00d4761801a1d843a9831b0037353c33a84ad00351d8626a84e70afa0bbc57a475583d6277a3a9c00d0ea60bbc176875515b60c8c570475586320cbc578475389ba00323a2c2ef05da2bac18c8af889bb0c5c26e84d50a711d0619b8e748e4b1d4c6f846ed9db636a2245c48b1cf51b6e1658ddc824735946e0400d8246006c00686db0dd326144b2896703ca2c1a36dc6db001a1ba478d8afb09722c4a374c6db1e3625ac4b4849b17d9048e36d800d02463c6c25641238dda048c37482ed0cea17dc5e68dd31b8202842a18e028ddb1b6c37686750bee2f346e983851b811bb60068ebc824700343748eed0245122e0528d22824712ac24581228db700341cf86db0035048e17782f3095a12ac6a1844b09221d8437681230e491b6e65c86b10caa3af21cfc39f1e320bb425984b912be25745f6439f89aa139c176857d16bd007e5af84bb16e50036006801e83cb12dc2588bec803f1354273857d05da2b9a006c7550dd2353c33a801f001a10b46f5801a803f00341e38455073e2174376400d9b4a0f1c17682ef06ce0da404781ed03ca003400dc2110db500361e3817f09c6135400f800d09ce006c082857d04820e7c2a880b10e8a08443a0439f890a0e7a3a2c75515c51b6e36d80cb0e892b8e1768f0f07070e0c5714f0f85da28a26d2c48f1dda300621f84a88eab0e041bf8e3a8ea730046e046e98dd2135427382ed0afa38a47878b0e8dd31ba41fc84dd09aa139c2be85950b1a2ca2374c42d1b4a1d4c37487551dda12a26d2c4930ea63c74374c45110ba1ba24c2c4bb130a369278ec48f0ea9369625d84af096a261c5f6439f85e20bb46d2839f0a86028471dce3b1b81)))) (q (q (ReplayFast.packedGroup 6 0x2c640f589dd03d22b5c0fb8317064a0cec57b8b110d420ee4625841307f22c9453c8475154507de0ad8b1903d22b5c0f589dd005201540e5807f0bb2096464b8af68397054c0a68b11189629e20adc41d146e02546448b1f0aca072c4ee815b0672271a0adc063008a143427885330d0a1a0c6198613192e2bdc1a4809103ce2b5c5cc8cef02b5072e20e8a37012a322458f85650a1a13c405c897f13020154014833d0c3236bc7848ad70d0a1a0c3438c330c26177433481bf039601fc0fb81f5042a0b1431984cb0c5e370c1298af7021e01b416b81a4883b02e44bf89e913ba015419e80cf083a19f2517c2e1165927a60f38ad70b4a271e588899f99022ca20adca7902b62a8a4cdc9771649265e1dc8a5c92ef0eb45824963875a2c92280c501163d25762848563065e32cc3428c1d09de083c67e802b156e07844ee49598b4a2c424aacb1112a7169459682e115ad25460f385a515ad24de3208611146e24864c68a78923f03d41fa48eb84ee1662467c009000a04ea3a0c0f517d50bc619482f08ae70cbc3a0447388e615ca438c2d114cd0176191805c840f064c4384201840e0802452c2c5119d0e967368e14851301541d2420b8512082a2d9c1790b651f667048de48eb30ae46fa457388fa15ca39acb27040e297a388c70d05b62c9a386c4e509be157a383c45509891bfe4aa8947040e25da16ac2d50e551bee2278eea83771bec0dd46fd945a28a41998a2e8df7028c05287348de7085474e46e58922315a290c5470e69083e1978cf2837312144cd401d836a004c00e81b90272083c09d42ed8a420bb233bc4871dd5181655c8ad9045638a22c2c5490df50e862fb8bcd12c50b5636e80bb0e7d06ee37d80a70e0d06de0058019015e337405941218242135c274857c824300640058121146a19dc05741998192277a090c1990242139426b81b304ea154c558419984ea0484397819905aa1c6c75380bb14a50666090895912b62fcc16f8ad88243099c0da81b902420b4412f41218332099c0db8589036a06e4090871b1d261cba0dbc1990dca099c26b84e9037206cc1378731057a388a0ccc19905a216140d9800b002606dc04881bb03f2271c1d080770eb10e862a486f28377099c26f8b1d19fe3ae20dbc1b7037606e40d986f7055a0e8430246f792a207e44b946058146029c05086fd1c2e1c542a483dd15fd0e860dd80a3014e02840db81b9078e033c37b82ad0dfa0e8430287150a920f6c4eb871106ba1ba2302c00b003a181237ec2bf0e0d1bde0bb83a30e0d1816244818c8b0b139426b85528377139426b81b312a6154c0fc89748333028c13381b5037204842c286f70376066413186fd0b123a4a0ccc0a3036a06e409086f70366043c093870d092a0af411d815b0dfe03240cc8605182a0b4412f858908091bfe49b893505a22fca0ddc5850146099c0da81b902421bfc15886f703663a9c37e80bb03e2293c11381ba85270a4c12e45858142361426b84e90b0a13940d98ab503f2154c58e467782ee25f416882bf17e5094e10a82528be7163c3e545599686168c5d645158fb21eac2a387b081630bc44f4400f801e00140584449893e0c34678423f843609cc11f436595ae2b342cf8ace847323ac1df810f0ab638f20c9c1930f9907ee27c8c1e8327064c2ac88a5057e0b3c0fd8921090e063c07486b5123e1144374899683f7156445284971802156445284970471064e0fd84870b86064a0fdc8290ab222940fd892111da0b2c2258d9d0c0202e40878de114b216242ad82071a7a32946118c83157d08e63398bcb1c5e23b20fdc2bf031e20a40c98559114a1f34471891f03f612ec2238991161e08e411988191d5a2acc5668b110b422c246388cff069a2b7c1b28aef0a2a274a0fdc499057e063c2ac88a5097e113c0fd88d107af3a5c4af86a683f7245c48d85c9079a25720c9c1fb032620a413e8c0a83270afc0c98921090e30440c787cd1336126c26084c307c2245c03b89df1b8a32620c9c7cd0ab2229424883d71de219dc2f98673178e2f2c09f81fb04ce0afc0bb82cf1a42361c6f78de3033602e42ad8589123e043c652899f06260c3448d8917054e12241b9844900ee34140ac8a1301d2399c0c943d78ab222943e683d107ae246a59dceab0ce90f5e1b982cf09220f1c1eb8917167606746f180b9123e127c1868586967712445e586090ce61afc6c3855b1cd2247c21b84a883f7156445282bf05c6125c47682c30f9a234459d890303f602840538c13123507ee15881f11d162b640dd861d03f52cee2ac88a50f9a02ec4688c0f12422cec48d8d9d19be11044144c0f857e121c4cd8e0d14bd266e24d83df098515663a4869f0b861d2434f89210ab219d45e682d3181a360c481469f857e121c68f8c0f031d156634f8829057e1d24220899b123618fc2ac88c31bd2247a4cdc69f105211043e683d109591a7e6fc891f133610bc246869e93372f34606890319be266c48d4c6b886e37a2607cef7131a2d1a5fdc4911c5d2f561698ea8934f0c34211499f8f9a123c1e884ab0cea2f344cdcabd11a1265e468891b1b2223b24c8c447131f160458745058a0a066a4b0c0f512c11a0601480550d02072a4c6c095008200324c5c063193125be0a08bfa8a7b14f429184ea92d72c1452e80cd13b9257e24b895e92cf) (ReplayFast.packedGroup 6 0x14c60e8079160a158c5ee8b2501032c7c03ec66f165101e60138b1900be2bdc0008ae9005227740158053183a0bdc1be83ad164a1584019405f804e2c640008ae9005227740158053183a0bdc1be8dd116222ca45968429163e3c0458284bb07c9014e0138b1912aa176c0008ae9005227740158b2d00be04fc03f805500a6015c5628aa31b4a2bda02fc6850bb600045748027163213bc02f85330a16142457b807d1649017e2ed8027163214bc03c8af700fa2c942b1805e80fb0004574802913ba00ac0138b190772297478a897680f319140008ae900520c1c4ee405f88be2c1202ecc1d19fa013e1be8428805300a401cc1d9158900a6014802f83c22ada014c027163214340008ae900522bdc0178685196600e458f85650ac2266a01cc027163200a457b802f165213fc000861503ce254456b8b11191e2a8c209815f1dc633d422e84d90072182c2a8402f80022ba401b80271632307417b837d005e00ce2ab8b1e805f009c58c800115d213bc01b8c33037e19a460e82f70a1a06b403a82e517ba15341c2854b07d2085c2b785e901ae1f4a014c00115d200dc0138b1909de079c56b80290c8a1924619861b037e09ac64d4029804e2c640308688804f0e6c12983b103b62b1402a800115d200ac27a80270c2229e401485db0bb230746198c3b187206fc1138229005e2c1401983af175e2bda019cb2909f200045748cfd06fa30ec30981db158a13d40d682e512fe29740198081163e07d42a283ad15ee145c32b8c55099a08141f3863b0add00ce5628b2519f633da017c00115d233f41be81db158a015401586410cfe28dc58f8041193a16745928c4f14b900a60ed8ac500aa000457480270c2229e4133802b00ea013c789807f00fa2c44551813f01ba0d4457b8029160a25ac49b800b003a32ac1fc864518a900a60ed8ac500022ba427a836119d606fc1128b290b0633fa013c00115d20c5c18f8af70a3a33fc5944001804e2c64000839a804f00044f489dc8003009c55b800103c62c62013c02700022c6427d804900520edc57b402980522b1400081db163100a60138001163213ec0248029160a0d6464a40298052009c0008b1918962c4468c85171546107452e806903ed000601380cd02b62b1403c8af700660c5c03a802f160a041455b805f03a601ac0378ad714ba25ac551805d188a0002082c15b158a01e457b850b0052107452e806b00bd00be0198317004e0d5c1cb8395162228dc58f8105156e00bc09f814902c22a8a082c393072e00cc1ab815b158a01d4013804900be074c008806f02de0634082415b945e056a0b0c0dd00920e5c1c9818d016d056e0198317004e2b5c30c80cf956e070c594405f80f22bdc28581b500660c5c013898100be2c9429281d703a22b5c55b85a500522c441ab8b05083a29740ad80cf146e26340d281cf18bd056e0148daa80bf01e457b805f162201ee2d2807a819b3334594405f80ae00cc1ab8b05190e1444276805e80f301e403dc1d715ad01e6019834512b100ce0138bdb1651009e594807b019a2bdc0198ad700f2009c58c8a7919022774684832b1e0a183c55b407b819a2bdc0198ad700f2009c58c8a79062e0d744ee805700f5033603c8345019a342455b40cd80f203344cf89dc819b03340198ad7004e2c640ad8ac5038e18620adc03315ae29e40a6802716322e6430685eb00f20d14685807315460fe402980d90232091461140cd80662b5c03c8027163229e4285850d15ee2b141a281d11a1601cc0ec8ab715460fe44ee8c231732014c0a080d9048a36c2019c027163206ac0668b290066011451b81df156e07240e589dd00aa01e453c89811306056c012896f160a0584551415b8bb630cc0de8c85163d00ce0ef8ab7004e2c640e481cb13ba015453c803300f225fc0ad8a371652140c64a834506ae2bdc5828511083a0a24012415b83be2adc0e589dd1652009c58c8a79006601e42818303192a0e5c1a28b0515ee056c20e8a5c8397267c03c41c983be2adc0e381e713b9071e18b80271632071402a832b067a2bdc58281cb008a0eb451b81f90c1a184c0e381c883f301e40de850083970d0c58f81cb03f2336c51b41cb804e2c6453c8033038a19a4306861303920eb40e3c3af19f506ae28680cd83ae2b1203dc5c51e0901e6588802712a62c6202fc249146d009e1cd8a79035601ec0e38b0514ba0334013805103d2078c0ed8ad7156e2b140e5822b00f2176c02f8c33154606fc1a884c915ee1076192852a838f19ac0f48a3715ae00b40f589dd0396078c0ed8ab70456071a03dc07b073707ac4ee407b962206ac52e8a7900ea009c0a781e903c6076c56b8171156e08ac0e38b0512d60cec03d8af7068e1dd20e3cac514ba01443358a371e2e176c2ec8c330c2606fc0de84c9163e07246db8cfa80f7014403d85d918762ebc1cd41ab835601ac56281c7076106ae0d583b183c62ada0d5ca7903560e6e0ed8ac484930e6c58f41ab83562bdc1d781f7160906ae0f589dd006606ac27d898113060b9c28b81f7160a19ac1ac8a3707662c9420e8c7906522c440f48ad708ea2c7c27981f9037a14ec340860d099a09242b68aa307620ea417d8c4d186d11d61ac839504b510760a6825383d22b5a0e3c1eb13ba00a427d800500d201b45518af71a32071c58841f782b6)) (q (ReplayFast.packedGroup 6 0x39a20fcc76703be37e422386f483eb10b40ef41bf837e37ca0efc2e505d6310c65c41c9836e0b941758cb90d5a196c1f8842d0dd21c8c0fb872c836b06d41468465050e16d43538bc70cc207e40908ef7021e077c695870f02661c020dac1b7036a1be4243801d03ea1c9a0dac2e702423bdc10081b509261c3c0e4844f003a04cc5c28c5908d6318c63b42018862111c3878df90dc107e60db86f9090e00746ae872683ef0b9417483d3024507d624984310369077e17582e70b1a101a0dec1bd017206746a086090b121afc29f83e103a70c343518e68836f06dc37481d283af0b9417582e907ed074e0db8eeb090e125c0ba82e505d60ba431b85f50c9e1a9c0e981d70d8a1c5c1e98d6283af0aec73d8dff0dbd074e38482bb039f0bac17486371bad072e2428c2c83930c3438741c78a8e37020e1c175092e06d20dfcd2f0bf1048e2a38122837b0c3411c41bb85ca0bac1f841b7892e10b40ba81b585ca0bac1748d2f08cd06ce15e8c52835b0f7c52b40538ad21a446c340398072014a0d5c2250333160456a418f89460dcc244807d03320a8414d8a9b001a063a0ccc17717de120a0b1c2bf17a9058624d83df1945056e0ad80ef01ea1fa20adc86101da2072005c00b1319052e005853c8243002c34f400d80160032082c00b1185040e0058e3e819f002c08140cd8016253a060c00b0581024e005894c8103002c2d9407d8016252a03dc00b127101e600584ea8043002c010405f859a2f6202ec3df1a99016e2438d4c80ab07c47194053949a28a2028c43f1b39013e6ff86a7178e362201cc99d149a0e0a01ac48f005d00c62a48bd0805f0f6c61240198b1e000200ac58d0001004e69a8ee88017004c00582b90e6d002e009802f09ae002c2748019002a0af415f857f0e2a02bc39b80a314690056009801502ee139426b800b036600642a980af0e6e1bdc4a14015802600bc00a8bf31bd600c40908748806309140da895709be13a44ad824b0b2e260a00ac013005e139426f84d7036a13a416b82d105a61c443a480150e560b5439f81751c16294452982031149004e00982bf057a0b7c16e84d709ca154c0d98b210a92161430287308027139426f84d7006200d401c8bf30abe0a9c2a980130e3a118c38d401388fe11dc237802f0016069c54d80130b3a38340dd89450a921482009c1b50016004c0d980191c020f7405781b71cd20eec75d8349068e07bc13a8a628073139426b80390aa625ca01cc179006a152438d4035832a00c401784e509be135c2748015006a02ec4a3894917e500de22a8eea806b00d439e83db09223094397403589ca137c26b855f1bce154439d854712ea25cc5f9403189d2135c27282d309be005438682db005e154c018871d0e3615742a48bbe806300c46fd872e806302ec2ae8a6c805f00bc16b82dd006100be01782df05b600c636e84e509be135c36785530d9a15244b983c317e500be36e84e509be135c0da84e9005e0af4171870d05a20b4c36886c9002a1b3c2ae8175166229b45a2820105721b32017c6dd09ca135c2a986cd0a92135c274857f178100a60a5814713a5009652f8199147100762278c748013016404980c08003009c58c800115d2007419b89dd005e28bc56b801d00022ba40138b19065e2c1418e8af701020ccc588833713ba00240af8163154629e45cc860d0c2633bc01c4009945e2b5c00e831700022ba40138b19065e2c1418e8af701020cdc4ee806706662c440ec8ac51932024453c8009173218343098cef1546104c1d786b6803b00045748027163200c44ee802b006e2c1400e85db183a0bdc780837d006500765178ad7004e00040188029006e0dac5828ae913ba00ac58c84ef1e2a3c0c52e8aa3003a015456281b5006a07445928ab70a1225742b183810a6628dc342898d18662e6453c401d804e00a40008031006e0dac1b889dd145e2b5c5748b191e062a8c209802b160a3c5452e807f004a04fc0a68a37003a248201bc03113ba00a40008ae9004e2c6401b85d90c2630ec7838af706960eb41d78b11164a2974680807b158900de01889dd0052009c58c800115d200dc1a583af061a0c3c5888a5d00a20fbc6878a79027e05246378aa2806f0004574803113ba00ac0138b1915ee015c2858d0f0d1219143238c1d18661a1c17b8cb3006e152c3348ab703be074456b8ac504da324a01bc02907ba00ca01ac051132d00c60008ae9004e2c642778031163e013c582856506fe014c1078035006e033c53c4053804e2c642868038806300c403e8b248063000457481e1156e009c58c84ef0a12014c0278b05006228dc66c8a5d00b600e2027c029004e013c58c4053804e2c640148563160a013e1b18954805300a44ee800115d2009c58c84ef00be2bdc03c805d010214cc34385dd009e2b5c2d28f0316222cb455184bb08ad013e0008ae9004e2c6401489dd00a630740278b1f00560bdc61981df156e153c61c404f9652009c58c800115d200a44ee802b00a6307402782f68103009c58c850912c5017601489dd00022ba40138b190056014c60e82f7160a0e0451b8bdd163e01e41be84ef01022c9428485330d0e177478a8a5d00ba010c55b405d80022ba402e8b2881030004574802913ba00ac0298c1d004e2c645828bdd010101e60138b1900022ba401489dd0056) (q (ReplayFast.packedGroup 6 0x8143f6849d168e02e4173855d059a072c2168cb90d4e1ab45e386210cb635bc6c085bd041a11844138589038a247c438881e851b205c0da882d040a1fb42a383d3051a1fec5a380b902190a36052828c840b048410287fa81a303441754341996204e2183c895116a22a42ae8e64860737246b4860a807300e44ce41c99c16398430181c9125d0bae42e82ea85ef23f470c88f685af372416b860a85d7220c14382eb05ee21044af86a717c6214217bc28711062d1c05c885b10a20ae42a48e6b00a90bae441887b0a8e21ec0da88510aae02d436342e9968e02e442d810d8aba151c1e9810d0ace0a141408bd6851307c43ac40d185120a1c10180d085cf116c3744203836a304405082e707ae080a173c8b5112a223416ac2b90a9216e46bd40d1850e06d460880a105ca121c24d80d107c236fc16a82e711fa382c15f86090d7e361c2ad8dd906f6383a173ce6107a623da16ac1b5182202841728d2d05ce02ec47e88f70a8e0b52173c0411a4229546a086091a52002c2c486bf0212006c6c388e90aba064a068cc1101420b94173807701a20f641e6892e81a3034405d88fd11ee151c06b86951ced03466908d1b01a10b9e4958e6111e10b9645a88af1d32225216bc0071ad10b5657f842916050b0657584bb15bd0a3605d80d50bc617945e586511a6e38ba144c121050d07962c7826d1afa0794744869c850f0a1c41981b508b2111c065898e850f10fc129c4590b862c4a115c22b095108e611c83db11c108e64608a6b11c108ae7708674845310fc6cf422789221b6c01788c08413205c102ce611069080e4608e6111c107e616781751c1602ec0f88d410b1208220fbc48f0385075e2c788a083a719cc37241cf80363b6443841b5836a1e740e781210f162d1c05c87bb0f5a1bb40f887d507421f743118e32839f073c24787da839f06d43ce81cf0fb6074c090878a83a71eb437687d5039e1f6c1d087bb0d7235bc3ee41cf8f5a070e15c81bb8b6a306460041b783722f220dac7ad0f761f746c485cd0d7103c66a781a880b33634690810500b234fc5fb8e290d62036407885d30232374c2e385ec8353180c35c8def1b1a1624087801a8247140c17d41058246123c08282eb05d205cc21f8cd68247041409182110e86032c36c4105836a048c08281a90ddd04162238104835306d40918713020a10b417582e908621d946fc872902ea125c0eb863501d21ae46638d671bde11ac2348d5f0e8d02b616984a103ee138a03dc4a100f606a2055c0ab015a00820dac43f0209063e2df85c10b12156c0e9405f83e2017a0aac0c3031d0416082848f036904160e781b702461d940828155024637e46d186ef04da1d1a082c123020a05560e18728820b048c250810501d237e416986ef1536043c0dd8e5d02a9041625082e505ce138c1698ef9012a2a6c082804515be104c56d41f780162a6a0e7c1230e26123c17582e9039e06dc38781230e261be46d185fd0e0107d61698092839f05d466b41bf8b1a07d20dac4a9040619d2091c123036a073c3a884430512070c0df41cf886206de0db828d039d07d613785a8837f1c3c0908726836f0bac17382e9092616343324123836e07d409141b7836e048c21686c50242070c36541bb85ca0bac1f941b78246114421681b703ee06fc0dd82050dd506ee091842d03f219740dd41f9837e07dc0918451085a0b94174864d0ca6089c1c480a1014a304437041bf83ee06dc0918451085a06d417282e90e9a1b9c0df81bb0e0619741608c1083ef06dc0da81f70e9a07e43ad41f7879a0f643b141df92be259a0dbc123085a077c0db812308a210b40da86e10e0607dc102c2270c96080e32c81ba83ef06d40db870307b21c5a0dbc485198e03a4090812308a210b417282eb07e6197432d864d0d5a07dc10181c3036d080e0da8e970e6507de0da8e970e720f6439941238246121c663812103ee080c11582048407048c2438cc7024207dc10181b504721c8416a822904a508e624c8123090e12fc1018cc7024207dc1e38c1101420bac1748175092e151c31c422b82460afc0da820306fa0b946c9822b0b022b9a0fbc0e90e5a08e40ba81d6836f1b8c22682268247080c16b83030246080c16b837d05ca06d417b830305d60ba43628547036e08a41c382870dc2193c6fc8637092e07da181c6df0e2e0b94174848a85ef0b5c10181b50e06048c3ad42d7840606d40fc82d7079a1d6a16bc203036a07e436f4239892e1cb2101c203047108a617282e7027e113411442038dd206d43a68531040606d4221874c84070b94173820285ab0ad40db42c18ca602841c442898886077a129c6e31b261c7a125c4851b1d0926153848284731ba43b1422b8b92141c777422980ee274c56f820115dd089e17282e700ee0d0210bc5990001083e17e82fb000a3b42102c1b505ca0b9c36986c30a621134101cadf161209645774201807e019c04841f987960f4c369412385ca0ba409141f785ca0ba439087230df20f2c09141cf85d60b9c2c68d5d09261ff20dbc2e505d20f4c2a38d651bfd06d60db81b5039e077c21884470daa37e436141b7836e06d436541cf836e06d436581b502421b120dfc2e505d606fa0e4c5f71cf506d61f081b502e60aec0e4849d03ea072c623846b08da073c24981f903ee1d7c6d18c77191a) (ReplayFast.packedGroup 6 0x16f2141c2830bad043621d810c86f7127c175407b86f601ea159c599123a0002080c2b30cbe1d0207cc0f9020200820d8c3e7086225820d7c1af036218c2234c3e108d111e6249858d080a305c2da4475859e1ad2239c4930b1a198c2024469861a316400e446785760ae43f14463859e117e5f68d5c86cf113c1b3438d871a18f42d8445d8b1a202222bc6b5003d0a267058e4d0511114e3338404887b31cc26083a9081d10de0f5843387c2113c721442984b60bb2203cb5b17260cd450240b19d8a0bcc0584137880e04dc2e14407826e20bc41b8547179104de09b8831100e15243bb8e110fd604843fc8e61102904de2ab8137101a101c2a786ed0d4e1fc45e58bc702421ffc6c68d671bde043c41485890036108e2c08b1c826f155c2a389730846121c60882bf0242383c0508975013210a415c8abd0d4e1abc5e3861f1af61dbc3fa813707a62f9c774859f0936366c57f801f1a0e2c2a214c76d07162002211c547016a28c421180a7014a1f8a211c76901521db220ec13500350fce2c4820a87cb09c466a43d58502376a1e7cc611cb60422129c08b003e10dc25282528793166400a43c3905635721bcc58d1dcd0d463728c1917c501665fb86a717960162162c54f11210a363be80a90f21093e1e783d10f7d08ae088826d0a09026e04d819386f23812045c48f0116064c45f8815089608aa0c9c08b032607dc40341c387b625ec5f1418f8d7e063a0c9c08b03ee123c3d5844b0bfa12a44668673179638bc6d1888a81ab19d42fb8e568117022c1e383cf07a203541ea877b0a2a1efc2ab8429093e0c3437682b903e21a9c358878f1796195415f81c30f420b4c7188e0d1536368c4b8844118b2064c34c8b0b058a2b0420a8631049e00020e1c491059606740cd84a90172043c20e40d581160f441e483c70f461ea43b682cd093e0c3422583e51dce0f0c2fe855b0b121e443d383511c7239a462c817902660a32045c1c30116200446285471a263bc2045c48f14d612ac3398675178e17dc5e684290412108c250808b095619e42f380a701a9022e25285c3011630346b8885511960fcc1388ee488532af43d84425814e3ada211cabd1121107621688fe880f2af440643f7894a110421e43f3840e36a4468423598ce33a206ac0d5017238c20a5cc8b029508be11a822e83670b440d943f188662dca1f7c487006d0d261a48cac84030d2410043e988f611ca1e1cd9d14b202e41e143e588962962004c0d90011070e24781c287bb123c382414b98ce052a1ebc51d08410f0e2ad8e38851b11e414643bb967e2e9a1dbc735158d0ec616889688737041c53b43958aba1c621c9c5550cad0e265058aab02822a3a185c51706150e1e0258ed6870b134c60243838b42000209bcdef0fe9003e345800f026d04ae24f8a9b025601f21abc2ad06ae15e421241379d3e04da1c0ca71136e272c0a889d286ff11f41ab437d89aa2bba1b1cd29000e04221abc47b1d4a0ab21a8c47f1cd20a9a1a5c33f066627aa1a3c12b04450c1e1838b1a8687315c60d8df2862f1a2c05b43098a3a109a183c31d15f10bde5768afd063a0cac56e803f13a10bae0bd85b685d300fc024816882d705bc6de816a85cf11ac676422f9c3a08ba172cd970ae626145a6428d876a10aa143ce8f0845081609282048453019c7514205823e0082101c2690de507262478228834f00440028108802f005c06f8d10821b10fc22388328103128c67c808081a331b46bc409380220c52013c5e1004d015670d80548047134c65d401f8126007c01180d1021a06d4242803703be32e45e78306823716641468000821b008c049848501a205e424e82d31dee39b408d810d054e0dcc24183ed08a6322c0b0410d88aa072a049c01f036a024c101810d07a623dc0e488ae812706d40d388fd012624ba0d3c02305a6034400f817f1d4235140da81a70aae081458f828d07160a1a101c8fd039222d2086c2bb021a398417b410d912a35cc457401f804603440da801f021a080c42d8841090a00dc43a82eb1105014e2ae8052821b04845a38d4510b6220c05c886d1b021af4312805510a1007e01181b505ce007c42d887b108202ec0868882803f008c0688d930b0206d469680fd1822028424382e5006e0bf4174892f12560f3422182f5003e2da2174c49705d223dc49182eb8aba14c41ec805285d3151c1e98d4b1ab214c447842e7824221ec1748882847312ec58142278156304a0e2c3d91c4d070e59d84aa82c712440e140238046058c0da81c511f624cc46f8dfd03e222dc44041c5836a07141138895111a07c46fe8be310821abc609861f014219b20e2c8fd116a014616580bb00a1058e0da8643036a170c4c38163038a384c11c41c5838a220a146c58f13650a1e2c78918841b11a470641a7834e029c0528850834f2364051887a8047008c0d3892e841312442ea8bfa834f06d447e80939b222382045ce7b0bee19d43854023836a008c045822711f624b46c888de811722544578d911119008e0da820901a204fc16985c3160e128c313809307ca069c2cc8023062e022c1d983af0002277c5938af90a1e0c2402b86490bbe01fa104c3db1c8908162a3854911b107164408d3310b504162d68a68801304140044003820a000a068c0d1036a0a1c40b8835051a071410487fa838b))))) (q (q (q (ReplayFast.packedGroup 6 0xb4c718800d1535043622c810d131d00b615c8c3d0b69002615d81c70e4a38ec353802d179606bc0cd800903390a1e14383da877712441dd889d09ea048443344f5826e21744114137877622742488df91dee0484486810f08e6219a017c02f026d13ce01785f289e300bc6ea44ef805e202a276c02f0dad13ae01787ca89d300bc3de44e7805e1f7a272c02f0fad1376017886e89b300bc48a44d7805e24a226ac02f115513260178842895b00bc45844ab805e228a254c02f1135129e017879e894b00bc3e1449f805e2082248c02f121d123e0178832891b00bc3f74481805e1eba23ac02f111d112e0178852889300bc43b443f805e21f221ac02f10c910be017878c884b00bc3bc4407805e24c21fbc02f12490f7601787d087b700bc48343d5805e23ca1e8c02f11a90eee1dd890d07a2349c43343bb87a20eec43343d1805e243c1e88823092e0b3c1ea849b1a5a0afc26e80e9085a08ac303890287ab0f4441183d511c624321eac02f07a2208c4878487182234b402083d5097626421eac02f0f8a208c487801d034e1604484809100ee276a1e8c3d103ee24321e8c02f121e121c2288d4d0b022c3c22183e112110f0e12981eb02dd0eee017890f0932160442e8cb91c52208c35380e908a22f1c6fb8b0f1bde11ac2cf84431e22353458b835912110ec608e810a85d30ba417e4395870a301a0dec49703790de622a816e86af0dac25d836c86a3277c0a08a7a86970bb40ad87608687025474d42f38b1e14c42d542f18b92012418142ef889e12640e542cb95262a241938a948567019c18a4287805e084443b426b8b02155c28a84e684a70eec59f8b410b462ee20c4c1770312371462f80b3050e026412a41c189920704129840706622d92129c33d1d8d08c604b8356844711d43ca4209805e190a0fbc1f70462364c10481211a5a088c4494209841208c2128c43118822fa2127c5930b6908c6127802f0461093e0fb824f057e170c68e40cb805e032a127c24f005e032c3cf81150f95093e0178901022a226a11bc26b04a108c61fc86270565082669680e9059a1ad20fbc20903ed088e0748474841334b4074820883ef00bc0fb86430f7907de017864303ed08261f384311ae907de01782b507ce303421886af1aea187c0748ef9198e028424488db1af61eba0eac37318b9005664f8014818f05f406341d38a3e098a0e4c2bf1a39070e7698e6680cb019409c411987f204620e0c42d069502b615f80ac802f05ec00b40599a7601620ddc559163d047e08f8127044500be01784a50b86302a0d0c12717bd00c615c80308323120426b418f884a3acc4454187846e08c20b1c001153a10045764117856e17ec0c340ff816e35b2058cec501620bcc17882ee81b70c945c0408b8382396203cc1d5047901465558b3d02862a3a021c5350a6e01e2017c225005d00d615e83b0805f00d41bc802e806b010c017808b006a01440da4035806a22d2045c0ff0116010c0178117027e0b2c2488175006a058c02887b1087e30040f882b70bfa367430086730c6202fc5e380da82c710fc289878e822f12945f08cdf08da361471281171916319c2e1857d1aad022e07f802f01160d0c1b9849f059612440b1843f1b3a12a405c86730cea11245e682a709ca122460982eb01560c4c6cd41638a2610b416584911c5e082436d8609078e063c1fb40ff805e010c0fb88911a661e4206bcead19fd03562ae805e806b10fc1ca402f81aa010c0178035092209f40b187a3087e06ec6008281057619e430088470bce043c66f80ff1df2059c45f80a100ea0f4406b40358f26226401a8884805f00bc472880f0086224c1a888b8805f010c0c88491005e36fc0d082d1043609c414881d2805f1dbc40d802f1001068645d835111d906463fa87931132072444240438322010c6fc86270235010e0c8804301ab239424787b307b6309445c4043832203540458253102a205c3b7824f091a10d41ee84a7102219cc33a8271178e17dc0218d5d07aa1f9206ac0d50ede206c24783db02aa1f9477684aa81ab112c21781a108961e8c0da81550f02035463541a1889606840e184ad07b631ac47e41c38ce619d45e385f7038636641e188c088970af4056844b09aa21743c044d590ba070e42f81c3108d068606081a10235064626a81908883029405188c88393112c0e14191832211040e4877110ba1e0a0e4c4d9100607243f344d98896123c2548675179a13a2220c2bf09b21102274ce97197221220aac4a3057e18fc0aa8e3089cb1dfc5f1878e89ab0b4c6fc84d489bf09b4741404385a60af42518e31153639b406180cf1df2010c66a8e4e89ab007c166848f1aba1aec60a84a309aa2a6a26cc0ad0115068616982711d5e06820c8c4a50b861362056c489198e02b40c844d985a6360a26bc47f1d290d0e24784d71aa2350c1a1880c89af0b34247843f0952367c52c86750aba17dc72b877a8883007c1bcc43506f110be220842f102d13560878d94823b047472d44c989920d2e26a834b080d13561968339067627ba266cb0b13ae053c53a414994e629bc0a489b68997281475a832713ed13264f68a0285ff012417f448b80e204e210cc0dd18a1043609f810c81b7036c16784971dd216fc08c858b043217b2149c295052511f615b8d8a87e72f1c310863107e6) (ReplayFast.packedGroup 6 0x368c05c84e909d6120402a819c809f172417e803f02d9002615d804f092e0022162cd89107d05065578a1902822a5a145c28306462832141c26b01b60ce419089fa81b70cf419d80da84d7132c75a833f06522de20a9cb0d15a6054c4ec41c5803a32520dfc1bf05ca15cc5fc4149954205244eb414f86260c3c22d4149828229d20a2c149028a05040a78a9e828b274c0a289c2837f0b940df8331063227ea0dfc9ef064a2d420dec44702e5044e0df88b3022624bc0de88e3005d06fe089892f001a21fc6a786b91cc623e2089c1bd005e044c48d81bf11660034316887e837f044c48d81bd1b7e00ba089c2d1022609c46d188b304360a443538e9711b9044e0ce81bd005e071420383bb037e21fc69680e904de044c4938e551a7217c2089c1bd005e101c0878ef71166044c49782cf030d07160e288b307760ad46c68e210c0507161dd800d10fe06fe0de8d3f005d06f620381bf0776364c43f81bd1236351407888b2837b101c0df83bb1b2606f443f41bf844a101c0df84511bf222cc2c082cf092e303469d86a712362f1c13b81270b7e05bc2c481eb04a506fe49781f7036221fa0dec2bb19721a9c1278bc7125e359c6fc88b2834703bc1dd419d833a1e840d1877b09ce3bdc08781bd088e05cc3e641bd833a1e846d181b5033a1e84006878f0576139c2da86a7178e398c00941a3833a1e84006878f09ce3bdc0878df908e606d20cec1bd0ef6139c0d18225033a1e3c0fb81b5093211442c08b0f1a76110c3e687d3049609dc093837903d609aa0dec1a3037a2a643e641bd834609bc0d5c275035506de1f58108835f089460541a3835e1f341dd84e71b7e06740d1877a835f1ec41dd8ee10351068e6c9878e833b0aec10885b507761a9c5e68bc70352359c3e6417384da068a004c1730a8e00220cdc10f1ded062622581891072066c42884931dee043c2c6885508a635bc423419b833621340c488391b46212c6fc819d0fc5068e2c782c909be3494141869a833b111442a826d05e6211a0cdc1891072112c6d1884b093a113c0e5884f10aa155c2c78547163e3234234418b88a2092a0c4c8550efe39844234187889e0f840de4181892e0b3c738819a829700042c6801e81cf004c10484e880870dcc1ef849b035a052c1e04013833a004c3d180e7108e010c44281df0301010e00980e7108e0aec0ce81791dee2d1c0c381b90dd2034410981a502c2010c77140d187be12140688dc8830f211c3d181819c3222fa073c19d0026304469680a1001a121c15f87a303020b6c17080e71dd61ba445e818b071a22fa073c49b0082121c0bb84bb030e0dcc6ec821318ce35e46258c95035e039a0c3c885092e0b3c3d1818b1c1e22fc04c83d3181237620c0c1b903162f22009c013033a15240db411f9c1a089c036816081fb10ec0df401385b60ae40ce854901fa3a5c35685cf030212140c3879315c6004c08f855b036a0a9c0b08de70dd20dcc03680c71a09061e77b810f08f206d46d08da30ede1ed422384de83033a5c35785d1057215242ab87b91cee1edc08f8793001a07143c0876f01da060208fcae30026156c23481b481fb06742a481a30aae03f460886c71bfa216207ec1a3033a0b6c17082df0aae0a2c0c3802f093615244b982b9016a3b3c69684871c1e07dc5f083ef01fa026404b801f054e353422882ad1a2a0f1c2bd8cbf023e06840ec82630312156c5e841878a9225cc09f82c5016a3b3c69684871c1e010404b810912ea061c58e42c59bfa152460886c710b10a2e2a4800d038a02d40178dfd10b2111c1e980a7149612ec52341c5893a37e459b8ea1003e2c7c2c889b28193275c51880c914b50696267889683470b8416d82b9033a0f7c0d180430746084c0b08de700da031a021c4850df6007c37483df05be0b8416d80e70b5a16bc02181af02c2379c03683450c1606940878478835f38741098c671cfe35e461f81ee81cf121437d83730936120c0d78213191638041f68cd301ce0ab20d7c3730dd20f7c24281611bce01b41a2839d0c16008c62681a4818f05e406341a3854e1ba4216837307be126c24285491d2e1a9c35686af178e173c2e881c5034606bc00f8d4d05d6204c6fe84df10ae239c0bb800d1a5a089c1de8eaf06c506be2c685bb0ac6169a0d1c2a70dd210b41b983df090a0ae42a48bd10ab6058418281af003e124c2c681a2835f259468241a387ce3a5c60b8402833b068c3df88c5035e11a447a828b11f20674053838c851711a4153849b090a0f7c1b981611bce3534175806d1036089c42e885e835f1efc462801f0b1a00040d788f907be1ba40b08de700da149c18a8595068a008c106c4851af106be338828b08bd068e0d1800d1132156c4628d871dc21ae20d1c85f118a384c3df419d831623142a788f8831715242a388be82ab1524427412f8a8e15244454121858a22ca067c8550a9e21fa056c4a509d6003469d84a6801b04840068df91b4602b401780cf090213ac279810d84da3a32067c1210b860484278400d803e07dc0678e531c12043415f815509461f64006818a821b033c00f81f705a60afc467863f0346083454d40cf85a6338400f81f7025204bc35b801f03ee04a40978227005e04840678ef918fa11641c082710219033e097801f03ee04a4113802f0242030c067810c801b)) (q (ReplayFast.packedGroup 6 0x4c06a8df300ba02f477b849d005a00bc00c824a817b02fc056802d002602f406a40bf81c6004c06a813701e202fa071c0ad005a004c06a8df30fed006622d8da3082a006405f40ad8bfe1acc0098cb901a900b6071802d015a11440b980bf031609f40c988190031064e14e81e31805062e0168c0a82e70b4413b8d1d006a049c14a858102de09740ee8c02815b00b40d7802d015a00b44848c29118d02b601a80ac81c700b427883dc805b038c6fc801f002603540168ef7021e11ca016c01301aa37e401680bf01860f4426b859317f9038e0b985c3005a02fc00980d5015a1264228824b01c6229a0b9c02d0026035405f8137115a38643cc41378026038c06a402d805a05cc6a281930316222400980d501e206a43ab80f3026d06a61678e190011064e00980d50e96229c07980f11209062e00986ed01a905ce016801301aa0fdc37683d0805b00b402ec01300b2004c143402d9a8a004c06a802d0f3222b46fe8888805b05cc009c0130912062c01681f700ba007a016c02d0316004c0c7c2a70dd2116c086c49905a20afc31f8d2d091205dc1ef837300f60bac1de81b7044e09c4757402d8026062c00680bf015a12641258451005a22243fb858f021900b605f82c70026062c0568499049611442168d2d01d2125c115802d1009062e061800d07ba063c26a40138316235c0c9818b124e003445687d30512004a0c9c0c30317062c1ee818b07ee0f546c883d0831f3984073418b831e062c2ab8422831f121c5f0802f031e00340c585b1179a1e646df81a9017d063e0c5800d182202840c788a71cc223ba0c7c38b0025062e2a3854911a506160dc802e83072eec5e1859f176105ce0ef80d482b71e0c0b6886282a311046e5412b831e0a343cd4115828a00ba06ac12b10ea045441e8449168e02e424980e710f203540c44115825621d40a88115017d05460958875059e3ba447186b9178e1fa45e6812b10ea163400080a50d6a18ac2da8c1f01d22184157823e8267342476f413185c2302a095c12b0f0e20f443c8e6110ad04ae6d180bf1bf21fa422481199dee036608781bc817f02fc434800d113e1f1c48b8e6111cd02fe15d87c7017e24446ed85ff0d66071c48b40bf817e036444f40bf89b202fc42e882481b3077c26c40bf893a062c05640bd82fe056c6f840ad842e163448940a7815a000a02cc0cb000710bc05384a70006038c275400380060fe405384a7085e13b406c80590949000e05384a7085e06d400181b10949000e08c82450b1a125427680e71dd235040d486bb017e02f42fb8c15080a000c15b84808233045427540f38ea6016206cc0a7094e03c4217400384e20b4410d810f04ba09842948e87030a03a407980d90eba000c64f82430231038e6a88d6681b70af41f240a780aa030c05386b91ade039a053cd4f085d01562498054813f027c156405580aa06d2026c04d014e003425640c38b8613c40ce40a984d60a0c06d828b13f102962698d4680f712141b9839e809b013427280a9085d013605380a3087d00e61698039025600e4250807b078900e601c8055009a316416f8c72809b015401c84691bf20584026800d057a041c0ad8557016a029451080e318fd029605a85151b76288a026cda3014a05e402a80390536128454d8bf507520bcc08784691bf20584017800d057a041c026803f05ba0e02026c0b5020e1604061853909fa07ac02640a582f2015401c829b09422a6c5fa83a905e6043c6d18df91d5a04c416f80a4826311a40b084cf05f611ac24384b90842146c15e81070186056c53d40c3816a041c01780c30dfa05cc0b6844d01da0f4a061c0c314fa2a1c1998a8481c705b46dd40c381862a4418d8a8081870c9c1a3403982f2015401c82a901c62fd41d4862905e604ac0b080c306f20f840988133054637e40a88183032635ac01e820302b6160453b420384f608ea0c9c193189216047568c3117a5064e0c9810704f6011a0c9c02f070209ec0ad8a76830700bc0f5825b030609ec62481070695060e1c0810701ae011a0a8c05501c605840bc803905522fd41d4862905e60f840a881eb0851054602a80e302c205e401c82a90c522fd41d482f302560f846fc802f02a200fc226837c82e7373c16541518162381426882fa81c700e42508193077d00e601c8ec900aa034e1f082a6807301542508a9b02f20ab401c846d18b212e417982e305da09ec071403980aa2fd42508a9b02f20ab401c82e1014b01542508179087900e602a816117ea128454d80c306f202d409584691bf200bc17180e700720f1c25d820302e6034c0b680a5071a157451940d3833a034c15d8d7281a71dfc15c8d72814b0f1c2ab80b900ee05b406985e50bee02940c4844d0a9e292a052c0a503060544513417382260b941ce403981ce043c02a84691b4637e40b0802f18b6080c21683c1007208440b987c88423084403b82f703d627421e9c17310d500e62ab80b500710f062ab80b5071a00e41cec7cf10e637f4469438d833a044c6c888d686f3121c707420385f63b042698202868f0c7453f42f3896a103a176cca90981029605282ed18fa28b2172c44d0a622c240f582ec84230f341ec8112840704cc1a34055801a368c02a8df90422123410184dc80ab015421a8df910ba127a0b6c0a5014e062202ac0cb09c6) (q (ReplayFast.packedGroup 6 0x281a128c9d103622bb211dc53704760944162c113047e0672154c9cd03822b6a128c4fb0476030c27b83c7041908ee29b80bd045613f427c852d064a0b143c4823b003e0aec12882a901d203d401787c104fe090211dc23b19721a9c3568bc70b9e169c2c787c91b461e6c6c480e6858b000c0bf800d0f720b143d543258a6e08ac00183c709f613dc10643238646064c0e089f086472d4c10889fc85af016425d824a84d709ac16b89cd0416275216bc18b05ad0c864de81bf13710b5e570821105ad09ce1398b7d141206c45af431f88a2068218cc319063e07140e48a0e863f27f40c78b82863328545d281c717110be64ef8aeb03622be216eca1d171e06c45b842b98562283c4f8824314290ac61588b67031e2db2158c24500262e9204fc09f09050a8e15189fd141e06a44f842a385462d9c0e38b528547004c0d88b82853703542e480be850701345b6427384e62d540e089f284e7084416e415583922742067c0cf0312152c0aa426b85ae274211bc0ed01de20ea109cbab03162e6a0ffc1ff16d62e6c1088a1283ff07fc5b1820313e907fe0ad8013141507c64ea831913a5079609b8b12834b09c415e821b1d7e301c0ed887082732c1c10889de822f2bac583819315f103465758b1b04162c1a02ac0d100a9040613084b9050609aa068c12708a209cc3a281d902dd028e3a285ef10e1016602c80a315c2064c57840a3841606fc56d405789460e92026c24303522e22016c475014613c417082db08ea00b407381f10186013408b84c8809b11d40f8804d09520ac40ff861d0aba38dc11b846500ad028e2a480c280af015c255402d814600b426440c7888e0792050c107152501665768add035e2bf2011c023091e13bc02c84ef057e00bc24482b91aaa094202cc0230006123c24680a30202016424f4023803e008c079802f006216340508def0d720e843b48e610fc9028677b80f300621f843b58dfd0fe5008e011807d8412000a011c02f090a0f7c5d08031021e03cc00f80c7168e03442a18023042606942ca81611daa01f41a2860b0142124c233813908e61f9209cce370aba11744d840c787be121414d8dc90546010c0b08d29091501f61ef848517420c7c03480c700f6039417c807d02710be624282f907da008c69840f381e620d406180310fe20aec693847903361ffa079c0c3093200bc24280f30ffe05e477b8da305de20a4153858f00020e5420a841b0bde092c68184be81e7030c01887f105761bc407983bb0b6a03c43538e8510510c7e1ef849b090a161c02183451af10c760848ef8848f0394123431b9432090c4fa431984862732183c06703590bde5098a19038a280217ac9cf03522732179c2f3149229140d48a4085e70bcc51f81af14850bce0e2824314790bb6756825285cb00041b285a30b422c220fbc1f7003d0b5e57e824515b90b5616a82d685bb27fc0c98a0885af27344ea81af139d0b2e65782ca85ab0b5457081b115e10b560e4824515b50b2e039826284d72b841358b08858b3a5c35382d5178e028460882c4856f35740a886b901d22f3469682870b690abe50b8b9f03822e2a154c0ed04a10a2623482888547084c653429d87e21eca14dc6171da60d02148ce4105ad005e1ba8016851b121c0fb8d53003d0a2e1f0830d06cd094612885b4851302f40b9856a850f0aec15c8188850b0f84383412f816a04ba125c24b15e22c240d48ae085070a0c105824315f50a0e56f817515b909ae0ad8afc84c32c4c57582431635092e12581c504862b6a125caef035e2b7a009c3350025091619b801284870ccc009423f879a004a11dc443002508ae1ec801284230cc4009420b865e004a101c33b0025077621c801283930cac00941c78652004a0e2c327002507061928012837f0c8c00941bd8642004a0d8c31f002506be18e801283530c6c00941938632004a0c7c33f0025062e19e801282eb0ce400941738a62004a0a8c43102a10136006804c82a70d6c12d407f857a080a02bc2cd07e500ae01589d906520cd4579825915c900ae4ec801306c20d341ac8535161a054c5798ae500ae00ac591807f0bb2184c61d8c91000215c434981db158505a627d82fe82b70cb40094137888a004a03bc077002500c601783df00620b240178d2d01d2121c09b86fb08ad04de1b986e9182234b40208487057e05dc153807b01c2116c1de811f0426319c0e28d78806304dc017815b031e1dcc018881082b700bc24386fb003e1ba42168d2d01d2054635a8be90502196c6ad4137805e34b4074800d10521ffc37482cf031e113c22b403180260f642ae80310a62014c443855d1cca1a343478bcd0c422d1c05c8e33050a16d2097c557025628c4090c12f0241045626381c481c705440ad40d582e20e0401740cb82d2045205fc1c106e2004a05ec3cb002502c6009830715d502b62c681b481530dbc0548012814f0dac0df801280bb02c400940558196000a00cc2f50025000e02a82d100060034253801904e2086c14886a700b9015602a84eb1a561ae45e6805d9d2e120202ac49700aa129a00cc0c3094a000c00684a7014e125c1678019084a09bc2238abb0b1212041688003001a129c158827501ce125c0ba855d1b121b0435e8625041500662e18018809b032c253402d8142304c0264019800607240534013815a) (ReplayFast.packedGroup 6 0xdc1044083801a001c694831d1c4a0d8c667403780ea34b4243808300620a340fb8d4d0976025404e82d902ba07dc2438d4d051a12cc25d8d2d01ee364c60882bf02ee1ba401b8e0f054e08c204ec083006201d40fb84871a9a0a3425d80950966304469680410722364c15f817702de081404b803704920b6c1bf4083890e01dc37d80830b32052a041c077027e30446968487057e00340bb82d1013a113c13a82e30962020c10d80fb039e02942bb8c1f047a3874117848306ee0332041c04102120f3c63080e101be097477e808309061504668409d8cee01da04ac1a103ed005e00b82ea80b7027404a8c2080ab02f4162404f82fa00b60bd80208007049c13c8003063e022402d82a700aa12e422886e90336013c0ec8263005a092a02dcd1d03b20a4a02ac00308a2049c168831f011209e46e6805b00aa042c06f81d904b900b61d382550d4a0a92001c0030186039c6fc8e610059066e13c811d805604720bfc18f00262dba0b5c31b1425047605681d30a7104666258166815b00ac6034009833a0aec07585471bfe1a9c5e3800915c602b408c8da30f2603ac15d8dff0d5e187c23e80c0823303ac15d854715c637fc356865b0d4e2f1c08c8e4b08c236043cb8df9005e111c07683f482331ed41648e50815b16ec0da400980120464019c0ad0b3200ca08cc55b01d60aec6ff86af0ba203ac2a3828900050026004855d0ab603ac15d8dff0d5e17442a38003051206d40258119053a00ba08cc0031a8a1e4a004c0eb059e0022078c3b3075e00e2075c0eb0f36125c07887c1018e1e2408c87c91aa234aa08cc0f100961f02078c0eb0f3603c4017826f153206ac3e440f1844a03ac3cd800301e21f2413b8581056a16d43538bc702321e240fb85150aae11442ac8dee8233000c07887c9056a09dc2da86ad0cb61a9c5e382d1044a03ac3cd817f0e8206d422881271b9a05bc6f7803b0b120ec2078c0eb1a761e6a075c0eb0f92368c0da81190f82047407840eb82321f0408e802f04d20854006878901d608b208cc00300961f2408e8119005d0476001800d0f120aec6a28df90f92093c0da40f187e200ba06ccaa707fe2e42060c19b036a03643c881bb0f4e03040c480f10312000c06c879103761e9c1678497039a1a9c5e385bf0b12076c3d28d3f0eda11440938277023a05aa060c19b036a000c06c879103761e9c1678497039a1a9c5e385bf0b1230446968041018216040f181f308a209dc1e141f383b609d41e741e3824e3182060c0c7083a03020e6c1db197230340c487a5018e086c13880c1026a073412e41bb892e06ec6b340d98006368c6fc8ef70f4e03643b641db85860b4c16887910f4e125c2c785bf03771ae45e680031a92303465c876d0f4a364c0c4419b80060adc14082cf08f2066c3c841b78b3202b40004157822204dc0ab419f85ee284c12d830a805300a44f240a39cce25e2037c1f31c0a32da026c06d014d00ce28a803280970134025821b04e20af456880da809b0134001806f086e000c037828b009b01bc01a81a50aae145402680a303b20ae42098411003501be03780b38eba09c415e8cd504360b4412681d10441027e13882bd03c23352026c04d000501be0018035043609c415e806f034a020404f804d8aae1454026409f986a3b7a026c04d097602ca040c073014501be00180c7006a086c1688271057a067c0378471096e12e41568387010206dc0f1829681030b4413880bf0076023c0ec8ac880df0af413882d10436000c0cf85570a2a25cc0378047052e078c0f081d11ce602041f08eca8103037401b8081091501be10d82bd05a20ab466681b700de1344052801b07d207cc24d809e836f076c2f0887080df086c168803504e2307c00d825f07d201bc0ec8357076a00dc637419f803e16b470e823d0aae14542c68b1f014a15f2063c003090e00346968c111b2603a4017819f02a2031c0da87970df60a9c066419f8006364c017819d1a5a30440068487057a238c0da86fb02e60a9c0668003090e1bec70685571b8a14546178b150056301c29c8519062103360bb82bd0366025c70740c986460c92059c0b301922e240c98b9c8193082c0d78b7a81672db45a981bf16b90136059804d050607145a940b396ce2e940d78b8280a708ac11f8112805700ac27c8b2a8057170c27b823b00562bfc24d84f7005625cc29b84fb09a612ec1ef80c91a5a304415f8041072202cc6e28249012e014c4b982a703d60b6c15182ad0d4232fc0d081b680a713dc27e81e9097600ac4b98537054e13e414b805281930f7c25d802b047613ec27b85370a5a02d40f582a3075e03240ce856b0d1e2f341438dc11bfe1e22029c385037500ae29b823b005636cc11c80e70aba08d4580402b8b860c9c1ef81e9005607ac06a402b864e08e429b81e900a600ec073855d046a00aa029c5c3064e0f7c25c82390a6e0a9c11d852d00a502060668b47033e0202029c0e705b602040294297852e06ca029c05302410c9e11d84fb09f214dc5af81eb064d08e611d84fb09f214dc0f580c304720cb2128c25115b90bd617a8013038e2b6a196cae713b6004c587402b80562c32185c30b038e004c5ab430b940206a44fa406180c20c2a192c32516b90cae2068cbc8653341c22d43279412004c5cb424989720922192cb7b0362)))) (q (q (ReplayFast.packedGroup 6 0x94a0ddc273198606ea08ac0a906d2012408a425182fe0a720aac1c1035a05840bf8afd02aa309a081c10304a10a8602c81c1846a05820bfc17f0382062c578429d95da055457e429393ea062c5b7420b960e2c6c105818b15d60d244ef42919b6a0382076c0ed1075092673381a0841b319c0b041a79dea06b2051c09704120afc0d380a2838b0a4c303415b82b60714599818b166907160e481c1167106be0e281af150e070454641af838a06bc0c58a8283770abc57a81c913b5064e6d989de82ff27540df89ce82bb064c0bf815d038228620c9cba316fe0724505415d837e05fa0adc9e313c206fc4f341038552064c10889ce819316044df406d837606aa005c00b020601b412480c88207002c036810313fa281c0df8a148207040c0c581c11711040e5ce81c916f5002e03689d700160c646d98bb703922e3a070c09902ba17240248397071e34340ad84d30206038409383ec8017002c03682a31b660b720c6c0d7005d0526004877c80170524036800b002d052606b815282070124070818d1d9901b603681a913ae091458a4091812a035c6bc406d92e605241488103053a035c036820d008a024c66180908127035c1068373012a341404941039356266427d8102853b052414e812304b62ed214ec14903522db2048c09117390a460a489f1142a092627d82fb09f60c040364149849227c40a48a0f02ea281c50d828d81ae048a065c0d70bde17240654149851a104c14885c902920a2a148c28d081224fc4b9807a851b24fc4b98093041d09260c58249053a0a44107897305190a46148818b08260a8412a8afe854317240a4429d84920a440c5818f172a035c2e484cc8523063c0c58291172a035c0918bac8523062c4b9828b04aa26941488297881201ea148c97305160a3612a89a5012701b403d8045192a134c267809307d90a2e0178127041d09566d981b8849314b4158818b16ba36cc5b841f18132057463d83a7189a056a0f4c35d19c906f618281eb151a06f40f48a9119022a520f4c1e9037e082c53e41e9950e064c54041c5864226ea0d8cb75172206c450f41af839206fc4dd417f971a062c500416b82d605fc50081bd141505fe10181c716fd05ae5cd8a1303822e1a009c1f1002609140c78ade82d305ac0bf8bab048a2daa0a0caf9028206bc0e489f482b709242418f0b0185050650c81b116dd01d603a838903160502044c6171855004e0f88b0900262b8203ec15b00f9002e0f5851902c202240054101820207ac00541018a32133c0f481eb02e2058417f40d58c0e0b445e2408986be05a40f480d480bb01740478089024e020c17e405d83d6040402e81c4810b0b947248c0280bb079c093805d011e021404482550136098212ac3a703360bac010817d04aa0b92121c127010507160f5808f024e092a080c127011e066c05e81eb020106a628e801682b7056c0ba81c482b706a40de815b16a106a60d48b5a805b066c144802d03a906a60d48b78838b01f40e282431699045627d8114851302540be8bf0850b066c00b80ad07ad0a0e00b80ad06110a0620f825284f3149c176426984ca0bb418a407d80fa2d645a781bf16c901f603e8b77035e2e4a03ec19304162e0202dc05b00f90836106807c8493092403e4263851601f2080c10100f90976148807c849f0a1403e4185830a01f2086c10d00f90936177807c806300c403e423f8b9601f203dc07b00f9061e0c3807c822b045403e4043808601f211dcd5300f908e6178807c84631bec03e422f886601f20efc1df00f908b6160807c84430c0c03e416182c201f20d6c1ad00f9072e0e5807c803b007403e41b9837201f210aceeb00f90826696807c840b379c03e41fd9bbe01f20f9cd4d00f9078e68f807c83b7304403e41d397ca01f20e6c69700f906ee263807c83572e8403e41a18c1601f20cdc49900f905ee258807c82bb12bc03e412788a201f208fc44f00f9042624d807c81f7115403e40f787c601f206fc3e100f9035e1ef807c81a7131403e40cd898601f2061c4c100f902f625f807c813b12f403e409b897201f204cc4b500f9025e243807c812b121403e409184062e92041c6e900f901b66e4807c80d7034c03e405d80fa11dc155847f08f611bc2608eeb049101566b0807c80a731cc03e402b80a60154075402986da017200bc02b0a71002e17a89d315de06c456f40058d42001466540038412000c00f80e7059a0ada001c209012a000c6968c110082002c7158ef5060e0242005c00d0412002c24c8095000600c42438d2d182200dc15f8177005235dc00b82db05c2020c62f8d2900d601b408f809b046a08bc0f740298932025c26082e1026e00a44e240978976277a00bc0950412121c01b8d7705b60a9c4e88499090e34b415f8053002e089c18981ac8017082424c8095000600c46968c110082121c01b8177001635ac04c8413012e0f1c2c380528133126426084bf0722092420c8cdb026e017406b8a10812f34b46b58c11001612640208487006e05dc2058c6104f6025c150847f127a09246bf409788260afc0bb840f01320e440fe4095812a007c1048d2d01d2054204ac209090e1bea001c2091a5a30440208487057e05dc1468d9303ee353407b839107de126417082db08a209240018cdb06fe025c102802102de019c0f582d6806f) (q (ReplayFast.packedGroup 6 0x2541b9840f0105001e084824d06e6035c0418043000e3bd41108dd9077201d2021c0d706e6025402183a3077900a60148db3014d02fe05380bf01c2268c4d08d0481c30384682893b048a264a070c93d048a2652016c0950059035613a80d481a700940e740d1812a0752008c417002103360128e908197047c4d340b581ae329a058c11f18ed00c60128030815f0094086409d84de03bc60686a902b1019e0338e6680ab015468b81e2813303bc1128581004a0e6a00ec34f0039023e0398082810f020c03ac0d7023e0552037c109008633c41a2809080c3023c076405d811a021c0104051859e061a01fc39300c100ee041802e8067066c23d85ad17fe10aa002c06f000a079c09f805d00a200cc002803f007608a4058403f807e2a92037c051004a063202ec1eb000901460128185000a00cc55280d3022e034403381ed193200fe56c814314f500ce0028033000a079c0378005007e080402e8aa500ea320404c8051013a2a2c0df81bc813b050c5a440999dea02d203ac05d01a501be2e48005007e08040d3405d800a00fc06b82fc800b0014012805d00ea02640378b1a8133001402e8099004a10b4153852d013a05044a08328813b09141164075852201d412a802e80eb0d44552405d800a0174296815d13be009429682a7048a062c5b189a9013a009403a409d852e116a02ec05d1432027412d813913e9027602e8a190382001404a802501390176583805d015e084457540af800a096c0e0802504b6025404ec32b0199017610880250526017403ac02f0b9201d202ec005004a116c4d6815d054e0a5a002c05d02d607fc002809d015e2e8c1018a18815f063c0ba8a0a813b05ac0ff80050426284a002c0050336027404a825a800b07f4002405d80ba05a40708bab015e284c0e480cb170d038602e80e101ea0bdc0c781c7171903d6065816881c301740b480af851a060a02ec05d015e0a0c00f80e1015a2eca057c05d154a0ff414e405d83520a0c00f80ad00b9008e012802280c7010476e80ae809b018c02640e188020fec556400980121e12013c027161103660f580c380e6092a05ac1ad005d02a601f8248811f03bc07a87e080e7009422d40718152047c0ad406d91c6007a02cc0f10d5500466f680110aed00ce01980df0066035c02c405d81b22e1a02cc1eb00b201740f480b080bb0ba4130405980ba07ac159826500b233941304059899e136c0b28d22806706e406980fb00562c1a012c0f9006603ec061806d004a02f40f5820b00b1009603680c3006603ec01281eb016204940618033004a057c07d80f900e60eb41d782cb076e046a012c03301f601b404782d5075a030c0dc80f9075e01cc092807101ce02d437f81f1038a00940db408f806601b406180fb00df005c28e82f880db00cc07d806d02a609640e0406d806603ec0478125018601bc08285810206038414c806c81c300cc07d808f024a030c03781050b02040c171829f00db03840b381f100d9041615e8132820700cc04780d703d1023e01980fb018604fc0dc808e8187049401980fb01f236cc0618103020a042c0af8154821703e401980fb024a030c08181050216083461f410b81f200cc07d81251b66040c082811904a10416684825900e60d240f74103818600cc0bd8db301f603e405e815f1ca6040c15983730342148c6ec4103806603ec6d982a1018703e400f80331b66049407d813f0056023c05e815f0186058c0568058818736cc565835504ca0e0c57e40bd820606a4135408f82a607a4145825080fb16340eb407181f207da036cb1715ea07244ef403380da020c019808f005500ce01980f900da09fc03881d3039a0d5405e8a6480e300cc04180f900da09fc047806319ca07ac134807c8067037c019406f852a39f2019c06f010600ca037c1eb00d900ce03880f9003e00cc0fb806f0aae05b408981dd19cd01be036806f075e03e40fb80b519ca0bca037c06d01f207dc05a801f006609fc061824b04ca01bc35580e7025602ec53040c399ca01b2038c06d075a07ac03840bd81f219ea038cce5049500ce041807101f200ca038c0f9036a07dc3138083029203ac23180c080df0774516406d81f207dc036808300de085406f824f08de11c405f80a905c20c3c0b8816f01ba01240fa810b027a0e1c0d9406f821203e4036806f00e6041405e80c3075e0b84355817102de03742f780711daa04f426d84cf10e215fc129410581f2020c036820f017e026c082816f04f23b52082c06d01f209f44758581030501be07c808300da02a4014806f01360e6409182fb047205c413b859b030501be041806d0052042407c80c305c205c417f8bdb04e501b603780f9029601b406f80ac80db03e405680a511d60da40b8804900d901be07c851d03520d3406981270b32165416884e10212085423882df020a19ec037412781f2052a080c2e101a503e609380f902620a14141801708320402098c27f011e049c0b88115861a037c08a40f980ba03e4092c27d026103e612180f9012a0a8c11d40f9824e05c40b78125048603e40be81f3051e3b0414d81688487049c0b781710486160414785c9050200a2151c1270106049c0b8816f024a03e40be81f3051e0a6e760829b0052026c1d5428f824e037c02e828e83e711bc03581f2853b0a0c00f4273814a) (ReplayFast.packedGroup 6 0x5fa002c003006a04dc00d89d28007006c0098005000e00f406980a5043609c400182bd027e371c60f8c69047a07443a240078032001c00d858113b5001609f800d020e394c09f80dd0d5601a4002813b04e2007c15e800d007e3ab400a4005800a006c009c11f0229001672980dd0d5601a40068005003604fc00e8219005600b40148413002500ae09f813b01020694061401d801a006609f8106800b04fc002810700360062002c01b000a006600389de800b001400c8271027e371c5318e530079006615e8e81000a007409f8dc700c631a400c8009003604ac0908557144a26d40a38a3a803b01cc0f24005857a00ac1198e81003a2f6c0f2801b027e001418b8413034a0502015c01d03ca0af409f827b1d0200ac05680170a3e21c418b8004805728ac20a8004803b006c09f801d043208ba00ec01b003a0124117401d827e007200dc037005600cc00d80370056023409f80b7003b3b34065401b806e00ac08f801b003a09ec0f082408057006c0228a77001200ac00d8045008e000c11b4047857a1d3c01e40458056000c00d813f198a079c08382bd007a086c03c8744803b0024104802b088e006c09f80611525006e00d8037003a07ec2b88eb104c5007600d85990ae2160400e8efb0e89007600d85810b3200ac662809e803700ac09f801d007a0b4400d8065043e09d40ec825e803700ac00e803d0036160200ec045006e047c023842705ce0072023c02b006e04fc12380b0808b160400d812d04e20af400181e1019a335201bc1eb000604dc0228036807b085c004807c806f0024015885d108900ae015800d013100ae015813f006e00ac01e8e5302f204fc010824d06a60d7472f80e500f60584048866f12f900f672986ab025200f4010805d06ba016a01ec13f006d00ae355800d0686012c01580470d5604fc77a803d1ca635ac13d807f01b607ac0458575119e016440c8c670072104c532404b801a0b4c7378e53027e023405b804b057a09ec0f081eb043a3354120813b1d5a047c042404b8d5600341a18047801a155c48580e3146100fe10d804701fd00b60d482350071009e01689de8033025402740098032002402588e3012e009a019c0970461009e118801e801300640128027005e025c004808e804f00cc0208025032a04dc01a8045035208d40b0802707f200fc016835f01b100fe002808913bd00b64e88db313a5009e0198137008a005c28f81a9046a058401a80410032009c02680351b5a00fc08882c702ae00b40cb402783522be40d4802715d9013601281db1c56272200cc04b00da0144025803300a604dc01a8045035208d40b08755026e01040678018808b05cc58d8173161236cc022404b8066008c012802f00a2035c0268044806700cc01280f28067014c001806d00a2217c6df820705a200d409b802d1a821624019810f003602741dd40339b7e081c01a81370302099c0c48287006501160b9804115f9010e15380d7012a09741028043008a3194025405383be2174012802e809f03dc029404d83520702025c373012a047c01281a10096070c05380bf1a0a010449a803501e5012e0d08373012a0dec0bb80ab009a0ef2022c1a9046a0efa021c02506e6024405a81ad077a01140a7804e806f010c1008036808706b406280a91de900de03381a0800f00dc00340038006001a020c22b000d00d603b8006806707e4003402d8176001a013cdb315dd00662ab8aff1b662c2a005c1930179002611882a702ee0dcc06b80831a0a0ef4104898b010d001e0038025005e111c0058007004a00bc075819d0a8e009c2d886ad0b9e137c004804b0b02373c00c8151023e06d2013c00701d606742a3800b004a00bc04b800d0412031c07485b10d5a173c013811f036a03f41114027842a002a00cc0250141002e0ce800b02e601cc0038025004e00ba005c00b07f2001c01580eb033a05cc01685571b6600cc01a80ad002e096c28f801916c22d34597858f1b5900d6003802b0a2a2e72019c00b005a36cc019819d02e6001c0158025005e104c0d48e53006a2aa40a48111001100ce0ce8173000e00ac012820903b6031c020858101462e7c0d481ba805b002c0128007000a104c20a802d04120afc06380dd00a900b60ce8173000e0094017802d002e096c28f80d5001209b42c78b4b03da06c2016c007177a00cc2c7804b0011002e00385570a2a001c0758019004a00bc09b800b19ca2d9a010c1090395001e00380210105009e0da843b0b1a009c5874021805a00840da80c109260674073855d00be02e4037402d80e600860ce8083023e0a9c0b9802d1b6600840578035823e09d408e8275023e00cc15e821b00361d14099841103b2029a019c0251b9e00ca010c1091b66047c09681350826102c11382890042009401a8dcf038200ca01ac27505a20af410d804702660644642823e806700942c08107152900b608f8025006a00140968135082a089c0838dcf152e005c28f80d48023394c0bc8042800f03840db8025005a00440b08033000d004608480e1036e06740128373012a0c340d48313054e05cc175822700ea00444b680d0802306740b98409002203b409b8ba8805b1a2c077830d06261064153802c81df095c0d640ed8ed6262465c876881c305e47298043036d01d62c78cb510ba1dca021c24d054e))) (q (ReplayFast.packedGroup 3 0x27040648db3001e06ba000c00b0012394c0038413082a0b4c00d81a3001e000400685a11b0609ec6d98070801f000c00b827b1d5a26ba006c03500362752005c0091ca6001c20980350d56006c0b9804101e200e411a8a0480130024003800500060824097803d023e010a003c009000a000c104801b027e05140038083001e111c0958a2c800f006c0038021026e00d44e940078036000c1c08101000e1aac00d80df075e026c01a819e800f0b4c3558005027e06ac03580590752015a002c0050b02000c00d82750332276c0a68a76800b02cc001c003006a04dc00d8005054e002c0138935189601246b485c90126) (q (ReplayFast.packedGroup 1 0xbc00880010046000c08f8025005e00c402140038002009401d4001800e000408f801f000a0f22000c00700e600d40048e53000e000c00d84130002) (ReplayFast.packedGroup 0 0x80250046))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19918 : (runProg 6 (evenMask 217) (s19918,get4 s19918 0) p19918).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H4_R1.H3 := by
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
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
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
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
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
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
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
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 53] [12] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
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
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h16 h42 h60 h62 h63 h64 h80 h84 h88 h96 h103 h106 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u24 := (R u88 Z1201 88)
  have u87 := (R u96 (R u88 (R u84 Z1232 84) 88) 96)
  have u86 := (R u96 (R u88 (R u84 Z1238 84) 88) 96)
  have u72 := (R u96 (R u88 (R u84 Z1244 84) 88) 96)
  have u120 := (R u96 (R u88 (R u84 Z1245 84) 88) 96)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u46 := (R u62 (R u45 (R u42 Z2335 42) 45) 62)
  have u49 := Z2488
  have u113 := Z2489
  have u58 := (R u62 (R u60 (R u42 Z2958 42) 60) 62)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have good : Claims4 f s19918 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4952 u86 86) u87 87),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1160,(R Z6855 u64 64),Z1160,Z1160⟩,Z2209,Z3460⟩,⟨⟨(R Z166 u20 20),Z5178,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u29 Z1468 29),Z7251,(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R u109 Z2326 109),Z3765⟩,⟨⟨Z499,Z5593,Z499,Z499⟩,⟨(R Z1762 u106 106),(R (R Z7464 u16 16) u80 80),(R Z1762 u106 106),(R Z1762 u106 106)⟩,(R u113 Z2554 113),Z4143⟩,⟨⟨(R Z692 u16 16),(R (R Z6342 u16 16) u80 80),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1937,Z7776,Z1937,Z1937⟩,(R (R (R Z2995 u106 106) u124 124) u126 126),(R (R Z4754 u72 72) u87 87)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4986,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u93 Z1293 93),(R (R Z6902 u16 16) u80 80),(R u93 Z1293 93),(R u93 Z1293 93)⟩,Z2236,Z3536⟩,⟨⟨Z247,Z5252,Z247,Z247⟩,⟨(R u93 Z1492 93),(R (R Z7302 u16 16) u80 80),(R u93 Z1492 93),(R u93 Z1492 93)⟩,(R u109 Z2421 109),Z3861⟩,⟨⟨Z544,(R Z5698 u120 120),Z544,Z544⟩,⟨Z1823,(R (R (R Z7482 u16 16) u64 64) u80 80),Z1823,Z1823⟩,(R u113 Z2612 113),Z4215⟩,⟨⟨(R Z771 u80 80),Z6606,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1973,Z7806,Z1973,Z1973⟩,(R u60 Z3061 60),(R (R Z4780 u72 72) u120 120)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5067,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1357,Z6995,Z1357,Z1357⟩,(R u42 Z2255 42),Z3633⟩,⟨⟨(R Z323 u39 39),(R (R Z5425 u86 86) u87 87),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R u93 Z1532 93),(R (R Z7418 u16 16) u80 80),(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R Z2484 u80 80),Z3886⟩,⟨⟨Z567,(R Z6026 u64 64),Z567,Z567⟩,⟨Z1840,(R Z7720 u58 58),Z1840,Z1840⟩,(R u113 Z2726 113),Z4436⟩,⟨⟨(R u84 Z923 84),(R Z6763 u64 64),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u103 Z2027 103),(R (R Z7847 u58 58) u64 64),(R u103 Z2027 103),(R u103 Z2027 103)⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R Z4829 u72 72)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5117,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1409,Z7121,Z1409,Z1409⟩,(R u45 Z2302 45),Z3716⟩,⟨⟨(R u65 Z441 65),(R (R Z5495 u86 86) u120 120),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u96 (R u88 Z1650 88) 96),(R (R Z7447 u16 16) u80 80),(R u96 (R u88 Z1650 88) 96),(R u96 (R u88 Z1650 88) 96)⟩,(R u113 Z2515 113),Z4051⟩,⟨⟨Z601,(R (R Z6314 u16 16) u80 80),Z601,Z601⟩,⟨Z1861,Z7746,Z1861,Z1861⟩,Z2841,Z4600⟩,⟨⟨(R u88 (R u84 Z1027 84) 88),Z6830,(R u88 (R u84 Z1027 84) 88),(R u88 (R u84 Z1027 84) 88)⟩,(R u103 Z2061 103),Z3385,Z4904⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4960 u86 86),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1169 u24 24),(R Z6860 u58 58),(R Z1169 u24 24),(R Z1169 u24 24)⟩,Z2217,Z3465⟩,⟨⟨(R u84 Z181 84),(R Z5212 u86 86),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u29 Z1473 29),(R Z7262 u58 58),(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R u109 Z2364 109),Z3800⟩,⟨⟨(R Z509 u106 106),(R Z5613 u120 120),(R Z509 u106 106),(R Z509 u106 106)⟩,⟨Z1789,(R (R Z7468 u16 16) u80 80),Z1789,Z1789⟩,(R u49 Z2576 49),Z4155⟩,⟨⟨Z715,(R Z6392 u58 58),Z715,Z715⟩,⟨(R Z1946 u46 46),Z7782,(R Z1946 u46 46),(R Z1946 u46 46)⟩,Z2999,(R Z4759 u72 72)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4998 u120 120),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1318,(R (R Z6936 u16 16) u80 80),Z1318,Z1318⟩,Z2240,Z3555⟩,⟨⟨Z267,Z5271,Z267,Z267⟩,⟨(R u93 Z1497 93),Z7371,(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R (R (R Z2458 u16 16) u46 46) u64 64),Z3874⟩,⟨⟨Z550,Z5774,Z550,Z550⟩,⟨Z1827,(R (R (R Z7486 u16 16) u58 58) u80 80),Z1827,Z1827⟩,(R u113 Z2616 113),Z4235⟩,⟨⟨Z776,(R Z6626 u64 64),Z776,Z776⟩,⟨(R u103 Z2007 103),Z7821,(R u103 Z2007 103),(R u103 Z2007 103)⟩,(R (R u60 (R Z3075 u58 58) 60) u64 64),(R (R Z4803 u72 72) u86 86)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5089 u86 86),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1368,Z7016,Z1368,Z1368⟩,Z2260,Z3651⟩,⟨⟨Z354,(R Z5434 u86 86),Z354,Z354⟩,⟨(R u63 (R u29 Z1566 29) 63),(R (R Z7435 u16 16) u80 80),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,(R u49 Z2490 49),(R Z3982 u72 72)⟩,⟨⟨Z574,(R (R Z6112 u16 16) u80 80),Z574,Z574⟩,⟨Z1848,(R (R Z7731 u58 58) u64 64),Z1848,Z1848⟩,(R u62 Z2749 62),(R Z4498 u120 120)⟩,⟨⟨(R Z959 u20 20),(R (R Z6780 u16 16) u80 80),(R Z959 u20 20),(R Z959 u20 20)⟩,Z2041,Z3320,(R Z4840 u72 72)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5128,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1416,Z7156,Z1416,Z1416⟩,(R u109 Z2313 109),Z3733⟩,⟨⟨Z459,(R Z5526 u87 87),Z459,Z459⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z7451 u16 16) u80 80),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u113 Z2519 113),Z4084⟩,⟨⟨(R Z613 u80 80),(R (R Z6322 u16 16) u80 80),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1866,(R Z7751 u58 58),Z1866,Z1866⟩,(R (R Z2865 u24 24) u64 64),(R Z4733 u72 72)⟩,⟨⟨(R u88 (R u84 Z1033 84) 88),Z6839,(R u88 (R u84 Z1033 84) 88),(R u88 (R u84 Z1033 84) 88)⟩,(R u45 (R u42 Z2089 42) 45),Z3399,Z4911⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4967 u87 87),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1173 u24 24),(R Z6866 u58 58),(R Z1173 u24 24),(R Z1173 u24 24)⟩,Z2223,Z3495⟩,⟨⟨(R Z189 u72 72),(R (R Z5218 u86 86) u120 120),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R (R u29 Z1483 29) u61 61),Z7272,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,(R u45 Z2386 45),Z3829⟩,⟨⟨Z518,Z5663,Z518,Z518⟩,⟨(R u103 Z1808 103),(R (R Z7472 u16 16) u80 80),(R u103 Z1808 103),(R u103 Z1808 103)⟩,(R u49 Z2587 49),Z4170⟩,⟨⟨(R Z721 u80 80),Z6536,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1954,(R Z7796 u64 64),Z1954,Z1954⟩,(R u60 Z3009 60),(R (R Z4769 u72 72) u86 86)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5025 u120 120),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1343,(R (R Z6941 u16 16) u80 80),Z1343,Z1343⟩,(R u60 (R u42 Z2245 42) 60),Z3589⟩,⟨⟨(R Z295 u72 72),Z5280,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R u29 Z1505 29),(R (R Z7400 u16 16) u80 80),(R u29 Z1505 29),(R u29 Z1505 29)⟩,Z2467,Z3878⟩,⟨⟨Z556,(R Z5807 u120 120),Z556,Z556⟩,⟨Z1831,(R Z7629 u64 64),Z1831,Z1831⟩,(R u60 Z2645 60),(R Z4318 u86 86)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z6696,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u103 Z2012 103),(R (R Z7831 u58 58) u64 64),(R u103 Z2012 103),(R u103 Z2012 103)⟩,(R (R u62 (R (R (R Z3179 u46 46) u58 58) u61 61) 62) u64 64),(R (R (R Z4809 u72 72) u86 86) u120 120)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z5096 u86 86),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1382,(R (R Z7069 u16 16) u80 80),Z1382,Z1382⟩,Z2275,Z3672⟩,⟨⟨(R Z375 u16 16),(R (R Z5450 u86 86) u120 120),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u96 (R u93 Z1580 93) 96),(R (R Z7439 u16 16) u80 80),(R u96 (R u93 Z1580 93) 96),(R u96 (R u93 Z1580 93) 96)⟩,(R u113 Z2507 113),(R Z4002 u72 72)⟩,⟨⟨Z581,(R (R Z6294 u16 16) u80 80),Z581,Z581⟩,⟨Z1852,Z7735,Z1852,Z1852⟩,(R (R Z2781 u120 120) u126 126),Z4567⟩,⟨⟨(R u88 (R u84 Z1016 84) 88),(R (R Z6785 u16 16) u80 80),(R u88 (R u84 Z1016 84) 88),(R u88 (R u84 Z1016 84) 88)⟩,Z2045,Z3335,(R Z4863 u72 72)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z5134 u120 120),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u96 Z1440 96),(R (R Z7191 u16 16) u80 80),(R u96 Z1440 96),(R u96 Z1440 96)⟩,(R u109 Z2317 109),Z3756⟩,⟨⟨Z476,(R Z5545 u87 87),Z476,Z476⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z7455 u16 16) u80 80),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u49 Z2526 49),(R Z4105 u120 120)⟩,⟨⟨(R Z617 u80 80),(R (R Z6329 u16 16) u80 80),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1870,(R Z7762 u64 64),Z1870,Z1870⟩,(R u113 Z2921 113),(R Z4738 u72 72)⟩,⟨⟨(R u29 Z1044 29),Z6843,(R u29 Z1044 29),(R u29 Z1044 29)⟩,(R (R (R u42 Z2157 42) u46 46) u58 58),Z3433,(R Z4917 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4974 u87 87),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1278,(R Z6873 u64 64),Z1278,Z1278⟩,Z2230,Z3505⟩,⟨⟨(R u65 Z227 65),(R (R Z5231 u87 87) u120 120),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u93 Z1487 93),(R (R Z7296 u16 16) u80 80),(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u109 Z2409 109),Z3854⟩,⟨⟨Z536,Z5674,Z536,Z536⟩,⟨Z1819,(R (R Z7477 u16 16) u80 80),Z1819,Z1819⟩,(R u113 Z2602 113),(R Z4176 u120 120)⟩,⟨⟨(R Z746 u16 16),Z6552,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1968,Z7801,Z1968,Z1968⟩,(R (R Z3048 u124 124) u127 127),(R Z4774 u72 72)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5058 u86 86),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1353,(R (R (R Z6945 u16 16) u64 64) u80 80),Z1353,Z1353⟩,(R u60 Z2250 60),Z3595⟩,⟨⟨Z300,(R (R Z5418 u86 86) u87 87),Z300,Z300⟩,⟨(R u62 (R u29 Z1509 29) 62),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,Z2475,Z3882⟩,⟨⟨Z560,Z5996,Z560,Z560⟩,⟨Z1835,Z7706,Z1835,Z1835⟩,(R (R Z2675 u120 120) u124 124),(R (R Z4355 u86 86) u120 120)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z6755,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u103 Z2022 103),(R Z7840 u58 58),(R u103 Z2022 103),(R u103 Z2022 103)⟩,(R u62 (R (R (R Z3183 u46 46) u58 58) u61 61) 62),(R (R Z4817 u72 72) u87 87)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z5106 u87 87),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1404,(R (R Z7076 u16 16) u80 80),Z1404,Z1404⟩,(R (R Z2291 u106 106) u124 124),Z3708⟩,⟨⟨(R u1 Z408 1),(R Z5475 u86 86),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u96 Z1639 96),(R (R (R Z7443 u16 16) u64 64) u80 80),(R u96 Z1639 96),(R u96 Z1639 96)⟩,(R u113 Z2511 113),(R Z4031 u72 72)⟩,⟨⟨(R Z591 u16 16),(R (R Z6306 u16 16) u80 80),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1856,Z7741,Z1856,Z1856⟩,(R (R (R Z2786 u86 86) u120 120) u126 126),(R Z4574 u120 120)⟩,⟨⟨(R u88 (R u84 Z1021 84) 88),(R (R Z6789 u16 16) u80 80),(R u88 (R u84 Z1021 84) 88),(R u88 (R u84 Z1021 84) 88)⟩,Z2049,Z3351,(R (R Z4872 u72 72) u120 120)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z5153 u120 120),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z1447 84),(R (R Z7200 u16 16) u80 80),(R u84 Z1447 84),(R u84 Z1447 84)⟩,(R u109 Z2322 109),Z3761⟩,⟨⟨Z488,(R (R Z5555 u87 87) u120 120),Z488,Z488⟩,⟨Z1751,(R (R (R Z7460 u16 16) u64 64) u80 80),Z1751,Z1751⟩,(R u113 Z2550 113),Z4123⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z6336 u16 16) u80 80),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z7770,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,(R u113 Z2934 113),(R Z4746 u72 72)⟩,⟨⟨Z1114,Z6849,Z1114,Z1114⟩,Z2189,Z3454,Z4928⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4953 u86 86),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1161,Z6856,Z1161,Z1161⟩,Z2210,Z3462⟩,⟨⟨(R Z167 u20 20),(R Z5179 u120 120),(R Z167 u20 20),(R Z167 u20 20)⟩,⟨(R u29 Z1469 29),Z7257,(R u29 Z1469 29),(R u29 Z1469 29)⟩,(R u109 Z2328 109),Z3793⟩,⟨⟨Z502,(R Z5594 u120 120),Z502,Z502⟩,⟨(R Z1763 u106 106),(R (R (R Z7465 u16 16) u58 58) u80 80),(R Z1763 u106 106),(R Z1763 u106 106)⟩,(R u113 Z2556 113),Z4151⟩,⟨⟨(R (R Z693 u16 16) u46 46),(R (R Z6344 u16 16) u80 80),(R (R Z693 u16 16) u46 46),(R (R Z693 u16 16) u46 46)⟩,⟨Z1940,Z7777,Z1940,Z1940⟩,(R (R Z2996 u106 106) u124 124),(R Z4755 u72 72)⟩⟩,⟨⟨⟨Z35,(R Z4987 u120 120),Z35,Z35⟩,⟨Z1304,Z6912,Z1304,Z1304⟩,Z2237,Z3538⟩,⟨⟨Z261,Z5253,Z261,Z261⟩,⟨(R u93 Z1493 93),(R (R Z7305 u16 16) u80 80),(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u109 (R u103 Z2423 103) 109),Z3866⟩,⟨⟨Z545,Z5755,Z545,Z545⟩,⟨Z1824,(R (R (R Z7483 u16 16) u58 58) u80 80),Z1824,Z1824⟩,(R u113 Z2613 113),Z4219⟩,⟨⟨(R Z772 u80 80),Z6608,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1974,(R Z7807 u64 64),Z1974,Z1974⟩,(R u60 Z3062 60),(R (R (R Z4799 u72 72) u86 86) u87 87)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5068,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1359,Z7002,Z1359,Z1359⟩,(R u60 (R u42 Z2256 42) 60),Z3642⟩,⟨⟨(R u103 Z341 103),(R (R Z5426 u86 86) u87 87),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1553,(R (R Z7419 u16 16) u80 80),Z1553,Z1553⟩,(R Z2485 u80 80),(R Z3975 u72 72)⟩,⟨⟨Z568,(R (R Z6042 u16 16) u80 80),Z568,Z568⟩,⟨Z1845,(R Z7724 u58 58),Z1845,Z1845⟩,Z2734,Z4451⟩,⟨⟨(R Z934 u86 86),(R (R Z6764 u16 16) u80 80),(R Z934 u86 86),(R Z934 u86 86)⟩,⟨(R u103 Z2028 103),(R (R Z7852 u58 58) u64 64),(R u103 Z2028 103),(R u103 Z2028 103)⟩,(R (R (R (R Z3311 u120 120) u124 124) u126 126) u127 127),(R Z4833 u72 72)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5118,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1410,Z7122,Z1410,Z1410⟩,(R u45 Z2303 45),Z3718⟩,⟨⟨(R u65 Z446 65),(R (R Z5499 u86 86) u120 120),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u96 (R Z1655 u80 80) 96),(R (R Z7448 u16 16) u80 80),(R u96 (R Z1655 u80 80) 96),(R u96 (R Z1655 u80 80) 96)⟩,(R u113 Z2516 113),Z4055⟩,⟨⟨Z606,(R (R Z6316 u16 16) u80 80),Z606,Z606⟩,⟨Z1862,(R Z7747 u64 64),Z1862,Z1862⟩,Z2846,(R Z4607 u120 120)⟩,⟨⟨(R u88 (R u84 Z1028 84) 88),Z6831,(R u88 (R u84 Z1028 84) 88),(R u88 (R u84 Z1028 84) 88)⟩,Z2067,Z3392,(R Z4906 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4961 u86 86),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1170 u24 24),(R Z6862 u64 64),(R Z1170 u24 24),(R Z1170 u24 24)⟩,Z2219,Z3467⟩,⟨⟨Z182,(R Z5213 u86 86),Z182,Z182⟩,⟨(R u29 Z1474 29),(R Z7264 u64 64),(R u29 Z1474 29),(R u29 Z1474 29)⟩,Z2382,Z3823⟩,⟨⟨(R Z510 u106 106),(R Z5621 u120 120),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R Z1791 u39 39),(R (R Z7469 u16 16) u80 80),(R Z1791 u39 39),(R Z1791 u39 39)⟩,(R u49 Z2578 49),Z4156⟩,⟨⟨(R Z718 u80 80),Z6496,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R Z1948 u46 46),(R Z7784 u58 58),(R Z1948 u46 46),(R Z1948 u46 46)⟩,(R u63 (R u60 Z3000 60) 63),(R Z4762 u72 72)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5017 u120 120),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1321,(R (R Z6938 u16 16) u80 80),Z1321,Z1321⟩,Z2241,Z3566⟩,⟨⟨Z282,Z5272,Z282,Z282⟩,⟨(R u93 Z1498 93),(R Z7376 u64 64),(R u93 Z1498 93),(R u93 Z1498 93)⟩,(R (R (R Z2459 u16 16) u46 46) u64 64),Z3875⟩,⟨⟨Z551,(R Z5775 u120 120),Z551,Z551⟩,⟨Z1828,(R (R (R (R Z7487 u16 16) u58 58) u64 64) u80 80),Z1828,Z1828⟩,(R u113 Z2617 113),(R Z4238 u120 120)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z6656,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u103 Z2008 103),(R Z7822 u64 64),(R u103 Z2008 103),(R u103 Z2008 103)⟩,(R (R u60 Z3077 60) u64 64),(R (R Z4804 u72 72) u86 86)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5090 u86 86),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1369,Z7017,Z1369,Z1369⟩,(R u60 Z2261 60),Z3653⟩,⟨⟨Z357,(R (R Z5439 u86 86) u120 120),Z357,Z357⟩,⟨(R u29 Z1567 29),(R (R Z7436 u16 16) u80 80),(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u49 Z2497 49),(R Z3983 u72 72)⟩,⟨⟨Z575,(R (R Z6176 u16 16) u80 80),Z575,Z575⟩,⟨Z1849,(R Z7732 u64 64),Z1849,Z1849⟩,Z2750,Z4553⟩,⟨⟨(R Z960 u20 20),(R (R Z6782 u16 16) u80 80),(R Z960 u20 20),(R Z960 u20 20)⟩,Z2042,Z3321,(R Z4844 u72 72)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5129,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u60 Z1417 60),Z7161,(R u60 Z1417 60),(R u60 Z1417 60)⟩,(R u109 Z2314 109),Z3735⟩,⟨⟨Z471,(R Z5527 u87 87),Z471,Z471⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z7452 u16 16) u64 64) u80 80),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u113 Z2521 113),Z4087⟩,⟨⟨(R Z614 u80 80),(R (R Z6324 u16 16) u80 80),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1867,(R Z7753 u64 64),Z1867,Z1867⟩,(R (R Z2866 u24 24) u64 64),(R Z4734 u72 72)⟩,⟨⟨(R u88 (R u84 Z1034 84) 88),Z6840,(R u88 (R u84 Z1034 84) 88),(R u88 (R u84 Z1034 84) 88)⟩,(R u109 Z2122 109),Z3422,Z4912⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4969 u87 87),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1254,(R Z6868 u64 64),Z1254,Z1254⟩,Z2224,Z3498⟩,⟨⟨(R u1 Z195 1),(R Z5222 u87 87),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1484 93),(R Z7275 u58 58),(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u63 (R u45 Z2394 45) 63),Z3830⟩,⟨⟨Z519,Z5666,Z519,Z519⟩,⟨(R u103 Z1809 103),(R (R (R Z7473 u16 16) u64 64) u80 80),(R u103 Z1809 103),(R u103 Z1809 103)⟩,(R u49 Z2588 49),Z4171⟩,⟨⟨Z722,Z6538,Z722,Z722⟩,⟨Z1961,Z7797,Z1961,Z1961⟩,(R u63 Z3018 63),(R (R Z4770 u72 72) u87 87)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5042,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1349,(R (R Z6942 u16 16) u80 80),Z1349,Z1349⟩,(R u42 Z2246 42),Z3591⟩,⟨⟨(R (R Z296 u72 72) u86 86),(R Z5281 u120 120),(R (R Z296 u72 72) u86 86),(R (R Z296 u72 72) u86 86)⟩,⟨(R u29 Z1506 29),(R (R Z7404 u16 16) u80 80),(R u29 Z1506 29),(R u29 Z1506 29)⟩,Z2469,Z3879⟩,⟨⟨Z557,(R Z5853 u120 120),Z557,Z557⟩,⟨Z1832,Z7697,Z1832,Z1832⟩,(R Z2651 u20 20),(R Z4331 u86 86)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z6704 u58 58),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u103 Z2013 103),(R Z7832 u64 64),(R u103 Z2013 103),(R u103 Z2013 103)⟩,(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64),(R (R Z4813 u72 72) u87 87)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z5097 u86 86),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1383,(R (R Z7071 u16 16) u80 80),Z1383,Z1383⟩,Z2277,Z3675⟩,⟨⟨(R Z376 u24 24),(R Z5464 u86 86),(R Z376 u24 24),(R Z376 u24 24)⟩,⟨(R u96 (R u93 Z1582 93) 96),(R (R Z7440 u16 16) u80 80),(R u96 (R u93 Z1582 93) 96),(R u96 (R u93 Z1582 93) 96)⟩,(R u113 Z2508 113),(R Z4011 u72 72)⟩,⟨⟨Z585,(R (R Z6296 u16 16) u80 80),Z585,Z585⟩,⟨Z1853,Z7736,Z1853,Z1853⟩,(R (R (R Z2782 u86 86) u120 120) u126 126),Z4568⟩,⟨⟨(R u84 Z1017 84),(R (R Z6786 u16 16) u80 80),(R u84 Z1017 84),(R u84 Z1017 84)⟩,Z2046,Z3337,(R (R Z4864 u72 72) u120 120)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5148,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1442,(R (R Z7195 u16 16) u80 80),Z1442,Z1442⟩,(R u109 Z2318 109),Z3758⟩,⟨⟨(R u42 Z477 42),(R Z5546 u87 87),(R u42 Z477 42),(R u42 Z477 42)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z7457 u16 16) u80 80),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u49 Z2529 49),(R Z4106 u120 120)⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z6330 u16 16) u80 80),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u109 (R u103 Z1899 103) 109),(R (R Z7767 u58 58) u64 64),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,(R u113 Z2927 113),(R Z4739 u72 72)⟩,⟨⟨(R (R Z1091 u86 86) u87 87),(R Z6845 u58 58),(R (R Z1091 u86 86) u87 87),(R (R Z1091 u86 86) u87 87)⟩,(R (R u42 Z2158 42) u46 46),Z3434,(R Z4922 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4975 u87 87) u120 120),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u93 Z1281 93),(R Z6875 u58 58),(R u93 Z1281 93),(R u93 Z1281 93)⟩,Z2231,Z3506⟩,⟨⟨(R u65 Z232 65),Z5242,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 Z1488 93),(R (R Z7298 u16 16) u80 80),(R u93 Z1488 93),(R u93 Z1488 93)⟩,(R u109 (R u103 Z2410 103) 109),Z3858⟩,⟨⟨Z539,(R Z5676 u120 120),Z539,Z539⟩,⟨Z1820,(R (R (R Z7478 u16 16) u64 64) u80 80),Z1820,Z1820⟩,(R u113 Z2603 113),(R Z4194 u86 86)⟩,⟨⟨(R Z747 u16 16),Z6564,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1969,(R Z7802 u64 64),Z1969,Z1969⟩,(R Z3049 u124 124),(R Z4775 u72 72)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5060,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1354,Z6987,Z1354,Z1354⟩,(R u60 Z2252 60),Z3596⟩,⟨⟨Z308,(R (R Z5419 u86 86) u87 87),Z308,Z308⟩,⟨(R u62 (R u29 Z1510 29) 62),(R (R Z7414 u16 16) u80 80),(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,Z2478,Z3883⟩,⟨⟨Z562,Z5998,Z562,Z562⟩,⟨Z1836,Z7710,Z1836,Z1836⟩,(R u49 Z2682 49),(R Z4386 u87 87)⟩,⟨⟨Z883,Z6756,Z883,Z883⟩,⟨(R u103 Z2024 103),(R (R Z7841 u58 58) u64 64),(R u103 Z2024 103),(R u103 Z2024 103)⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R Z4820 u72 72) u87 87)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z5109 u87 87),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1406,(R (R Z7077 u16 16) u80 80),Z1406,Z1406⟩,(R (R Z2292 u106 106) u124 124),Z3710⟩,⟨⟨(R u1 Z420 1),(R Z5476 u86 86),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u96 (R u88 Z1641 88) 96),(R (R Z7444 u16 16) u80 80),(R u96 (R u88 Z1641 88) 96),(R u96 (R u88 Z1641 88) 96)⟩,(R u113 Z2512 113),(R Z4032 u72 72)⟩,⟨⟨Z593,(R (R Z6308 u16 16) u80 80),Z593,Z593⟩,⟨Z1858,Z7742,Z1858,Z1858⟩,Z2787,(R Z4575 u120 120)⟩,⟨⟨(R u88 (R u84 Z1022 84) 88),(R (R (R Z6790 u16 16) u58 58) u80 80),(R u88 (R u84 Z1022 84) 88),(R u88 (R u84 Z1022 84) 88)⟩,Z2050,Z3352,(R Z4889 u72 72)⟩⟩,⟨⟨⟨Z163,Z5159,Z163,Z163⟩,⟨(R u96 (R u84 Z1450 84) 96),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u96 (R u84 Z1450 84) 96),(R u96 (R u84 Z1450 84) 96)⟩,(R u109 Z2323 109),Z3762⟩,⟨⟨Z491,(R Z5572 u87 87),Z491,Z491⟩,⟨(R Z1759 u106 106),(R (R Z7461 u16 16) u80 80),(R Z1759 u106 106),(R Z1759 u106 106)⟩,(R u113 Z2551 113),(R Z4130 u86 86)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R (R Z6338 u16 16) u58 58) u80 80),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z7771,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,(R u113 Z2939 113),(R (R Z4747 u72 72) u120 120)⟩,⟨⟨(R Z1116 u24 24),Z6850,(R Z1116 u24 24),(R Z1116 u24 24)⟩,Z2197,Z3455,Z4931⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4956 u86 86),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1165,Z6857,Z1165,Z1165⟩,Z2212,Z3463⟩,⟨⟨(R u84 Z175 84),(R (R Z5208 u86 86) u87 87),(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R u29 Z1470 29),Z7258,(R u29 Z1470 29),(R u29 Z1470 29)⟩,(R u109 Z2357 109),Z3794⟩,⟨⟨(R Z507 u106 106),Z5608,(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1765,(R (R Z7466 u16 16) u80 80),Z1765,Z1765⟩,(R u113 Z2557 113),Z4152⟩,⟨⟨(R (R Z694 u16 16) u46 46),(R (R (R Z6346 u16 16) u64 64) u80 80),(R (R Z694 u16 16) u46 46),(R (R Z694 u16 16) u46 46)⟩,⟨Z1943,(R Z7779 u58 58),Z1943,Z1943⟩,(R (R Z2997 u106 106) u126 126),(R Z4756 u72 72)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4992,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1307,Z6927,Z1307,Z1307⟩,Z2238,Z3540⟩,⟨⟨Z262,(R Z5254 u120 120),Z262,Z262⟩,⟨(R u93 Z1494 93),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u93 Z1494 93),(R u93 Z1494 93)⟩,Z2435,Z3868⟩,⟨⟨Z547,Z5756,Z547,Z547⟩,⟨Z1825,(R (R Z7484 u16 16) u80 80),Z1825,Z1825⟩,(R u113 Z2614 113),Z4220⟩,⟨⟨(R Z773 u80 80),Z6612,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1976,Z7818,Z1976,Z1976⟩,(R u60 Z3072 60),(R (R Z4800 u72 72) u86 86)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5069 u120 120),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1360,Z7003,Z1360,Z1360⟩,(R u42 Z2257 42),Z3644⟩,⟨⟨(R u103 Z344 103),(R (R (R Z5427 u86 86) u87 87) u120 120),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u29 Z1564 29),(R (R Z7421 u16 16) u80 80),(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R Z2486 u80 80),(R Z3979 u72 72)⟩,⟨⟨Z569,Z6084,Z569,Z569⟩,⟨Z1846,(R Z7729 u64 64),Z1846,Z1846⟩,Z2744,Z4452⟩,⟨⟨Z936,Z6772,Z936,Z936⟩,(R u103 Z2029 103),Z3318,(R (R Z4834 u72 72) u120 120)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5122,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1411,Z7126,Z1411,Z1411⟩,(R u45 Z2305 45),Z3719⟩,⟨⟨(R u65 Z447 65),(R (R Z5517 u87 87) u120 120),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z7449 u16 16) u80 80),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u113 Z2517 113),(R Z4062 u86 86)⟩,⟨⟨Z611,(R (R Z6318 u16 16) u80 80),Z611,Z611⟩,⟨Z1863,Z7748,Z1863,Z1863⟩,Z2852,Z4675⟩,⟨⟨(R u84 Z1031 84),Z6832,(R u84 Z1031 84),(R u84 Z1031 84)⟩,(R (R Z2082 u72 72) u120 120),Z3393,(R Z4907 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4962 u86 86) u120 120),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1171 u24 24),Z6863,(R Z1171 u24 24),(R Z1171 u24 24)⟩,Z2220,Z3488⟩,⟨⟨(R u84 Z183 84),(R Z5216 u86 86),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u29 Z1475 29),Z7266,(R u29 Z1475 29),(R u29 Z1475 29)⟩,(R u45 Z2383 45),Z3826⟩,⟨⟨(R Z511 u106 106),(R Z5639 u120 120),(R Z511 u106 106),(R Z511 u106 106)⟩,⟨(R u103 Z1796 103),(R (R Z7470 u16 16) u80 80),(R u103 Z1796 103),(R u103 Z1796 103)⟩,(R u49 Z2579 49),Z4166⟩,⟨⟨(R Z719 u80 80),Z6504,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R Z1950 u46 46),(R Z7786 u64 64),(R Z1950 u46 46),(R Z1950 u46 46)⟩,(R u63 (R u60 Z3005 60) 63),(R Z4763 u72 72)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5023,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1330 u58 58),(R (R Z6939 u16 16) u80 80),(R Z1330 u58 58),(R Z1330 u58 58)⟩,Z2242,Z3572⟩,⟨⟨Z291,(R Z5273 u120 120),Z291,Z291⟩,⟨(R u93 Z1499 93),(R Z7382 u64 64),(R u93 Z1499 93),(R u93 Z1499 93)⟩,(R (R (R Z2461 u16 16) u46 46) u64 64),Z3876⟩,⟨⟨Z554,Z5802,Z554,Z554⟩,⟨Z1829,(R (R (R Z7488 u16 16) u64 64) u80 80),Z1829,Z1829⟩,Z2628,(R Z4239 u120 120)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z6670 u64 64),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u103 Z2009 103),(R Z7824 u58 58),(R u103 Z2009 103),(R u103 Z2009 103)⟩,(R u109 (R u93 Z3150 93) 109),(R (R Z4807 u72 72) u86 86)⟩⟩,⟨⟨⟨Z87,(R Z5092 u86 86),Z87,Z87⟩,⟨Z1374,(R (R Z7053 u16 16) u80 80),Z1374,Z1374⟩,(R u60 Z2262 60),Z3656⟩,⟨⟨Z360,(R Z5445 u86 86),Z360,Z360⟩,⟨(R u63 (R u29 Z1568 29) 63),(R (R Z7437 u16 16) u80 80),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,(R u49 Z2505 49),(R (R Z3990 u72 72) u86 86)⟩,⟨⟨Z579,(R Z6224 u58 58),Z579,Z579⟩,⟨Z1850,Z7733,Z1850,Z1850⟩,Z2753,Z4555⟩,⟨⟨(R u84 Z970 84),(R (R Z6783 u16 16) u80 80),(R u84 Z970 84),(R u84 Z970 84)⟩,Z2043,Z3323,(R (R Z4845 u72 72) u120 120)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5132,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u60 Z1423 60),(R Z7169 u64 64),(R u60 Z1423 60),(R u60 Z1423 60)⟩,(R u109 Z2315 109),Z3737⟩,⟨⟨(R u42 Z472 42),(R (R Z5528 u87 87) u120 120),(R u42 Z472 42),(R u42 Z472 42)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z7453 u16 16) u80 80),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u49 Z2523 49),Z4088⟩,⟨⟨Z615,(R (R Z6326 u16 16) u80 80),Z615,Z615⟩,⟨Z1868,Z7754,Z1868,Z1868⟩,Z2893,(R (R Z4736 u72 72) u86 86)⟩,⟨⟨(R u84 Z1035 84),Z6841,(R u84 Z1035 84),(R u84 Z1035 84)⟩,(R Z2133 u106 106),Z3424,Z4915⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4970 u87 87),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u29 Z1255 29),Z6869,(R u29 Z1255 29),(R u29 Z1255 29)⟩,Z2225,Z3500⟩,⟨⟨(R u65 Z221 65),(R Z5229 u87 87),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1485 93),(R Z7280 u58 58),(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u45 Z2395 45),Z3832⟩,⟨⟨Z531,Z5667,Z531,Z531⟩,⟨Z1815,(R (R Z7474 u16 16) u80 80),Z1815,Z1815⟩,(R u49 Z2589 49),(R Z4174 u120 120)⟩,⟨⟨Z724,Z6540,Z724,Z724⟩,⟨Z1962,Z7798,Z1962,Z1962⟩,(R (R Z3046 u124 124) u127 127),(R Z4771 u72 72)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5043 u120 120),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1350,(R (R (R Z6943 u16 16) u58 58) u80 80),Z1350,Z1350⟩,(R u60 Z2248 60),Z3593⟩,⟨⟨(R (R Z297 u72 72) u86 86),(R Z5299 u120 120),(R (R Z297 u72 72) u86 86),(R (R Z297 u72 72) u86 86)⟩,⟨(R u62 (R u29 Z1507 29) 62),(R (R (R Z7408 u16 16) u58 58) u80 80),(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,Z2472,Z3880⟩,⟨⟨Z558,(R (R Z5970 u16 16) u80 80),Z558,Z558⟩,⟨Z1833,Z7699,Z1833,Z1833⟩,(R u84 Z2664 84),(R Z4334 u86 86)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z6726,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u103 Z2016 103),(R Z7834 u58 58),(R u103 Z2016 103),(R u103 Z2016 103)⟩,(R (R u62 (R (R (R Z3181 u46 46) u58 58) u61 61) 62) u64 64),(R (R Z4814 u72 72) u87 87)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5098 u86 86) u120 120),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1401,(R (R Z7074 u16 16) u80 80),Z1401,Z1401⟩,Z2286,Z3677⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R Z5468 u86 86),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R u93 Z1591 93),(R (R (R Z7441 u16 16) u58 58) u80 80),(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u113 Z2509 113),(R Z4027 u72 72)⟩,⟨⟨(R Z588 u16 16),(R (R Z6298 u16 16) u80 80),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1854,(R Z7738 u58 58),Z1854,Z1854⟩,(R (R Z2783 u86 86) u120 120),Z4572⟩,⟨⟨(R u84 Z1018 84),(R (R Z6787 u16 16) u80 80),(R u84 Z1018 84),(R u84 Z1018 84)⟩,Z2047,Z3339,(R Z4870 u72 72)⟩⟩,⟨⟨⟨Z141,Z5151,Z141,Z141⟩,⟨(R u96 (R u84 Z1444 84) 96),(R (R Z7197 u16 16) u80 80),(R u96 (R u84 Z1444 84) 96),(R u96 (R u84 Z1444 84) 96)⟩,(R u109 Z2319 109),Z3759⟩,⟨⟨(R u42 Z478 42),(R (R Z5547 u87 87) u120 120),(R u42 Z478 42),(R u42 Z478 42)⟩,⟨(R u42 Z1723 42),(R (R (R Z7458 u16 16) u58 58) u80 80),(R u42 Z1723 42),(R u42 Z1723 42)⟩,(R u49 Z2532 49),(R Z4107 u120 120)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z6332 u16 16) u80 80),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u109 Z1905 109),(R Z7768 u64 64),(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u113 Z2928 113),(R Z4741 u72 72)⟩,⟨⟨Z1102,(R Z6847 u64 64),Z1102,Z1102⟩,(R (R (R u42 Z2159 42) u46 46) u58 58),Z3451,(R Z4923 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4981,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u93 Z1286 93),(R Z6877 u64 64),(R u93 Z1286 93),(R u93 Z1286 93)⟩,Z2232,Z3527⟩,⟨⟨(R u65 Z233 65),(R Z5243 u120 120),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u93 Z1489 93),(R (R Z7299 u16 16) u80 80),(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u109 Z2412 109),Z3859⟩,⟨⟨Z541,Z5693,Z541,Z541⟩,⟨Z1821,(R (R (R Z7480 u16 16) u58 58) u80 80),Z1821,Z1821⟩,(R u113 Z2604 113),(R Z4198 u87 87)⟩,⟨⟨(R Z748 u16 16),Z6572,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1971,Z7803,Z1971,Z1971⟩,(R (R Z3050 u124 124) u127 127),(R Z4778 u72 72)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5063,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1355,Z6992,Z1355,Z1355⟩,(R u42 Z2253 42),Z3613⟩,⟨⟨Z314,(R (R Z5421 u86 86) u87 87),Z314,Z314⟩,⟨(R u96 (R u93 Z1527 93) 96),(R (R Z7415 u16 16) u80 80),(R u96 (R u93 Z1527 93) 96),(R u96 (R u93 Z1527 93) 96)⟩,Z2482,Z3884⟩,⟨⟨Z564,Z6000,Z564,Z564⟩,⟨Z1837,(R Z7711 u64 64),Z1837,Z1837⟩,(R u113 Z2708 113),(R Z4402 u87 87)⟩,⟨⟨(R Z906 u20 20),Z6758,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u103 Z2025 103),(R Z7842 u64 64),(R u103 Z2025 103),(R u103 Z2025 103)⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R Z4821 u72 72) u87 87)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z5110 u87 87),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1407,(R (R Z7080 u16 16) u80 80),Z1407,Z1407⟩,(R Z2293 u124 124),Z3712⟩,⟨⟨(R u65 Z434 65),(R (R Z5477 u86 86) u120 120),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u96 (R u88 Z1643 88) 96),(R (R Z7445 u16 16) u80 80),(R u96 (R u88 Z1643 88) 96),(R u96 (R u88 Z1643 88) 96)⟩,(R u113 Z2513 113),(R (R Z4034 u72 72) u120 120)⟩,⟨⟨Z594,(R (R Z6310 u16 16) u80 80),Z594,Z594⟩,⟨Z1859,Z7743,Z1859,Z1859⟩,(R u63 Z2796 63),(R Z4576 u120 120)⟩,⟨⟨(R u84 Z1025 84),(R (R Z6791 u16 16) u80 80),(R u84 Z1025 84),(R u84 Z1025 84)⟩,(R u103 Z2057 103),Z3357,(R (R Z4890 u72 72) u120 120)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z5160,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u96 Z1451 96),Z7248,(R u96 Z1451 96),(R u96 Z1451 96)⟩,(R u109 Z2324 109),Z3763⟩,⟨⟨Z496,(R (R Z5573 u87 87) u120 120),Z496,Z496⟩,⟨(R Z1760 u106 106),(R (R Z7462 u16 16) u80 80),(R Z1760 u106 106),(R Z1760 u106 106)⟩,(R u113 Z2552 113),(R Z4134 u87 87)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R (R Z6340 u16 16) u58 58) u80 80),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1924,(R Z7773 u58 58),Z1924,Z1924⟩,(R (R (R Z2993 u106 106) u124 124) u126 126),(R Z4751 u72 72)⟩,⟨⟨(R Z1117 u24 24),Z6851,(R Z1117 u24 24),(R Z1117 u24 24)⟩,Z2198,Z3456,Z4932⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z4957 u86 86),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1167,Z6858,Z1167,Z1167⟩,Z2215,Z3464⟩,⟨⟨(R u84 Z177 84),(R Z5210 u86 86),(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u29 Z1471 29),Z7259,(R u29 Z1471 29),(R u29 Z1471 29)⟩,(R u109 Z2359 109),Z3799⟩,⟨⟨(R Z508 u106 106),Z5612,(R Z508 u106 106),(R Z508 u106 106)⟩,⟨(R Z1788 u39 39),(R (R (R Z7467 u16 16) u64 64) u80 80),(R Z1788 u39 39),(R Z1788 u39 39)⟩,(R u113 Z2558 113),Z4154⟩,⟨⟨(R (R Z695 u16 16) u46 46),(R (R (R Z6348 u16 16) u64 64) u80 80),(R (R Z695 u16 16) u46 46),(R (R Z695 u16 16) u46 46)⟩,⟨(R Z1945 u46 46),(R Z7781 u64 64),(R Z1945 u46 46),(R Z1945 u46 46)⟩,(R (R (R Z2998 u106 106) u124 124) u126 126),(R Z4758 u72 72)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4996,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1309,(R (R Z6935 u16 16) u80 80),Z1309,Z1309⟩,Z2239,Z3542⟩,⟨⟨Z263,Z5268,Z263,Z263⟩,⟨(R u93 Z1495 93),(R Z7369 u64 64),(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R (R Z2456 u46 46) u64 64),Z3873⟩,⟨⟨Z548,(R Z5757 u120 120),Z548,Z548⟩,⟨Z1826,(R (R (R Z7485 u16 16) u64 64) u80 80),Z1826,Z1826⟩,(R u113 Z2615 113),Z4231⟩,⟨⟨(R Z774 u80 80),Z6624,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u103 Z2004 103),(R Z7820 u58 58),(R u103 Z2004 103),(R u103 Z2004 103)⟩,(R (R u60 (R Z3073 u58 58) 60) u64 64),(R (R Z4801 u72 72) u86 86)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5088 u86 86) u87 87),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1362,Z7011,Z1362,Z1362⟩,(R u60 (R u42 Z2258 42) 60),Z3649⟩,⟨⟨(R (R Z347 u72 72) u87 87),(R Z5433 u86 86),(R (R Z347 u72 72) u87 87),(R (R Z347 u72 72) u87 87)⟩,⟨(R u29 Z1565 29),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R Z2487 u80 80),(R Z3980 u72 72)⟩,⟨⟨Z573,(R (R Z6110 u16 16) u80 80),Z573,Z573⟩,⟨Z1847,(R Z7730 u58 58),Z1847,Z1847⟩,(R u62 Z2748 62),Z4495⟩,⟨⟨(R Z957 u20 20),(R (R Z6779 u16 16) u80 80),(R Z957 u20 20),(R Z957 u20 20)⟩,Z2030,Z3319,(R Z4839 u72 72)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z5123 u120 120),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1413,Z7152,Z1413,Z1413⟩,(R (R (R u45 Z2312 45) u46 46) u61 61),Z3722⟩,⟨⟨(R u65 Z452 65),(R Z5522 u87 87),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z7450 u16 16) u58 58) u80 80),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u113 Z2518 113),Z4083⟩,⟨⟨(R Z612 u80 80),(R (R Z6320 u16 16) u80 80),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1865,Z7749,Z1865,Z1865⟩,(R (R Z2864 u24 24) u64 64),(R Z4679 u120 120)⟩,⟨⟨(R u88 (R u84 Z1032 84) 88),Z6833,(R u88 (R u84 Z1032 84) 88),(R u88 (R u84 Z1032 84) 88)⟩,(R u45 (R u42 Z2084 42) 45),Z3395,Z4908⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4966 u87 87),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1172 u24 24),Z6864,(R Z1172 u24 24),(R Z1172 u24 24)⟩,Z2222,Z3489⟩,⟨⟨(R u84 Z187 84),(R Z5217 u86 86),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u29 Z1477 29),(R Z7271 u64 64),(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u63 (R u45 Z2385 45) 63),Z3827⟩,⟨⟨Z512,(R Z5643 u120 120),Z512,Z512⟩,⟨(R u103 Z1798 103),(R (R (R Z7471 u16 16) u58 58) u80 80),(R u103 Z1798 103),(R u103 Z1798 103)⟩,(R u49 Z2586 49),Z4167⟩,⟨⟨(R Z720 u80 80),(R Z6524 u58 58),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1951,(R Z7790 u64 64),Z1951,Z1951⟩,(R u63 (R u60 Z3006 60) 63),(R (R Z4764 u72 72) u120 120)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5024,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1341,(R (R Z6940 u16 16) u80 80),Z1341,Z1341⟩,(R u42 Z2243 42),Z3575⟩,⟨⟨(R (R Z294 u72 72) u86 86),Z5279,(R (R Z294 u72 72) u86 86),(R (R Z294 u72 72) u86 86)⟩,⟨Z1500,(R Z7387 u64 64),Z1500,Z1500⟩,Z2466,Z3877⟩,⟨⟨Z555,(R Z5803 u120 120),Z555,Z555⟩,⟨Z1830,Z7589,Z1830,Z1830⟩,(R u60 Z2633 60),(R (R Z4314 u86 86) u87 87)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z6676,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u103 Z2010 103),(R Z7830 u58 58),(R u103 Z2010 103),(R u103 Z2010 103)⟩,(R u109 (R u93 Z3151 93) 109),(R (R Z4808 u72 72) u86 86)⟩⟩,⟨⟨⟨Z88,(R Z5093 u86 86),Z88,Z88⟩,⟨Z1375,(R (R Z7068 u16 16) u80 80),Z1375,Z1375⟩,Z2273,Z3671⟩,⟨⟨Z366,(R Z5449 u86 86),Z366,Z366⟩,⟨(R u63 (R u29 Z1569 29) 63),(R (R Z7438 u16 16) u80 80),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,(R u113 Z2506 113),(R (R Z3994 u72 72) u87 87)⟩,⟨⟨Z580,(R (R Z6236 u16 16) u80 80),Z580,Z580⟩,⟨Z1851,Z7734,Z1851,Z1851⟩,(R u62 Z2754 62),Z4556⟩,⟨⟨(R Z988 u87 87),(R (R Z6784 u16 16) u80 80),(R Z988 u87 87),(R Z988 u87 87)⟩,Z2044,Z3333,(R Z4859 u72 72)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5133,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u60 Z1429 60),(R (R Z7173 u16 16) u80 80),(R u60 Z1429 60),(R u60 Z1429 60)⟩,(R u109 Z2316 109),Z3738⟩,⟨⟨(R u42 Z475 42),(R Z5542 u87 87),(R u42 Z475 42),(R u42 Z475 42)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z7454 u16 16) u80 80),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u49 Z2525 49),Z4103⟩,⟨⟨(R Z616 u80 80),(R (R Z6328 u16 16) u80 80),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1869,(R Z7758 u64 64),Z1869,Z1869⟩,(R (R Z2916 u58 58) u61 61),(R (R Z4737 u72 72) u87 87)⟩,⟨⟨(R u84 Z1039 84),Z6842,(R u84 Z1039 84),(R u84 Z1039 84)⟩,(R u42 Z2151 42),Z3427,Z4916⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4973 u87 87),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u29 Z1261 29),(R Z6871 u58 58),(R u29 Z1261 29),(R u29 Z1261 29)⟩,Z2229,Z3503⟩,⟨⟨(R u65 Z226 65),(R Z5230 u87 87),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u93 Z1486 93),(R Z7282 u64 64),(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u63 (R u45 Z2398 45) 63),Z3841⟩,⟨⟨Z533,(R Z5668 u120 120),Z533,Z533⟩,⟨Z1818,(R (R (R Z7476 u16 16) u58 58) u80 80),Z1818,Z1818⟩,(R u49 Z2591 49),(R Z4175 u120 120)⟩,⟨⟨(R Z745 u16 16),Z6548,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1963,(R Z7800 u58 58),Z1963,Z1963⟩,(R (R Z3047 u124 124) u127 127),(R Z4772 u72 72)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5047 u120 120),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1352,(R (R Z6944 u16 16) u80 80),Z1352,Z1352⟩,Z2249,Z3594⟩,⟨⟨(R (R Z299 u72 72) u86 86),(R Z5303 u120 120),(R (R Z299 u72 72) u86 86),(R (R Z299 u72 72) u86 86)⟩,⟨(R u29 Z1508 29),(R (R Z7409 u16 16) u80 80),(R u29 Z1508 29),(R u29 Z1508 29)⟩,Z2473,Z3881⟩,⟨⟨Z559,(R (R Z5972 u16 16) u80 80),Z559,Z559⟩,⟨Z1834,Z7705,Z1834,Z1834⟩,(R u84 Z2670 84),(R (R Z4354 u86 86) u120 120)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z6749 u16 16) u80 80),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u103 Z2021 103),(R Z7836 u64 64),(R u103 Z2021 103),(R u103 Z2021 103)⟩,(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),(R (R Z4816 u72 72) u87 87)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z5105 u87 87),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1402,(R (R Z7075 u16 16) u80 80),Z1402,Z1402⟩,(R (R Z2289 u106 106) u124 124),Z3707⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R (R Z5469 u86 86) u120 120),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R u96 (R u88 Z1637 88) 96),(R (R Z7442 u16 16) u80 80),(R u96 (R u88 Z1637 88) 96),(R u96 (R u88 Z1637 88) 96)⟩,(R u113 Z2510 113),(R Z4029 u72 72)⟩,⟨⟨(R Z590 u16 16),(R (R Z6300 u16 16) u80 80),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1855,(R Z7740 u64 64),Z1855,Z1855⟩,(R (R (R Z2784 u86 86) u120 120) u126 126),(R Z4573 u120 120)⟩,⟨⟨(R u88 (R u84 Z1020 84) 88),(R (R Z6788 u16 16) u80 80),(R u88 (R u84 Z1020 84) 88),(R u88 (R u84 Z1020 84) 88)⟩,Z2048,Z3341,(R Z4871 u72 72)⟩⟩,⟨⟨⟨Z159,Z5152,Z159,Z159⟩,⟨(R u96 Z1445 96),(R (R (R Z7199 u16 16) u58 58) u80 80),(R u96 Z1445 96),(R u96 Z1445 96)⟩,(R u109 Z2320 109),Z3760⟩,⟨⟨Z486,(R Z5553 u87 87),Z486,Z486⟩,⟨Z1735,(R (R Z7459 u16 16) u80 80),Z1735,Z1735⟩,(R u113 Z2549 113),Z4122⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z6334 u16 16) u80 80),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u109 Z1906 109),Z7769,(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R u113 Z2933 113),(R Z4742 u72 72)⟩,⟨⟨Z1113,Z6848,Z1113,Z1113⟩,(R (R (R u42 Z2161 42) u46 46) u58 58),Z3452,Z4927⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4985,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u93 Z1292 93),(R Z6883 u64 64),(R u93 Z1292 93),(R u93 Z1292 93)⟩,Z2235,Z3531⟩,⟨⟨(R u65 Z239 65),Z5248,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u93 Z1491 93),(R (R Z7300 u16 16) u80 80),(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R u109 (R u103 Z2419 103) 109),Z3860⟩,⟨⟨Z542,(R Z5694 u120 120),Z542,Z542⟩,⟨Z1822,(R (R Z7481 u16 16) u80 80),Z1822,Z1822⟩,(R u113 Z2605 113),Z4203⟩,⟨⟨Z767,Z6580,Z767,Z767⟩,⟨Z1972,(R Z7805 u58 58),Z1972,Z1972⟩,(R u60 Z3060 60),(R Z4779 u72 72)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5064,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1356,Z6994,Z1356,Z1356⟩,(R u60 (R u42 Z2254 42) 60),Z3620⟩,⟨⟨Z317,(R (R Z5422 u86 86) u87 87),Z317,Z317⟩,⟨(R u96 (R u93 Z1529 93) 96),(R (R Z7416 u16 16) u80 80),(R u96 (R u93 Z1529 93) 96),(R u96 (R u93 Z1529 93) 96)⟩,(R Z2483 u80 80),Z3885⟩,⟨⟨Z565,Z6012,Z565,Z565⟩,⟨Z1838,(R Z7715 u58 58),Z1838,Z1838⟩,(R u113 Z2720 113),(R (R Z4406 u87 87) u120 120)⟩,⟨⟨(R Z907 u20 20),(R Z6761 u58 58),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u103 Z2026 103),(R Z7845 u64 64),(R u103 Z2026 103),(R u103 Z2026 103)⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R (R Z4822 u72 72) u87 87) u120 120)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z5111 u87 87) u120 120),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1408,(R (R (R Z7081 u16 16) u64 64) u80 80),Z1408,Z1408⟩,(R (R Z2294 u106 106) u124 124),Z3715⟩,⟨⟨(R u65 Z440 65),(R Z5494 u86 86),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u96 (R u88 Z1647 88) 96),(R (R Z7446 u16 16) u80 80),(R u96 (R u88 Z1647 88) 96),(R u96 (R u88 Z1647 88) 96)⟩,(R u113 Z2514 113),(R (R Z4035 u72 72) u120 120)⟩,⟨⟨Z600,(R (R Z6312 u16 16) u80 80),Z600,Z600⟩,⟨Z1860,(R Z7745 u58 58),Z1860,Z1860⟩,(R (R (R Z2835 u87 87) u120 120) u127 127),Z4599⟩,⟨⟨(R u88 (R u84 Z1026 84) 88),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u88 (R u84 Z1026 84) 88),(R u88 (R u84 Z1026 84) 88)⟩,(R u103 Z2058 103),Z3359,(R (R Z4894 u72 72) u120 120)⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z5161 u120 120),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u96 (R u84 Z1456 84) 96),Z7250,(R u96 (R u84 Z1456 84) 96),(R u96 (R u84 Z1456 84) 96)⟩,(R u109 Z2325 109),Z3764⟩,⟨⟨Z497,(R (R Z5577 u87 87) u120 120),Z497,Z497⟩,⟨Z1761,(R (R Z7463 u16 16) u80 80),Z1761,Z1761⟩,(R u113 Z2553 113),Z4138⟩,⟨⟨Z671,(R (R Z6341 u16 16) u80 80),Z671,Z671⟩,⟨Z1936,(R Z7775 u64 64),Z1936,Z1936⟩,(R (R Z2994 u124 124) u126 126),(R (R Z4753 u72 72) u86 86)⟩,⟨⟨(R Z1119 u24 24),(R Z6853 u58 58),(R Z1119 u24 24),(R Z1119 u24 24)⟩,Z2199,Z3458,(R Z4933 u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19918 ok19918)
