import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s34127 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473791) (lf 57349) (lf 57349)) (node (lf 90673421238059478307651620) (lf 963882476215304222) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 16309215443) (lf 9298122883533751631926) (lf 16309215443) (lf 16309215443)) (node (lf 9372026984762366017710) (lf 8781316786604770230280) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 13624254603) (lf 954875276826345539) (lf 13624254603) (lf 13624254603)) (node (lf 134702859460757) (lf 8265096200508301541416) (lf 134702859460757) (lf 134702859460757)) (node (lf 123709622493385) (lf 131955757547606) (lf 123709622493385) (lf 123709622493385)) (node (lf 140204310421719) (lf 8707529813608332689422) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 117110136283283) (lf 7895990175650529263644) (lf 117110136283283) (lf 117110136283283)) (node (lf 12685058205) (lf 9298077842039919706156) (lf 12685058205) (lf 12685058205)) (node (lf 843843) (lf 1130534357884059662) (lf 843843) (lf 843843)) (node (lf 3449251) (lf 972859988790083606) (lf 3449251) (lf 3449251))) (node (node (lf 29140078370853) (lf 819747494782369822) (lf 29140078370853) (lf 29140078370853)) (node (lf 57729796874249) (lf 7084369478396991160372) (lf 57729796874249) (lf 57729796874249)) (node (lf 1080992019110461608) (lf 138005219033136) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3293521) (lf 140751984590896) (lf 3293521) (lf 3293521)))) (node (node (node (lf 1409359877) (lf 109955995164702) (lf 1409359877) (lf 1409359877)) (node (lf 26941189349391) (lf 1080987063388209182) (lf 26941189349391) (lf 26941189349391)) (node (lf 134704470319253) (lf 116561118134336) (lf 134704470319253) (lf 134704470319253)) (node (lf 13577312605488510992464) (lf 74772159791112) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 95118293049483) (lf 16107044899) (lf 95118293049483) (lf 95118293049483)) (node (lf 16577454263) (lf 9372026945722454507560) (lf 16577454263) (lf 16577454263)) (node (lf 1827019) (lf 1130493675550572552) (lf 1827019) (lf 1827019)) (node (lf 2089211) (lf 8560181040999756775438) (lf 2089211) (lf 2089211))) (node (node (lf 5838921751) (lf 7084369465202851627036) (lf 5838921751) (lf 5838921751)) (node (lf 12953575599) (lf 139649520484396) (lf 12953575599) (lf 12953575599)) (node (lf 7852597349) (lf 1130538756333289492) (lf 7852597349) (lf 7852597349)) (node (lf 3473693) (lf 9076843001849941131286) (lf 3473693) (lf 3473693))) (node (node (lf 1026919682631049348) (lf 918828887084204062) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 630859) (lf 9371810779537410097204) (lf 630859) (lf 630859)) (node (lf 68727060930605) (lf 140754334302278) (lf 68727060930605) (lf 68727060930605)) (node (lf 3490139) (lf 8707836089169320017990) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1105927) (lf 900815587818102830) (lf 1105927) (lf 1105927)) (node (lf 35737416622125) (lf 7084333443002902364200) (lf 35737416622125) (lf 35737416622125)) (node (lf 103367511432038939215052822) (lf 112163608428616) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16577896691) (lf 8560262102494514708488) (lf 16577896691) (lf 16577896691))) (node (node (lf 2080497675) (lf 1080949679992324124) (lf 2080497675) (lf 2080497675)) (node (lf 516123) (lf 7896017206044386557996) (lf 516123) (lf 516123)) (node (lf 16980353229) (lf 698140415009931276) (lf 16980353229) (lf 16980353229)) (node (lf 14093884496544902398014) (lf 1153003977911222292) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 172041) (lf 7896107269240841109532) (lf 172041) (lf 172041)) (node (lf 13758963845) (lf 9297978763947629002798) (lf 13758963845) (lf 13758963845)) (node (lf 7449944167) (lf 90170355744804) (lf 7449944167) (lf 7449944167)) (node (lf 3457327) (lf 8560181053094384680996) (lf 3457327) (lf 3457327))) (node (node (lf 1384489) (lf 11677319198) (lf 1384489) (lf 1384489)) (node (lf 15906480269) (lf 8855401024664405458996) (lf 15906480269) (lf 15906480269)) (node (lf 132507057823917) (lf 1071975466825269336) (lf 132507057823917) (lf 132507057823917)) (node (lf 3228009) (lf 140751984590928) (lf 3228009) (lf 3228009)))) (node (node (node (lf 1630343) (lf 12214362166) (lf 1630343) (lf 1630343)) (node (lf 16308936883) (lf 9371765736944066543656) (lf 16308936883) (lf 16308936883)) (node (lf 9076770979996205891734) (lf 131955086458956) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 139104664461493) (lf 891789696731316236) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 14161191059) (lf 6420241642551826022428) (lf 14161191059) (lf 14161191059)) (node (lf 2056363) (lf 7896071249239915102252) (lf 2056363) (lf 2056363)) (node (lf 17114587351) (lf 1130534357749841932) (lf 17114587351) (lf 17114587351)) (node (lf 141304224686305) (lf 1107966880113098772) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 8117414155484147122316) (lf 117658213859356) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 118210990497927) (lf 9298077843139431333934) (lf 118210990497927) (lf 118210990497927)) (node (lf 1908841) (lf 1130538757407031332) (lf 1908841) (lf 1908841)) (node (lf 3506497) (lf 108857020432432) (lf 3506497) (lf 3506497))) (node (node (lf 1400875) (lf 918834384642424862) (lf 1400875) (lf 1400875)) (node (lf 5436448841) (lf 7896071254737473241142) (lf 5436448841) (lf 5436448841)) (node (lf 69826572574767) (lf 1130537662727225452) (lf 69826572574767) (lf 69826572574767)) (node (lf 3252619) (lf 8781713156148537688168) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 90119) (lf 783712100156727324) (lf 90119) (lf 90119)) (node (lf 130303739125925) (lf 1135019264605519902) (lf 130303739125925) (lf 130303739125925)) (node (lf 1744981) (lf 131953610063926) (lf 1744981) (lf 1744981)) (node (lf 1144045712696983726) (lf 7305586267904576503816) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 7453250302387237781643) (lf 1135019264605519939) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1098981675319574676) (lf 9371900844932887904296) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 123159866687688) (lf 139652339056726) (lf 123159866687688) (lf 123159866687688)) (node (lf 140204310323383) (lf 738668407435853838) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 117110136283269) (lf 9297942725255005323292) (lf 117110136283269) (lf 117110136283269)) (node (lf 16980091037) (lf 9298113870836938735660) (lf 16980091037) (lf 16980091037)) (node (lf 942115) (lf 85222083657748) (lf 942115) (lf 942115)) (node (lf 3547567) (lf 1107967979624464406) (lf 3547567) (lf 3547567))) (node (node (lf 88255274414891845003001860) (lf 954855485616750622) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 14564270279) (lf 8855256909476329340980) (lf 14564270279) (lf 14564270279)) (node (lf 1080992018976014504) (lf 138001997496390) (lf 1080992018976014504) (lf 1080992018976014504)) (node (lf 3375445) (lf 1071986461069115440) (lf 3375445) (lf 3375445)))) (node (node (node (lf 2483200005) (lf 286750) (lf 2483200005) (lf 2483200005)) (node (lf 11142112670088899674126) (lf 16107044894) (lf 11142112670088899674126) (lf 11142112670088899674126)) (node (lf 16443482325) (lf 117660629778496) (lf 16443482325) (lf 16443482325)) (node (lf 141303419363565) (lf 140746615554056) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 11610988677) (lf 17046683715) (lf 11610988677) (lf 11610988677)) (node (lf 450613) (lf 6641611587432091074604) (lf 450613) (lf 450613)) (node (lf 2056403) (lf 1130512367248523272) (lf 2056403) (lf 2056403)) (node (lf 14020088513050675347516) (lf 140747018469390) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 100065692762246) (lf 7896026204447548293148) (lf 100065692762246) (lf 100065692762246)) (node (lf 17114325167) (lf 7896017207143898185774) (lf 17114325167) (lf 17114325167)) (node (lf 7852564517) (lf 891797948437413910) (lf 7852564517) (lf 7852564517)) (node (lf 3408159) (lf 1153051257046138902) (lf 3408159) (lf 3408159))) (node (node (lf 12282306695) (lf 1080958476085461022) (lf 12282306695) (lf 12282306695)) (node (lf 128656552321162) (lf 9371846808334429126708) (lf 128656552321162) (lf 128656552321162)) (node (lf 59930162339885) (lf 138004279394384) (lf 59930162339885) (lf 59930162339885)) (node (lf 3408225) (lf 9076843028238220197958) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1543626759) (lf 918833285130903604) (lf 1543626759) (lf 1543626759)) (node (lf 62126769446959) (lf 95668786282536) (lf 62126769446959) (lf 62126769446959)) (node (lf 135804250415303) (lf 9298122893429356281928) (lf 135804250415303) (lf 135804250415303)) (node (lf 16577880243) (lf 8781695088973470040072) (lf 16577880243) (lf 16577880243))) (node (node (lf 11745222791) (lf 6346436651858344083484) (lf 11745222791) (lf 11745222791)) (node (lf 1548467) (lf 9297969755648862617644) (lf 1548467) (lf 1548467)) (node (lf 6510338135) (lf 137998104920076) (lf 6510338135) (lf 6510338135)) (node (lf 140204310388927) (lf 8707601874500905631764) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 237595) (lf 8265060165114212745244) (lf 237595) (lf 237595)) (node (lf 15369674957) (lf 7896071250339426730030) (lf 15369674957) (lf 15369674957)) (node (lf 7449927751) (lf 90165322481691) (lf 7449927751) (lf 7449927751)) (node (lf 3309873) (lf 972867685371740196) (lf 3309873) (lf 3309873))) (node (node (lf 2751766537) (lf 864790088797028382) (lf 2751766537) (lf 2751766537)) (node (lf 7449747527) (lf 8855446060660679245876) (lf 7449747527) (lf 7449747527)) (node (lf 139104127590605) (lf 140751985139800) (lf 139104127590605) (lf 139104127590605)) (node (lf 3244397) (lf 1071986461069115472) (lf 3244397) (lf 3244397)))) (node (node (node (lf 4899282953) (lf 12885426211) (lf 4899282953) (lf 4899282953)) (node (lf 1482805) (lf 105564391079976) (lf 1482805) (lf 1482805)) (node (lf 53332287348821) (lf 8855401042256591503444) (lf 53332287348821) (lf 53332287348821)) (node (lf 1135041812513980596) (lf 891789697402585100) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 7748434236364146507923) (lf 7527046286976412385308) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4362575901) (lf 9298023798844391161900) (lf 4362575901) (lf 4362575901)) (node (lf 1585320401457315920) (lf 738675560569667598) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 1157564759124345056) (lf 1153040261795479572) (lf 1157564759124345056) (lf 1157564759124345056))) (node (node (lf 10551960982613777399830) (lf 123155772080156) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 126457260597382) (lf 8855401021365870575662) (lf 126457260597382) (lf 126457260597382)) (node (lf 108807456308923179341512744) (lf 10402529328) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3211591) (lf 1071965570347876400) (lf 3211591) (lf 3211591))) (node (node (lf 15772000427) (lf 12214255646) (lf 15772000427) (lf 15772000427)) (node (lf 7583965257) (lf 9298023804341949300790) (lf 7583965257) (lf 7583965257)) (node (lf 8523735143) (lf 1130538762373087342) (lf 8523735143) (lf 8523735143)) (node (lf 3219847) (lf 9076870070726705397868) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1138821) (lf 963856087936163868) (lf 1138821) (lf 1138821)) (node (lf 130303739076749) (lf 14227767326) (lf 130303739076749) (lf 130303739076749)) (node (lf 1531272257522515988) (lf 109964048269376) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 62129856946225) (lf 8781325793804024987656) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 42334217805837) (lf 14227767331) (lf 42334217805837) (lf 42334217805837)) (node (lf 1499191) (lf 9298122875837170237480) (lf 1499191) (lf 1499191)) (node (lf 680011) (lf 139653010145376) (lf 680011) (lf 680011)) (node (lf 1144050111280365750) (lf 8560027918612425900046) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 954862087049461892) (lf 7379508363183486566428) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 4362592287) (lf 9371909854331165917228) (lf 4362592287) (lf 4362592287)) (node (lf 1925349) (lf 137998642053140) (lf 1925349) (lf 1925349)) (node (lf 3293449) (lf 8560181045397803286550) (lf 3293449) (lf 3293449))) (node (node (lf 99517145063557) (lf 11274616862) (lf 99517145063557) (lf 99517145063557)) (node (lf 119310502125705) (lf 7379562419573154644020) (lf 119310502125705) (lf 119310502125705)) (node (lf 15906726059) (lf 1130531063107223622) (lf 15906726059) (lf 15906726059)) (node (lf 3359063) (lf 972886377069412422) (lf 3359063) (lf 3359063)))) (node (node (node (lf 11074084997) (lf 1080956277062172707) (lf 11074084997) (lf 11074084997)) (node (lf 16040452267) (lf 17046683678) (lf 16040452267) (lf 16040452267)) (node (lf 1761367) (lf 123158187999296) (lf 1761367) (lf 1761367)) (node (lf 132507124990184) (lf 8707754990291166740488) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 13758734477) (lf 783712100156686364) (lf 13758734477) (lf 13758734477)) (node (lf 532533) (lf 7895990184446622285868) (lf 532533) (lf 532533)) (node (lf 9224371956932425629850) (lf 1044920334828765192) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 141304224653533) (lf 1153049057485979662) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 117659959222406) (lf 9371765730346996776988) (lf 117659959222406) (lf 117659959222406)) (node (lf 17248559295) (lf 9297969756748374245422) (lf 17248559295) (lf 17248559295)) (node (lf 15638241445) (lf 972859991139221526) (lf 15638241445) (lf 15638241445)) (node (lf 3522847) (lf 891802890870849572) (lf 3522847) (lf 3522847))) (node (node (lf 15503646895) (lf 810743593928343582) (lf 15503646895) (lf 15503646895)) (node (lf 1495254455284244554) (lf 112162266251316) (lf 1495254455284244554) (lf 1495254455284244554)) (node (lf 139104396091627) (lf 138005084799056) (lf 139104396091627) (lf 139104396091627)) (node (lf 3539297) (lf 1153052359779008582) (lf 3539297) (lf 3539297)))) (node (node (node (lf 10134560903) (lf 12080144436) (lf 10134560903) (lf 10134560903)) (node (lf 62126769446953) (lf 8855247895680004816936) (lf 62126769446953) (lf 62126769446953)) (node (lf 118211661586583) (lf 9372026963314640552008) (lf 118211661586583) (lf 118211661586583)) (node (lf 68727329415221) (lf 1152999579327774732) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 1171593) (lf 7084306414808068325404) (lf 1171593) (lf 1171593)) (node (lf 1564851) (lf 7896026213243641315372) (lf 1564851) (lf 1564851)) (node (lf 778327) (lf 137998105182220) (lf 778327) (lf 778327)) (node (lf 9445881521099197104318) (lf 140747420860436) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 1269899) (lf 9371864809538799108124) (lf 1269899) (lf 1269899)) (node (lf 125358017413252) (lf 9298023799943902789678) (lf 125358017413252) (lf 125358017413252)) (node (lf 15638257863) (lf 1130531060825522212) (lf 15638257863) (lf 15638257863)) (node (lf 3424567) (lf 1098968476817162276) (lf 3424567) (lf 3424567))) (node (node (lf 7046832169) (lf 963869282075574302) (lf 7046832169) (lf 7046832169)) (node (lf 7449698319) (lf 131953475846196) (lf 7449698319) (lf 7449698319)) (node (lf 9298240007368016167116) (lf 1071984265065775208) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3457393) (lf 8707908156658962727000) (lf 3457393) (lf 3457393)))) (node (node (node (lf 11342520453) (lf 918844280247222339) (lf 11342520453) (lf 11342520453)) (node (lf 7852171301) (lf 8855337967672552390696) (lf 7852171301) (lf 7852171301)) (node (lf 5973401673) (lf 123159530176596) (lf 5973401673) (lf 5973401673)) (node (lf 2023543) (lf 972854491232206860) (lf 2023543) (lf 2023543))) (node (node (lf 1946329093) (lf 94568469331996) (lf 1946329093) (lf 1946329093)) (node (lf 4094009373) (lf 7896107278036934131756) (lf 4094009373) (lf 4094009373)) (node (lf 15101321433) (lf 85221681266702) (lf 15101321433) (lf 15101321433)) (node (lf 1157564758318907584) (lf 1153051256911921172) (lf 1157564758318907584) (lf 1157564758318907584))) (node (node (lf 1843357) (lf 9298239962830412316700) (lf 1843357) (lf 1843357)) (node (lf 48933703852103) (lf 123156980039726) (lf 48933703852103) (lf 48933703852103)) (node (lf 132506789404873) (lf 127553751547952) (lf 132506789404873) (lf 132506789404873)) (node (lf 3375437) (lf 127550328799280) (lf 3375437) (lf 3375437))) (node (node (lf 1053937981860438154) (lf 963875879145439262) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 62128917192777) (lf 9298077847537477845046) (lf 62128917192777) (lf 62128917192777)) (node (lf 140203907735787) (lf 5460875831733246869512) (lf 140203907735787) (lf 140203907735787)) (lf 3441021)))) (node (node (node (node (lf 1204363) (lf 1144000075715338268) (lf 1204363) (lf 1204363)) (node (lf 1062952877763674252) (lf 1080981565829988382) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 14564368595) (lf 8855355995265201438784) (lf 14564368595) (lf 14564368595)) (node (lf 62129722695761) (lf 8560027915313891016712) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 9887797121271134789636) (lf 14362001475) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 11437512784544503578646) (lf 9298167911833444024360) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1810635) (lf 139654889193596) (lf 1810635) (lf 1810635)) (node (lf 9372058511608756486326) (lf 1071934784022118414) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 2080563219) (lf 8855247889082935050268) (lf 2080563219) (lf 2080563219)) (node (lf 4228243487) (lf 131952938975276) (lf 4228243487) (lf 4228243487)) (node (lf 1990891) (lf 1130531059751780372) (lf 1990891) (lf 1990891)) (node (lf 3244301) (lf 140747555340310) (lf 3244301) (lf 3244301))) (node (node (lf 125905692565637) (lf 810742494416699422) (lf 125905692565637) (lf 125905692565637)) (node (lf 15638012041) (lf 8265006135112823734324) (lf 15638012041) (lf 15638012041)) (node (lf 1941613) (lf 1130534361642156102) (lf 1941613) (lf 1941613)) (node (lf 3359067) (lf 1098987168514834502) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1155205) (lf 11543085091) (lf 1155205) (lf 1155205)) (node (lf 16040452239) (lf 7527046293573482151976) (lf 16040452239) (lf 16040452239)) (node (lf 65426781003847) (lf 9372026958916594040896) (lf 65426781003847) (lf 65426781003847)) (node (lf 1990771) (lf 1044909887320621064) (lf 1990771) (lf 1990771))) (node (node (lf 112711552966797) (lf 918820090991067164) (lf 112711552966797) (lf 112711552966797)) (node (lf 499755) (lf 9371729710346070769708) (lf 499755) (lf 499755)) (node (lf 15101304989) (lf 1130534357481406472) (lf 15101304989) (lf 15101304989)) (node (lf 9445872513899808129212) (lf 675621313334919188) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 5972877333) (lf 8265006121918684200988) (lf 5972877333) (lf 5972877333)) (node (lf 614467) (lf 7896026214343152943150) (lf 614467) (lf 614467)) (node (lf 2007269) (lf 1130534358420930582) (lf 2007269) (lf 2007269)) (node (lf 3260709) (lf 1098968476816900132) (lf 3260709) (lf 3260709))) (node (node (lf 126456052433064) (lf 954858784151683102) (lf 126456052433064) (lf 126456052433064)) (node (lf 13758980237) (lf 116560312827956) (lf 13758980237) (lf 13758980237)) (node (lf 139104127639725) (lf 1044953871208480856) (lf 139104127639725) (lf 139104127639725)) (node (lf 3309923) (lf 1062968266563715152) (lf 3309923) (lf 3309923)))) (node (node (node (lf 1171591) (lf 918834384642531382) (lf 1171591) (lf 1171591)) (node (lf 3691421747) (lf 8264961092519480180776) (lf 3691421747) (lf 3691421747)) (node (lf 135804116066455) (lf 116561923440716) (lf 135804116066455) (lf 135804116066455)) (node (lf 139104664576213) (lf 7305649320498383061004) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1543675923) (lf 8855193845887406506012) (lf 1543675923) (lf 1543675923)) (node (lf 1466539) (lf 9297978762848117375020) (lf 1466539) (lf 1466539)) (node (lf 778271) (lf 1130531059214909452) (lf 778271) (lf 778271)) (node (lf 141304359002305) (lf 972858889278717972) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 1279055281468424204) (lf 116558702215196) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 5839069255) (lf 109962840309806) (lf 5839069255) (lf 5839069255)) (node (lf 1958119) (lf 1130534359360454692) (lf 1958119) (lf 1958119)) (node (lf 3350935) (lf 8707836070477622345764) (lf 3350935) (lf 3350935))) (node (node (lf 15637749925) (lf 1135006070465789982) (lf 15637749925) (lf 15637749925)) (node (lf 12322920481182422974478) (lf 139650057355316) (lf 12322920481182422974478) (lf 12322920481182422974478)) (node (lf 9298226494919463764140) (lf 1108013062084804712) (lf 9298226494919463764140) (lf 9298226494919463764140)) (node (lf 3228021) (lf 8781713147352444665944) (lf 3228021) (lf 3228021)))) (node (node (node (lf 1006739467) (lf 13422362659) (lf 1006739467) (lf 1006739467)) (node (lf 134702322573477) (lf 8265060171711282511912) (lf 134702322573477) (lf 134702322573477)) (node (lf 6510288969) (lf 138552693194836) (lf 6510288969) (lf 6510288969)) (node (lf 69826975162423) (lf 1153049057351761932) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 29139004465157) (lf 6715398554930970476572) (lf 29139004465157) (lf 29139004465157)) (node (lf 12953559213) (lf 9371846803936382615596) (lf 12953559213) (lf 12953559213)) (node (lf 17248821465) (lf 1044920335231418382) (lf 17248821465) (lf 17248821465)) (node (lf 3195139) (lf 7969732112650693017622) (lf 3195139) (lf 3195139))) (node (node (lf 303139) (lf 9372080982320913285148) (lf 303139) (lf 303139)) (node (lf 48933166964745) (lf 9372026949020989390894) (lf 48933166964745) (lf 48933166964745)) (node (lf 132506789388457) (lf 130852286480432) (lf 132506789388457) (lf 132506789388457)) (node (lf 3359055) (lf 1044953867785797680) (lf 3359055) (lf 3359055))) (node (node (lf 26941055082509) (lf 1144019866924613662) (lf 26941055082509) (lf 26941055082509)) (node (lf 102158438002440724053245970) (lf 9371900852629469298742) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 140203907735727) (lf 666607514862911496) (lf 140203907735727) (lf 140203907735727)) (lf 3359103))))) (node (node (node (node (node (lf 155653) (lf 3506559) (lf 155653) (lf 155653)) (node (lf 90673421238059478307651596) (lf 1008918473160097822) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14430134419) (lf 123157516910646) (lf 14430134419) (lf 14430134419)) (node (lf 1080995317913796782) (lf 9002677715489687502856) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 11476787339) (lf 963882476215304259) (lf 11476787339) (lf 11476787339)) (node (lf 134702322458773) (lf 8855392010868080934952) (lf 134702322458773) (lf 134702322458773)) (node (lf 1008925627905638600) (lf 9298239994716249522262) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 140204310421687) (lf 1153002877996924942) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 99516339626117) (lf 8264925057125391384604) (lf 99516339626117) (lf 99516339626117)) (node (lf 16980091061) (lf 7896161321232462676012) (lf 16980091061) (lf 16980091061)) (node (lf 942187) (lf 1107970730014720014) (lf 942187) (lf 942187)) (node (lf 3457285) (lf 1044917583901753366) (lf 3457285) (lf 3457285))) (node (node (lf 88253503491431971867082756) (lf 864783491727163422) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 57730333745161) (lf 7379517383576880857140) (lf 57730333745161) (lf 57730333745161)) (node (lf 8855486620552901755048) (lf 17181138992) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3342673) (lf 1062977062656868400) (lf 3342673) (lf 3342673)))) (node (node (node (lf 2483101701) (lf 112155286855710) (lf 2483101701) (lf 2483101701)) (node (lf 34637904994319) (lf 15033171998) (lf 34637904994319) (lf 34637904994319)) (node (lf 16443449557) (lf 9298113881832055013440) (lf 16443449557) (lf 16443449557)) (node (lf 13577312605488510795824) (lf 972852292208689160) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 112710479093899) (lf 16107044931) (lf 112710479093899) (lf 112710479093899)) (node (lf 16577388695) (lf 138549740404776) (lf 16577388695) (lf 16577388695)) (node (lf 2056415) (lf 85221278351368) (lf 2056415) (lf 2056415)) (node (lf 2056435) (lf 1153030365788028942) (lf 2056435) (lf 2056435))) (node (node (lf 47832447049751) (lf 7379517370382741323804) (lf 47832447049751) (lf 47832447049751)) (node (lf 17114341567) (lf 9372080991117006307372) (lf 17114341567) (lf 17114341567)) (node (lf 7047258149) (lf 140754333892628) (lf 7047258149) (lf 7047258149)) (node (lf 3490077) (lf 1153049058022850582) (lf 3490077) (lf 3490077))) (node (node (lf 12282355881) (lf 954857684640038942) (lf 12282355881) (lf 12282355881)) (node (lf 15772262603) (lf 7896107282434980642868) (lf 15772262603) (lf 15772262603)) (node (lf 62129722466349) (lf 118757658394704) (lf 62129722466349) (lf 62129722466349)) (node (lf 3539291) (lf 8781623065464292442182) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1006706695) (lf 954858784151855150) (lf 1006706695) (lf 1006706695)) (node (lf 62125695688749) (lf 7379481348182792060968) (lf 62125695688749) (lf 62125695688749)) (node (lf 119311441748119) (lf 116561655005256) (lf 119311441748119) (lf 119311441748119)) (node (lf 16443662547) (lf 8707836055084459556872) (lf 16443662547) (lf 16443662547))) (node (node (lf 2080497671) (lf 10469228572) (lf 2080497671) (lf 2080497671)) (node (lf 1007679) (lf 8264952087519248678956) (lf 1007679) (lf 1007679)) (node (lf 14832738461) (lf 738675560435449868) (lf 14832738461) (lf 14832738461)) (node (lf 14093884496544365527102) (lf 738671705970737172) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 5972860937) (lf 109961632350236) (lf 5972860937) (lf 5972860937)) (node (lf 15369674953) (lf 9371765740242601426990) (lf 15369674953) (lf 15369674953)) (node (lf 7986815079) (lf 137999715532836) (lf 7986815079) (lf 7986815079)) (node (lf 3506479) (lf 8707755005684329529380) (lf 3506479) (lf 3506479))) (node (node (lf 3288670245) (lf 1135002771930857502) (lf 3288670245) (lf 3288670245)) (node (lf 1062970472097464460) (lf 117659824472116) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 139104396091597) (lf 1130534362850115672) (lf 139104396091597) (lf 139104396091597)) (node (lf 3309929) (lf 1062977062656868432) (lf 3309929) (lf 3309929)))) (node (node (node (lf 1122313) (lf 1135007169977540662) (lf 1122313) (lf 1122313)) (node (lf 12282388627) (lf 7527136365566029725736) (lf 12282388627) (lf 12282388627)) (node (lf 9076798002144061472918) (lf 9298239989218691383372) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 139104664330421) (lf 76971183046668) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 12013723795) (lf 6641602571436743295004) (lf 12013723795) (lf 12013723795)) (node (lf 9224227824150015983770) (lf 8265006130714777223212) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 139653010940118) (lf 1130537656284774412) (lf 139653010940118) (lf 139653010940118)) (node (lf 141304224686273) (lf 140747421122580) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 34636696838159) (lf 9298122869240100470812) (lf 34636696838159) (lf 34636696838159)) (node (lf 127007083520135) (lf 8265096203806836424750) (lf 127007083520135) (lf 127007083520135)) (node (lf 62129453998121) (lf 140754334023716) (lf 62129453998121) (lf 62129453998121)) (node (lf 3522881) (lf 972886377069330480) (lf 3522881) (lf 3522881))) (node (node (lf 3154485291) (lf 954863182198259742) (lf 3154485291) (lf 3154485291)) (node (lf 6510223437) (lf 8265006136212335362102) (lf 6510223437) (lf 6510223437)) (node (lf 7584210991) (lf 1108015261108060268) (lf 7584210991) (lf 7584210991)) (node (lf 3277175) (lf 9076861061328427384936) (lf 3277175) (lf 3277175))))) (node (node (node (node (lf 548875) (lf 819740898585133084) (lf 548875) (lf 548875)) (node (lf 130303739125901) (lf 1144026463994478622) (lf 130303739125901) (lf 130303739125901)) (node (lf 48933972369429) (lf 9298239977124063477814) (lf 48933972369429) (lf 48933972369429)) (node (lf 1974385) (lf 675614716265152520) (lf 1974385) (lf 1974385))) (node (node (lf 1155085) (lf 1144026463994478659) (lf 1155085) (lf 1155085)) (node (lf 1098977826827436180) (lf 8265105207707556298792) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 123159866671304) (lf 131956428636256) (lf 123159866671304) (lf 123159866671304)) (node (lf 140204310192311) (lf 7305649321597894688782) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 810733704834072708) (lf 9371729701549977747484) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 9298023808193998979228) (lf 9371900847131911159852) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 548899) (lf 891797948303196180) (lf 548899) (lf 548899)) (node (lf 3178761) (lf 140747555078166) (lf 3178761) (lf 3178761))) (node (node (lf 99517413531813) (lf 963862685005709342) (lf 99517413531813) (lf 99517413531813)) (node (lf 15638012103) (lf 100067638165556) (lf 15638012103) (lf 15638012103)) (node (lf 7449976939) (lf 972886381565771846) (lf 7449976939) (lf 7449976939)) (node (lf 3391829) (lf 1108015258624950320) (lf 3391829) (lf 3391829)))) (node (node (node (lf 9592469058911473827845) (lf 548894) (lf 9592469058911473827845) (lf 9592469058911473827845)) (node (lf 91277957943850287122169870) (lf 1135039055815114782) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14832803989) (lf 9298122889031309770816) (lf 14832803989) (lf 14832803989)) (node (lf 141303419363561) (lf 891787498379329544) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 13758472325) (lf 1144052852273938499) (lf 13758472325) (lf 13758472325)) (node (lf 4362526761) (lf 6715398563727063498796) (lf 4362526761) (lf 4362526761)) (node (lf 1728667) (lf 85221278613512) (lf 1728667) (lf 1728667)) (node (lf 1711436586065756220) (lf 8560262105793049591822) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 117657878806662) (lf 8264961085922410414108) (lf 117657878806662) (lf 117657878806662)) (node (lf 1144019871287656622) (lf 8264952088618760306734) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 15906709733) (lf 1130512368188047382) (lf 15906709733) (lf 15906709733)) (node (lf 3440927) (lf 1153052356557783062) (lf 3440927) (lf 3440927))) (node (node (lf 15503646889) (lf 11543085086) (lf 15503646889) (lf 15503646889)) (node (lf 1679437) (lf 7822338320538517733428) (lf 1679437) (lf 1679437)) (node (lf 68726792233005) (lf 129752774836304) (lf 68726792233005) (lf 68726792233005)) (node (lf 3473761) (lf 1153049061244076102) (lf 3473761) (lf 3473761)))) (node (node (node (lf 4764852231) (lf 963869282075697204) (lf 4764852231) (lf 4764852231)) (node (lf 35737416605737) (lf 7379508369780556333096) (lf 35737416605737) (lf 35737416605737)) (node (lf 119311441649815) (lf 9371909869724328706120) (lf 119311441649815) (lf 119311441649815)) (node (lf 9224480056519836713138) (lf 1153049057083326472) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 95667109314694) (lf 6420223628153316507676) (lf 95667109314694) (lf 95667109314694)) (node (lf 1548459) (lf 9371756731943835041836) (lf 1548459) (lf 1548459)) (node (lf 794719) (lf 891797947766325260) (lf 794719) (lf 794719)) (node (lf 9445881521099734106334) (lf 81369229557780) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 253979) (lf 8855355975473992138780) (lf 253979) (lf 253979)) (node (lf 14295867525) (lf 8265006131814288850990) (lf 14295867525) (lf 14295867525)) (node (lf 7986798663) (lf 90168208523300) (lf 7986798663) (lf 7986798663)) (node (lf 3195187) (lf 1044925280483409956) (lf 3195187) (lf 3195187))) (node (node (lf 7046766629) (lf 900818886352863262) (lf 7046766629) (lf 7046766629)) (node (lf 5436399631) (lf 123157382692916) (lf 5436399631) (lf 5436399631)) (node (lf 139104127590573) (lf 140751984877656) (lf 139104127590573) (lf 139104127590573)) (node (lf 3285391) (lf 1108015258624950352) (lf 3285391) (lf 3285391)))) (node (node (node (lf 9740205152082650513412) (lf 12885450816) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 64324987412517) (lf 9298023796645367906344) (lf 64324987412517) (lf 64324987412517)) (node (lf 5973401685) (lf 117661971955796) (lf 5973401685) (lf 5973401685)) (node (lf 1135041812513849524) (lf 7969885229540465754124) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 1220629) (lf 7822194192156302082076) (lf 1220629) (lf 1220629)) (node (lf 8389140541) (lf 9371810775139363586092) (lf 8389140541) (lf 8389140541)) (node (lf 193520556818520) (lf 1130493675953225742) (lf 193520556818520) (lf 193520556818520)) (node (lf 1157564759124345024) (lf 9003056024455457079316) (lf 1157564759124345024) (lf 1157564759124345024))) (node (node (lf 10551960982613777399822) (lf 9298167905236374257692) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1035945575462789254) (lf 117659421818926) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 13282128667113555558440) (lf 16844980272) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3293511) (lf 1107994367903711280) (lf 3293511) (lf 3293511))) (node (node (lf 11745452171) (lf 1135007169977434142) (lf 11745452171) (lf 11745452171)) (node (lf 7584096337) (lf 109963377180726) (lf 7584096337) (lf 7584096337)) (node (lf 69826438291503) (lf 140754334679156) (lf 69826438291503) (lf 69826438291503)) (node (lf 3375485) (lf 1153052362329145452) (lf 3375485) (lf 3375485))))) (node (node (node (node (lf 1204357) (lf 1080949679992627228) (lf 1204357) (lf 1204357)) (node (lf 846771849111306380) (lf 1135023662652096542) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 12544308436063486623764) (lf 9371846814931498893376) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 62129856913489) (lf 1153003977105915912) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 9887652997285959254020) (lf 14227767363) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 7986470967) (lf 9371909852132142661672) (lf 7986470967) (lf 7986470967)) (node (lf 12765696389844098957338) (lf 9372081019704308629600) (lf 12765696389844098957338) (lf 12765696389844098957338)) (node (lf 1144050111280234678) (lf 8781388847497343172622) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 7822230220957683957892) (lf 7527082315773431414812) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 8523358271) (lf 123156845821996) (lf 8523358271) (lf 8523358271)) (node (lf 1990885) (lf 972862741596012564) (lf 1990885) (lf 1990885)) (node (lf 3326217) (lf 1153030366324899862) (lf 3326217) (lf 3326217))) (node (node (lf 125906229469349) (lf 1134999473395925022) (lf 125906229469349) (lf 125906229469349)) (node (lf 128106595147913) (lf 7527136372163099492404) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040943819) (lf 1062958374113345606) (lf 16040943819) (lf 16040943819)) (node (lf 3408215) (lf 1044943972181082182) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1122437) (lf 810742495423397932) (lf 1122437) (lf 1122437)) (node (lf 131403384971407) (lf 1144052852273938462) (lf 131403384971407) (lf 131403384971407)) (node (lf 65426915254343) (lf 9298167925027583557696) (lf 65426915254343) (lf 65426915254343)) (node (lf 140753663541484) (lf 8781541966586139164680) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 95118293049477) (lf 810733698323562524) (lf 95118293049477) (lf 95118293049477)) (node (lf 434217) (lf 8264925065921484406828) (lf 434217) (lf 434217)) (node (lf 15101305045) (lf 1130531058946473992) (lf 15101305045) (lf 15101305045)) (node (lf 9445872513900345131228) (lf 9076861011850404134926) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 963870385950048390) (lf 7527136358968959959068) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 17248559293) (lf 9371756733043346669614) (lf 17248559293) (lf 17248559293)) (node (lf 16443613413) (lf 1044920335768289302) (lf 16443613413) (lf 16443613413)) (node (lf 3178789) (lf 90165322580004) (lf 3178789) (lf 3178789))) (node (node (lf 15503581319) (lf 819750793317302302) (lf 15503581319) (lf 15503581319)) (node (lf 1495239061920104460) (lf 9298077846437966217268) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 132507057873101) (lf 138005219033168) (lf 132507057873101) (lf 132507057873101)) (node (lf 3162467) (lf 1153055658313941062) (lf 3162467) (lf 3162467)))) (node (node (node (lf 1122439) (lf 1135006070465912884) (lf 1122439) (lf 1122439)) (node (lf 11216124826914795126824) (lf 98967321215016) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 135804116164759) (lf 138551887888456) (lf 135804116164759) (lf 135804116164759)) (node (lf 68727329300533) (lf 666609716033650700) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 1155209) (lf 7822176177757792567324) (lf 1155209) (lf 1155209)) (node (lf 1564843) (lf 8264961094718503436332) (lf 1564843) (lf 1564843)) (node (lf 8523604055) (lf 972862741059141644) (lf 8523604055) (lf 8523604055)) (node (lf 9408965512754617893054) (lf 891794095449096212) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1286173) (lf 7896161312436369653788) (lf 1286173) (lf 1286173)) (node (lf 125358554284164) (lf 9371810776238875213870) (lf 125358554284164) (lf 125358554284164)) (node (lf 1908967) (lf 1062939682415673380) (lf 1908967) (lf 1908967)) (node (lf 3359035) (lf 1107975676206120996) (lf 3359035) (lf 3359035))) (node (node (lf 57727649128457) (lf 1008905279020367902) (lf 57727649128457) (lf 57727649128457)) (node (lf 7449665551) (lf 9298239976024551850036) (lf 7449665551) (lf 7449665551)) (node (lf 9298240007368016167084) (lf 1130534363923857512) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3482023) (lf 8781695132953935151192) (lf 3482023) (lf 3482023)))) (node (node (node (lf 13490004101) (lf 954873077803057219) (lf 13490004101) (lf 13490004101)) (node (lf 7852171285) (lf 109962437656616) (lf 7852171285) (lf 7852171285)) (node (lf 53332287332425) (lf 131955623329876) (lf 53332287332425) (lf 53332287332425)) (node (lf 69826975260759) (lf 1062926485121794060) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 3557007381) (lf 9297933718055750565916) (lf 3557007381) (lf 3557007381)) (node (lf 8389107757) (lf 8265042159511796252716) (lf 8389107757) (lf 8389107757)) (node (lf 17248821471) (lf 137998239399950) (lf 17248821471) (lf 17248821471)) (node (lf 1157563658807279808) (lf 738672805482364950) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 15101075613) (lf 9372026939125384740892) (lf 15101075613) (lf 15101075613)) (node (lf 57729796874311) (lf 9298167915131978907694) (lf 57729796874311) (lf 57729796874311)) (node (lf 132506789404841) (lf 138004279394352) (lf 132506789404841) (lf 132506789404841)) (node (lf 3391821) (lf 129749620490288) (lf 3391821) (lf 3391821))) (node (node (lf 1417261) (lf 1080969471201902622) (lf 1417261) (lf 1417261)) (node (lf 12396716473473078755400) (lf 8855392018564662329398) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 132507192090799) (lf 639585919246123016) (lf 132507192090799) (lf 132507192090799)) (lf 3473789)))) (node (node (node (node (lf 80273610948740) (lf 94562496643102) (lf 80273610948740) (lf 80273610948740)) (node (lf 8707709974640019669132) (lf 14362001438) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 134704738771155) (lf 112163071557696) (lf 134704738771155) (lf 134704738771155)) (node (lf 62129722695729) (lf 8781388844198808289288) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 10537246859) (lf 1135024762163740739) (lf 10537246859) (lf 10537246859)) (node (lf 12282388631) (lf 9371954888128416448552) (lf 12282388631) (lf 12282388631)) (node (lf 2056413) (lf 698134917183275016) (lf 2056413) (lf 2056413)) (node (lf 1024123) (lf 140747018207246) (lf 1024123) (lf 1024123))) (node (node (lf 2080563207) (lf 98966515908636) (lf 2080563207) (lf 2080563207)) (node (lf 8523341871) (lf 9298239971626505338924) (lf 8523341871) (lf 8523341871)) (node (lf 133056612319460) (lf 1062934734143586324) (lf 133056612319460) (lf 133056612319460)) (node (lf 3375389) (lf 8560262110191096102934) (lf 3375389) (lf 3375389))) (node (node (lf 125906229436549) (lf 819749693805658142) (lf 125906229436549) (lf 125906229436549)) (node (lf 128107668906121) (lf 8855301945472603127860) (lf 128107668906121) (lf 128107668906121)) (node (lf 68726792478797) (lf 1130537660177088582) (lf 68726792478797) (lf 68726792478797)) (node (lf 3391835) (lf 1107994367903793222) (lf 3391835) (lf 3391835)))) (node (node (node (lf 11074183301) (lf 1144008871808360492) (lf 11074183301) (lf 11074183301)) (node (lf 131404458745999) (lf 7895981175048344272936) (lf 131404458745999) (lf 131404458745999)) (node (lf 65426781003799) (lf 138551351017536) (lf 65426781003799) (lf 65426781003799)) (node (lf 7986913395) (lf 1062924286098538504) (lf 7986913395) (lf 7986913395))) (node (node (lf 7527046286980775231620) (lf 954848888546902044) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 499739) (lf 6715425585324827770924) (lf 499739) (lf 499739)) (node (lf 14832804045) (lf 140747891343368) (lf 14832804045) (lf 14832804045)) (node (lf 9335178535360133824700) (lf 7969669061156398088212) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 188425) (lf 8855301932278463594524) (lf 188425) (lf 188425)) (node (lf 680003) (lf 8264961095818015064110) (lf 680003) (lf 680003)) (node (lf 16443547813) (lf 1130537656955863062) (lf 16443547813) (lf 16443547813)) (node (lf 3309861) (lf 140748494602276) (lf 3309861) (lf 3309861))) (node (node (lf 126455515512966) (lf 963865983540641822) (lf 126455515512966) (lf 126455515512966)) (node (lf 130305886871693) (lf 9298113875234985246772) (lf 130305886871693) (lf 130305886871693)) (node (lf 130307900154029) (lf 1130531064315183192) (lf 130307900154029) (lf 130307900154029)) (node (lf 3342691) (lf 1071975465952673872) (lf 3342691) (lf 3342691)))) (node (node (node (lf 13355835527) (lf 954863182198366262) (lf 13355835527) (lf 13355835527)) (node (lf 92487031301390908245950482) (lf 8855256902879259574312) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 9076798002144061571270) (lf 117661435084876) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 139104664576181) (lf 738667310071709708) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 5570224147) (lf 92369446043676) (lf 5570224147) (lf 5570224147)) (node (lf 1466523) (lf 9371765739143089799212) (lf 1466523) (lf 1466523)) (node (lf 8523603999) (lf 1062934733606715404) (lf 8523603999) (lf 8523603999)) (node (lf 141304358904033) (lf 1044916484390387732) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 10537312397) (lf 9298113862040845713436) (lf 10537312397) (lf 10537312397)) (node (lf 4899528711) (lf 9371846805035894243374) (lf 4899528711) (lf 4899528711)) (node (lf 16577781959) (lf 1098968479434702884) (lf 16577781959) (lf 16577781959)) (node (lf 3375425) (lf 1153040262869221412) (lf 3375425) (lf 3375425))) (node (node (lf 15637749897) (lf 1144013269854748702) (lf 15637749897) (lf 15637749897)) (node (lf 12322920488879407054862) (lf 9372080995515052818484) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 9298240007367613317292) (lf 1130538761970434152) (lf 9298240007367613317292) (lf 9298240007367613317292)) (node (lf 3277173) (lf 9076861052532334362712) (lf 3277173) (lf 3277173)))) (node (node (node (lf 5033271307) (lf 13422362691) (lf 5033271307) (lf 5033271307)) (node (lf 134702322573461) (lf 8855355982071061905448) (lf 134702322573461) (lf 134702322573461)) (node (lf 123709622509781) (lf 139652204838996) (lf 123709622509781) (lf 123709622509781)) (node (lf 69826975031351) (lf 9076861010750892507148) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 46732801187861) (lf 7084333436405832597532) (lf 46732801187861) (lf 46732801187861)) (node (lf 12953559197) (lf 7822338316140471222316) (lf 12953559197) (lf 12953559197)) (node (lf 1153045214564942040) (lf 1130531059349127182) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3293443) (lf 1153011674626949142) (lf 3293443) (lf 3293443))) (node (node (lf 352291) (lf 774711497837576222) (lf 352291) (lf 352291)) (node (lf 57729259986953) (lf 138550143057966) (lf 57729259986953) (lf 57729259986953)) (node (lf 128108474212521) (lf 138004682096688) (lf 128108474212521) (lf 128108474212521)) (node (lf 3408207) (lf 1062968266563715120) (lf 3408207) (lf 3408207))) (node (node (lf 59926672416805) (lf 963880277192015902) (lf 59926672416805) (lf 59926672416805)) (node (lf 14430150867) (lf 8265105215404137693238) (lf 14430150867) (lf 14430150867)) (node (lf 140203773485231) (lf 666607517010395144) (lf 140203773485231) (lf 140203773485231)) (lf 3383707))))) (node (node (node (node (node (lf 286725) (lf 85766403506204) (lf 286725) (lf 286725)) (node (lf 90673421238057828838834188) (lf 1080976068271767582) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 16309182611) (lf 9298167919530025418806) (lf 16309182611) (lf 16309182611)) (node (lf 1144046262788374702) (lf 1153002877594271752) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 13624270987) (lf 13690830883) (lf 13624270987) (lf 13624270987)) (node (lf 846776247694688404) (lf 116559507521576) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 123159866687700) (lf 9372026971011221946454) (lf 123159866687700) (lf 123159866687700)) (node (lf 135805995245751) (lf 6051207674188580175886) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 117108525670533) (lf 8855220867485170778140) (lf 117108525670533) (lf 117108525670533)) (node (lf 12684992669) (lf 8265096202707324796972) (lf 12684992669) (lf 12684992669)) (node (lf 876611) (lf 738675560972320788) (lf 876611) (lf 876611)) (node (lf 3482023) (lf 1062931982679670806) (lf 3482023) (lf 3482023))) (node (node (lf 88255274414894044227608610) (lf 900812289282998302) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 12101460473106039095304) (lf 7896026217641687826484) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 1049465172316979368) (lf 17181925424) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3293523) (lf 1071984262045827120) (lf 3293523) (lf 3293523)))) (node (node (node (lf 1409392645) (lf 116553870237726) (lf 1409392645) (lf 1409392645)) (node (lf 61026184060943) (lf 1135030259721961502) (lf 61026184060943) (lf 61026184060943)) (node (lf 14564368533) (lf 9371900858127027437632) (lf 14564368533) (lf 14564368533)) (node (lf 13577312604388730732592) (lf 1044909887320358920) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 112711552835723) (lf 1144046255204073539) (lf 112711552835723) (lf 112711552835723)) (node (lf 1107989974220161174) (lf 139649252048936) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1826971) (lf 137997836484616) (lf 1826971) (lf 1826971)) (node (lf 2056427) (lf 972855590743834638) (lf 2056427) (lf 2056427))) (node (node (lf 118209782145171) (lf 7527091322972686172188) (lf 118209782145171) (lf 118209782145171)) (node (lf 12819292335) (lf 7527082325669036064814) (lf 12819292335) (lf 12819292335)) (node (lf 7852630117) (lf 1130493676490096662) (lf 7852630117) (lf 7852630117)) (node (lf 3522845) (lf 8781713111068560949270) (lf 3522845) (lf 3522845))) (node (node (lf 11745435783) (lf 963864884028997662) (lf 11745435783) (lf 11745435783)) (node (lf 13758980235) (lf 109963242962996) (lf 13758980235) (lf 13758980235)) (node (lf 68726792429645) (lf 138003205521488) (lf 68726792429645) (lf 68726792429645)) (node (lf 3318163) (lf 1153040265150922822) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1543577607) (lf 963865983540813870) (lf 1543577607) (lf 1543577607)) (node (lf 35737416622121) (lf 7895990182247599030312) (lf 35737416622121) (lf 35737416622121)) (node (lf 135804653084887) (lf 8855401035659521736776) (lf 135804653084887) (lf 135804653084887)) (node (lf 16443662515) (lf 8781623031379431981064) (lf 16443662515) (lf 16443662515))) (node (node (lf 3154370575) (lf 1134992876326076444) (lf 3154370575) (lf 3154370575)) (node (lf 94905178124558540946620442) (lf 8855247897879028072492) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 16980353181) (lf 1130493675819008012) (lf 16980353181) (lf 16980353181)) (node (lf 141304358953199) (lf 7305649324896429572116) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 729109) (lf 9371846795140289593372) (lf 729109) (lf 729109)) (node (lf 14295834757) (lf 7527136368864564609070) (lf 14295834757) (lf 14295834757)) (node (lf 7047274567) (lf 891802896575283236) (lf 7047274567) (lf 7047274567)) (node (lf 3211569) (lf 8781541981979301953572) (lf 3211569) (lf 3211569))) (node (node (lf 26940786647049) (lf 1144009971319816222) (lf 26940786647049) (lf 26940786647049)) (node (lf 5436432455) (lf 9298122882434240004148) (lf 5436432455) (lf 5436432455)) (node (lf 139104396091565) (lf 1130537661385048152) (lf 139104396091565) (lf 139104396091565)) (node (lf 3342697) (lf 1071984262045827152) (lf 3342697) (lf 3342697)))) (node (node (node (lf 4899020807) (lf 1144014369366499382) (lf 4899020807) (lf 4899020807)) (node (lf 16308953267) (lf 7896071247040891846696) (lf 16308953267) (lf 16308953267)) (node (lf 9076798001593970114710) (lf 138552156323916) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 134705544077493) (lf 972854491231944716) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 14161207443) (lf 6715389547731715719196) (lf 14161207443) (lf 14161207443)) (node (lf 4362575925) (lf 8855301941074556616748) (lf 4362575925) (lf 4362575925)) (node (lf 1843297) (lf 1107970729880502284) (lf 1843297) (lf 1843297)) (node (lf 141304224555201) (lf 8781623037976501747732) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 10551816850382935736334) (lf 9371909845535072895004) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 126458200129735) (lf 116559910174766) (lf 126458200129735) (lf 126458200129735)) (node (lf 13282160193960349040712) (lf 108862053597232) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3547567) (lf 1044943972181000240) (lf 3547567) (lf 3547567))) (node (node (lf 11745468587) (lf 1008906378532012062) (lf 11745468587) (lf 11745468587)) (node (lf 7583965261) (lf 8855301946572114755638) (lf 7583965261) (lf 7583965261)) (node (lf 8523735147) (lf 1130538762238869612) (lf 8523735147) (lf 8523735147)) (node (lf 3449251) (lf 1153051262549065832) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 77978150488493595035746308) (lf 900805692213452828) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 103915460010125) (lf 963886874261880862) (lf 103915460010125) (lf 103915460010125)) (node (lf 64327403610133) (lf 138550679928886) (lf 64327403610133) (lf 64327403610133)) (node (lf 62129856946281) (lf 7969669054559328321544) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 42333143932939) (lf 963886874261880899) (lf 42333143932939) (lf 42333143932939)) (node (lf 9002857884217955877012) (lf 8855401018067335692328) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 778323) (lf 9372026976508780085344) (lf 778323) (lf 778323)) (node (lf 135805189939383) (lf 738668409583337486) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 954848892909928580) (lf 6715425576528734748700) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1564735) (lf 8855401020266358947884) (lf 1564735) (lf 1564735)) (node (lf 106994141370981130044981282) (lf 1130512368053829652) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3211529) (lf 891795194960723990) (lf 3211529) (lf 3211529))) (node (node (lf 95119098552453) (lf 1008898681950502942) (lf 95119098552453) (lf 95119098552453)) (node (lf 13490512009) (lf 9297978767246163886132) (lf 13490512009) (lf 13490512009)) (node (lf 16040960235) (lf 1130522267014070342) (lf 16040960235) (lf 16040960235)) (node (lf 3424597) (lf 140753326932016) (lf 3424597) (lf 3424597)))) (node (node (node (lf 9463472261) (lf 138546787147806) (lf 9463472261) (lf 9463472261)) (node (lf 11142328850567594852366) (lf 1144046255204073502) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 16443416725) (lf 9371909865326282195008) (lf 16443416725) (lf 16443416725)) (node (lf 141303419347177) (lf 7969885227341442498568) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 11611119757) (lf 756690501989810204) (lf 11611119757) (lf 11611119757)) (node (lf 532535) (lf 7084333445201925619756) (lf 532535) (lf 532535)) (node (lf 2056395) (lf 137997836746760) (lf 2056395) (lf 2056395)) (node (lf 1711436586065690684) (lf 8781623034677966864398) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 117659959222418) (lf 100066027552796) (lf 117659959222418) (lf 117659959222418)) (node (lf 1581121) (lf 8855247898978539700270) (lf 1581121) (lf 1581121)) (node (lf 16443580645) (lf 85222218137622) (lf 16443580645) (lf 16443580645)) (node (lf 3473695) (lf 1153055655092715542) (lf 3473695) (lf 3473695))) (node (node (lf 15503532167) (lf 1135001672419213342) (lf 15503532167) (lf 15503532167)) (node (lf 44535388921869) (lf 8265060178308352278580) (lf 44535388921869) (lf 44535388921869)) (node (lf 110016824881924623630630988) (lf 130852286480464) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3490145) (lf 9076861042636729712710) (lf 3490145) (lf 3490145)))) (node (node (node (lf 4764917767) (lf 1008905279020367907) (lf 4764917767) (lf 4764917767)) (node (lf 62125695672361) (lf 7822230227550390878248) (lf 62125695672361) (lf 62125695672361)) (node (lf 135804250415255) (lf 123158724870216) (lf 135804250415255) (lf 135804250415255)) (node (lf 2007157) (lf 9076861008551869251592) (lf 2007157) (lf 2007157))) (node (node (lf 9597722761) (lf 6641584557038233780252) (lf 9597722761) (lf 9597722761)) (node (lf 1548443) (lf 7084369473998944649260) (lf 1548443) (lf 1548443)) (node (lf 8523620447) (lf 1130512367516958732) (lf 8523620447) (lf 8523620447)) (node (lf 9445881521099734106302) (lf 972858889278455828) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 1286299) (lf 112160655638556) (lf 1286299) (lf 1286299)) (node (lf 125358554317000) (lf 8855301942174068244526) (lf 125358554317000) (lf 125358554317000)) (node (lf 16040927463) (lf 1130522264732368932) (lf 16040927463) (lf 16040927463)) (node (lf 3277107) (lf 1062939679261327396) (lf 3277107) (lf 3277107))) (node (node (lf 57727112224777) (lf 918833285130780702) (lf 57727112224777) (lf 57727112224777)) (node (lf 7449747471) (lf 9298167918430513791028) (lf 7449747471) (lf 7449747471)) (node (lf 130307497500845) (lf 140754334449752) (lf 130307497500845) (lf 130307497500845)) (node (lf 3342703) (lf 140753326932048) (lf 3342703) (lf 3342703)))) (node (node (node (lf 11342520455) (lf 1135012667535679552) (lf 11342520455) (lf 11342520455)) (node (lf 64324987412501) (lf 9371810772940340330536) (lf 64324987412501) (lf 64324987412501)) (node (lf 53332287348809) (lf 9298122900026426048596) (lf 53332287348809) (lf 53332287348809)) (node (lf 1103514964915290292) (lf 8707754992490189996044) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 1946329107) (lf 7895981168451274506268) (lf 1946329107) (lf 1946329107)) (node (lf 4094074909) (lf 7527172396562072010796) (lf 4094074909) (lf 4094074909)) (node (lf 193520556818512) (lf 891797947900542990) (lf 193520556818512) (lf 193520556818512)) (node (lf 1157564759124213952) (lf 9003074038853966594068) (lf 1157564759124213952) (lf 1157564759124213952))) (node (node (lf 86441664369572064459407374) (lf 9371954881531346681884) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 126458200121478) (lf 9371909855430677545006) (lf 126458200121478) (lf 126458200121478)) (node (lf 13282160193960348811304) (lf 118757658394672) (lf 13282160193960348811304) (lf 13282160193960348811304)) (node (lf 3342663) (lf 140750776483888) (lf 3342663) (lf 3342663))) (node (node (lf 15772016811) (lf 918839882200645662) (lf 15772016811) (lf 15772016811)) (node (lf 62127843418185) (lf 8265060179407863906358) (lf 62127843418185) (lf 62127843418185)) (node (lf 8523735087) (lf 140754334695542) (lf 8523735087) (lf 8523735087)) (node (lf 3391869) (lf 9076897092324469669996) (lf 3391869) (lf 3391869))))) (node (node (node (node (lf 1138823) (lf 10469531676) (lf 1138823) (lf 1138823)) (node (lf 1062952877763674276) (lf 1144030862041055262) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1531287650685304852) (lf 7896125303430559924288) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 62129856913457) (lf 738665108900970504) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 9887797121270128132100) (lf 1144030862041055299) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 7986405399) (lf 8855446054063609479208) (lf 7986405399) (lf 7986405399)) (node (lf 1827037) (lf 138554572243056) (lf 1827037) (lf 1827037)) (node (lf 1112522164304265398) (lf 9076536752677232869390) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 954862087519248516) (lf 7896017197248293535772) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 4228309023) (lf 9298167914032467279916) (lf 4228309023) (lf 4228309023)) (node (lf 1925351) (lf 1130522263658627092) (lf 1925351) (lf 1925351)) (node (lf 3178765) (lf 972859988790345750) (lf 3178765) (lf 3178765))) (node (node (lf 99517413499013) (lf 1144006672784883742) (lf 99517413499013) (lf 99517413499013)) (node (lf 15638143177) (lf 7822284277342989189172) (lf 15638143177) (lf 15638143177)) (node (lf 16040943787) (lf 1130533262130511942) (lf 16040943787) (lf 16040943787)) (node (lf 3424599) (lf 1062958370958999622) (lf 3424599) (lf 3424599)))) (node (node (node (lf 10000375941) (lf 963864884029186092) (lf 10000375941) (lf 10000375941)) (node (lf 12819226767) (lf 6641602578033813061672) (lf 12819226767) (lf 12819226767)) (node (lf 48934106488855) (lf 131954281152576) (lf 48934106488855) (lf 48934106488855)) (node (lf 140753663541480) (lf 1153030365385375752) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 112710479093893) (lf 819740897712521244) (lf 112710479093893) (lf 112710479093893)) (node (lf 532521) (lf 95669054717996) (lf 532521) (lf 532521)) (node (lf 15101305037) (lf 1062934733338279944) (lf 15101305037) (lf 15101305037)) (node (lf 9445872513900345131196) (lf 1153052356020912142) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1543675913) (lf 7822284264148849655836) (lf 1543675913) (lf 1543675913)) (node (lf 140750441922748) (lf 7084369475098456277038) (lf 140750441922748) (lf 140750441922748)) (node (lf 1941733) (lf 1130531059885998102) (lf 1941733) (lf 1941733)) (node (lf 3195173) (lf 972867685371478052) (lf 3195173) (lf 3195173))) (node (node (lf 15503646855) (lf 864786790262095902) (lf 15503646855) (lf 15503646855)) (node (lf 12249124497688531386380) (lf 7896161325630509187124) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 132507057873069) (lf 17180876880) (lf 132507057873069) (lf 132507057873069)) (node (lf 3195235) (lf 1153056757825585222) (lf 3195235) (lf 3195235)))) (node (node (node (lf 13355786375) (lf 1144013269854871604) (lf 13355786375) (lf 13355786375)) (node (lf 11216124835161333661736) (lf 9371756729744811786280) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 135804653068487) (lf 139651399532616) (lf 135804653068487) (lf 135804653068487)) (node (lf 68727329169461) (lf 675616915288408076) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 9530605704) (lf 7895963154052764991516) (lf 9530605704) (lf 9530605704)) (node (lf 1564827) (lf 8855256905078282829868) (lf 1564827) (lf 1564827)) (node (lf 6376054815) (lf 1130522263121756172) (lf 6376054815) (lf 6376054815)) (node (lf 141304359002353) (lf 8707754996888236507156) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 1279038238836817932) (lf 8265096193911231774748) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 125358554316932) (lf 7896107279136445759534) (lf 125358554316932) (lf 125358554316932)) (node (lf 16577847527) (lf 1130533259848810532) (lf 16577847527) (lf 16577847527)) (node (lf 3391803) (lf 140748494864420) (lf 3391803) (lf 3391803))) (node (node (lf 7046766601) (lf 1080962874132037662) (lf 7046766601) (lf 7046766601)) (node (lf 12322920488879407054918) (lf 9372026952319524274228) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 8855504637150434525356) (lf 1099005862830047336) (lf 8855504637150434525356) (lf 8855504637150434525356)) (node (lf 3178869) (lf 9076843038133824847960) (lf 3178869) (lf 3178869)))) (node (node (node (lf 13490266249) (lf 963880277192015939) (lf 13490266249) (lf 13490266249)) (node (lf 64324987297813) (lf 9371846801737359360040) (lf 64324987297813) (lf 64324987297813)) (node (lf 6510288981) (lf 9298239993616737894484) (lf 6510288981) (lf 6510288981)) (node (lf 69826975260727) (lf 8560262104693537964044) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 5704491029) (lf 9371720694350722990108) (lf 5704491029) (lf 5704491029)) (node (lf 8389107741) (lf 8855337969871575646252) (lf 8389107741) (lf 8389107741)) (node (lf 15101305049) (lf 972862741193359374) (lf 15101305049) (lf 15101305049)) (node (lf 3162371) (lf 7305649325995941199894) (lf 3162371) (lf 3162371))) (node (node (lf 1843393) (lf 138548935098396) (lf 1843393) (lf 1843393)) (node (lf 44535120453641) (lf 9371954891426951331886) (lf 44535120453641) (lf 44535120453641)) (node (lf 128108608430249) (lf 129752774836272) (lf 128108608430249) (lf 128108608430249)) (node (lf 3457357) (lf 130849266335792) (lf 3457357) (lf 3457357))) (node (node (lf 59926672416811) (lf 12885426206) (lf 59926672416811) (lf 59926672416811)) (node (lf 1728595) (lf 116560447045686) (lf 1728595) (lf 1728595)) (node (lf 140203907735783) (lf 7969633025762309292040) (lf 140203907735783) (lf 140203907735783)) (lf 3506557)))) (node (node (node (node (lf 1089541) (lf 95662008287262) (lf 1089541) (lf 1089541)) (node (lf 1062952877763625100) (lf 1135024762163740702) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 16443416787) (lf 7896161332227578953792) (lf 16443416787) (lf 16443416787)) (node (lf 62129722499121) (lf 1153011673687425032) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 11610988683) (lf 1144031961552699459) (lf 11610988683) (lf 11610988683)) (node (lf 16577388723) (lf 131952670539816) (lf 16577388723) (lf 16577388723)) (node (lf 1810587) (lf 698136016694919176) (lf 1810587) (lf 1810587)) (node (lf 1040507) (lf 891790796914212878) (lf 1040507) (lf 1040507))) (node (node (lf 3691241495) (lf 9297969746852769595420) (lf 3691241495) (lf 3691241495)) (node (lf 8523341855) (lf 9372026947921477763116) (lf 8523341855) (lf 8523341855)) (node (lf 1876069) (lf 1071941933398343700) (lf 1876069) (lf 1876069)) (node (lf 3391773) (lf 1153040261929697302) (lf 3391773) (lf 3391773))) (node (node (lf 1026915284316102788) (lf 864785690750451742) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 1044953874296258696) (lf 105565196386356) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 68726792478765) (lf 140750777180230) (lf 68726792478765) (lf 68726792478765)) (node (lf 3440987) (lf 140750776565830) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1220741) (lf 810743593928343587) (lf 1220741) (lf 1220741)) (node (lf 1071961176664260750) (lf 94569274638376) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 65426780905495) (lf 139650862661696) (lf 65426780905495) (lf 65426780905495)) (node (lf 7852679251) (lf 1071931485487497224) (lf 7852679251) (lf 7852679251))) (node (node (lf 1171471) (lf 963856087935860764) (lf 1171471) (lf 1171471)) (node (lf 1007677) (lf 7084360466799689891884) (lf 1007677) (lf 1007677)) (node (lf 16980353237) (lf 140754333794312) (lf 16980353237) (lf 16980353237)) (node (lf 2089087) (lf 8707538824106122330132) (lf 2089087) (lf 2089087))) (node (node (lf 5972877321) (lf 105563585773596) (lf 5972877321) (lf 5972877321)) (node (lf 14295867593) (lf 8855256906177794457646) (lf 14295867593) (lf 14295867593)) (node (lf 1876133) (lf 140747891458070) (lf 1876133) (lf 1876133)) (node (lf 3391789) (lf 891802891542118436) (lf 3391789) (lf 3391789))) (node (node (lf 126456052383878) (lf 1008901980485435422) (lf 126456052383878) (lf 126456052383878)) (node (lf 15906611405) (lf 9371900851529957670964) (lf 15906611405) (lf 15906611405)) (node (lf 139104396091621) (lf 1130533263338471512) (lf 139104396091621) (lf 139104396091621)) (node (lf 3178857) (lf 1098997064119550032) (lf 3178857) (lf 3178857)))) (node (node (node (lf 1237127) (lf 963870381587324982) (lf 1237127) (lf 1237127)) (node (lf 12282405043) (lf 100066832859176) (lf 12282405043) (lf 12282405043)) (node (lf 8191327264458147414166) (lf 123158993305676) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 134706483601589) (lf 7969732107153134878732) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 10134659219) (lf 9297915703657241051164) (lf 10134659219) (lf 10134659219)) (node (lf 2056371) (lf 7527136367765052981292) (lf 2056371) (lf 2056371)) (node (lf 15101321431) (lf 1130533258238197772) (lf 15101321431) (lf 15101321431)) (node (lf 141304358904001) (lf 1071938082557263892) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 12684861581) (lf 9371900838335818137628) (lf 12684861581) (lf 12684861581)) (node (lf 98531217821732469624815622) (lf 7822338317239982850094) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 2023655) (lf 1130537657895387172) (lf 2023655) (lf 2023655)) (node (lf 3408193) (lf 1153049058962374692) (lf 3408193) (lf 3408193))) (node (node (lf 128104447385737) (lf 864791188308672542) (lf 128104447385737) (lf 128104447385737)) (node (lf 12322920488879407022094) (lf 7527136373262611120182) (lf 12322920488879407022094) (lf 12322920488879407022094)) (node (lf 1957999) (lf 140754334580840) (lf 1957999) (lf 1957999)) (node (lf 3162487) (lf 1153051261475323992) (lf 3162487) (lf 3162487)))) (node (node (node (lf 9597722763) (lf 1135017065582231619) (lf 9597722763) (lf 9597722763)) (node (lf 103915996881045) (lf 112161460944936) (lf 103915996881045) (lf 103915996881045)) (node (lf 119311441764553) (lf 9372081013107238862932) (lf 119311441764553) (lf 119311441764553)) (node (lf 13798732086116386390102) (lf 6051198666989325418510) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 99516339626131) (lf 7379481341585722294300) (lf 99516339626131) (lf 99516339626131)) (node (lf 16980123837) (lf 8265060173910305767468) (lf 16980123837) (lf 16980123837)) (node (lf 843877) (lf 1062934733740933134) (lf 843877) (lf 843877)) (node (lf 3326211) (lf 891795194289455126) (lf 3326211) (lf 3326211))) (node (node (lf 417827) (lf 783718697226534942) (lf 417827) (lf 417827)) (node (lf 57730333810761) (lf 139649654702126) (lf 57730333810761) (lf 57730333810761)) (node (lf 132506789159081) (lf 134150821412912) (lf 132506789159081) (lf 132506789159081)) (node (lf 3457359) (lf 1071975465952673840) (lf 3457359) (lf 3457359))) (node (node (lf 59926672416781) (lf 1080973869248479262) (lf 59926672416781) (lf 59926672416781)) (node (lf 16309199059) (lf 8855401025763917086774) (lf 16309199059) (lf 16309199059)) (node (lf 140203773452463) (lf 7969660047360073564168) (lf 140203773452463) (lf 140203773452463)) (lf 3408255))))) (node (node (node (node (node (lf 548869) (lf 756690501989851164) (lf 548869) (lf 548869)) (node (lf 95119232770189) (lf 13690830878) (lf 95119232770189) (lf 95119232770189)) (node (lf 1089988771796639890) (lf 9371954895824997842998) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 1144046262788341934) (lf 675614714117668872) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 13624500363) (lf 13690830915) (lf 13624500363) (lf 13624500363)) (node (lf 1098981675319574692) (lf 9298113868637915480104) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 119311374647496) (lf 138552827412566) (lf 119311374647496) (lf 119311374647496)) (node (lf 140204310323415) (lf 1153003977508569102) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 117110136348821) (lf 95667980976156) (lf 117110136348821) (lf 117110136348821)) (node (lf 16980091053) (lf 116559775957036) (lf 16980091053) (lf 16980091053)) (node (lf 942147) (lf 1130493676355878932) (lf 942147) (lf 942147)) (node (lf 3514795) (lf 1071939182068629526) (lf 3514795) (lf 3514795))) (node (node (lf 88255274378863047984037892) (lf 918826688060915742) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12101532530700077023240) (lf 8264961099116549947444) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 1080992019110232232) (lf 108862053679174) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 3342675) (lf 140753058463792) (lf 3342675) (lf 3342675)))) (node (node (node (lf 2483134469) (lf 131948912074782) (lf 2483134469) (lf 2483134469)) (node (lf 61026049810447) (lf 1144037459110920222) (lf 61026049810447) (lf 61026049810447)) (node (lf 134704738771093) (lf 8855401031261475225664) (lf 134704738771093) (lf 134704738771093)) (node (lf 132507192107241) (lf 1071931485487235080) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10537246853) (lf 16912449603) (lf 10537246853) (lf 10537246853)) (node (lf 4362526773) (lf 9372080988917983051816) (lf 4362526773) (lf 4362526773)) (node (lf 1728715) (lf 891797947497889800) (lf 1728715) (lf 1728715)) (node (lf 2072701) (lf 1044913185855504398) (lf 2072701) (lf 2072701))) (node (node (lf 118209782145159) (lf 7822239228152575868956) (lf 118209782145159) (lf 118209782145159)) (node (lf 17114325175) (lf 7822230230848925761582) (lf 17114325175) (lf 17114325175)) (node (lf 7315693605) (lf 85222217875478) (lf 7315693605) (lf 7315693605)) (node (lf 3359007) (lf 9076861016248450646038) (lf 3359007) (lf 3359007))) (node (node (lf 15503581353) (lf 1008900880973791262) (lf 15503581353) (lf 15503581353)) (node (lf 15772246155) (lf 9298059832039456702516) (lf 15772246155) (lf 15772246155)) (node (lf 68726792429613) (lf 127553751547984) (lf 68726792429613) (lf 68726792429613)) (node (lf 3375457) (lf 8781695123058330501190) (lf 3375457) (lf 3375457)))) (node (node (node (lf 4764803079) (lf 1144009971319988270) (lf 4764803079) (lf 4764803079)) (node (lf 62125695688745) (lf 8264925063722461151272) (lf 62125695688745) (lf 62125695688745)) (node (lf 122610110881943) (lf 117661166649416) (lf 122610110881943) (lf 122610110881943)) (node (lf 16577880275) (lf 1153040260990173192) (lf 16577880275) (lf 16577880275))) (node (node (lf 11745222795) (lf 1144000075715035164) (lf 11745222795) (lf 11745222795)) (node (lf 1564861) (lf 98967589650476) (lf 1564861) (lf 1564861)) (node (lf 1826911) (lf 85221546786828) (lf 1826911) (lf 1826911)) (node (lf 141304358887647) (lf 738671708118220820) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 729097) (lf 7896125283639350624284) (lf 729097) (lf 729097)) (node (lf 15369576581) (lf 7822284274044454305838) (lf 15369576581) (lf 15369576581)) (node (lf 7986864231) (lf 1130512369127571492) (lf 7986864231) (lf 7986864231)) (node (lf 3244337) (lf 1153030367264423972) (lf 3244337) (lf 3244337))) (node (node (lf 57727649128485) (lf 819754091852234782) (lf 57727649128485) (lf 57727649128485)) (node (lf 7449747531) (lf 9371909858729212428340) (lf 7449747531) (lf 7449747531)) (node (lf 132507057627309) (lf 140751984590875) (lf 132507057627309) (lf 132507057627309)) (node (lf 3195245) (lf 140753058463824) (lf 3195245) (lf 3195245)))) (node (node (node (lf 4899020805) (lf 918839882200670272) (lf 4899020805) (lf 4899020805)) (node (lf 16308920467) (lf 8265006128515753967656) (lf 16308920467) (lf 16308920467)) (node (lf 1777753) (lf 139651667968076) (lf 1777753) (lf 1777753)) (node (lf 1135041812513980628) (lf 1098955282677366796) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 14161436819) (lf 7379472334386467536924) (lf 14161436819) (lf 14161436819)) (node (lf 4362575917) (lf 105564659515436) (lf 4362575917) (lf 4362575917)) (node (lf 1585320401457315920) (lf 698140415144149006) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 141303419248833) (lf 9002983966861419020308) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 10551960965571011592206) (lf 8855446047466539712540) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 117661167575174) (lf 9371900848231422787630) (lf 117661167575174) (lf 117661167575174)) (node (lf 13282160193960349040680) (lf 138001997414448) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3162439) (lf 1062958370958917680) (lf 3162439) (lf 3162439))) (node (node (lf 11611234443) (lf 1080963973643681822) (lf 11611234443) (lf 11611234443)) (node (lf 6510223433) (lf 105565330604086) (lf 6510223433) (lf 6510223433)) (node (lf 69826438324271) (lf 1108016360619688046) (lf 69826438324271) (lf 69826438324271)) (node (lf 3187075) (lf 1153052362060709992) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1106053) (lf 954848888547205148) (lf 1106053) (lf 1106053)) (node (lf 130304812884133) (lf 1080980466318344222) (lf 130304812884133) (lf 130304812884133)) (node (lf 1531287650886656082) (lf 139650191573046) (lf 1531287650886656082) (lf 1531287650886656082)) (node (lf 62129856946257) (lf 8707538817509052563464) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 42333143932933) (lf 1080980466318344259) (lf 42333143932933) (lf 42333143932933)) (node (lf 1098981675319459988) (lf 117659019165736) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 778315) (lf 138553498501216) (lf 778315) (lf 778315)) (node (lf 1144050111280365782) (lf 7969732108252646506510) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 954862087519248530) (lf 7084360458003596869660) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 4362592303) (lf 117659287601196) (lf 4362592303) (lf 4362592303)) (node (lf 1892581) (lf 85222083919892) (lf 1892581) (lf 1892581)) (node (lf 3227913) (lf 7969885235038023893014) (lf 3227913) (lf 3227913))) (node (node (lf 125905692598437) (lf 1080956277062172702) (lf 125905692598437) (lf 125905692598437)) (node (lf 128107668906183) (lf 9371765743541136310324) (lf 128107668906183) (lf 128107668906183)) (node (lf 15906726091) (lf 1044943975603830854) (lf 15906726091) (lf 15906726091)) (node (lf 3539285) (lf 140753461166128) (lf 3539285) (lf 3539285)))) (node (node (node (lf 10000343173) (lf 139646432993310) (lf 10000343173) (lf 10000343173)) (node (lf 11745452175) (lf 16912449566) (lf 11745452175) (lf 11745452175)) (node (lf 9003002018649834406036) (lf 8855446067257749012544) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1153054011731837160) (lf 8560181037701221892104) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 13758603405) (lf 774704900767727644) (lf 13758603405) (lf 13758603405)) (node (lf 450601) (lf 7527055302971760164908) (lf 450601) (lf 450601)) (node (lf 1663131) (lf 972862740790706184) (lf 1663131) (lf 1663131)) (node (lf 141304224719085) (lf 1153040261392826382) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 963870385950048390) (lf 9297978754052024352796) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1441187619047702576) (lf 98967723868206) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1908965) (lf 137998776270870) (lf 1908965) (lf 1908965)) (node (lf 3490079) (lf 1153056754604359702) (lf 3490079) (lf 3490079))) (node (node (lf 12282355847) (lf 1144008871808172062) (lf 12282355847) (lf 12282355847)) (node (lf 59928820162573) (lf 8855355988668131672116) (lf 59928820162573) (lf 59928820162573)) (node (lf 110016382146554406048989228) (lf 138004682096720) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3514795) (lf 1153051260267364422) (lf 3514795) (lf 3514795)))) (node (node (node (lf 9597689991) (lf 12080021539) (lf 9597689991) (lf 9597689991)) (node (lf 62126769446957) (lf 8264952085320225423400) (lf 62126769446957) (lf 62126769446957)) (node (lf 135804116164807) (lf 131954818023496) (lf 135804116164807) (lf 135804116164807)) (node (lf 68727329415253) (lf 1153051256106614792) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1171597) (lf 6715371533333206204444) (lf 1171597) (lf 1171597)) (node (lf 2056381) (lf 7822239236948668891180) (lf 2056381) (lf 2056381)) (node (lf 6510338079) (lf 85221547048972) (lf 6510338079) (lf 6510338079)) (node (lf 9445881521099733975230) (lf 1098959680723877908) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1269907) (lf 9298077833243826683932) (lf 1269907) (lf 1269907)) (node (lf 116561924391044) (lf 105564793733166) (lf 116561924391044) (lf 116561924391044)) (node (lf 16577798375) (lf 1044925283906158628) (lf 16577798375) (lf 16577798375)) (node (lf 3326259) (lf 1071946878650286116) (lf 3326259) (lf 3326259))) (node (node (lf 3288670217) (lf 954862082686615582) (lf 3288670217) (lf 3288670217)) (node (lf 5033746447) (lf 9371954894725486215220) (lf 5033746447) (lf 5033746447)) (node (lf 139104127393965) (lf 1130533264412213352) (lf 139104127393965) (lf 139104127393965)) (node (lf 3375473) (lf 140753461166160) (lf 3375473) (lf 3375473)))) (node (node (node (lf 13490004103) (lf 1144019866924638272) (lf 13490004103) (lf 13490004103)) (node (lf 3557072917) (lf 7896107275837910876200) (lf 3557072917) (lf 3557072917)) (node (lf 6510288983) (lf 9371909876321398472788) (lf 6510288983) (lf 6510288983)) (node (lf 1135041811574325428) (lf 1153030365653811212) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 29139004465171) (lf 8264916049926136627228) (lf 29139004465171) (lf 29139004465171)) (node (lf 8389107765) (lf 7822320301741961707564) (lf 8389107765) (lf 8389107765)) (node (lf 193520556769360) (lf 1130512367651176462) (lf 193520556769360) (lf 193520556769360)) (node (lf 9482770506746634698944) (lf 9076861015148939018260) (lf 9482770506746634698944) (lf 9482770506746634698944))) (node (node (lf 1581213) (lf 131951865233436) (lf 1581213) (lf 1581213)) (node (lf 1646665) (lf 8855446057362144362542) (lf 1646665) (lf 1646665)) (node (lf 13282160193960214593576) (lf 138003205521456) (lf 13282160193960214593576) (lf 13282160193960214593576)) (node (lf 3375433) (lf 118753162035248) (lf 3375433) (lf 3375433))) (node (node (lf 15771984011) (lf 954868679756480542) (lf 15771984011) (lf 15771984011)) (node (lf 62128917192781) (lf 112162400469046) (lf 62128917192781) (lf 62128917192781)) (node (lf 110621361578709332567834670) (lf 7969624018563054534664) (lf 110621361578709332567834670) (lf 110621361578709332567834670)) (lf 3416479)))) (node (node (node (node (lf 1204359) (lf 1134992876326379548) (lf 1204359) (lf 1204359)) (node (lf 1062944631225090188) (lf 1008923970718318622) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1531287650886656020) (lf 8265060184905422045248) (lf 1531287650886656020) (lf 1531287650886656020)) (node (lf 62129856716849) (lf 738665111048454152) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 9887797121271134789642) (lf 14362001443) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 65424633258007) (lf 123156577386536) (lf 65424633258007) (lf 65424633258007)) (node (lf 1810643) (lf 139654083887216) (lf 1810643) (lf 1810643)) (node (lf 1144050110474928310) (lf 1153011674090078222) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 1237015) (lf 8264952078723155656732) (lf 1237015) (lf 1237015)) (node (lf 8523341879) (lf 9371954890327439704108) (lf 8523341879) (lf 8523341879)) (node (lf 1990887) (lf 1044920335634071572) (lf 1990887) (lf 1990887)) (node (lf 3195149) (lf 1107967979624726550) (lf 3195149) (lf 3195149))) (node (node (lf 125906229502117) (lf 783720896249823262) (lf 125906229502117) (lf 125906229502117)) (node (lf 14564270217) (lf 7896071253637961613364) (lf 14564270217) (lf 14564270217)) (node (lf 9224444023324234301610) (lf 1071965573368102982) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3539287) (lf 1071965570347958342) (lf 3539287) (lf 3539287)))) (node (node (node (lf 11074117765) (lf 1008900880973791267) (lf 11074117765) (lf 11074117765)) (node (lf 16040583343) (lf 7379472340983537303592) (lf 16040583343) (lf 16040583343)) (node (lf 65426915254295) (lf 9298239982621621616704) (lf 65426915254295) (lf 65426915254295)) (node (lf 140753663525096) (lf 972852292208951304) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 112711552835717) (lf 864776894657314844) (lf 112711552835717) (lf 112711552835717)) (node (lf 516157) (lf 9297942734051098345516) (lf 516157) (lf 516157)) (node (lf 16980386013) (lf 1071941932593037320) (lf 16980386013) (lf 16980386013)) (node (lf 9445872513900345000124) (lf 675621311187435540) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 188437) (lf 7896071240443822080028) (lf 188437) (lf 188437)) (node (lf 581699) (lf 7527091332868290822190) (lf 581699) (lf 581699)) (node (lf 15906676901) (lf 1062934734277804054) (lf 15906676901) (lf 15906676901)) (node (lf 3227941) (lf 1044925280483147812) (lf 3227941) (lf 3227941))) (node (node (lf 100067236446342) (lf 918829986595848222) (lf 100067236446342) (lf 100067236446342)) (node (lf 15906480331) (lf 8265096207105371308084) (lf 15906480331) (lf 15906480331)) (node (lf 139104127639757) (lf 17181925456) (lf 139104127639757) (lf 139104127639757)) (node (lf 3260771) (lf 1044953867785797712) (lf 3260771) (lf 3260771)))) (node (node (node (lf 10134610055) (lf 864791188308672547) (lf 10134610055) (lf 10134610055)) (node (lf 1466419) (lf 7527091329569755938856) (lf 1466419) (lf 1466419)) (node (lf 122609976533143) (lf 8265096220299510841420) (lf 122609976533143) (lf 122609976533143)) (node (lf 13724904574675183108148) (lf 1153003977374351372) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 1204243) (lf 8264898035527627112476) (lf 1204243) (lf 1204243)) (node (lf 2056383) (lf 100067101294636) (lf 2056383) (lf 2056383)) (node (lf 1040479) (lf 1044920335097200652) (lf 1040479) (lf 1040479)) (node (lf 141304359002337) (lf 1153030366190682132) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 1279055281468424212) (lf 8855392004271011168284) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 1630279) (lf 8855337970971087274030) (lf 1630279) (lf 1630279)) (node (lf 16040911047) (lf 1071946881670430756) (lf 16040911047) (lf 16040911047)) (node (lf 3506491) (lf 8560262117887677497380) (lf 3506491) (lf 3506491))) (node (node (lf 11342749833) (lf 12080021534) (lf 11342749833) (lf 11342749833)) (node (lf 12322848423588385046542) (lf 138550545711156) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 9298240007368015970476) (lf 1130537662458789992) (lf 9298240007368015970476) (lf 9298240007368015970476)) (node (lf 3195253) (lf 1153049062452035672) (lf 3195253) (lf 3195253)))) (node (node (node (lf 900812293645844612) (lf 1080973869248479299) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 99517816152213) (lf 7896125290236420390952) (lf 99517816152213) (lf 99517816152213)) (node (lf 5973385289) (lf 9372026969911710318676) (lf 5973385289) (lf 5973385289)) (node (lf 69826975162455) (lf 8707836057283482812428) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 5704687637) (lf 6641611578635998052380) (lf 5704687637) (lf 5704687637)) (node (lf 12953559221) (lf 109962706092076) (lf 12953559221) (lf 12953559221)) (node (lf 17248821469) (lf 972855593092710414) (lf 17248821469) (lf 17248821469)) (node (lf 3187075) (lf 738672807629848598) (lf 3187075) (lf 3187075))) (node (node (lf 15033958556) (lf 139648446742556) (lf 15033958556) (lf 15033958556)) (node (lf 57730333745223) (lf 131953073193006) (lf 57730333745223) (lf 57730333745223)) (node (lf 132506789388489) (lf 138004547862576) (lf 132506789388489) (lf 132506789388489)) (node (lf 3490125) (lf 17180524592) (lf 3490125) (lf 3490125))) (node (node (lf 59926403964941) (lf 1135012667535654942) (lf 59926403964941) (lf 59926403964941)) (node (lf 5839167571) (lf 9298113876334496874550) (lf 5839167571) (lf 5839167571)) (node (lf 132507192058031) (lf 5534689829625983565832) (lf 132507192058031) (lf 132507192058031)) (lf 3539325)))) (node (node (node (node (lf 872488965) (lf 98960543219742) (lf 872488965) (lf 872488965)) (node (lf 1433647) (lf 1144031961552699422) (lf 1433647) (lf 1433647)) (node (lf 14295916693) (lf 8855392024062220468288) (lf 14295916693) (lf 14295916693)) (node (lf 62129454063665) (lf 891787497708060680) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 13758472331) (lf 15033172035) (lf 13758472331) (lf 13758472331)) (node (lf 12819292311) (lf 9298239969427482083368) (lf 12819292311) (lf 12819292311)) (node (lf 1827027) (lf 738675560167014408) (lf 1827027) (lf 1827027)) (node (lf 2072827) (lf 7969885230639977381902) (lf 2072827) (lf 2072827))) (node (node (lf 5838725143) (lf 9371756723147742019612) (lf 5838725143) (lf 5838725143)) (node (lf 12953575607) (lf 138550008840236) (lf 12953575607) (lf 12953575607)) (node (lf 7315726437) (lf 1130537656821645332) (lf 7315726437) (lf 7315726437)) (node (lf 3440925) (lf 8781695096670051434518) (lf 3440925) (lf 3440925))) (node (node (lf 1026919682362613892) (lf 900814488306286622) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 1663051) (lf 9298023803242437673012) (lf 1663051) (lf 1663051)) (node (lf 68727060930637) (lf 140750776918086) (lf 68727060930637) (lf 68727060930637)) (node (lf 3473755) (lf 8560262136579375169606) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1351813) (lf 819750793317302307) (lf 1351813) (lf 1351813)) (node (lf 26941189365801) (lf 9371720700947792756776) (lf 26941189365801) (lf 26941189365801)) (node (lf 103366625961301253300994070) (lf 9372081002112122585152) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 7986896979) (lf 140746615816200) (lf 7986896979) (lf 7986896979))) (node (node (lf 25840603750411) (lf 1008892084880654364) (lf 25840603750411) (lf 25840603750411)) (node (lf 516139) (lf 7527082324569524437036) (lf 516139) (lf 516139)) (node (lf 14832803997) (lf 698139315498287116) (lf 14832803997) (lf 14832803997)) (node (lf 14093884496544902529118) (lf 8781325800401094754324) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 729111) (lf 9298023790048298139676) (lf 729111) (lf 729111)) (node (lf 15369609417) (lf 100067235512366) (lf 15369609417) (lf 15369609417)) (node (lf 1892455) (lf 140754333909014) (lf 1892455) (lf 1892455)) (node (lf 3457325) (lf 7969885242734605287460) (lf 3457325) (lf 3457325))) (node (node (lf 126456052433030) (lf 1080959575597105182) (lf 126456052433030) (lf 126456052433030)) (node (lf 14832738445) (lf 8265105214304626065460) (lf 14832738445) (lf 14832738445)) (node (lf 132507057823949) (lf 1071975468972752984) (lf 132507057823949) (lf 132507057823949)) (node (lf 3211625) (lf 1108004263508508752) (lf 3211625) (lf 3211625)))) (node (node (node (lf 13355901063) (lf 12214255651) (lf 13355901063) (lf 13355901063)) (node (lf 12148170899) (lf 9297978760649094119464) (lf 12148170899) (lf 12148170899)) (node (lf 9076798002144061571222) (lf 9371954907919625748556) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 139104664461525) (lf 9002749775282748817420) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 12013707411) (lf 9371702679952213475356) (lf 12013707411) (lf 12013707411)) (node (lf 1400987) (lf 7822284272944942678060) (lf 1400987) (lf 1400987)) (node (lf 17114603743) (lf 1071941932861472780) (lf 17114603743) (lf 17114603743)) (node (lf 141304358772929) (lf 1098959680724140052) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 14832345229) (lf 8855401011470265925660) (lf 14832345229) (lf 14832345229)) (node (lf 127008023060679) (lf 112161863598126) (lf 127008023060679) (lf 127008023060679)) (node (lf 1892551) (lf 1107975678689460260) (lf 1892551) (lf 1892551)) (node (lf 3473729) (lf 9076861023945032040484) (lf 3473729) (lf 3473729))) (node (node (lf 127554691563656) (lf 900819985864507422) (lf 127554691563656) (lf 127554691563656)) (node (lf 12322920488879004368910) (lf 7822284278442500816950) (lf 12322920488879004368910) (lf 12322920488879004368910)) (node (lf 8523751535) (lf 1130534364192292972) (lf 8523751535) (lf 8523751535)) (node (lf 3211639) (lf 1153052360986968152) (lf 3211639) (lf 3211639)))) (node (node (node (lf 11476770955) (lf 1144024264971190339) (lf 11476770955) (lf 11476770955)) (node (lf 134702859460773) (lf 9298077839840896450600) (lf 134702859460773) (lf 134702859460773)) (node (lf 123709622509769) (lf 123159664394326) (lf 123709622509769) (lf 123709622509769)) (node (lf 13798700558169410289718) (lf 666610815545278478) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 117108525670547) (lf 7527055294175667142684) (lf 117108525670547) (lf 117108525670547)) (node (lf 12685058221) (lf 112161729380396) (lf 12685058221) (lf 12685058221)) (node (lf 827459) (lf 1071941932995690510) (lf 827459) (lf 827459)) (node (lf 3416479) (lf 82468741185558) (lf 3416479) (lf 3416479))) (node (node (lf 1351717) (lf 810740295393411102) (lf 1351717) (lf 1351717)) (node (lf 48933703852041) (lf 9372080992216517935150) (lf 48933703852041) (lf 48933703852041)) (node (lf 1080992019110461640) (lf 135250333057072) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3244369) (lf 1108004263508508720) (lf 3244369) (lf 3244369))) (node (node (lf 59926403915789) (lf 13422362654) (lf 59926403915789) (lf 59926403915789)) (node (lf 14295916691) (lf 117659958689846) (lf 14295916691) (lf 14295916691)) (node (lf 1144046262788374758) (lf 8707529810309797806088) (lf 1144046262788374758) (lf 1144046262788374758)) (lf 3441023))))))
set_option maxRecDepth 524288 in
private def p34127 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x180a8adc55107260da22a4c5491c2e454c7a551598a22180a8abc54f0b01455625384a108b5454e2a981db073245028a7c2950cfd441601c914e871f15441c79104a2a314ac01c838b229f0f041a8514d877e452e1dc84b0a27714bc89d444f889e12c28a4c047226144f614e82a105c5152689e85488f6b1fa43da850ca28f1f548a2c7e70fb9450e2a8838b228314bc2c2513f803202ea89ec1cf1e6544ee1c5857ea2371634301476d8c4e41722a4d11b1e96154c2a4852b0eda431288ed11d0ba144e632086af0ccd1db63168f548a933d2c3b68548a257115c2584f4f8e3a1ca23e6c1ed05c51db688d8551071e0da22a4cf4d1e963cf42a4911a8a9700f489c4549808e44ec03587130eb21db419b85491ea6152c1ae843102823b1c2f7c42522551526023913b00d61c4c3ac87cd224e154c151844d037e1a4c10f86bd1e663d543628f4f0b1618442a485eea27700740108ec7084a14bc89cc39506a544de0d18604a26b087c065513382b600d48585131866e152c219835ca25f13e4244512d884a0432895d125090944a602f912782763bda892c4f91ea9448e28c8600a243147c2b544478a321822221c447088612c288fc6af0ba6447628c8666a237051c7a44463871a431a230c461093e118a88cc06120b1445e1fd845ea22b190429c851aa22714e421190c8a223008c00f8e5aa21f152c21e835ca21b1e94388510b8ab601541b551098a5a161285ac1792169441e33382610bb54416225836aa207004c0078128851f003c095428b851e0b24145510182961a74266831d0d8240140b4503b80c240ea87fc44906c943f687e8b9f05e62af287ec2eb05ca0b9c56441318936125419386ce825b04c400b812ca1f70c4426790a08cdf0ad45ce466b81ba042a2edc66f0a2619aa2ebc5db0a22175a87cc7f30e7f1f4c39f50f78a8a15aa87ac53d034143ce20f84b0a1e3190429c8668a1df037409550ed880a12c23e2c7590f8943ae29a9032830f05e401381ff030d43a632090e0a1cf041c14446978b1a1762349c6930a2e1a5a872cf731eea18347b847ed858a1fb43f550e38aba06fa3ffc32120991f9625984b506a91d463ff87e50ea143862aa86c50d21437e348868f0546117286ec3fd0c951f5e3f487d6a1b7079c00d47db8f961f6a86cc25d05c5435e01e810ca1ab156428d50d380d61cd639a87e90e1943463e090cf8fc21d1a3c0c7a50f01433603587670fce1c2a865c38106e632a268fc26f1a3d1e363f2878ca1930e5c863c03306a543161ca857ea18715342c047ed8ff61d4a37fc7ed0dfe43063d484eaa17f0bac35450bd8fce1d9a85dc179030d1aa634d86a8a17315342bf46438d46190a85bc7190e6d190e32184b0a16b09bc2918029031142ce33186b6a163037408650af87420eca850d0a109d542b635084e10d161b3a855c14b062a04740b450a982960c64062816aa0f70c3c83d50a78cbe196428d50a585e616ac35650a389da428619787ad0f5e1d8284fc58d0229427619186d0a1371c04395440d829213ac20681568d73130435c41158d3e1adc35c86410a66146a087c10f0026045284cc03d069d425e2c983a8a12b13b43619093a0061e9a848c3290da5423e297834c8b0714c40ec8582a11b18542a0856ca117148c0c35089864e1b32843c4270909421620e84290961420e2968580a1030994171507f89760f0a83ec03d022141ee175832ea0f30064095507786060c1c0d04795829a1e52369c6a10da541d601f801aa0e70fec258507187164192837c535077a0d52836c1e5042533fe6808cff096141ae83387bea0d314f401f8350a0cf1fa439a50658aa20da2831c0df05c502260a880888f2b12c416781608e4f1e543935061803204ca828d0510e4d417e2ee823c87af0f5c809c7050e591df6809877ca0bb16342ff505b8d4206fc2ac855d0da541662af8368a0af15740de505581c604a2829c0dd02511de63bc90518ff61e9a827c10501fe006a826c1e50479412e81b84eca093157c1b650478abe06fa822c1e50b8a086238cc7e10e31410e36c8c64a0831fec3bc47c98fc21f2281fc4b7060640f634f86b8a077157c0de47918ff61e4281cc71d0f511c16382877c8e7b1fbc39e5037a01a1ea23cac7fb0fd51c063808794a06b0be481246cd8d421b32819c58d0ba51f3e3e786228b13153c2bf418f83ca17340c782148b0f161c2878588a063145c28c85fea05f143c28885fea05b1c1c3fa502b8116166481250298aaa1a423e7c7f90ff61f3a4efc31d13bd1f4638287d0a0330bc480c5027a0061faa35fc69d09ae177c35f502583ca08627fec69d0bbe3ff2811c3a50961408634f83070b9e1aea355c69b0d55407e3ae871d8fde1c7280ec18b05fe084a80dc0eb0c9a10ba80cc5a10d59405e12e901583ca0bfc17147b38292055a3b1d00d0eb9181e29c83528c0b181428a86068e131c243b146f78dee1ecc28650138fa620023a0c7d30e81404606e801aa01f0fec217500d8fde1fb2803c69d200d402e3ad90098ff61c9a803c4d90296177c18e86c302d64016401872f8f5e1cba801c7fb0ff1400604582189fff0bfc10a4ffd8626135c3618ffb865e1fe43fd875a8e0f1c1c3914ff987d63fde26584ec9feb052417481569fe7052c267831102d13fc61f583e318c13fbe2cb82df0961) (ReplayFast.packedGroup 6 0x3bd402987e107961f8a7f7c10101d13d5e290856a9deb014c3f08ef48fc73d1c89787e29e6710941a94ef587963bd23e9c0030fa6014c3f091751e653b1e09b8e7c8fa71f4c7a88ec71e9b0f2c0014ef980663a5e29783508fa7000c3e98e971d1e3d341b88e8a8fa7000c5cc87d31df20f2c3f1c13f1e7d1f4e02a87d30fc53d56315857e8adf093c7fe44fd8ade13f42b64f45879a0f2c7a24f53885a181a7a8c05506cd3d3602a87d29df33be41b88ef49e930e940444d479a8a351c2584f3d8f021f0a799ce9106e63a2a74bce8f06fa3a425ccc003173244bc02883671d8e0f2c74b4ef789f23cea763c48909f23d1a5ccc00300a20d9c8778b989d8b10cc6234b9997320f2c74781451cf92e6679f81451d892e1e5cc82ad170d3a4e29a83508fc71f843f14e8d9e6207447a047ef8fde3a2c1e68f449cb7026c00d47fba062462a3f7c3cb07923a4a3f1c7e31e7e0dcc7ab47e98ab206ea3f3cf310c3e3d023f1c37d06e23d023f0c55f06d51f4e2a8836a8f97157486f47bb8aaa448a3dcc39522e11ede3528fee8f5f0cdc88747ad82f2422a3d2c69b21491e8e34f90b28f430f8c857479f8a5e43120b2c14b02c905ae0a5816a830b05e40c2418382f2060a0c4c179031105660a4815882ab05240aa416d829605b20b4c14b02d1059e0a5816686bb0cdc1ae46c18d3a1b023b2c69b20311ab634d86ac8d871a7436147318eca1cc2392c7650e491d3e3d7874e8eef1ebc3d647598f5e1dda12dc75904b51bf63ac86fc8e271d6438947038f4a1c0a37dc7a50df51dae3d2876a80571f4c01547758fa61dd23a6c7ef0e990b163f782c48ee71fbc3b947558ff61d5237ac7cb0de91e763e587e28eff1f843bf47178fd21c5a006c7e7001914363dd850c8f371ee428647998f6e1432249c7a309251e1e3ce84928f0b1e7c24947558f32124a3a7c7a109251d363cd849287f31e1c1fc47038f0a0fe2162c7550589096e3a7825a8deb1d3412d402b8e0600aa006c6f500191bee37d800c8dfb1bf40064e178aae0d926a5c3792291352635190dc830f149c0c346b98d3e1ae23fcc4d921511f760e590b48f8f1a8484e45838aa6160a074c14f01d1192e351864a8d971a8436546cf8d421b3a368c6a10da105860a681608b2f1a942cb46b78d3e1ada35ac69f0d691ace34f86b28d771a7c35d475785ea1aaa3a5c05d23251d1e19390ac8bdf0184823439189824082001c3911e7a000c02585ee8e4708e430246f987f6116a1c8ce17071a0e4233ec63b0cad17be8ca8e8c843b09ec1714217842e0b2c10e4549871a0da2284c7bf0f7a1fa43f386f90fba0034284867e8a0700cc1c680768723157c8bd8e1685270154111c55706d108861c884492215055e2c685d0812f14d48824005864a405a001c5ef06de385c02985491e7a15141bb8f491e66000c76380d11d1a04dc77b91131ea209cc14591a11a963d5427c848909162f2c218844d081213bc7a987a70c761fec32b87f90faa1f9c3ee867f0cfa132c1e982930d85000e70b803300ee07048d085491a963524075842506a60d3c29a83ab1e9a186c2b387bf0f821fa43f080d301a21f1c38b874b0e8e396c746916700f207f41118221012e095404a85af05d20ac415680050006140c0ab825b0e460b143d787568bdf449470b8ec700a63cf42f78f49027e3bdc06e919d0ed61e943e18f3301ba385c01785490a8a07448b090f70ada44847a8851d0c163d342168f55223e44cc83e82ff0ecf436c10945ef9e663b1c8b285491e7a151419b81d121ee1ef43f3876706ba10c42f751259e6605147a491a10a920744892919ea343385c2a4852122263d428cfc5491e7a151419b8e1721ee1ef43f3876706ba10c41cb8488a33b385c029854906ee151419b835d226210c47a982a3025d466e27c8636a2cf152430d8e1722ce094a8ccc0dd2162006c05784c3232f0e941e151659c2e14748b2519581a2385a8c5c5552315464e151905682bb057405d50ff8ab643fa8c8c40f231f1ea43c5c7ef0f15444619b9110a247448c34750f3885643ca70bce171e654636148867ea3171b14347518980ba0a8c87151398a6644e2893c03d0035444621a835c9c2f385c0a391111e92385c89391111c2e04ec0a08ef71d8e461e02f90eea24f112c893518580b60db2888d1111e91458629090f6a2233cf470b80470a920dec2a2833703a64614218835d0ece1f9c09d81410e163bdc763916108fa44cc888806aa30b385c09d8ef700ba05048778ec6a307163436285fea303163c258517f867a1212388c7c30f4a1c44035517d80c241228b0c42522c11f1638987c50ad145a63e28712889f115422751298e22094c3d28748871f017c1c74f4b897610ba2a4d1691e9615442a4836f225245ee02a8368a2f30dbc1b451299c2e45a489491690a920dbc8328f4aa12b133484a51778fd21f1a8bac03322e7076c03b5171806601da8b7c0cb043e094a8b6c019019545a68b48f3ca2d700bc03b454b8a5e152a8b3c1fd22cd45a68b591691e9145ae2a48f4b06f2454c70b51699e9614bc7a585530a920dbc2c281db1c2e0504763854b884a152a8b0cf5509f2122a3a9c7fb0ea60b1289dc551227515268b08548a2cf034c72d5165884a43228b1c6410d1d45860298e1700ba449a8afc52b0b1a189c2ea515d8a32)) (q (ReplayFast.packedGroup 6 0xca411e520d89b20c748f3520b83160a12904c5530afd481e2f086c2a40b027400d520384ba0a22900c4a1078547fe0f280caa3fb14d41a951fb8e9e1fd23b1c7630d5947e621791f7894e0f0a8fac75907611d463a886c0a3e70e841d851d5896e47528f8c53906a147be2ac81b8a3db17e41948059047947ae2aa8114a3d3400c36151d58dc247528f3c5df0d8505b626c80c502d9479629b819ea3c70bd42cc86aca3c3062c8ee91df8d5e08528eec18b050d476e1fd845ca3b3193414443db87420f6a8ebc059003547562e2903ca3a71fd43bb84e6a3a3171c8e7c0b104311f3e3e786c2a39b404c1ed50f98b421d9487c8200a3970c7436091c9a00a05aa3bec77d07a946c62f686c2a35f03cc3d951938d861df41ed517585b20852888c2d304294046627847718e53fb6190823c9fc719ec360420584d608127d6c7750e411d663ac87f49ebf0ea42584f278fe61dd41da4eef84263ace0f485d09cf700f47494e4d822e19c4152456d8a5a471a066c0cd1c9a464c2b680cd22ea39323b5c057202115b60668e4d0ed6011c2b6476b8ed615b62b68fac8ed73f8c2a280cd1c9a0dec8d7801d00423bbc00f8e7b1e4e03347268fe306f615143b587c31d663d7c29e8fe322223d5c7f651af819a39347f1837b0a8a46c438590bd1e4f3c9c1ae51ad80b23a2a8b6c05722da04ca8b3c0570255044e18281129e4f10c40668e4d235a459c793814121de3bba7c5c02321a6378a759c0cd02fe077c8d7456d9d66016c7c5856ca38f15343158580a38b137c3674fdb80b6088a7c5c55706da3e2c7ed51af8ada3a1475951ad9d66015c8d74e8580b23a127f6d1ad1fd9457628b915ca38700dc0ce51b784de060a8d1c53d236d3ace75991a31fc5470629e803f220944860dd80050379443e01d853b0506067a7c5c44b235d3ace8908fad019a39347598f8b0086443a8bcc039069d443e2b6855900c245e40668e4d03a64704035910d0f86443c27e51c1819a393400e802300423d7c777853d1fb63cce1c48f32a37f115c1b64de38a46378a8dec53d007e0d5284bc081212d46e68678252a36b15141bd80230a461f128d9c59503e146be8b38f26a23f1464288866c9fd3148c2a08615223e378a7e5c01f008601aa2b6d1a31fc63fa48d98fcb221a1f0c8da8fe923463f8c2a091110ad93f2e7e58f27019a39348d78041008e3eb48dd8fdba3723f6a8ddc44b07121f828dcc0cd028e39328d7d1b5019a39348d78e7b003e44440354fcba36a033472691af1cf6007c888804500d646d47f491a31fc61504888910d0f863f2c309856ca36f00fc1a94711803e1c423e2c7c500d546d68d18fe3019a39341c08fcaa36718547c551b1a22203340358e4ca35f3fa47e583cd019e3aca8d6c42d05060d5405881a0a357109484c51a9807e442a7a9c03d1ea5469e1da87750f09442e0ec910aa2eb152c8ba519f84e2467a8d2c52d0afd468e0668e4d028e05047ed854b1ddd468602f9064a33f14a40c4519d8746165a8cac25d0549464e0a08eeea2eb051c7ed517180ba442a8b3c0cd027639328b2c55f037544460668e4d039e3e2a884c61f06e615a2748c00d0e2b1c5404a4de3804e07e485d40cd9d220e5c7488de503ae3d7c066827122263fb23c3c78d0f0d03366f18fe31bca075c7af852300a644240668eeea21337940eb8f5f1f16378c7f181d10a46014c3ee90670f7e44247e5861f0ace151488851098a7e15642b386151fd1416629d819e9bcb014c8b84de3a0b2014c7488f8b1bca378c1cd81db2246154c8b58f5f22123bbc0e18fed04ea294a82cce91222609a40298fed22ce3d7c145852922ca033606690591f5903360298f5f1f16070c8ba81db1fc603341b98fca819b43dc3df90670312009c73d80cd224145d68b2916aa2cf014c01881d700ee45961cb8e90a2c3097419282a4a1a3094c86884fca2b7125422f5149806201da897c2ff204944960298076a247077401880532215448675983cb1f95447e83387bf0ad13a460688fcb223e3c9c759805122420f2c1e68e911f5944861c683cb1f59447e09f8fdaa2230da47d64f558a9a3d52887c61f1f95442e2a98531220b06f40dd819f000a067286fc53d033d43761698218a18b14f40ce4e9580aa456a748c2231fd11fee36287fa9d1f171c3184e8b847215640df4e8584721fa23f3c4050c9203a23f1c04d2221120e3f387e31d0a120c09f8e8e89070e5c24147e389060e643f387e30e963a548568e8b09060e5c74784331d123a440e88a8e8fcf1f9c1cc84828417082c2c890a49e9b0c7c19a4f4589d61d343d447e79e9a1f9a7a0c25d05093a362ae81ba8fcf014c241836f00063d142ac836d1e823cc43f38e8d09fa1f04867807501a606ec72c821f04a607f47a18f470c522a7285ac2651a9141260f6851a9e8b41247a250b3885a0d52857c5150ba142b60299048a1531654852c07f03e142762378c80a11713940bb5047a05e430a810c54d0a56189c2c05019864e0b8a80bc4b70d653bd638e8ff49d8f01448774e7d8aae0db25ccc7550e351f8e03a84828fa7163488a448380062e643e980530fc63a142418077005e3b1a241c0530fc23a2c02681c103b63a4474485450c3e13f43de87c1217a1dfc1ae84351d1e00cc09b8e7d084a120c1a784e507560fca3f1c0031732) (ReplayFast.packedGroup 6 0x351c29583c919cd333e2a081f903e609d40228143197e14ac66783c924d2339e6ab8ce58c4e457c2a6814f02a2006c66bc3410afd333e0fc814f02a241d46a24cc19a5204d46854cbf829e054466b8cc119ae32c46d38d8f029e054465f8ccf008e0dd400f8151038a0f240358dd10e1a1c5c93c8d5319f1333e0238375003e053c0a890751a9e07140fc806b0e1e433c1e583e522de33e20a1c04520e232c40a8814f003600f468b81351a6646ec0a14cc38282343a660c1f9197f41d46a74143828636e264dd0b701292bd6011801f19851cee02390cd1a9511260ec8580808b1124022836f0e7632ac1b98dbf194d1cee022844906de0e041bd8dbf1b0d11260a7815120ea01142a0814d0892326c65b8c9f195618540fc81c71bc60df439b8caf219e0954196817709f232ea224c14f02a20e0c1c0837b1b46361c8dd801b1a5a00f409a8d0e808b150457a81d31a0601146698ccf0c3e4a3c93a8cc30a46008c660910d0f8615a429f854308923392022c14f02a241d42a08af503a6340c6748cf5197e378c7f48ce70e7649ac886861f008a36b265fccbf15e936fe7ed80d499d3074c0a880471f16000c1e483cb1aae354c6744cf583a6158425784a5093a12ac6a38f8b1fd2010c6cb8ced03be3a12673c1d31f163fa40218dbf24da33d22ecc5190bb1011600f8fcb00d60114943926d19cd49ae0e981f91bc63e2c39b8043008a433c129821f250e49ac6734cc180d60114660527583a64a3c0a78151003600ec93a4cc1a50e3302947c14f02a241d46618ccb236b011c8da528d886204aa224c44906d9379e0e38de295eb326c2a0827505be053c166815120ea084c64f81f9038e3fa465b858d15ea18a465d4af58a6a053c0a885d51956187c57a8d5f8682006a681c541029e05440a38c9b20ea327c0e38de320ce1efc0a8814f20ea327c0e384fd0c3e32aa672c1d319ca357c7c58fe90086379c9368d02a51715642ae8de6a50b011c1ae5283829e053401d810c9a37163486a45418a8249cc68d45418a8235c4932928503aa328c0189282a50b15046b89265250a00cc65183811ad14a1e0a7844b02554a1693280330a8235c4932801d1ada328c942928700d54a260ca8212a50f1c34833803f007a35043ee8d08a50b011c0228d652376349a941c1cb1a814a060a7814d021915060a781510a82006a93fc5150bb1346e0a38ca28a8309d42958d1b072a154c2a0857ea4fb189c2bf45418c5a360a13ad2650a8200fc0198d411946072413a4d758aa6161213ad2650a8235d46638d1b007e35040ff8033194600740c387370e761c6488682751ae235a41d78381012a00240354275807e00f41ca8cc71aea35040ff8d09059a0b7c10c84af093a0b6c1e18d69211e0ebc2118d7d051a09d455f4d1b8066328c01e8d09028635b22a0d2650a8200cc01e8cb50282346a93dc14d24f62bea2a0d2650066150293dc0f511d149e603c80948f8b011c30d851f03a60dec2a287c48a8315040a88d5301a949de07a8d0aa4df49bc6c3837f1b1549be1ba83791b4549b60a88d538472032a31cc06301a915062a081cf0a8249940e18d528a83150410f92650c7249bc9368033193549b630881fd04a61d1483381871aa700fc0198c9e8c73150410f9265003a49a46a986390a4e42ec39b90cf04a6184430e8dac8a8349a49398541193e32fe31c92649067133c91f4639828200f46824541a4e615040e081c5038e06ec2a98cb08a83150416682df04324994934926d0b16354c3088527030e1cdc3e485af075e433c9388151019633c22a0d273059a0b7c10c926524d249b46a9849d094a12bc25587b71936162c3088cc30a4e00740e290bb20ce1efc399854119ae154c0df8cc302f20b3416d803d0a5e32fc142851b04de18e44198aa90dee151c2f58ce50d062b2a2a0c5410ad20dec1c18ccb19a600f493ad1bb197e04d4660527380664992938c22504a549b66a98d5724da49be0198cb6a4db337c00e81c5030e1cdc38c8cdf095e12741e18dad075e12bc252849d0956054455789a1012a02fc0658cfea4c7154c0dd4d539aa6498c66d4d5383f207f46a9526b82a2032a934c14f02a241d2933d075198549960a781510035498e0fd8cc2a4c3047c0b347a3897a0c0c3d1525f8abe01848e0525d834a069c1b6525b8122056292cc5b30b7e146a92bc6a524ab164c2585253899a1a740a4874ca4a3118423283fb0915493e0f5823ca49b16f42d8851aa497196c330851aa493145c287866ca48f414427752459ea60582921c5391ea60d4c05ac0b502c1490625384a108bd48fe0b5923da0a213aa8fdc69b23f548ee2c783a8a4730c2435b523787ee11ac2095215898a485291ac491082148ce27086cea463474c3d2522f87ee1d52916c6db245317e491451fba3f61ab2915cba5054e2faa3e7c3e50f9d48a619486d0a43b12dc90e52278aba06e2912c40301d1484e17e903c8fe3484c3f852238bc2488618e84db0d85487e27087c6a3b303ac8ec521d8dca40f290dc647080d417e05e905ea43308ac3a1c72f0e85485e29d85370d754856184903c876b0e841da47cf8626177c26b87cea4271e3420945b58b8216d428d51e789ae479a908c2ef0caa1aaa8f5c4b7060e137c36b8327207a1b3c36885b923d5475618391d4a40b02a4902520f83ca))) (q (q (ReplayFast.packedGroup 6 0x47c0b44d0f899e1a7427690950f4e177480487ff017a05aa4efc31713bd34162758d03a1261b0267fc3a1092533f616c82c90316085267cc23d00fa475a67ac2ff22ea0a1a678c2ff031645d48ee4cdb85a60b1c2e38218998f01648714cc18b9e1ae265bc3290bf21b32653c0370422068264ec3b7077a12c2473c5331a351f4e01e90b28f73014c0ed87b88e93014c2ae91c08e77047c09089e88e1b053c0a887d28e1714cc88e4639801e0da204cc0570195010613a804119b61d2404c863922a2329a31cccdb008232ac31c870a8133336c02080990e9209d4386839d012d1c360208cdb199e00e43a446398082336c31c409981321c3402a9272813302641c4870d99b601043a48ca719560f2c0678c9c8e170f2c64e4639819e1d2204cc04104ea025c3a4404380b20352020c04111ce49bc13a804111ce0dbc0218063012e152c02280d500ae02641ba8cc0868b0f4c6c340418e761c3431c804304ea0d144738d87198e3514011870b1b2e185c64f8275029e05340a883c1003602ec020805903e601ac676870f044a46e2385c27500860d142a9852b0b1a189c1e0851b0e161742473c3450086454413a43458e7601141a28d8700be04ec6964345808a018c4738cf5008a010c13a8345196d239e022804304ea0e2c4738cb780b22bea39dccb70e760d5c0678aef15f60f4c6d64cc783b2339265bc73b04ea010c295858d0c4e32dc2e880b10ba532de02182750b1a14ac86a870b8a9a189c2c6870a8e7709d4021873b11cf40842a686270b1a33f4022473b8e7612bc252849d0956239c67f83cb1b59239e1e483d319e11cee02c80448e1b09d4021852b0e7635e42a6870d24f91cee4738cb68e1b010c1ca8d6904ea239c6b28cf90086327c6b6870d198e007c1e4873b1af235fc313854d2306360a386c2750c72239c6b28cf9008e010c2958c9f029a054468783c1017607cc1088d4100d61cec3868d7f20ce42ec2948d7d196e190468d8d7899f30dd46b448e78c72333a385c2cd093a17fc4738d028c73003c01c8044808709d431c804306de025a021c63900861c2a3e9c03700351c2e64f8275029e05340a88039078202ec0f982111a9e008c667801b1b1e010402c805d00d633e4699870d0e16419c85e90bb07a61ebc2948dd11bb24a2c3e940438c7200e4667863900c609d468e8043003a008c01083c1029a054405d82111a0a14d404b8355084a0e72021c0430072327c13a814d02a2361c023806b0e1a419c1e080bb03e61eb468b40438072327c694870d00d6011c02180cf19d934a68338063193e09d4257814d094a127425581510a6a0f0404b835501760e7421181f304221eb46a38d5b008e1514290806b22d2442268ecc9f04ea05340a88d65008e343c035870d20ce34741e080390175347664f827503e608443d68d409a1f05340a88d0e9a2f0f040a68151017608440014d0f803a008c6a083c1042202ea31cc04500b218e2681c4a505aa0b6c255864b0d5e1b3a67ec1a50c051f4e3e98dd499eb016c06a4ce9a0961ab264fcc9f04e9339e0ea81cf1ae1327e0e08c9f19ca336c3a48ce7039e04ec6934ce78382327c672805d0089339601b8ce4993f336c6738ca30386327a673c1c9039e3502576c03d15d9339629b82110339336e0299272946f155430142759b5628dc67e82750796364a13ac27519b600e4667c14f02a2018400d4cb5a1a642ea51bc275019e336a13acccf196a339467e808b04ea015c51b4ccf99ca33f40458cce99cb022c6728cb50796364c02a827499cb02f4045863899bf136c0b54ccf809e09d2665c03b24c9330e02c80ca997f0bd43564cb79ad20f246b24afb95de0f341e58d9695eb01848b24aef895e129424e84ab19e233fc1e48cec95db053c0a6912c94731c943fb86ac8f8b007c3e24a37827634da3a4c0450e92016464e48e7a30604523a4c0bd01a9011693980448a83379c0a1d1b90e6d01160228cab029e05448938cc28133343c09a8d2c808b026451c8aed07ca0f842a083ab008a050c65f8275095e0b7c0a782cd094a1274255815120ea084c8af8a3715de351c6cb81c503f2239c3a287490e2e419c886818300d60024049801b01e600f46854aef895e129424e84ab02a2011c1e483cb1aae33fc0e281f9019601ac10f9128946f28dc6654aed829e054483a8af4947302641d58541008a050c65f827505be053c1668151194e41d4109915f147102660a7815101322bb483a8c9e95db0b3416f817f042602642a08275008a050c65f852b19ca329c51cc3c9196d0d162958a38813309d42a08045028632fc29584af029e129424e84ab02a20d141b7837524de332c2a590751a16351c0e281f90132239c6cb8a398c4e42e2473c1510c2e49c4129913519d9026600f87450e2e419c04c80f303050d162a08045028632fc1a288e7199528de1e48cde91cf053c0a8926704ea14ac16f82cd02fe084c1e48ce519bd0d16667854119ce071416682df02fe084c51b8143029a239c474926515da035401e834515f649ec51c8d0a91cf053c0a8801b059a0b7c0bf82130a82050c0a6803d06820d2c4738aef01aa49dc51cc1c5003e054402383c900d61c348338183019603ec68e81a31d1528de0a781511472357c51b4ce78a8201140a18cbf04ea12bc16f82cd094a127425592690426) (ReplayFast.packedGroup 6 0x154428d536f8bc632329acc3f7082146ce17a9358846708cc8d95369842614dc9b4536d84c60b8a9b5c531033d4da6018819ea6cf40248018e4d05b2417a9b2c1e520561ff4394905ea6c714c410b536185da03ec3d9502b85ea1c74806902aa0bf0c7482f50f5862a43d2815cdbf20561ab29afc31723cd4d7638e87b2a6b700fc86f53598e3a40343d982730ead4d5e2968668a6ab0c8419a47078fea1c1c74546a985ea1aa46df53538432085401b9058a6a300dc01a8284a69f300c648867b18fd4d367a78dd0a6970c4c8f3512d8bf644b29a4c57d03bd4d1e007810ca68b0c0c98286baa68742c498f5341851200ec143533f82b6470a99ec2970e354cee26d831d02d14ce61818663097a1aea66fc31d19bd4cde9228c30a66b4ba454b53338a2e160252cca5917c60abc53353318ba64c12997c35f07394cb60f580a31e914cae298852d05154ca61e58f6c942f048408e8a16a64f146428a86948ba714cc2e9419b83360a2a992c55d0d294c8e27086d2a6430c0489a810723854726910831d09b6472298fc285261606723e6c6a50f994c7611882e2a637134c3614297a0064b9434e8315029640248018cdf052e02f43a981e104794c6602e9314a62f166493e4297862e136c6af829702d145d63519174a62b08f42ac81bca0e712ec83951b3810646ca05ac4c3060202d2989c40309614c46173832ea61f198c873530d8c9a03ac91b51c3a616470c1424e4d89b60c7480490031c994c2e142853b05114c263388464a60f017c09752fb83c64bea100c28705c605fc0f08200a4fb49f43945305850e14dc8ec530383be014c0df51b7a36e0b8a93ac4c10b861aea101d27504054c06189832ea5ff040414452fd8d16465297dc5e3237d4be63838802a5ef0c8c36e83348d531c9435452f586320c6c51352af8be24aba96dc54d25b5464e26b9192a5e70ba4978c0f50f654bbe16c827904294ace9598c30a5db0bfc141821102c144468888334a5d70d548de8039042500b617f819500594ba61578c028c03156430052e78aa6160282bc05320ad4b962ee9220a53f154c0ef4e1d863a136c94f922099cf392c0e38e1c9947339c65881d119454b8e80492bca53b0bd494e5277a4ee36fa354c7f70d514b8665281d11965329665281d51ae54b7e0288128a5bb430c2c092db8a9e1b4a96cc28525af0b6410950cd897e433296ac4070961048e26a831d1a9e048c94f52d384ee0b8a968c7f5259f1c1c6ab52cd9e3a04ec723402d805a084a67ac19719e94b2e0298e8ca59308f42ac92c780a606f27becf7d1ef218347bd52c586de15aa961c1df21c7014c87152a986524aa2960c4d31f9541c62e09070a57f02e49555135897e44d295ec4db21554aee1d786aca3f312ec8fc4a59856a0ab452c52b984be037414252b785d61aaa95ac68b0da54ace15a8a96a56319c46af52af8b664672956c08b2557062c10b52a98bfa17ec8e552a78b8e085a952c6af05154a8e2e186b8a363135c8d852a1a076118294fd00502d139366af8e4d02d1417e910905f19bd4a76356902d1b7d4a6e2cc912ea5331254900529785a20a1294ac6a503d20b8a949c5dd0c6146ee05c91baa5231d74197528f831616643268cf4a517022c83f528784ae1d4a93ed00d0d5949ee0a7825f2029040e17a92770f6502d608180b4a4ef40b43ab52758e7e1c82938c64d0d5549be6ad8728a4db01740dd526b88d631c2933c6670511498607e81030035496e26c90aaa48b0ab460152438622345c91cd00b065d439e18090e6a43b163410a521985fe0b6413b8212a2b3143c8ac520785b20b2c1434bfb97f6047c4f251dd84c2192a8ecc287051200ec0ce51d784be006a8e5d01504c2146a8dfc7f9063248628ddc4c302c144a63449128a373003c019836d0739460e8c1823ca36f0e8c1d281f0a36b0ca435086890d0646be82482e2a30701640de517584c20b8a10dc21b05191f263e48736a2e30b8c0f4851aa2df017482d5169832e085a8b2c03906a94546323851aa26b041c0b0512d8bfa146a894c6830a35449e0f4919ca23b0c440b55109860a02e410c50f98bf6467267ec18b19fa0a1287ac12321a713540b450cd85fe041c05c8160a18b167c35650b98326077a10dc2d9043542ce13b821a8c9f193c3da50958316077a838c2ff032e079410a45f38be617dc28d504b89864912810c2f521f13fa634e90948e93075c3a44fe38a8a44227edc1d922e1350629c8d409f970c6c9034f8b87c60ed2799c4d524c13be626d91ca9d170bb48d74e8585fe47726f1c029236d37660e38fe89bab07348da470386761c0a1fcc33b07f1096e0be825a8deb05f437a4dd185e2496a6afc4db1abd353e18b8d4e9b7f0bd40ac4dab8aae46fa6cbc03d1e651ebe02687ae994f14dc65347d38a721f4a6c9c03f2189363e17e921c9b07131491c4d7f87323be23f0c0610fc135f601f90f49ae30c7480490031ae135e690690931ff135c626d8d5f02d219c46b6c11708bd35a61f784ec9acb04140b04d5f863a1b026adc2f50e3a40343d991d90ead355e07a8d5385ea1eca6a7c4d31fc5352e26f83270d9d351625a84fa9a830d342619242852b136c804900302d20a543604d37899a13aa696c6dd0f8d34a608e8ff299ab13242754cd399aa334c2584d1d85a60b1c10a4d1789aa)) (q (ReplayFast.packedGroup 6 0x505c0d581ad027634ac0a090531a19505e35286a3282d45de09781d7195245b62af948a8b5b45dc32785ac825f075c09786a50d4614f486a8cb9079232b269cc425284d34be1ba8da8825f076409786a50d4614f486a948e825f070435286a306f614f486a812f09fb13f43d78d6b211a36ba3d7c61f0c2635ea097d48b0aba06b40d581a70d4a1a8c29e90d503820dec2a287bd217a4a1421887c3221a04bc1bd85450f7a42f4942843107920f2c09d8d0122da34e2097c04700d600843d7812f01ba34423d7cd2f0f5e36caa50c44d29411a6635186a10aba0a8c34c54a18d461a84a4fc55d0d1d52765f582ad18214dc635286a326e1526629e86a30d3e52625abcb5b0bbe2d5aa4dd427234552662118666a92f1a7c35084f90dd1109e21386669b2f14f46cb549596322ddc1208c34a9270dcc6d2549181a233baa47cdd3079236a2a46c50f0d1d522e35286a30a7a146aa44c1fb217539760fd8e5ca90f14e480745af87de167c67442b98c1e162c0ff85ae84570c3c124832f057208aaa42c5e11fd1520e2e38632a9030c4426790a2a5f7031497d547f85e6168467452a98d424aa29dbc4cf276d51f607a8d53207251c2a3dc2ff202a4a543014ee99dd2391c0a28e049dd3051c0a08ee8a8f304fc709547787460f0aa3ac13f1e3151ce9ae87fca8e311a466a546f899e13b48498d5ea8db13748ed449f893e13ea681c4cd1a0551ae7ad81c91c8d4d1e00b9346a2230be488854698162085aa33c2f728160cd2a32c2fd0d69518e08e8315278d518625c8160a01f12cc23d900ea8bf139c81b8756a30314d42e886a5230151766a98f4f02d1516e7458f4f1a2d51661279310a8af0bac12785a10ec64c42a2ac6230fa21eaaa29c2fd0dc64a8aa28c55106c9513e2db919ca89b172432f86baa89703148e654498db21d1a3f8d2110caa1fc2a23c2ed0f65511602c9262a8870c6c682537f8fbe19fa87cc1ed21f146c618d91b084cf099c9bf4dab80be36aaa20c2df0082166416682189a1f0c7468751fb85d647ea8f0c2ff23c150fe02b90eea6fb053c9be4a61a156298267ac52d19e947a626691e909d550e6a1c80baa87b11bc587543b85e61aaaa1cc019021950de1788158a86b07440e781c31c3150ce26684cf132950c616382a4a85f005400780baa85b3d3c7fa53fd8a5e4ff250fc4cd099e132450f542b8e3a355aa14c53906a9509e2118288a84b40b43d254238622345aa10c05d21dd507e38e8dbf01160bfc10c82d91ab540066ad8dbf05b24002a0ec2610cba192aa0dc7a909d9506682884eca82f157c28d541580720d42a09c47918a945961e09164a8231d2c22d53f783de165a7bcd3f71ef20754711421b84360d3aa07c4a7093210baa06c3030d75340e68184eca3d347a43d3540b85a20b1c14340e181c20432a04c4c50d75501e19f851aa5c30c4c7f44ca5a5c23292a02c2d904ba460aa01c01304be040498f5135860244d27f7c3ff1fdd50061ff8132a7b709849ed53ff8b8a4ce2970c1cf25c14ff601c8352a7f70ba40ac530185d64c029d6c30124c2475c9d64e7383f607e473953f9a0d20d3484c853905154fde0e781d11c814fd62968531050d1d46297835285331d4414c53f3a0164c429f8c2e905ce23c29f7c47508de31b29f6c31f064217ba10dc03f04354bbe17f92eea7d70c0c92586ba9a0b133468252d584be4b522ecc5130bb14b5616e826125a94fa618091d724c20a229f3c319278d4f96834828aa7c74d4405d527f8156006a7f7c25f1fdd48f6287927e81d304b40744167899e48f40b353e186220cba9efc03306a14f763328286a7b719746a453d988de11e462353d78a6a18c29eac28b05120bfc0ce52ff8cba4bfa8b8c2ff22e14f4e60d8ae71ba224f29e8cbe721ea30a29e7c71d1ba14f367c88fb706f638da9e5c3270da54f2629a834ca2cb14d48b253b593ea4ed44c848f385d20b9c17588f2a0a341440b453c7899e48f40b450198d42097480c53c58a72199a10dc2ff007200f410d53afa75e30a29e1c47508f2310a9e0c301029a4efe8eb82e2a77b145c2878666a77711d45084e659cca07fc79a53b9899e0c449dbc4ed20a205aa9dac2ab13d14ece23a8c20a7630c6441953af88d230829d6c1610036125c074523f899e0c4491f4ecd9c46050476653ab85121904933d30b24cd4ea6237847518d54e9e2378c28a0bf400c80481e5064a417a80fcdd1203e4c429d2c3130622289a9d1c3191a2d4e8602e845ca703156c22e502785ea1c748068dbf0d5a022c9c04bfba04e1ab217dc2fb0669285e50b8bfaa73f131408a539d8a5640ca9cdc6191eed4e6627086d0a2a3454425853978292052c45f51bb860a46ea6b2c4bf060a02cc6b2539580ba41524aac0f312a94d9e1929366a6eb4dd45e553938076084a9c8c2eb0d594e3e20084b0a71b0c5418e8c06a213171c88444478a2e111a9c5d00d218908a63968741045133061838cc0816f063405b5389860e0b8a8d9d1b30e514e1e109858d270b14dc2e85383810a0ea28a5c4bb22954e062cc8216816f02dc109536586420be49b2537f880a192a9bec6a304ce0b8a9bdd0092006417a4aac0f712a94de617790c4a6c34d848169210a6df4de49b78b74a6f317b42ef8b6ea6ef15f431b5375856230c29b9c6410d214ad619392b4a6e3) (q (ReplayFast.packedGroup 6 0x7fc0fc8f729adf070c7104afb83f635ba37fc6ff0d592bbe17094a6868b2bec57783451b5952d616782e10012084a91ac3f701ea48d43aa4427884e0a12a59c2f71e9952c618b8fe8a95f40b47454bfb97f64882a56c31128b152ae0568160a9531b646605455a8aa13baa53c0090429529618e91e8a9470bc40fe8158a6e31b6417e93709d77050475d549b85d64312a4cc2eb2141524619192d0a91f0baca40538ba7161d728fac30523e952261968176a85711bc08f93c6a2ef0ca48bb53cfa79e1ea2a13c3e309d9509681c92f0825f04bc0015419864645dc16592f6a82f40e4745538588de518a9b8c32306694b4617b8334a52f0c8c36e925f85f20cd2905d29706693c9e1f283a11e4d44160049104a3eb02b481251bf83c603148df43b587ca0ed28f8c0af2269466e25e917f8dc6171490951778bf208f28b5c321221b0bf419a502183c6090c81050cf8dc61e8a865c4c3015e058285bc30902c1424e17b9202a11b0c0c144502da07213ba7f1c31b23d13dfe1898d049ecf424c2734f6583ba067a7abc4b709be1b5c27d4e7789ba116a3eac7d51ec5398626e845c9bd33d9c79881ff1cc1377e29394889ba712dc26e84fa9b8707e473b4db3a31e10426d8c4e10961365e17b92f69b2b0a0c10b4d91899e0c54a0c4a7194e2354a6c0c25d05fe482a697d4251ba134ae8068cbf0b32507a688c17b02fa0b12680c24920f533968fa8cbe99734b4465f4cb585ee32a612e8d5a954302f47994a9fa8561ea253dc71f0f1a1042538d02d197d298e32688d381d6040a418c08b25391f567bf843d1e011f062c6859104791ebe28785150ba91c5e07b80f311a51c4652680f511991bde029916a8dcf011c0118cb48c9f0bcc2d086ac8ac707e401383af030e42dc93c44fda3e210ba231c0b11b2509561be83711ec904be0e581c31ee1033629181c71fc5024e54b8c8b0ac63132027c03f0012333c92f40098952128c35186a5025e364c29e948b0012013c6d28093081246f46b580cd1b5207442af90d50aba36246d78e8f1b66116c30a9384819b154ca4540938012522c04985531b51024e004804f1b4a04bc049910f028a3442049c009291614fc37b8db101264dc47ab40938012522c097935b04d236c429087bf0fae195c31d855d1b65013e0498009009e36a2049c12f26b60b3c16e83950a96526a027c009293236c429085610012522c29f812f26b614f46c986f7059e1a7c35082dd0c9a0a246cb84251b1246f48648337194a35ac2b587bf009e15646d7404f8ac2177430a8e8f153e193c5504009825e4d6c16782dd0012024c0279113291d025653182ad14ad013ea45855d291604bc37b84a3095202540278a8f14e60d7c22d404f812a024c027948b0dee03342b084a309521ebc2af845b188e320419e863518b60f8c63f86e7056a30a2066c55929150256027948b019a025423180cd2196013a04ac5570129033627e8093025e002441886f70946126c5398463071a0cf412a80cd1a5e29f431484fb07c62a5a27ec12f009e20c46de8d6f1a02187c2318a9d1b8618a46e644638862118c8568008819b365421980cc88c713f40044093809e1584004812f1b2607cca45853d0dee1a9435184a30d4212a423191bd219243542ae87af1d1e116c3888aa1151a024c12a85ed21a11c4629e804f0d4a1a8c86a90cb0a7a002423184fd87920f34a4842559b3237a42198dc2812b0744049cd671b0210cc6b7404f8012013c1cc80931b2214f435286a321aa29c2027c0090126522c0978d93007e41a402785531b21013e17082cf00ee013c8e891770fa9024e1c68094801313f429e8009282e32a2004c4fd106204bc6c981f3291614f437b86a50d46154c2af90d5194a36546c88d671b321ebc6728ccd211a007c3df87c10f861c5c867910d04aa01ac1968147001236846c6809309f2054c0bb44fd94f6011ca4586a50d4614f486a855310621bdc0978ca514e20f246ef8ce519c21c4427e4a718792374a418c53d14e220c4a0b8ca914e220c453dc53d0d4a1a8c86a8a7a906304bc6c9859905c20b3c41847d587961f5253dc3c9197129c62cc8a7b14e2522c8bf8d2b0aae18c28bfc12f1b260b8416782192916466c2b8917ea33704bc6c982e1059e0864031839d22ff02c4834516da5f246c2538ca7b00c6522c8bf916d2336154c1ce8a70a70b10cc546519b8c3a183c6b9854d1af545fe53d80630a7a158430c8a71282e0e72538c6f7025e32945384a7b94f645dca1383950b32466ca13938522fe04bc9ad82cf05ba34e48de548f884a0a2253dd427072a018c2cc812f1b260b8416782190c62523c30e8ca5025e364c05891bd14f612041f18a94a91f509c1c48d67079235eaa13c599025e364c256849b284e41a29c2c599025e364c256849b270a509e05883c2a70b41a423e91bca6e307446b551778d4a1a842ac85fea293156430450cb83a235ea697c6a50d3e4e12541c6a30d3e199a418c0d30431193e2f285df1062193c5414d0183a235ba659c5e30bda314237bc6f706de04bc2988d748def340437b916d196634bc6c84d01a2da1bdc3ecd0cb195a0dec6c446f780a61bda3eac3c91a011bde1b79148812b04bc8bb400b8cae1f543ec86f70e32002c04a5149825e45228bbc055229134ae2989370825f45dc097853d2916) (ReplayFast.packedGroup 6 0x1a0428d4bd388de33525c1c08b20391d8e1758763065d104e8c7841295f7079457d4b5583ca413457dd02529b2084a57cc4e10d952bce1618d1695df1c748068d5320361aaa521c3030d6d267e80487f8930b137c25b86cf0f5a1b42471d44b0ff11f66104820f05c51f2e26f86048f5b155484f903c8e6f16342ab851a8dff35f400146f985d609449f0469987ee132421f456b89ba1be22a4c4cf20a213a2294c03922ca0d5429c86ba8953163c213c08107510b5e17b920a84b30da428a83a88313062475683cb1f4506261e483cd1d3d061602a8548830700c47b240cd899a1bfa000c1830ac2002406681df194a00040c486a11309033600081832232096406980cd1af6359c1e48d6a819b002416b8d991ab233846d7818501990b5e00482d70006376466842d7801212b4251849b09520b5c6a383d301a233aa16bcdd90792333212cc1890a5106163df90671bcd00060c484270306000412c91190ac2002425682cf0946126c16e84a919ba444c577828709f2034c16b8cc50e6e034465e853f03f2061229fcaa9018a2662294c6a50d42452212cc18322321f620c4c183223206243ec825885af1094245425983061584004818903be32945394189884e060c0008189292e119c00482e1059e0b5c35084f901a6084c068823d0bba18a438c8af315f252944cf4189a92e182c10f91190ac2002425684a3093612a466e80d3198a15040c2cd4706e6000a04dc033069d000600081830012072c0e88d4280533a3415281b6800344640c28001095212b400484a30936351c0148bd3013619c422d8c4681370004254800909461a8c35087cb1ac100a60048431086610d46b086991a4900060c18bd300121a9435182cf09461a8416e84a90a46026c29c8f530a360a1429f855d0ad6116c3df90670002292c5d48ba3031206ac0148b830cf63482000c1830a462f4c35186a5013614e428d853f0ad61ef485e87bf20ce1a7c7a984a90946157422d864d030a1a842948259226210cc0008a6f189631243d681a728762d543f587e3a00646c212cc26f1a19026e0c18523030a2f4c00486a50d460b3c25186a105ba12a4143809b0a6a146c29f855d0ad6116c3de8c4714e631545d290bd09a606ac47187e317d610cc18b82588137002416e82cf050e2f4c04d8de104e22e9204dc00905ba0b3c14381830a4606145e98a4311c61cdc2a290f7007a1efc3de9067217a061c3f1827119c634ec02e80dd0136006a521c00905ba0b3c1438bd3174906165e98183001212b4251849b0952353429181cb2232363487b87bf20ce1f7468a8f531b8a290c8cf8185004e334c04b8afb1b792f4e0c18bd32232524c6c64bd386ee0df488c8d88948709c46e248e384e2366a3cac79511c62afc2cf8ac491c716ac2d08bae8f2b2ecc56485a317a5060e52181828e7305d4374473780121cdc6ae82731a0d1cde1388d1e8e3300246598d43199207fc6bb467d8a5e3d52334c55303b64b1a294c0091ac209bc6904183884e002416782dd0cd233bc0c1828501a634640048d511ae6070c17084ad059e128c24d869f0d4212a466c82130f2a07e46f18ac91596238c39c8145026e03d43ed8dbb1a6a13e4a508ac31bb6133427587a9201a1d5c294867c830733bc33480091aa235cc0e180091aa203440698cfb19b236a42b1802703f2373c0c187370e3249e41d58e7a99df00246a8827104de375c7a98d188cd300246a88d7303860b3c16e81df0cd20a1c6eb82711ae600246a88aef146a07ec0fc8cee8cd3002435182cf0d3e0b747a98539050a19a2677ccd9012e373a66ecd731ad60dcc6b34cc599b233441b98ccc997b33ec679837319dd32ce0048cbd1966355265ec1fb03f23372577c00905c20b3c109809715dd32ce0fe8cc496af2d5c5b485df16d92d5e2f685e3190929d66598b5694871a9435194e0884f368435286a329c6109c65e8d850a8a00246b18523084e32f41bd8db7039243dc0a087bd1a4642f406e928d2509261653a8a4329a626126dbc427197a01746c2c13b1a7d109e6db84270012358c351869f04d209c49ab8dea884f36dc6e680091ac636140e182cf0d461a7c16e8ddd0a5a109c9ab4ddd80120b3c16e828703b6294a6d0d1191b4136de6ee82cf05ae0cd46c286a3223236846db8ded0c3e0dcc5ac8c4f1822090431b863515ee170468d4ded9bba00246b18d8503860b3c16b83350d460b746db861f06e6313c5398c110c6e18d40d1922b11ce0a1a6e6d1190d46128c35084a91b9a1f2c22d4dcd9b9a3684a7294e70d323b146f654e79b9a04fc69f54e58d4a1a8c1bb94e39bba53862a9852f0a35537e07a8154a9bb0c9412e800524f60544a20935129b706bc00d532386464c8a93fc2d905960a1286fc03f1b2644bc86f4541838e07e42a04e5b813e49fa053c0a71cb5026e04d810a8e2f294c1588a688e231c5c38854d98a6e346a147c013051d535e47785a312cd53560758ff4a9a746c480287f8a9a3097472654cfa012508aa4cc313099a526277acef50f5153361e98e7ea9970f348f454c985d643eaa63c4df0d95531619386d08533174410b425984b20a62a61c31f232953062668fcaa90b0c6ca4254bf815a084aa5ec11d1b2152ee36c87c6a9730c7468b4e259e6e072471254b786461b32a53c2f125e13dce0e180029b5b))))) (q (q (q (ReplayFast.packedGroup 6 0x146e88834a70b136c453869b063a2192440c33d110d216e36f879709ba13ec25c84b51a42229c26c869b02960cec19c875509261c6c3f587312156216c3a39385101e225444082f51aa636fc99d813925763f029c2c69b06760ce43aa871b1aae205242dc80b1aae216a432c14b06760ce4249873102d11b7e45384d90dbe4e1434d814b06760ce417a87550e9a1c6c3f587291aa63a2c35590ab0c9a219409b933b02d20c44437486581d604dc99d88552126219236fc69b02960cec19c93850dbe0c4426c87550e9a1c6c3948d53026e05a236fc6df10d51e4e3c992e2a70b05c440a536d8b3240d28a7c3110a0e14043fe87291abe453c0b453578ffa48329a8c17510dd4cfe2cf8cbe99cb167c67252fb80ea4252579c0f508211e5e23f92fb1132119c26a92e30f2e1cc40a58af324594bfe0b88810a5f711fc26c879308ce2264971c33b066e047c21f52d58672052c95384d90676334a953c7290ff14a9617b90d8a527156c0c2528d82b64e4c08852858cba146a93cd135020e0c0499082070509353680490031a99423612e908ca4ef171436a9214a45b0ce419d874ca4230bd467447f18b6e146a246c47524221fc43fa848d0eee346290cc2a9055a2e72739c4b70d7536b67398daca4172f2c6388655191d412e0578309098a170c93a92990786412c253924124030e2423251cf899a133c51851c78bda3fa2816cd5708ea40b28e0c5c7206935ce19182fd098235ca6fcc1eb011133be0a28df88ec71d843bb875b20060c4c2668cef0ec546a62cf87629a93192c6a48497094e0f0c8de452783ae149a8d3c523038e159a0cec7d90339467e2cc9292a31f17b48df514989ba0db2898c3030cd932ce659907aa24f0fac891c0c52771442e16a84a50da1442603c8c9aa1ef12cc24084faa1d307fc00150d187f611ec22f50bda076504285dc4c10d7542de31a858d0c6d427e0ca91d6a113014c018853b220941c614f829b05c541461319224a03714642ea4dd780c2375a805c50f06a1050e6ef81fb02853f6e32692769ecb0c24a044f278a5a14ac3594eed884a45923e4c20d040e44f2293c03122490ae61d78527030e1f2415c4ec98622515a762c14f240a51026a1cd431d1539ee38d8e67826e1eca731c59f2539397e4c78993130e167c79386ac96ab0c940f281af0d3e0c1c5aa9205029e4db25aac3070d3e0c940f2944121022d52712c2e9214137b605691349bd704fc0a2942d1fe5378e19282d904ca2bb26d6cdad1cc502e605c91bb1bc3173c1c8910f042d1a6623486988fb300243ec4cd98dc233626eec24325f51d2600487489bb700248d44dd980123f6a6ebc009221534862598d2089331b5424c4dcf8c4e4e722b5c47b0ad512ae19484aa9897004c6254dcd89825132254c00922450eee1dd84a8830714c40c14dc58b76449a650c009194136f6180933e84374f2410d4dbb85b64b526dbc2d1280936bea4591c09b43098497f4cf58a5633d217dc31f05f5366e2709091198a31226ccc4e118921b3a6c6c3e709dd36262708d8585fa0c8c6b94d7784ca192a6b9c6d9194a52ea6b3c6d52545358e0f29108930b1b5c4c24d61860e173c8e74d5d81624a9a6acc69f2711355619482e29aa30c14a5f4d4d99be08949104c9b804e326c85d4d478bc63e3a329c7a91ad119462f08e1c8a1b194c328850c9a871c743d48bd29a3f193468f4d3b850e298c1424d35a36605a2692c4df1a4934ce26f922c9a4b1b6c6a24d23899e42aa690c4dd08f613ea68fc0eb201d346623a84ea9a2b0c04a304d0d898a42da683c4cf05e616ba11fc181047e3cea3f6c1e30fd933ee971871a99e710648a64cef8d86183c2764ceb99d607fc0fe8f3899d7397c0fd8e6699c71c1c65f4ce19dda09c47644cdd828e3b9a541c14b09b22a0a66cc4b71a8a170c9004a8b84a23ff2541c3a1234d1286378903c893316c424c86d1092a128481e82cb0b2d126616382d3207a12642cb4a77a252422252bc68715f11ce61f283da895717e4369427795060c8417b8335043e07cc0f2927b04ee1ce425582db094a51049a88285051233e40c5870d29ba15b4029806121d2328c0ba80b100ba119453b8afb14ae29e450b83e11a4e34cc1f290d094af0f8c4c3938514ad29de53b8a8b07c62bee57d8e0b02823ae257dc137027637ea576cd1b04791ce6576827706420bdc19a873915f608449524afb86421ce45768a83202a07947ff92ef2672065c01b839106a91ce60f28cd91ffe065c5768a83064249ec01b8cf925520bdc57d87390669336657680b104ee2bb4108828b0a662bec19085d1019e1f0257dcaed0642079417b917520e217cc06787fe95db2a0c0028321202a079417b901d0426065457691d7018e4c52576c2f703ca0c848ba8afb00b21ffa13bc1e515060bdc190827724325104171427781620c840f28cd91ffe0bdc541827705c61c34029818b29ba065c01a927b19f20cd481d8aed20d2471c1ce4cd9806a2a0c190927b03ca33e417b85990b1a01048ba853521a9072ea1a8e250396075470a4a8385ee0b740048285050e10b417b8cd905ba0024541828699b30b740048cd58a720a1a669c69b0e9933461878241203d333638e92f29993267c38d4cc583da513a65ec5ab0ec532ce80587f8994b1eb43674c4b8032005c9f44c498d0e) (ReplayFast.packedGroup 6 0x18da40ec4bd214e1aca25cc5b102920cec19c84b890370bf436c86b6903310048ee41158d421b4488582c7022a12c42c7903c893317c424c48158d1612aa2d8c5b110191e4e18294aa8edf07a40f38f5e8b6320543b788050b611dbe2d8876f0f2611e443d833d110e133434e942706760ce43d38755029620aa407c46f11311e4e25f846f114e22a444c87791b121e4c428480588ea224a3b7c5b110561a6c0a584cf245a1ca43b7813f1fe51e4e158886a8b6316c4406869d101620aa3bdc6e329651de64079339012e44d22d8c80d102a1e4c3bd88a7115213146c4886b0b62224c4158311099e0cec9e384eb0f521e2c09b84108b63205441585b1114613142708d8910d6133c15688610d164ad42ee8819022e445c23e887b07e21de44024819899e3fcc39687051009205e19392fc8b631b5490a8d830b62429c409c5f514ad203e26283fb0cc6041c23e842e8ef71dec44c4793901a1e4c415480d82e6227a1efc3df202605aa405c33b0672052c2678f44900b0cdc19c83eb07a91e4e26787928ef31de4277479382960ce419d869b1e891e1621683908ef71dec415477d897a36123bdc835102a1dbe0b7886a82e705cc0ba886a8dbf48841e68cde89af0e8c28d44b99732354a207d2db0afd0f86806871d1aa6347c3ab43d78dc21e8a1c3c4dd21a10e16124832e82e705cc36f887b110e0e1445483871eae349441588a711460bac34d814b06760ce496a889c870b0e141c3c4670dbe21ec0b884f910560f846908792870b05cc36f887b105605c440a83e1070e13741eb838511450fb6331839087c322644078834870f136c0a5869d06760ce43aa83870e364bca1c2c3e907090f5e44388a70dc235121c2c4d7066e0ce43be417387da05cc451436586ca0d9c287800f06a105ce0b8838509be1b6c914882d02e634841f083d708ee1e4a1ebc84307ae20921f0c6df10e62084420880d076333249794173870a1b6c36f83b1081e05cc1f0887308d621d20b9c77b070a3d5c35e881302e6202a207c3850ef6137c36d84b909f50f8623b847111190f5e1f083d687630e1426f86db0ef612cc27d438591520fb4451840f0ef60e1437087a310b6220a1c3c2eb06720cec34e814b0e9e1fd435583130e9a1ca428384ff1a2e0ac48a791470cad0e161f686df06760cdc19c838710ee2294413869d0626135c0a583e110ca1d543b7813f02760e121c3c6df06760ce41c3887f105e22ac0a5831109b205c434d83e107ae33fc3c28819108e1c943ba8dd11d1636fc1d891fb10750e1e36f869d0626205c38d84d7070e20844328171101a1dc609b8ff4870f0f8426b88170ee21dbc38d833907620ecc2cc808b02e20e1c0a4814b10090e1e34e833b06721d3c3a688030e520e1c4028dd1056246c440d881f225e20721c3ccdf017a0cdc91085dd0c6203542b08063070d205e34e833b0672217434e833b0672135c0b8875502922012407c4711131103e207869d0626205c422882509b6052c19d833902e2203c3aa88650e3604e47fa484582e21b7c42584db108a11dc406484b88ee2082422c2e902921a7419d83390eaa1c6c978440f912a20bc2078819108a1b7c23b887e881f225436f887f08ee052c44a83ed114a1b7c43f833b0672212c455869b09b20f843aa87710f120ecc2078411011619540758d1510a9212e36f86e1061235046c1482d861e0c4440e477b8ef6119c44c88351055204e43788049017226c41a882c8ef711ec23383ed0ef605c4409477b88f61dec449884b101605c440c480b8db61d1c0b8880a9097119c42248139096204a42ec14b09b61d523bdc77b10551e1e3c3841090972114447477b8ef6119c40bc1710f27217440a477b88f61e4a1f6c17110560eac40b881507da119c36f8845106a21cc23d887487db20ac1d5881707da13e426c877a906b1354971909b28451dee40a882b05d20c440a5833b066e0ce46da874d0f0a1d743bd8775065e212c1ea480b855a202a411c3e507a90f5e06283d6902f208c4388e7b102e20d47ab8818906b182c41a4e7b914e3d5c26c8e7b0d3a22a28fdc08b2536215273dc2e90622052c19d83390eaa39ec43248718296208c19d8339111213647ab888b0d3a1d3c401920c90471b7c41186df23f6167c34d82eb10e24b56188814b06760cdc19c84d907d21d3c3a687610ef60cbc30883d4a3f7052c19d8339113b13648fd482386722084411880507da339236fc6df1055220e158881e90df2114412485d9126211619d879781ea29ec97946df8dbe1e5c7ab884487af0cdc19c84d907ae05aa422c8a90f2e1b7c422885b896e13ec26e879290970ce430886170761211636f86e109b61a740a5833b06721d349ab88a28efb1df49a5483589b60cdc19c881307ca48343bec5df0ef9204638283d48f27226426d831d0d3a047c43246df90b620d436f8797114e05cc25984fb09be227408f84c70d362194188935082e71a6c0a5833b067205cc3c9888d1022355c38d84d90ea91e4e44984d502960cec19c846b19a61e4a0b9c69b097205cc27d84c709be2274437811f0622219241ac85b114e1a6c0a5833b0672136c9c2811f106a22343aa871b1aae4bfa41ac85b270a047408f885d09b61b7c3cb88a7029612cc27d92d5108a4bfc25284a30d360cec19c87550e363a2c19e884b1106)) (q (ReplayFast.packedGroup 6 0x236c6ab8a84a72711d454253638a564d8a9c4c35f0a9e1182970d11b25c14e1629792e6a707138495a5357873a14bc861535188023272992c08524754c4e09d8f14a60f07440ea8e20a5ff042c57d52fd8bde331c92852e383ce0222970cfcb0c05476e028805523b545be270916ea5b70b640f48d1505494ac620092b0a5ab462422e52d3843247ec2e85051824a4142958c6851aed4abe6069463145d43c6878842ea0b7138482d85ef2741255e23a8956a53714440cf52558a663bba8d0c39d006650a2872d1a108b53b363938cbe99df3b340a38ceea15f143c8574e239c4604fc7034fc99f924392916c32103ca0be481a91fb0f8217427e4d2291f8618547e452298c22186c7e25063829e418a777ceef042d489e0c592072039486631a90b70c1147ee10c8537042547e63ce85cca3df4df42e64a9f953e34628efc0330739467e2709228a2ff13842dc85cb25523124848515b824e0494052514fa20642c28a3c1e9255d33f617f8cfc8ab7156c2a7839c84370d3429c821a9b8b1b146e250d187f6116c02f9116a1671934678509b89824faa6e2cdc5189140de81b8ff8a10344b46cd481589c22052809c479295d40064e489ef091a27da7fdc0331d2522ae0a79312814b22ac052801a9f9707a410c4d558d4207946aa4f4b8432085c01d90da9d674aa467c4e918b264e0a6e5cdcb24322f9a73dc8991421372e90c8dca9ccf049c092801a9b970ac45c54db5855a30326cfc2ad167d36165ce8c3b0caa308214ac313052a1e9a6a0c49722b534ee16c90b28b9b17342dd851a915722ac00d4d1f8d1a3456342851a99ff00249694bb5855a0ac45c7448d81ee12325cccfc11e3204f471f4b8584b212c2594d2571b8922ae86d8f489153100432540b38032100c7af40a1814202ca453c47518f522961588bd891470ac44eb489f8752146428a8690913b360c7b285c50de1226e8f792272645226632a89d6912b084c10b852b1d65224e7458bc2911f49fc8ef828a911b062c80e82170d5e481a445d129196d044600b800f0221222672687a6910f05340f2928d01be3562441c47518d122069d48c7e90ff0b9c85040b38166006a43ec263003521ee072930690ef172c2dc851a90eb1f641434873a27a1924992487192be193c476486f8dba48a237dc6fb0f3521b627690370f4921ae38e900090cf1c9c3fc486585622f0a3edc6570fb61e623cec6a32101143633f879d0f31001e003850c8b5b001c2d646fd800e1bf2006c00700191e6e003879a8f6b001c3da4799800e1e6237dc0070df51426003850890c70ab45ff486190ba286a42cc4d910b121763fc8b6a90b703cc07a8bb490b30c5408e885581ea5172429cfb71f7214ac207485181160eca425c33d091121265878d2f18b5211e19e8489281d211617785ae90872f04745895e908324a47458b84907704742a44835822e19c4a618b28905f04745ff482da6ce1e9a415d4212985209e80192b0904b13148bf473989b2178c06287f920261ce2410c2ff0316097469d480f862609247fd8fca901b0c4c405c2e7236209047fd4805819a467c8f447ad87c61d8e2f692e08e9f1844970473187d6177c97045b187d651fa285c049017e13fe38e900d09fd141e18c83eb0a0b03149db4501862209049f987f889ff001c17a8d5302b2431406c80251d2112e66ad833889271c6c3f594a3197d11b63b1930086774f3c6b443398e521ff46af933b057b19c408b94c282e70c7ca6841158e361e9c3f58dbf257613b2003c82b0b6220342678115057a001c40584eb0d360b0c3d387a9278e402438e811702e621b408f8e8b2156226c4298863066f1a2ca614007900a0454003869b114d001e08a85b102920ce419d880d099e1d3c3fa8337000e19343ab88a6866f2034267811501d612e445340078b6220342678339067605242498731022a001c17482ed05ea21b442990932156218a003c4670b62052419c833b101a133c3a787f5022a001c2cc8cbf066e222419e8f4b10fa0fec236889a866f16c40a4880d099e48b4005c7a9284d001e2d8880d099e0ce419d814909261c940ac808b08ce503c91687a90e9e1fd4204811520fe001c65f94271111001e2d8880d099e0ce419d814909261c940ac922d0f5213b408a83af1112001c433800b062a21648498e8b1091002e2d8880d099e0ce419d814909261c943d9813910c9001e2d8814906720cec40684cf0e9e1fd43ab922d0f5213b4249872502b20ebc3d987090a16141c003850109fe141400593e0857b045440684cf104216c40a4833b067222ac34d82f50972124c3a7922d101603ac39287f50f52119c0ac87570d5a13b404592bb0c9a10342cc888b23f2225208ac80d099e16c408a880b09d60b0c15e87a9278e1c747334115901e0cdc1fd84bd08ce209c41284e1105a14d441786b70cb21eb457c8a5702291eb63d6873708b520be27082c7059a1b4492b8d98905b13841fd84bd0d3e1acc81e865f058e0b346cc92550da105ce19685b102a605cc0bb4337866e209e2d8815302e6522443586d910490cde4068173066e20144058dcb1b3e0e242454825904222a2402c8051019203e412880f10192096406880b058650ac44c4821901a13342d8833b0672494c3d4869d02923d1423c880510f6509c440400b84e6528c005481f8aee) (q (ReplayFast.packedGroup 6 0x168c4d6462189de1eac3e8831928c620cc60488950c42089431248958b3e168c56c483d91f237445554795920e52bc598933f1659086e0c7821b0b0e139424584ef0f521c747db8f6f03a24e7210dc6fb09ca122c27787a72012063c37483230f2a0be410d883d0bb6043c7de8ed904e61fe44eb46cf89c24e0c3698cc70d9d20f60c5883d243a513428793bd0ba233c241ec4e127061b4c36792c3019e225210dc4e50916086c08789071db203d4a578b268f2b1394245818f27f2176c08785d71f723ef476c82730f290e6ea578dd11551063e1f1839b107a063ca50d413238e504241ec3e310791f8e27787e30f4d20f637d94dd073613bc3d487730dc60bf4a7584bd294240f2404c809295e20f2a75c4e509163f0253ad41128260c6c7f4847914e9436e143859900821f620ccd20510ee086410b81e921b6066428d5233863248caa70c9311ba22b6a96ad2d508b50af627787a72006402448289bf05ae52bc99d8d5f057a2cb2a6ec18f07c62d0aa32c7f9118d31de23a8c76a88b15c431a539f935e374446353999382521451451dd899a13b43d4871d1f9e52144cb833b11613f3e4d48dd111812ae65bc89c51572242c267833a87370f8c1cd49b9a49647721cdc18f0df64e645a1816f073611d426584ed0f4e1ea4804871d13721f8c5b289070f463a2c59749b996fa1fe4518439b8df605bc0c784ef1f821e9c3d4847d20061c741cd89b90bba0e5431a49b9a3d2488415b831b11624bc44dc439b89de1ea438e87a7208240247e0816f1eee0f6c1cd85dd044a18d4754857d28890f6e336890b296652bc599439b9f9e0f6c3fc80bd118e2854a6f8559011648641cd80d4a733063c37d86e31687132c27687a72012400c9ca8b43273227049108b7ca733521439c8a30a72b28a43fc8b769687178c5a192fb9af22df277ac4cb284d2d0e2ef89c48d9f3eec7b782251d4919b65a1946313890b5e4df94631679063e1f186fb09c21df40c786d909ca122c9e18fc0831f1bec27086d906461b3c34087c70aaa3bd427086d906461b3c3408d89093a1f1c2aa877d05fa1a7c0c7911b0a221654a32866d05c609e413d82d69deb3664926881e8a6f04dc77a419d8a6e06723e4c0090f91366636e8d9887b70f8c1ed52298c3a48a267fc27d19fd34ee17f8d3a8b63132c2d8527985b249e2952c31f25494226173856e83af075c84452b585364e52822c3072089375e6678dd68b5b14942d6528f85fe537293bc30f062226da57cc30f06260c444e247a181d64c7a37dcaf90f421bec891c3e718811e8657c87a10df63fc45038b5f0ff240243ad94ab056a0ac45d88aff14fa15f497d4c19818a20ca35ac6d509320c0c3ef924b092e1ad42de924d1892477257cc3e30df5267e4fb946317d11f7e181924b0d6d1e8637d83e318351dc61f583e318311d8e26784e90cff267c3d345a98a8e1a743b9814b074217943a6863f0cfe1f7c8f985a90f691bee57c8763273e1bec3b887a105622d7c59784cf22462dec4368ab4a247133c27687a9201a02b45bd93910b320ad49558a488f4326dc4e289c3099a13b443687a9132e40340569391056216644d882b5255625f23b8c9c1099e0c4427687a70f52402438e81690ee2241a37dd39f0ec60ac4597876316be422c3bc86fb0ec6133c27687a90f161dcc5b284750f411bee3b189c0811f1d5c31d8dbf197e023c046859b0b4a1bea3d0d1f30f4216640458f651a1a193407584168ec753843b19122a147428c4c85123a9c22be48918a309b2b22740568d951a193fde82880a695f34e7c57c84cf06223fdc27687a7201205a408b8d2905622cfc40b8b2e9fef4e7c8918af8997b0ab45f74af9940e27049cf8af91fee26ac65e8a2e9fef0ad451789911fee428e17587a9201a4e44355928f114532f61878cbc95f34e7c93b830f13560b9c12084cb2145295e24c86d515f2295c9cc5277a73e1384272830724ee539c95a82b5114653644c854e9849228a2a73c2ad13d153965f487a515994e7ea708b4e94af295c163939f02ed51ee0a6832709c24ad4350825d0ab251eaa70c4cb29c213b2a71c8b71d162722a70c7a720121fe44fa54d9831606aca265277a4ee05daa68c977164234bc63354bf88ea256265ec241197952ee1568ad6a9630ab460454ab861e0904988479b855a24c2381c7030f35529618186610d6952862cc91f2a927168ca4951c78636471aa4bd20504313d9e7b391b0a927090c3114b4596a22ab45a284cb10d94fde1d393f6807749846864037834200ec01b8d0ca917177ca58486ba01a21aa2a8c55108b500c617c825d254a4a5486d81271a3e4652016c031005e49fc016546185ea16ba79dc1cd1e75478e019835490d7478c435529b85f2138444d92b50d16156493681bb289a180ca61800f2535513e2f08fe2a89b48743014fcb8a3621dc7e541d383a607147ae4d998be23662a25c61b1f9950d62f18c96a85b2ddc2f68c96a8532f64a578976a82311e45ac5409a71216021edc4cb07b55016299828c9b330c8c6cc53f388ea316290ec1e9243948ce272925108b6045c2338548946f42ac59f418f8c0a28dc91940b783ca02dc0f2818f034a44b49be80a49ebf1384362846493bf277c8f346b18d6216e47af53cf80ae41529dcc1451bf536c63508db0a74311d45fa539d9546) (ReplayFast.packedGroup 6 0x319c27086dd1a5a3664503826d0b7a31922e0c08f0b822d7a336cb251d1623fa2e0c7630b820bcc37d808f18ce138436e8d2d1b32281c3fc931704d9170637d808f0b8219b45b08aaf09961b8c412919b136e23fc5ae84751a32518c3d48b370e3a52cc7458b248cdb1bec04785c10cda319c27086dd1a5a17d46cc88050fc609b613683e70c6e15dc62048058a2616f42da8b008b83023c5af87630df6023c40288091416268427086dd1a5a36642e0881e90131d8c37d808f0ff2319c39484e102de1b746968d99201a15dc31b85990b8232fc4744805900a448c136480594161f8e94b89a08ec7023c33646cf8bda0f9c7f4466da9a6281a047c3e3011d189636e87468a0b132c275439b88ea2c1a0c7ca330f4a26ba0c1c47516c9023e37d816f0306023c0c78a29145e230c2cf84cb24210e4e99f88c285f72aa441e90c514510b5e5968e8b1209060e13684cf09da1e9c804808f03060bec23384cf09da1e9c5a184e127061a2c2ee82bda08240240a583a107aa0d5c22d846107ea045c3aa82c302d1060e13684cf09da1ea480687a72012023c0c786fb030605bc0cdc853099e42ac16b933f11f1060e37d818f011e09b40c184cf09da1ea4806819b02de1a2c9c186fb0f2a3ef4367419b8d16530c0b78794830713943748b7d02de52cc15e408f8336063c37d8183011e27020c1c6fb031e066c0478183238e4eec51884e11a5a0d0c6cc41838ec61bea047c26d099e13b43d39009011e2df436e874705f5023e047846704da133c27687a72006402499d8d5f022e19c4230818305f7133c51b418382de1e9c80190092676045c91085dd0f521c744838dd1030618d41c98b9883070c7c8018d5f0ce2402499d811706662bd417d8ab4811f09b40c18b7d02de1b743a3808e830709b441f84cf09da1e9c8018d5f0ce2402499d811719be02f418e826d0f52530c0b7871d120e0e6c17a8dbf0436409c402808b030603521edc47916b50af626784ed0f52403415e83db073624221edd33f108a23da0cdc19b14ea066ca08826d863214120cdc26d0df6066c0c786250fc605bc4e0808f8cda0bdc429808f25ee0f6a336c8090cda2702404c16f120e4a5c10d466d901219b23f1c6fb03361d8e0c787630fc62c9c17b92f714612cc62e09168964f1d8c3f184ef0f524034518816f252e1f1e55487a51355189627787a904da1bec0c794b302de18943a384ef0f4e400c3b191b1146109b60cd86fb0dba528413686fb0336063c59389c10df605bc37d818f033609b43f18b2716620bdc27787a90e3a1b743e34b318dba50a2593c6dd0ec619b43b1883f90a605bc047c4ef0f4e402499d8cdf00920c748f48d050a8e1ea4806871d28c6046441f808f11f120260b7880890a7518c5a0480989de1e9c804933b19be012418e91e91a0a151c3d4900d0e3a241c4048119011e0e6a136c6fb03361b7413684672822504c266831b1a0613b433887a710a629d623c89fe90a7402499d87ab822e4464230426d8f561bec0cd826d0dba1f8c518483d85ea331a136c7630f55096e27787a90e3a1e9c17a8d5328be1d4c06c863b04da096a17dc2a505b2098c13281ab03520bea3e3d39f118e21ac51947ab8df6066c36e816f16fa270427787a90f4e1bec18f818f1c9a0974312c90704360e6c8349026873752bc59842fb8b6a525a10dc4ef0f521c741cd419b8df6066c10d8467278629d41fd83230e8e416a10dc6fb05f613840cd87c70bba0c8c0b7821b031e189419a46e78a460dec373462589de1ea480682f705f21e543d5862485f71bec0c7819b02de0bec10d84ef0f4e40243fc84ef0f52403438e879528c60bdc41e88f910d62d0217dc4ef0f5240349cc88c714664cfc516422380ba04a210dc4ef0f521c743d386fb063e1d1c7a682fb29660b2417c81bf1c9a50a20dfd1dd273d066e0cd818f09ca1ba4270846727861bec0df86c521a20fec111845a837f0fec37483232706416a0cdc6fb02de066c0df821b031e1bec27286e907f6226c27286e90d8a177427787a9201a1b3c3ca84e125362bd491986248d9f0c8c8ca86218ab249b22ebc993115a4cfc4c7419b89ca063c37486fb037e4e0c44d41098cca04240cd41bf8df6086c1fd818f037e175c27286e9064644648b78f5e8baf1bec272818f0dd2086c0df85d70d8a177442983fb09c244647af9233024e049431282f9240a156497045d787f60c8c88c8fce837f175c272818f0dd21bec19184e10da6214c367844d0d0e4e0c87181bf002e003c97f45d789ca063c37486fb0646138436988530d9e1134343938304360bdc7f78cf500da01c4593801b0bae4fdc62481932586158431048538df6086c1fd84ef0f524034272818f0dd20c8c3ca911910a63f3e7af916f1f7b0bdca6c812704ba06ac3018595203205449f1804490a71bec272818f0dd20c8c27787a9201a1e5417b821b09c24e0c369868710a611347f78fbd19eb4bf467a4fbda70613bc3d4871d00da2c9c41e9463138133d60df80d5285e425467a858890a7214c7b74cc785de22ca3d5c4ef0f561f44a318c0929262b5a593c18b240a4aac92a922690a713849c18fbb05ae184430a885295532764a5788c48c4b13bc3d587d10f521c747e79493133252bc457462189de1eac3e887a90e3a18847e788950c4a090c4d548958b3e)))) (q (q (ReplayFast.packedGroup 6 0x21c26787a7201242ac60487b10e12036c43e94ad15ae1ea480684cf0f4e40248558c092936023c272830503ca02b46a89025001230342628dcb16b64bb444e4887910e031c06493ac910f493c0d293ac90fb036c0438771899e1e9c80490ab17cd021e0438a368e7f092c5284087811e2e64267808706221e9c804816b017a3acc19285a9029a036c272873f0d3e0c2443e825d0f9a0b8c3b886f104624e0a43ec08f173216a43d38087099e0c44804816b017a3acc3d8870905622b1ca2c8bd08e7f133c18887a7201205ac05e8eb30f52403427286f30e8e4d9c7c5408797321cfc06d85a9010d0af643e82bc810f133c04394268ee3131490a87af0fbd021e04787a9010e0af43b88773186a2b9c2d191f2857b0c2434f8325029a02b400288871a19021e3b884e5011e1e9c9b390410612131434f8325099e05341fd83a1187a138434593831b6217742fd83a9057a0f54043847d06ae0b8c14d925090fb0c940a681e516aa35646b280c7019221f2452c30503ca02b46b28d51204a068c8f2473f8b52036c27286f30e8e28dc3d38c3d011e417c26787711af230dc4368ae48b532e6406d808f09ca340c39f85a90bf2295a2d4ccf5099e2294a1384cf0f4e1ea480490ab181e402426790ab200610c49108d5f099e16a2452c4cf284e1e9c9b388a510bf1a7c0a68309064a097417181eb0f9a06c40d7924b24c2480a39fcd03099e2e64047885f102a509c2fc8311099e1e9c3d49009201a42ac7f9816b0562045c05e920f17163f3c1f1873f0f4a303242fcd03099e2e640478d3510be509c3d390092156303a42fc08f1732340c26794271a6a133c21887a70f52402480190ab2442357c7de85a987c6217c2d48ad69f9f44d47f780a7034a06cc6db93209f7b1e9c80484cf21561ea480691f50b324e446064d358622133c69a94270f4e1ea4804900d02d602f47598f8b99321e945904eb3864a053418281e5015a47d43ce91fb15d934d6267936711ed340e2678b9901b6023c68184e1233e12ac40a86d50d021a1c51b87a70f52402480690ab29ca16d48fa4d0381b6340c61e4d07864a493c0d7904e9a07023c26780db146e1e9c80490ab26ce2f9a67ac0ad2089331e19284bf26f60b2c0f581af209e3fdc0b04b9981b6422a5c7d05f0e352d766e88b1896b70c1c19481e524f62d6c24e8041288216640548fff0d7633e40cb865b22592d6e19481e522fe44bc7ff80a9032e3aca5a1c9f724622672337c717056619ba06dc16f01b52d069af8980966f26ac2d18f8a965b11d45dc4b2788ea31e2592c7a70f52402438e90ab1d16374455d4b019d16374456448458e3a26da41fc7a70f52402438e90ab29c12016267883f07c613a239fc39b1009194e7458dd1158d036e06d808f108a194c461873f09962c0239fcb25145e1cfc5184b25964a28a44f483ef29152c9626686a9160328a419d89aa955f28ac19d89ac8d530c8417c81e504ee28bc5aa80c701923b146ac826300364814109818d13ae0acc4c84653908a036c32986a9155e25d4a248976955f25bc49683ef29791aa62678845011e28dc3d3900921564d9c6bc8c088ca7211406d808f155e194c5938b25099e1aa458084e10efa37441cd946315ad2c9e2678b2528922c8419d8c96964b133c55fcb1f06763252329c08f157e194c592811d1fe23642592cc0f0e7f1b6439f4b01899e1c6c38e90090f5242ac6b48c088ca7023c329827717ad194e2678e8b0e3a194c64a4abf83ca0be41908277157e06665aa80c91d8a35643ce82630362066255fc4cf192a2f5ca0b8d68955f133c1908a370f4e1ea4804900326f61c74855933b1abe07947458dd1022e19c455794c31af22b52557cd79158928de2679426908b21144618845011e096c4bb84cf108a036ca13808f099e0c843d3900926f642ac1658a37141624ba51bc82d011d2116047825b108a28c42668853284e1ea438e8dd1135526de7458dd11331214e26694270f521c74745827713ad2116047825b01b6133c4228853284e1e9c3d490090e3a42aca708dd110761dec5914853811e036c12d8845099e0c844db900926f6214c85582cb284e1ea438e8dd115b2282e3719354936f133c47bc7a7284d214e9b3808e908b133c19081e5284e1e9c9bd883f8f521c74745883f04ee18f241fc83f04ee2f6a41fcb55019e411208ac2f5022920ee7458dd11595209608e83151a6918f63d387a920121c748558e8b171d036e047863d01b6209441d896f1186341c478483b9a5e207c26789aa904b1a8417c81e509963fc427687a70f524024815896f1186167c42290ab0082246c952892c903f34bc17a85af163118f604780db04b7138443740db811e0c84218881f29a213341f180db10da40b447840db899a1a6c1d083e3284e21b43d387a911e226ac80490030e3a4034929814905ea0a5c18e937b2676357c3d987570c7a036c1fc81e10272096a40fc4cb05f20c84a1381e50f4e1ea4815897726f6230a404c8ab0035201641d8ad68e7f0c8c92f46a9981e201459042039ba20244101420585e616ac34d8dd101221c6c39086a90ea61cfc1024805a69a42aa3f1c71d294d1d8e7458abe8df740e4a53426d98ce410c3a38bee811f023c5af808f04da281c2838c608b830bdc0b7825d1ab622e2136c08f16be1bec04785c10ec6) (ReplayFast.packedGroup 6 0x1aa441d939f28560adc97887b310a62c2a354c46f09d61e9c8048b5515421aa241acbd504ee2c720dfca1f067611bc27587a90e3a20d41f78843157202fc0df4843943e0cec23784eb0f52403441a933f0e3a3a2c6e882f9108627145998b2528560adc97887b316ce214e07586632405210e05f8a30906b28b405f8b788677287c64289651ad20cec3d48b110e3a3a2c5e3827702350f56003808709ca0f540bb47ff97362b9417f8b55205630da1eac3d5099a11bc27587a90f4e4104801865314520fbc16043d5899a0f544af88bd07de35a4a4287a712024024855936712510f5626683d50ffe42741f78d69290a0cec3d3900916d6286c68790ab15a10f5626683d5106a35a419d87a9105a269438e827710a520d62668a19105a10e684e84ea87ab13341ea83ef1ad252143d387a91376402438e946f26763a2c41a43d594322da484e84cd09d64f9ca2187a9022e19c438e94c310850b0634e83a10bbe1afc8f383d508720b043a64b2597b62dfc13b8b22907b20f48624115941604748558d9120120fbc641811512bd1ffe50d84eb0f4e400c18e9463106648845fe8929017a17741f7948506762ce43ff8ad0941730045fe9461125126de641895f1a5e2c3247bc8bd10a73a2c4e848459a9e27a2113c06f01a9001e043800702de30a461e865313e9063e3d28b0e82731ea45928844800f001c0438139127a25dc50f818f12c211bc32984eb115e1ea480687a5044e23120c7c32103ca063c402c6531185063e45e937b11ed04e600384e502ee021c50f813917a611bc42982270f521c746e8900d100a063c41d8b23196a20fa402c2f920562014519485397a61ea438e8dd10f4e400c3298d4f10a6266c4db825d05ee52cc6ad86e3135904e60438c89010e04e4113c2fd141504e61138a1f02720be450f94270f4e1ea482f902b145d21b6497886d11c91dee3298d4f1169194e18e942a800f021c4248087000e1dec50f811b0ca613945ff8a1b185242aca31872911021c7486788928ef7046c65e8bd30f4e1ea4804871d29723a2c4fa877b13ad32f66148897863e1b8c8864007810e001c424c90712c202fc4614007810e001c50f88490237046c51848498272194e5e987a72012400c6a794b913d104e65ff8a1b190e42ac8048114800f021c003813904d7089c5e987a90e3a374432993d3196a2c7a113c849190d001e0438007027304e44b2890b017e231a09cc8c3063a50ac4b04007810e287c0038139146104f643587a88273021c50f800702372df464480bf863250aa003c007017e2f4c50d40bf8f521c74745802b945e34ac4eb4007997a0c74a15869d02922dac6148897190e249408a82f50ffa1ca43d483391abe488499d816b09d62f0c44985470bce046408d80bf044e04f409c87210e4a1d4c08187f704d6001c95d802b0df932f618e942b09da1ea4492c71d112634ac64348858bda2702249c75b09264c422d6c63b0b5a4dfa14bc1eb059612fc0b08d070192413a136c5df1c39023e3a388150de5021e4428087197a221414b8087011e09b44928c671a060ac45d84925811e0a5c1368deb057a22140438aff21123182136cdeb1fe2021c13684e50de61d1c6338925011d37ae14b8087011e16d440a8c6715fe22141898087011e281c9b3875b2622092c0d18a7c924b1334276882d140d22161368087183514de26783111bd613ac29b93c68cf30ab44924297a11609b60b7826d052e3fc2136c679010e281c0438297011e133c27687a70f524024855900d0e3a31841368fe90c9e09dc57f4679852e021c5038d7918c10a5e0b782968b830c74a658832852f021c14b808f04b6319a14bc6790b82023c04382970642281c5f7888528c6433c9f94885929a3fa45d88bef05da4cf233cc679296617040438ff68cf31b8c2e0808f010e3ffc14bc321140e407c7e78fe904d22bfc63282f3110a25345f794a7052e04743f59101197e50ec33c86750a4a16743ed501f929a4d946324fff8dc63fdc17b825d129a319425c8a069fef281c7f48fcf8e361b7e80490030dbd273645c8e8b13991706043808f04b61704633916b1f9d3fa64a68e8b17611d8e3b188e89f9f133427687a720123fa426684ed0f5240343d3900320120c847fb869d08620a447e78a0702960c749bd8cdf2442357c0f085e90bca0f443a68c650c7e0bcc35687530b4e05f42864ff7899a0c840f284ed0f4e4dec50345c182de021c047825b18ce133427687a7201217047f4ca0721562fba2e0c4cd0dc613b43d4871d0f4e3fa43d487a726ce17045044fe9929a3a2c9b389cc9f9f1e9c9b389a08407168c12782029f7b168c61b4abf899621b455f89749f174cfc5cf4d5987ea1d520c8c19103bd35462c785d49a6b01d406a42bf8bba4e0a101c2e7203e0afc1014d03861205349c18231203133d64d485ab14552e66804933b022e4a825adc32521b117de2fb9444820b0c1405690250ba20c140f280ad23f5036e0f28d50810f036c082808729cd04160828ef494af068c4bd4a518346264251bc1a3132516d6192814d060a079405690250f3a06c42da410581b61ea480680871732023c082885f114522761898a30820b04144d5887d8f4a28ba082c305015a40942cc9391145d036e06d808713e903fe08280ff0b53031c064801a810f133ca1385a91732)) (q (ReplayFast.packedGroup 6 0xaee05691350cae11bc17d82bb07ee132404384e5090a1bcc6e3879485770bec05691350cae0fdc80684c9000e1aa410b85990d5a0aec3cac3a119a51aa619382ff04ba053494a80ad166244a489a85a50d420b8c0f38195232a49b40da85170cce4fa233fcb49015a44d44f893af0de919de015908a8caf27bc05f8b4685f72d4405f89f6805705bc16b82fb000e021c9b88d970cae212423784c909d61ea4134802a8caf11bc26484eb0f5250ac05f82b70cae24242d789048caf0bfc4358b7a85f7001c0b793711dea021c3d4892512c10b5e16b82fb02de195c264846f09d61e9c80482bd1d66229405e8f332001195e0438b97057a30ac452848d18390bee16b8007010e0bec33b846f099213ac3d4871d0f4e402432b80bd1e66538a32bd00d0e3a07940f98b5522ee1aa44878f8b0ffd0bee16b80870cae001c9b8846f099213ac3d4900d0f4e402417c92f705f63ccc05e922d035e481476282631aa90bee1f182fa85af021c16b816f0e8a19fa3bdc0bf13e919fe0b7867e85af1dec16b84c908de13ac3d4871d127a3a2c5ce42d7899211bc27587a9201a1c74003808726e21e6417c846f25ee0b5c05f82fb07de275216bc2d707de1e523ccce8b10911dee04386568e8b27d405f8b4e8cff2d244f884cf0cfe509a37ac0c527611aa6745893b26f224fa33bc937172e4e9c1f194ae8ce7230474589d48caf3bd43d4871d11262582172c1eb16b5058625f885102c1002e17382e51595001e0058007010e3224264846f09d61e9c80494231461171612e818b050a4c3474245a5815a062c80e927f03ce06a4930411b8dea2ad2005c0070b8a11bc7bf867b0ca627a435480070016171408d846f1a6e1ec438487a9201a194c18985a529564c443d2824b0cae217c4e04657946e270a2d2c00b0b8a194c4d5411b88de34dc3d4871d1efe19ec08d94bb1ba224b2129c2d905960a2208dc46f1a6e1ec438487a90e3a0c4c129811b295651649888dd1120a092c0d188d8823719dc2d28731023516962378d370f4e400ca608b1884a711bc69b87b10e121ea438e831304a652ac9888dd10496236c0d1890684a7182c3d68677023711bc69b87b10e120c4c329826911e60cbc15a82530e8a1f5c52b88f308de34dc3d4900d1efe19cc55b88e1256e1ab408d85a50cad1bd60d18a3c8cef0c0c2378d370f521c74478811b1fea214c58345d78dea1e622e2c007010e218c00380870f5a2dac15a859b83462a3a005c6a9000e0c4c043800b0b36218c23786531efe34dc8f4867b0f4e400c2eb85c518120ad4a6082ff015a26cc4c0818b20d917162e291f51109175e431846f1efe19ec69b87a90e3a1e9c80186530bae0ad459f81e50ef626041748b8302b1175e2378f7f0cf634dc3d485d70f4e400c19694c10ced175e9ff892d02362fd22cdc00b0d3e1aa400380870bae11bc3298d370f4e400c2cd8807029a001451494c11381201e2eb846f1a6e1ea43d39003065a201ca60846f0d3e139437887a3090a3724002890702362d92403c46f1a6e1ea4196867789ca1bc44b787a3023631ca2cdc46f062647a4329869f0b36053400288848b3717149ff846f1a6e1ea47bf86710b360ad446d811b1509175e2eb869f106a201c12e84cd056a19dc40187771ad2220c54686631d0920d634f8d370f4e400c33b8807856a201c0d18b6a900f4a3c5224677a98232022ebc32d09ca4ffc2e288811efe19c46ca859b056a2a3a2dac69f251d166e0c592ab19fa347405490b12329002e3548007010e002c2cd84cd0b6a11bc3298f7f0cf6175c4f545b58b6a02b489a84cd0bae30049f794631439175e17585af296116d626682ad1415166e35480070016021c2cd846f0ca6175c05685b5145d175e33b846f1a6e1ea4806871d0ca6097417f8807056a175c0c581a3050a5354484480788de34dc3d390032982325233bc46f1a6e1ea480684cd05d616bc06692b7056a1664326941f19e223622cdc4cd0b3602b489a867705d616bc44185b48cef1cc464145b59a6e1ea48068f7f0ce216d22cdc4cd056a20d43d48d371ad24272005c6a9000e021c005859b08de3dfc33d86530cee34dc3d4900d056a303405692b70c9a489c4c04677856a11bc69b87a91efe19ec606900d05d64adc356864d0b3233c4a0f88ce8b37002c2378d370f5240347bf86770ce619c4329859b015a28bc2dac2ff05d64adc356864d0b32480c62582191e960b4c02e91948b37097469b87b10e121ea438e860b0f5a0ad42da900d05fe07cc1759301256e1ab443582530c9a166c2d287451d0a201c3da45b585fe25d455182e91fea05640c580eb01164b62005c8630f5a133415a85b5106a002a2dac5b516d520d6806871d04ba0bfc41a818b050e0a1432680eb256e3fd44b1483585fe2a4443588d48d53001c04382b110ca18f632989d689cf0ebc6f743d5a9860a3c02e90ef263d046e3c5846f07ee2bca003c11b000e0cee0b78c3c858327c4a5e8be0800f0cec0038087099a0f541f7863d08de139c3d387a920064104160463d9af227c21eac9f30ca6309a19dc16f023506fe59c90ab1375046e00383d5187a021c4bb8a1f067611bc27587a90e3a06fc08d863d04ee20fc9cf463d8f521c74745863d13b506fe50f833b08de13ac3d4871d1d16374480681bf043e20d499f8b2505fa) (q (ReplayFast.packedGroup 6 0x1dce259842e8ee30bd45774763a5ca18ca3a2d34101c11c5e0c5901d244e298c93f46a986261c6c38e8d4d252119fe8948d4a8cf7196c9264677a792423c31b467399923742336c5a3012237447d683b48caf07a492545bda2521b4a146c25d051916be120918e8b374bbc9a9452d8776035224ac3070b9614b435d444185d2136c4074439801e032a104c20924fd0fbe77782d9280904e608b8386800f021c003813918b611bc5f79463140d0eb636a84990fbe143c1d64139800e281c00380870272316ca158311183504e60b7813887271a0c894924d294904e61c984e5027205dc15d86d9296504e61c982bb000e04e448982b112660f8e17e86d91e990eb62fa8a768273001c043813907c62f4c3d387a920121c7474583ac87c7305429b8a0082730e4c15d83270d42001c04386d905fa04e462d8bd30f4e1ea4804871d139a3a2ca1580bf1e660adc33680bd25e22eac3be84bd094a206c90986590cbe2d546f187af235d04e61c982bb000e021c09c8a0718b62f4c05f87a90e3a19b21c9c39321150eb65c9942313990e4e04380070576316c5e987a9201a0e4c12e83ad07c6253c45c864f017e23a413b88fe87c7097417b8bd30f52001c6ad8c64875b0bdc5e987a9075a356c4a588b90dba4d5405f88fe875b318c50486dd26aa02fc5b04393810e001c15d8c5b17a61ea4806871d0f4e40244e6942b017e3ccc15b866d017a50641c983ad1d1605645d9808b0c9e1ab49b68762875b001c4a64393929a3a2c5d742fb88de0c5c33d8d0485af12f4331934485770aec0038c670ca6281a15dc087000e316a10dc035287100ae01594df075a1e1a015c71b00561c7a0dfc2a917c10586090811f13b904e617e886f092a0aea015c78d029248d2003c161027200ac0038087037e132423784eb0f4e1ea43d890090ee61c24a11821b061213140a686a1135652ac15689c113d20aec5148b371146022c5ad8d0d03d60af60d792608437021c0158161027206fc264846f09d61e9c8049423056a264445185a529cd06fe0df821a8577126436a888b0b7a40f210dcb0f14360b9c1f182ad29022ffc120824b0b362daa0dfc4cb284e1e9c8048a1b1a52217415e8bfe827300ac0438139037e132423784eb0f4e1ea4804900d284621f20dfc4cb037e321a09cc1390056021ca1e8b0f099213ac3d39009284626aa09cc21b005611bc26484eb0f4e4024a118139145d086e0b0802b010e0ad41588863151e16945e1418f8bea146a0b0c02b065a422a09cc4c908de13ac3d3900928460ad485141158ab2180a015c139031e00ac4fa8087274e132427587a7201243d45f3402b810e045409c802b02c2063c9d389f50436052ca1582c309920e847a283f71841086e12e930e831f021c09c8c2882c304e4845402b82720454015908b010e001c10d846f099213ac3d4900d031e132423784eb0f5240343b98301029a40641d083e31686052ca1580bf05862d147a281eb07ee068c0d7926102c21e9493c8c2282c3058456f421b93e22b8461584cf037f1e943fa8777284d04e60038115005604e40df821a84d70bdc7a6812c843705bc135846f099213ac3d4900d0576086c40f8aae85770aec1f18abe857750ac15b84c9163216bc58f426b9b2e001a09cc1150056001c09c81bf8db2524209cc08702de132ca1387a90e3a40345878dd10f4a258a08ac11502de04e43a28dcb173a0acc0d18716831f267ca7287a528c6267209cc11502de021c614411589ca05dc015800726e2021c0038139022a0beca1582b708de13240df826b12de16bc4ba4115822a1b640c7419b90b6245407b8952831f045417e84cb1e9a0b5a08ac2bb136e133c6b487a90e3a403408a933f10e104e60c79371099211bc27587a9201a066c09c83e310da518c10dc8af0f4a23120dfc4eb02721ea480683e30f8e518c436419b8dba132423784eb0f5240343d387912012066c2fc8cb70ce20f8c3e3811f1e6611041e982a31e55066e264846f09d61ea480683e30f8e02fc10d8906831f4dc426594270f521c74806818f022b2c044b1402b805606fc08a8393010e02b489a93af000e0fbc0cd84c909d61dc44fa43ef88720b0432b946313e90e4e01581bf022a422a160c6a1065249ec0f282ff22ee47b40638ec5240a4a249df419b85820fbc613411582de09dc0039371022a11bc26484eb0f524034339819b0f4e40249578393272919ce3398006822b001c043867326e2045450d467385fe4bda0dfc02b037e372a32bcb35017e277221cc3e3058106fe01581bf02de195c0039371000e021c21c84c908de13ac3d4871d0f4e402417d942b28c63ccc15b80bd245a022c0ac8c090b5e24ba32bc007010e10e4265816f05af0b5c3d387a920121c7442090ab11ed10e60f282f906461a842fc86dd22161b344398d54837f05bc015800726e2021c00381bf252e066c17dc46f099213ac3d4900d0e3a19cc1f7883d1551066e23784c909d61ea480687a7201202fc0cd41bf82de06fc77a42d79ad210e20dfc4cb037d0aee50c88bd13a21c1c15d4115899e045215dc83d143906fe3d387a920121c740df87f911ed00ae00386a109ca0b5c0158277000a05340bb402b85ae021c01586770cfe132423784eb0f521e2c0a6825d05fe001c19380ad226a195c15d8d0d01d648dc32688751ec9) (ReplayFast.packedGroup 6 0x122c9e18f8091c304542ca92a48d330f3c34c44ad895a46da46ad4a71645229623c93b311470cf460846038c06155c22d489784824282449c2ad1219223e23c84ea90a30c0c4284847811603ac3268599108e0f0a446c18310fb0cf4a08487785fe21d62e3948323a218dc0f4854d0c1121ce15a88da90e334ac3d4486f867a4f62436c5bf0c6d218e2658a9e90bf07a442f86090a9a1bb431b485f8dda520a428c6630f4649d43784849a55a4fea421c5c7257d20fe9ad8d5c90174a1c72647b58d121a0c92c84d682db0c640b645e98bca17a43da47ffa236143c8194787a3661fe2371c31120f61d6c3ae900902d6142c0b444ff8b324a2a024c0c1009213fa26bd07f0692135a099c013001e04ca366c05720f2026232bce39279a0ddc715462f807a0d4221cc0110871168e039806f003504c67d18ead07963eea018c1310062168c18380b10b9e4094a548b711446534c64845b58b6a05140a38e008b6b3b940a08e448b4704c401880b10b9e4dd495592b287c720fc63f41ad81ba435a0ccc199098206b46ae818b0b9e0c1c8e881e7016240941c8878502223d4c0658d34835b1e4c0bb4199817205da018c13103320f8c0d685a300624cd22d1c30703160cd4a33911105a6196c80e85a310ed06b609883e30062066499a816f060e062c446888f015216d412f81ac8b6b22340c58e8523c2196c33081e90a36168e069929e835b043499c8663111a3a149028261035a21da1f1d33700630f8c9b88a23033204c418385b502de52cc317825d063e1e1c32b86610d5e1b8c3d2869f12d21b340ca910f00622a5c5b88247191500c618f8c8b192231c42d180f518fe342482880308d9b0c7c09882170d9a034c38d81cb1c9a2a6a3c3c3070cc6436c99c46cd8262085c04580d329be072c540465784ba424c9a090b1021a530c00b8e8c8c5f09740d591e10cae3a121c2c62f070a2dbc1228a948c5f2d2c617824714cd0f8e1f18176898b12742528ca522150f8e0cc81310b4a4aca0cccbcb109204c49ba83e3064207940cc43e390a204c49ba8307063e0f8c371833487c71e1c1f18b2b17922f3c4e992f509890f8e9ba816f0f0e1b34745871b20060f8c51089bd144e4bd48f343e3a6ea05bc3c386cd07c61e1c31743e39d161c6c801922107c61ffa3c3d37126e91b364a4896712061ce445f465fa4d62202317cb75191a1ce462f44c58f0e2eb2100c7f9049248e2098cb1304021314a2981308bab3d2400d44c5962613141008131219e1b8ca59816f0baa288c3178c028bab131410085d5072632422eac4c502620804371816f2966433c511896910c63d3c2ea4131986204c499b462f908625a2098c1312566068c5b841318c5e08042628131274a202a317c201098a04c464844998b861b5424c8d67103a0b1c2fa86cd0a9e18ba25ec4bd0d6618cc32f86590be5214e063924e8f9f22ac72d44c58f9e13144298ac2908733ec431483d9e9e4cea262c4c5040220f4a2987cf17da279417e86e3108624ac6e8871b26aa40243fc8b3a908705bc41ec7cf170e1f3c15888428f9f080444b93748403080464547a584ba4fd4973473d87f636c21f1c5df0bc62dd2100cb1314460f8c100938d0e7a300c95e872f1006479a262c2a91795080626287a504ba08040b7873d03464d9c16b871b12d2529c638473d87c63242100c4c50f4a217c0b7831f04ba0ce438e873d0402090c5b845a3a972401441e420185fa1a7c3e782f1294e168c33193390b3201041004863a94e374462b485f87c6217a3d2c7a51796068c1598a9690bf37745ba485b823e38721f1d37107c64cda429c2a915a521465e588498552300a1f1c3e3098b1314618484385522f8a262c4c5191521061a593be907f11c462644c5898a52223d2c7a51445128618184a0903f198440f483d99224b045b8483b87860d2c1d2801a904f209c2db85c92102312441ac65b1031209e260940d21f2426c33085fd1b35207e32d912d198a06c4925481382d240243ad94588fa30c443af47cf9bba240a3afc71d0eba51622eacc0321ea31fa2d1cddd16c515be2db85c92251131658984c50b4617549d294590eb64024173875f09b242ac2b78c068ebf4e94a2c875b201202bc26c816b017a37743af932d05621f3c0d7803a8f9f0b9c2b78bce8ebf0b9c2b78b748b4713142d1908918bd13169228a2306121d7c865869f098a1e943e8825d0f9d1f469c18327029a4c723e7d38304ca098c8968dcd20f91e966ee8b708ebf168c62e46238b92426a2ead089144d168e511924519162c4c19683ab0b461e9426c86f10622080ca2c875b201205ac2ea87cf12d9175605e8325242a360c29987c10ba9168e645831110262c4c9c185dd0b46093ca2c875f0fa20f9431148139626131618894590eb6402468b8c7e806f0c242629217006d1ad616883ad85b2098457643938daa204c35a413189321b541d681310d120e4a40dc6af2609201e4138b988f9f535c477824f0f9d1ffe51094d316dd1f5e2f082491f1d1f1e18381e5042a409419486a124f6065c67c85fd0bf64aa424e93ea8f5b0f948f94621864e465431086d28f4b1ce45b84199860e06621c2c2510492291a0bec311070905ee0bd817d0ea51e66268922e8f0f17841d083e50f0d1e5618189848f0f03148c9477d89b6052c34e8d591ae1)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x133c27587a90e3a518c5fb8ad9294e24ba301c603018a4ec4043881710eb0cf4a699412902f534c4534603810e05bc43b80b12882031443a84e1010e0c6417b883308ce205c1fd84bb1652180a40bc4cf063205ac39488330a0e205a43ac08709c20c6443a83fb09762ca430184671831180e1fd84e106923124301932292270fac4b84875810e13846b9887490ef021c2708d73063221dc1fd84bb1226252c06284cf02d620cc39484670ee223c24a5c913010e13846b9887709760fec0628319099e05ac419872908ce40343b8864f12dd244e04384e11ae6244c2838b1a9227021c2708d731bba325243bc31910ea21dc1cd8c1890ef031417981e30d360c64267814b05ee05ac4198729058a377412b8d5b12ad21d618c80c510d720cc9db83eb0ef11dde3bb88c088e7091423981728df74eec277c33d14e911ce043847328a605bc6cb8a31145e230c2668a9f14220cf453a88851fc511ce51484730df6217c04382f710ea28bc19e8a7507d613bc3d4886b135521d6239885f145e218e4318a1090bf05bc46146fb88e628a42d88a2e8bab16c47fc86fb142511ce5148473010e13046c485d507da0faca4289ae8bab4eec280d44f146111ce04384c11b1205bc514808708e60cf499c8a750b3223fa239c4cb277611cc178944f09d6509450a44738996231c1f58f66881b193c4c94245848a001a141c5ef25a90916141885f08e605cc28085d510ea0914267885d20121e9c19e84ed07ce311a122cc870ff232cc20682450b8e02c49558a8e90eb0c6427291f1110230622eac4e50606359c0cc894a8a030a0c6144393a35a18d2141c5d510be11cc0b984e507260a0c376887712261394376830123e221d4280428382e611cc42f82830ba9103647984cf0e52402438e900d0eb61e9ca558b1f256e23c42068b0685070a0c28091f112271fe4804875b295614dc4784501922614041cd494ba9a616be3fc90090eb652ac590439389ca0e4c42881990b5e244e062923e8b5f0e6c2d788a68bab217c0b985d5121b534c61e45d590be11cc0b983930baa47c425d83fb0dea119c3fc872918761dc449e42838506422a42fc47302e6217c50d48978606359a42fc91321160c044fa890d09ca225c2e391d10506217a49fc6090a9a18da44bd3bb061e26ac2658a2f05e6225a141c4e10d420c0486580af029a451c2e391d11aba2cc469d8c4905a60a0c6a491710bea1b4a494c30f122b17b48f4490d93ea170c99c8393277628c427281991a6e1ec4384888da95626aa43ec7f90e521c74a5191be902f21ac4ab477988ea31d23bbc8af0c9e23123a0c5cf28d108ae39690090e821d6c11547618ff20fac923447382e611cc845471581624aaa2d6c3eb07ce27f2239c4730b5a1c543b0912719011d862838c268e2b02b489a8715224e133ca6987f920121e9c27588a728f652c238ac0ad226a175618c85d48b5b11cc2d68715000e0c6426791f12752449c586824121420b9c587471595c2377461345ad8e2a133c04391f10ff240243ad87a7295616b238ac319010e47c42ead3b3183116b61cd84ea88e7286c23985ad29d227d22d6c08723e24eec4fa85d520f628ba239c301010e432c05784730b9e4aac6f0447388e615262a48249048226a22a4c9f304862672239c779277615242d684730bab1d843bb85048b5b0fac4f94549a77613bc3d8870913ea11ce187931113550fc623983f089d3185c30e8bfa894319d43ed413d85fe04f21f8c64f07e2474a09ec13d09d50b0e1fb811f08ea133c0a583eb09d215243d387a9058640243c8874d0d323cca195d453000d05ce0b98b2e84d7051409f945c830716742d6417383060cac003816f28a62704483826b16f6133c5be8a9f02e621f45b2432b830627045bb826b25f505ce267946309d62cfc0b987a684d7001c446800702de241c4e084cf05ee1394a3184eb04d62cfc3d48ca916f509ee006871484d70bdc26086d91b121e8c35c826b090a3c7408f811d167215bca614183800e2d3c13d8817060202bc86584c323e2060c4e084cf16f613ac91f87a9056a02f48068a4901aa4e440368599232e498213dc4e509422d3c0cc88170606359c93a85c30982053405790cb078609ec1d283a3095a00ec84d81b50655128600384a1169e27042ea82b51b3e169452444a1894224348f88914921b13943798183169e27044868b7716fa2ad45bd824f2931243618884cf09d6518ca1587b10e1224343a38b6a8943001c25080b9122b2d3c40bc9c10bab14dc48340b98162173c95580b8894313940bb84e50982205c25085b706061bc435b924b10a2432c48a8af90baa2702492c24f21f5175626780fd016a02bc2ea8d1916c9175626787a70f62402480187091fe6508c691816b022e243405e85d50ce21a346af8b6c8bab465416981b50ba924564da8b4d1af22d4a40bc817122747c48454817922a24944948b650622133c68c942b0f62205c3848912902f1e9c3d890090e12348c7f9890d022e205a494c3eb137d24961f58b4c922b060c27787a70f6240243848b4f13820c447f981171a2e348c486881712272da4a568ab0921b2cf4a568aaa9213050409d8ec09207384c09b8e048dab1b543d148ff87d6178c1219454908f12ec38e900d1aa636fc3ab8847197d23dea128d1891df064c9ee48e989ca) (ReplayFast.packedGroup 6 0xbdc194816f13461a1c2708807264644b4200845f0fc6122a403c3290d8a1a0449447e384d2028c17b832913461384991912d0802480422f46878bfa1a1c991444589ca1ba437882690146217c22286f78346097431184c102de0c8417b881b268a196c37b868d235e053c25783c321ae470a37bc25d06420bdca6181b1035e04948d7852d9cb60112222c4e50dd2188c296920904d2028c27286f1064205bc222852d0dee1ba431187a183220d4a37bc2690146161c3d08f7901a2364c96486f724fd1e86a198a8509d61e9c3d490030e3a261440388df294e28fa296c44509ca1ba431184c10de209a4051832105ee217c2968075034e1c3466293eb2496146c2cc881904c2100422ac041050e07641ce845519391c360d3903120ba17fc82483a307860d0404f81a524ca4efa13cd03120ba09e48d7452d888a139437486230de205bc13480a306420bdc4d187a1207611848ab90571ef11116272848b0dd2188c26086f102de09a4051832105ee217c4c48075034e1c3466293eb2496146c2cc82611152010422291510d0a19c429680bd0fc6284477c946317f11f8e4d284cf1df220cc27583150f5224c43f18ada934b132c27587a7200628c435f8a288e1b01d40d3903120ba17fc82483a307861e7c1a0809f03be069438693be9313139424586e90c46130437882f710be09a4051898904ba206c4d28cc503624faa4d2c25d02de0bdc1a09343263e530c94082312279188e28785110c452626272848b0f4243241ca88428f4309a405184e50de20bdc19086e9098250cc54284eb0f4e1ea4801878b130a262416c93450c9a0d043d084169347440c9a182d9279e4c624cfd12d2645266e0a08eca881b263c206897a932b34641fb8db2931340249bd8a60930b26545a0898e93034eec45384751c3a04745fa49739fda06cc824496d84ba2d6c004828692cf167c1da49659b2610941454963a6ba1ea2484c9090035257e1ba8f9e9297125c8fb4929a092460a0e9c92903a6339a494cf871e7638a2484ce5b05f506460388190920724244814927a7ea4762491c1411dc523b6a1b8dbf161123867bb93291d3523660f6823c91ab3c5421e8f9091934c5416c81eb1b7a4eb2463c2d911de412245ac2f10f652236a588c34910715d42bd851a90ff4d040849284909344b41fe884890e33df443886110c2a3f42438cfd90c363f4a40fc4c104ba207c9a2485f8d421a7c37448498ff65074896484591ba23642d888c89087364c0e5427984f250323d8c2f726a91dee46d877b01ea2a123bdc8db0f660bc451e46618606170c93a86610cb617cc66286310aa6492a2e9c7c10ba517160f282ff251114067578fa507963f02271c0ab0066035217dc1eb1e910916043833d114d048675d8e0c8173048450940a3848a02e405181728417231450994a713590486507864f1345028e05f80a2820f05bc4ba40a3800e0bdc09082fb28a6138c12e80a3219a041a051c4e304ba001c17d945302420bdc21880a3020f2f4c51787a91ab6230a051cd9704ba0bdc0a69135020e02d487380a31e82002495290a9041607c428a91632986376431844e38862001c17d9453024213946cb816f17a628bc3d387a9108e400c42288c685f7048400384e50a020bec27183ed0add138e17d85010242001c21884e509c615be37494b289c7097425d82f70d3e4ce43318dcd268a16dc8499341050e040441581a90356006c93483a509c6454217dc50113d20bec5184501824214045e987a9000e10c4272856f219a211c461456f97a61ea48068a290c9e26aa280c121145e131636c87a28243001c17b812128a62f4c3d48501098a09742b78a2e8a03365c090c12108de140451444c5898a285417d89e2898b51c43d39003108a28c2090c4c5024115be6ad885e898b05bc508947d118504860038121145e0c8c35082f709821b64262921311c215bca5b4121886213942428007025a28bc23784c129521b649098f1d0b3204844f388ff133504f66f68176817302e4122813d02e511ce18090ca827b02fc239877b08de001c26485c523e22f4c3d487b10e3a403438482b510e2171c421813d256e42cc45648439326212446245c588e61dec237800709922f4c3d487b10e3a1e2c38482b510e2210c2e28a13027a22ea2e2c2ff25e622b415685c51169210e42191bb131203ac9ac4871911a1dea239c0bf000e0c0c6b3877b08de24a451840b9848a05cc23980b90ef621fc05f846f09922f4c3d88709110623044388a2a91070c3c1248d011c4a231243fcded017e0bfc5e987a90f621e2c38482b510fe283c4c782ad0b8a302243fc2b505fe34041568a13132617144f540b988e613940bb80b9000d1bd64f9944f13f111ce272847302ed15264ce89ef294e22da239c24502e611cc12280bf02e511ce218854909921bd49d489f508e626aa37ad1f1000d11ce187887e848b11cc0b982451106365c50f88d50dea001a46ac16f0656287445e8007153e235237ac8810de9235650684e51102211c860488382e611cc50d80070dea141c4418479067a3112440c4e510de220243ac95f1bba23b240bd4d312e5180e63e88d512f111ce0b9824508e6021c3018d97102e21d437a4817902e1bd2301c60302e50fc6267946307e22a7c65f8acf0b422fca1f8c92711ca30241f8892290ef)) (q (ReplayFast.packedGroup 6 0x1e9c3d493670e3a180a0f5c1b30076514c0f59453057a09e619e8278857b518c606427988f2314a0f5cb2710ed06ce01d9453145d06463948d22807700ec0034127825a3fba084c61f0a8100ee13480a30076139408491f10f6205da084c03b04d2028c06384e50212049c0bb8301057a432a093c32525a1042613480a3018e139408481770602432c93080af04d2028c064803b044e23a4093806d01a9049e9e184e50916161c7eb93b503a2518c52e410984d2028c19082f7066a00ee01d91f109ca217c13480a302ee049c0c881b30346097419082f7018e500c1ea86830d1206bc72d8045003604248d741b389ca09a4051803b024e097437481a305ad064612e832105ee031c13c9383066e1a1c2fd887f1ccd049e272803b23e205dc13480a3024e21bc19082f710be09e41a4839b05f60642063c1eb018e0e9404f8088832703241d64127807647c413480a309ca05dc17b832107e204b47f78127032606cc4248109034a08e448441b390a606941a5801a832700ec1a484e5007647c40bb826901460bdc19083f1025a049c262884910a60cf42448587032647641a58db70366475a0c9c12d1fde09a405184e523e205dc19084bb0c9a19740c98f7901a2034c4b985d31075064e265884509d61e9c3d49009201a10343ab8a9121ea297a093cfef10be1ba499c8663024e166416b934105120a1c020819319fd0fc6272803b23e205dc13480a306420bdc25d885f07f609e434383f103220bec289810911de231c16d81a5277e0e946d842fb8d0e0cf42bf41918d0e0c8417b81911036034403680d324ca0bec9df801b1b42231a1f8c2690146139401d91f102ee0bdc190827906920e6e343880727b6267a13cc85f0dd24ce433185990082049c16b934105120b8c080819383d6069400d4127a67216640208dcd05b20eb406380c9108100ee01d812704ba4f0c9d484e510be09a40518193104e4e0c34586f30346530c17b816f27261e94118934316b601cc6514193a752139442f826901461bc437b86e8824f00ec9dd84cf07364f0c9d484e510be09a4051812700ea064c41386f305ee05bc343881b0af64e8418a827905b20984896851b1fda467405e859910d605ac179927c84f34ea4270826901460ca49dd8467125209e434084011ad909e62678d91062a0fac0b4895724de1de20c9d3c300ea09a405193a908ce139442f86f10dd20bdc190816f0982188c0d3870d08b633149b986910c8e426c130859908a9049e9e193a908ce13949c981270652209c27086f30d0e0cfc96e92c71085049e37886e905ee0c840b7862313465024421903b258e1574230403b84d2028c01d81a30076097413480a304f20ca4272812710be064c37982f707aa1a0c34489291b2633520c9c03b04d2028c40f8278807709a40518279024e1394096868f00761bcc17b816f0a0a1ea438e900d088a064c0d283f1032242e4069853901a20bec8eb828687e315ec99580eb0baa0fc43bb45d59aa621dc2ea444589ca09a4051812704f204b4347803b0de605bc17b832910be06940d38445008a1e84063822f277e335c0c8444584d2028c0d285050f5240342728485011602ac04f80d3088a475c3a2835304d2028c92e839d03b20a1c32687e28f43069c69a857f0f411f8e43b9463287623923a2c71d29be23b201dc32906061b643118177029a02d40578887225a45d40f581a500751a3e13480a304f20ca42728127090a1a3c379816f20761f8c9c287448fc7034496492c71b264ef490347459ef20e7440c468f8652217c36c8177016a1a3c06380c9045e4f02347c0af016a04b4464805301a909e627286e909821bc413480a3024e09e40d1825d268a196c1ea81b10d1d0f5612e82f707a909e613c87e3024e1a4c27286e90c461bc40b7826901460c8417b885f08b6069c2bf445b8c46130438681a7198a146c925826113721d1414442798fc6049c34984e50dd2188c26086f104d2028c19082f710be064413c807506a509e60c881df034a069c932827910a6116a3f1c4e50dd2188c973812709ca1bc40b7826901460c8450f84850fc63de4068917d2592364c097823103111f8e27587a90e3a1dea22dc1910036475c9df81a70f9a412420289b8888b403438e87771b7e1752093c4e510be09a40518445104e1bcc17b845b27060cdc1188125024e14b45ad445b84d2028c22284e5104e1bcc343885f0fc62614245845b08bb14bc2bf445b8d0e05bc17b84e1104e064440d80d100da034c8bd82fb23ae006c201845b08ba453c9d549858fc609a4051844509ca209c379868702de217c03a881b0af6262416c8261220e44b428d81d91fda467414580bd0b3203ac4c284cf106613ac15b83150f521c7480687b30d5a24ba4c2c98514e2175651585d5135926263f182690146139442f8445104e1bcc03a881b0af61a1c17b84e1065224a4340840113120e2c22d49898fc609a405184e510be111441386f300ea0e5440d4985918a22bc2d888c09253199c8d7926725060a1a40dc2f70652064485c81a524ca206c13091d7225a214a40dc687065246bc171868104624c8a3f1c2690146111427288270de61a1c0b787e30916161c40c92c71ef120664228819099e13ac3d4900d07e30fc443b47e3867e1f8a40cc98f0baa25ea3f1c2690146139422288270de6) (ReplayFast.packedGroup 6 0x1ab42cc87a72012197c0b783ab056227d405f8245169d191e32f811905de11bc2648d4309d61ea480686ad0b32191c36e86330bf2230c05f89068cbf197c0b78687056230f2343c65f02de194c340c2b113e919d66d686fe8cbf350c4bb8d43100908fe47c88e5047e233a31fc00728a618fa08ccd4302320cac08341198c8e04641588c3a8233001c05785c31eca3434326842d0232197a330c2b11849197e1588c208c8f350c158893c8baf068c2eb463f800e139425781768c47307c9b08b9a8417082c61b46038976031c058902b204e1dc410783ff21be069483a43cf879e2e6a2f2cb530a0e30e21fcc2490dc503061e880c301821d5437e843b0c7e0fe22ebc5c71aba169c058912e88db0faca478251119a068c449427985d6133c23682790e9e33a22eac6a10652167493d87c70b5216642e586b50082405208cc4690231174e17b87a48b370b642cd45c589b2238a2d5d3a90cbd169e41f8d928b3b02a42e2459782e62caa051c2690145162e0d194d8816f08e405b45878d3e1ac22bdd28d021d152616992da8167053c059450d9b5a000a07dc2ed01f61312274c4e91cca07f472e44e99eb2370c7bd44c5899e258c27544b98b563ef2257c3091acd12b644c86aa895730fc61293611741128638d871d0dbe506a245c23d03624122239cb5307aa304a22dc31b0d9d11561208cb2888b0f9c5d2440d92160f544a243f18ec22d3a1eac319018a0f9c9db43cf9af22e821e3c3c7158a094451a43c7849e1cfa1d6c95d211223aa0c0c1810dfd0e6e48c91e7123d0a9e5628ae5054e2b5219cc24f08d90c5e77f8f6f086a3d8218acf171f7e10d47cd420583c605241024133826650bc83080ba85f741242cb42e580724a6216bd12923290af625784ac852b16640208c9c8503133c275882d05ce133c27590fb052a093c604427989d211b2122c5f9183643e494c8631095614bc8948c4927a1058e0b183cf087d08766af933b0ce21eaa105cd79187d07ae20c8c9c8327402499d419182a20b920c1c42312c904f6140821c823351c41fb919082034c1c7b881cf1c710326350832924f60bfc05880c928823552064c2ff03ca02c406385c5043247ec0c9801a8077139413480a3007609dc09e803b04d2028c00380b128820bfc0f2821300122d6c0808277023214dc0c193c3019252fa0c1c03b04d2028c00380b128820bfc0f2821300122d6c13b810102324074a3182b514b904669d9946317cd04060038269014600ec13b82ff03ca02c4a20901d042600245ad93b4807700ec00340c9818e11cc05792610192089a01dc1eb23e2040401d826901460ab49d081a3056a4e4a080c101114a00ee13480a3032200ec29b9463247e0ad405e80b508e64cb493081af034a297207ec5251efe47a42a3863b0b16143205ac92d0346236a01dc191099e052c080803b04d2028c05a869b28c613ac3d390090f2203f40f591f1187a2f9c40a8c211852047c79986990f3103f60c884cf016a13ac3d4900d0f4e4024a31814b02020eac01d860b04d2028c18e865323d2341499d8cdf0a8e045c08c80bd01fa47c4239932d24c206bc566885717be0bcca1d8183019903f6338826922c203f205ac101007602d461e8897187502d60c89463016903f6806871d159a248415e8dbf03ee32fa05ac191020200ec0f5847301fa02d418e8269014620cc05e932d003606bc3308be8832300ec13480a3032204044fa81eb08e603ac8f88a1109960ab44f48815132a286a0c8ca310322040413480a313ea26aca4c82ad049629444f441eb8202422a0c8c03b032207ac51783011ace28c20f5c4cd0202064423980eb23e200ec13480a309d607ac4fb89ad06260b9c85082ad049628dc4f541eb8f521e2c18092751422193420b4191820200ec272819103d6082c36a8a2e8417214451941eb832228c401d8897041606ce38e84cb2181064608084e50d7a06444288a2e8323133427587a90e3a152446192f3142104060b781b3007607ac08084790322365c122825b04ba0bdc6ad833d0672504a122c25d05ee52fc25c88a68323040423c81eb036600ec122819104b70cf44a14191897611e4237846711020fec19e877103222faa122c47508de133c0a5869b04d2028ca5f93a927424f0c448825b062a04746918d91048a2604a2e91010e52151c0768675201a17941e38cbf0eae1d342928702820307ac26781b3007609a405182f709d61e9c3d4900d04f20b5c12e8d9726ce356c063810111e90b5e01d82f725ee09a40518321036607ac16b9463181d0b5e26784eb0f4e400c80487a928c6052c18e937b267648846af81e1023224b415ec547201a1d5c31d900d0d360bd465f87571a221d4c292858b0bad09e626784eb0f521e9c17b827904ba365c9b38d5b12ed09e6267946304f22a7c5fa4279a8c624b20f5c6fb036607ac13c82690146031c12e82f7099613ac3d4900d1ab622bc080d43b0c9a424c9a0810129b509e601d82f725ee06cc0f5840904d2132c27587a9201a27a451889ab1052230c18b943b197e47a468285a70b3a151c25041eb90c6230a0d9c16f00760bdc97b81b30076514c13480a303d60af413c825d099e0c8417b84eb0f4e1ea49b3871d12f22c8c45a943701d6022c9018f412616197400481af008a06c48d742bd899e0af468c8c78857b))) (q (q (ReplayFast.packedGroup 6 0xcac1ea80bf120e02fc0b9816f05622d3a1eac4a11d150cae05f8173000e021c1958b7f05de12345b383d5121603cc262833d07b50cae05f808702e60f5448585371d162d4c38e832b0f523fe45bc43d5817e021c0b9816f05622d4a05fd4d3017d06663d3888e817f028c0038087017e066420983d48333104c1f540bf800e021c05f8199067a10320ccc0a3000e021c0cc82b107ab0cf41ea8ba8833305bc0038087067a11ca05fc0a3017e021c1f5848d033225721f5c319010e0faa0ccc16f010e123433040bfa9a602fc051808708da0fc40cc8bdb082733247454199800e021c272945303320cf42d7847287e3021c209800728a614dc1f8446d810e141c64b441397b631f423a80fa817f534c05f83f9810e25da05fd4d3017d044605785c30612343493a8111007a492488f9199222a412a05fc16f0146001c04380bf07f2104c23482b117b511a6057865e882702bc32f8c3e87f305bc18c80a3010e0fc415883eb87d62ef21f8c319010e30941f5c475183102fe0b780a3010e02fc04385e4817f0ac48938bd4816f0cac46240878076021c08c80b707e202fc1568bc3102a2e2a161d463170102de05f817313ae0fc40438119000e02fc29b82ad12362f0c5c580af098613849c187470d1618a406283d5078648fc5d28341094e0e94233808f9cce117a043c03b010e02fc5e8408787d6021c05f83f8810f0b0c00380bf07d602dc1f8808709ca104c23488b309923fe481687a9139e180c15689c7011e212a234c53708d9104e4ec8537123902de05f83eb0586001c05b83f98d0e2f5a1f5c0bf17a202fc4eb82c3000e063c1f880bf158e0b9c12783eb290102de19486a1098602dc0a643f1810e02fc5ce42c3817e028c4eb82c3014602fc0b9912717a10b0e05f808701462e72134cff90c45059e1248cb281ff3b241fc40b78652130c05783050f26359406d902501fe479405b920e829b0c143c981e520c615ea083d47107ee11a420940bf8562041c00380bf010e24f4745871d0f5214149d984991ff230d2083c2b1017e001c0838309219612bc04389f5186a05345738ddd169e031c82782a9035e2f9a0a6c785000d041e15880bf04d2001c2578087276630844fa8c3505520fc41618be718520c24865814d020e037c83e410786521a8498e9382817f041c24680bf0562001c04384e5184227d40b38b4f011e2f9ca31823f88f2228a0b3c3d5114502fe083823f0562021c61489f5274e047c05f946302ce2d3c5f380bd02323acc61a85b115cd0ade3c980ff1d6508fe08382b1091a001c043893d18420cf42d98c10820f0ac461d8087810e169c003816f020e0be406494a9047e2f445eb82b72056246a15bc7a91ff108fe08385a7000e02c40f282f9043216640b78087056e25bc11f82ef206e1ab211fc5a7000e05bc08394a9056e02c411f863e856f041c2d380070162079417c82190b3252a41768e8b14720ada11fc323036217e2083d371020e08fc2658687807616c456344cb8076021c5e8423f8d0e041e003816f010e041c26583eb047d132e0b78087056e244a083c00702de021c083823f099613b4a0b8690847f08fc4b74691a8fe23c22fcc1e505f240d4a2091f88b4f021c2d382fd0db217e40b98007014635cc66086b909c2166434889d117823774560469188de02fc4ea88ff133117e600385a70db235cc2708cc10bf2021c0b786910b4e05bc00386d905fa1ae42cc8cc10bf211bc36a86e3116223fc45746e3920e11bc3b046d582de021c4b745f98b4e001c6a18e8b1ae61c6c270900910c1169e05185a702e6021c5e8850713ad169e2d3816f010e25bc48385071185169e0838007010e169a11fd361047e16ce1f390128b4f3a2c38e87a901e64d841778ff9145208fc23c84c4820f041c15bc0871d161c743d48ff9192908fe639833d189d021e0b7803b06561b74043919f047e04645e1423f8dba17e48cf8007023218cc2df85b311160aa45ff4087810e001c08c86dd0dc62f0a043c119047e286c36e8747010e226a11fc6dd000e0adc08c86d512c21d1c04385a7055208fa36ac00702321b7436a86e3a43e36642df852f0c6d1b5664391b310b91b4e92c83c28d231a4448046cf80a204aa2e2c39f0b89021e90f80871b321ac62bc886c8d573a44258469981a2120a348c87511791a3e1548be882c70bd434d811f02920fdc07a92f128ba1c6c80487910f32058c79946898cda267231fc2a9125d18f64b78ddd11e113261f589d4895b0ffc92b4445859250c215bc2f90162336c19a4297958e1114a53833d177109162fa8634831f02c42e7830720490466264800708de046401d863d0c7e1a2427587a9201a0914057816f031e272408f9463285602fc0b38b81061a0adc0b980bd0d5617e411e82971b09063e0038245098602bc08c846f09921a2427587a9201a1e9c804863d00760ab41759423256e4e444e3864d0b320c9c25692990786273c1a484a707461ed46bb818f0da50916122811908de132434484eb0f524034218863d0c7e00ec00384e513ae50ac05f82b702e61aac35685f90b3218cc36e890f108e3612344c63d0c7e0464343c03b17ad18f608c803b17b2046431e465f8b863d94323c42d1a1918f601d863c848b046401d891b0a6e275a08cc0070c8e02bc08c82ef08de132427587a9201a) (ReplayFast.packedGroup 6 0xbd407e80b7029200dc25087b301e203b406087a7052e13b2077c00b017213340438a9f006e2ee206dcd7d21d1021e0518007017e03f405b94530016052401b808713b22f6c56484cf05e223dc2508bbb0f6603c4076833d018206645d340bf817e00dc4eb40bf806e2f446bc80b9810e00dc5ec40b781624702005c00b123600de01b8467000e02fc05b80b9067a036c26684791d161c6c38e900920061ea427680ef043a29d2077c1190dbe27ea06dc007006e02e419e8087282502e606d80bf0172133474593610942284205cc037010e229a05bc0bf000e00dc04384791d161c743d480b7067a473c27685ad0942021c7fc8c50816f036c05f803726c23a2c38e87a901de0ac426687250fee32fc2cc8007016e028c134814d094202e2077c0871ff231da06dc0bf016e3a2c0438c99099a128451740bf806e001c00594bf08f2096a05bc0fd000e514c01b80bf01b63a2c23c871b0e3a400c3d480b701de0cf44ef8c4e81df021c0518007239e0bf46e6811109dd036e04388a7099a0f549dd40bf81fa001ca2980a300160fe44b788c30bbe387408e82b3016900de05f84cd006e036c083817301de518c005892c81df133c0a582ed01f6131427580f901de03043d34173820e05cc17680f3098905ce0058087055224c2083c0bf099a00dc08340c1a006402434e831d19be4cec9108d5f02f603020a6c0b12069044618e869f064a400c9bd86c105b20b7c0f68671036246bc85390b4820f002c05181a30566236a07ec00b2115036e00588c2817f02fc0d98e8a817f021c0058976806f505c275400b810e0aec01d80bf001600dc23c833d174900de05f803b020e275c0b7803b017e00dc07e90fd01b605cc1568111029a2e34a4c80cd0b8207ec37f414d8222052c0b7803b017e00dc07e90fd02e6036c18984cd0d3a028c192814d2932033427581f510161e9a0a6c0a3010e0aec005811901b600dc05f803b178a0cf46638ba70f4e3632088c03b017e03f406d8173055a046405184cd00162b0455d84eb198e1e9a083c0fd01b600dc0b980bf0076041c4cc89d506722762083c0db041603f406d803702e602fc01d8ac504f22b2207ec0db006e002c04382bb015e028c26182b7029a16640df40db806e08fc00580870576130c05182b7020d00de0c0800b817e00ec596817302de02fc01d803701b643f40058119047e0c4c69b87a9055a403408880cd256e213c07e411182e600ec05f803701b608fc15684cd13b22eec0888b8c847f00ec05f81730146021c5658bdb13b65324125810703462952005c16f007602fc01b80db21fa05cc051800b099a0c4c85082ad078e068c55d8b8928ae2e32005c0db02e602fc01d800a81b700ec01b8087057602bc26180a301b605341928599020e06fe0b980bf007634dc3d4900d27222764a318b8c820f05cc01d8087176900de04382bb015e02fc01d80a309ca0c240c780371a1a06fc08c85c324ea041c84384e9158106fe04382bb0146063c0b980bf0076002c0df820b82e60b9c18984cd017e00ec05182812142093c4ea41bf810e0aec051818f02e602fc01d87311589002e04389db17aa2b2c005892482e705bc05f803b010e0aec11f820b047e05bc05f803b02e62e7c0438ba1099a0aec05780a309d61e9c3d49009200640341328abd21fa193c0668b9b0b32046419e8b97253227241fd8cc7037d09960b780870576130c15b82c3139108fe0b780bf007605cc5cf808717420aec05780a3172a11d411f8abd21fa03342cc89c90b8219d211fc16f172a11d404382bb0986036c4e483250585082e23c833d1721060604382bb08d205bc27286f1047d05ce01d816f017e021c15d89c91742194c5cb8107079d0446051882d1a3102fe158816f017e1234088820b184104460b980bf05de044435384cd09d603343d38599200606020dfcd232676357c5f0811722324c220c0c08709ca1bb43b189f482e702fc1778111091a021c15d80a3186a3084057820b019a16642d08ae7029b0c1481240bf987602fc04382bb08d205ca05fc173029a1a3c04382bb00760c2493a80bf010e0aec08381be829b0444266814d184634643d390032012028c04382bb02e6358c5748111007627dc66f922103460f340c08a6a817f193405f8c20829b05cc0888119010e0aec184803b020e432c83e8c1d13e2098c0a6417382e600ec6e5417382e6021c15d84e50de230ec11fc0af0c8e360a105c087047e0aea0b9c9f5010e082c088808709ca1bc415d803b1b06485488f92490b92146c1328c21029b028c19284cd11123462088c0870675036e06d80090299041e234811081ef177c5a640bf81ee041a05bc0871ff2325a051c0bf138202fc051800702e602dc18d833d07b50c6e0b9832b063602fc46143db88b6272a18dc0a3017e275c0b780bf0d0102de0b984cd017e028c05b831b07b6273c54f88b287b7123445d832ba2da3a2a18dc31b07d605bc24683da816f05cc18d80bf0146001c19580b707d6133474582b10e361c7480187a92982346450789ef28a6284a05bc8b3117611d4158944f116e02dc460432b82e60c6c05f80a306560fae4e7847512290cae0b78007010e0f6c23a82b106561bd408889f687b70ac44f7432b86560ac44f8432b810e046423782b10de905ce05f8087146102fe26780bf02e6)) (q (ReplayFast.packedGroup 6 0xadc23484af05560c1215bc2fd056e116c15584c485fb398c13442ef858209a42ce86a1065249ec2d485d501920bfc8268199011617ec08282ef099e167c1da87750fe6526c13b82fc8c073b14301456d8cae1d4c3a787551c5912365388c5285770aec551402f82ea00ba236c51329190cde17c929485670cac2d08268805f00bc0d181d783ae0acc14b431b9f06183c7c24309896e00c215dca850caa294a0ebc31b05660f9a09ec3e1081a0bb469783f8805f0c9417b825d02de52cc0ba8031066e03ac09e94c3034606bc0eb823108da1934887856d0576072c069802f008a42c43e6879d0cca43520ebc13d0362075ca61413d82ea52cc13b82a3027a0c24195413d834606bc19b80eb02ea00c4a59816f05ee09dc192823108da193488786410ada0aec47381cb01a600bc932813d0e320f4408188f088db06bc12e8287199625b219bc46d0aba0bdc2368175006206bc19b446d85ee3d0416e94c3035e06c493492a50462075e12e81af05ee09dc23682dd1e820a2493481a3254a075c8e1822f01a911b60d7832510a643bc01e8e6685770c1408182ba861305d4018825d035e05bc17b82772986068c0d887a106120cdc16180eb14e2040c2cc864d124e18c219bc25d064a0b747a0828926164eac934865d235d0c2612e81a3298605d4018816f05ee0cdc184846d091a168464f8a7101d64c2c8da86e8866f09740d18175006209dc19286e9066e126401882f7023e09a414b824d0b42349c78287cd26611e860ba8799806213923c9c351007a403a3c8c7911e1e04ec7164791827e051c70443f181ea0fc23c2c5c90fe1080630586ef0b62181410043ef85fe085c1f782128ef311240b8893c8eef22e4a1189468883234446584411159142e2f092231c3a472428587fc8183136c0604441856a236c2208aa48edf27d44868b4e8ec70ad461a47618b260f0a3aac75306e639023a9c6570e9e0df41b88e2e8e9f0e041bf895e8de70bac37946578cae4f341c183791f251b8e371800b18711cfe39f874593062904a698a6c8e7f292446d8a9d01462642398c6fd14d10a3617f828c8e1b10940d645bd864e16f2381c433086a3c8237fc2b5055e2f9a0d9c1b320d1025604a82b5055e2f7237ec2b5055a297237dc5350ba11bde29c8e728deb177c5be46f3a7161be2378d0ff1c2e531a371c00b0bc62d4a36cca7d13222a7439c8a4882db03148e6816c8dab0b7c3b746c1a3fa0d3c30390ba8113079c04e8089074e4b4a356c4b714851a961348c350dca3252121c2430676092427742019f1e090c27782010fae0cea121c243049e0a02348cf8d27363e1a347c32d0a55114e229889f09611a1e0b888fc8d0300c41e84675a5f24832299c533050d19863308ebd0282383a330c13b026e37fa090c121028e05146fb465f912a26842d08a088ca733d4502464f9b92051c65d42dd85ba00241424647806205bc0a68265091a166413b8ce308e5169623a80c5099515ee0ba857b0552130a2bdd2f705ee05d41f3452b8a5615ec22482b107ce1694195857b0a56112401884e508de068c22a82788b4b00c4272825d1d0a0bfc0c585a50c9a3d0446982c28c7f00c437946238a5e14d431b460385fe0b8c9df909f01520b222fcc59f14e111e69148fc90c2e187c7f0429984ca1234236933f08f1067e0cf829885930b2496b45e5a34651a20b4c4d902d117061cc90c68b67135408f8854800f001c4aa43e3800e0f8a2d8c00726dd0e1600383848063001c01845af800e482a049c007012516b60038a168b4f001c9cb457b800e4cda29bc00714b114c600392e88a57001c9594507800e4bd2282c007106d13be0038ab289db001c4de44eb800e2dca272c007191d133e003896a899b001c62e43f3800e0fca265c00716751326003892a898b001c5f644c3800e300a257c007180912860038c068933001c63f448d800e22fa23cc007140511d600389e488e7001c4e9446f800e288a236c007144111a60038c3288b7001c60b4449800e30c221dc007109910360038ac287f3001c5d643f1800e2eda1f5c007177d0f9e0038bca87c3001c5e643db800e2f3a1eac00715a50f460038b14879f001c4d343c7800e2bf219dc00715c50ce60038b048657001c589431b800e293a184c00713190c160038a9885fb001c49c42ef800e2522176c007122d0b0e00389688577001c46b42b7800e29e214bc007152d0a060038b4a84f3001c5b84269800e322a132c0071449096e0038a26847f001c649421d800e3242105c00716e908060038b1683eb001c62641bf87421df209cc31d09b60f843fe87291abe05a43388138836712048de419983ca4e1c81241818db61d1a0b9c011001e167406541198d16023a088d181042d041e04485a2805703d423583f709aa052c01540fd8a56055a07dc6a30d4a146a07cc9e1055627b207bc9e7055627ca077c3292389036e2988448819b0b1c86e4049809205a205fc00723ce289a05cc4d306261a740a484932012400c99d8cdf1abe488421d83d10ea902de6978cd116f5028e18882e90401021e73d8a2e8077001c9a740378b42167c56e400b8bda03da003c03b0146001c05f80fd016e002c01b808705ea02e426680ef067a03e44cc89cb08f20f9c27580cd0f521c7406d8dbe81f3028c05f8007001602e42668087153e) (q (ReplayFast.packedGroup 6 0x425413088828b0f15d499c8599008200c41f686630f4613cc2c3908d0581161e34f841f21e602142c345758cde0c1c2ba80a9031915d606783090aea173c0c79197198515d6018830708b60d0c2cd86591f9615d4125932f22f9166e183803106121aec35b84f30b3610bc80783ff22ce167624f8120831b063483684388b371664020803102e200f4087810b083e00642c3458186120c1c35b84f9006115b601883070b9e13e435c453b82ea00c227fc011001e47fc06a439d873a30a2271d441060e1a7c3578217019a166c29d90590cb645c2267cc7301ea25ba262c03123aa131408f8c80898b00c48ea8a28897b1d8c54e449f826e04fc09d8dfc83cb0b4c0f28028891b2f441588c3488d338dc09f8e0a88b73a4c37b835088ab129c20192e300350fd657386e5163d0fc602486f8876b149c14543b38a6a43221d8c3b10d010d661ac80b887633774275439d88d63082199c5bf24b203ec9c743319bd20cc472c81fb1cd90cc60fc81fd1e850c169a8925885cf130c15483e685831bfc39842bb86061b84951406980d202e2125c39d04950ade06384e30035092e2b680b883eb327474941998c460d4a0acc33106660b8a0a9c4bb05ea1c74806877102b232fc25384fe8247399c92040498622515c3ad875d201213641888049223903fe0b7852a817302e462a812301fe3042091c17503e902e6091894303ea05d460881530172314a0a9c32d03ea054c57b91eb2939054e4ff8153188207d40cc8c4f1a6605c45ac8673128506660fa82c102a619b4620415383ea092c0ba8c1102a61b5c7ab84870f4606620a9cc5303ea05c44a180b98172054c4ff40b995ee0adc62780b91a5e310205cc1f5049634940ba8c110172121a15bc1f513fe0aec173415383ea05d46088305189e054c12580b9188e0adc2f290f50b323b32182c1f502ea34cc36d8b59060a34ac39493a30762311a182cc1103330ac45d2415398220c446208d2f15ee1a9c0a9859f0de646a40cc8a730492022c5ac8717034648aa125c1f504960b9e0ba8c1084970cb40fa80b913fe0b9c57b824b18aa0c1462986d707631d1ca4e43058496315418881f528ae313c699845516b10b9e62181f502e217944a185990b9e03d4246424b86220b9c1828a7304960cbc3ad90092006337c91083cd07a644647b040ff93fe0ad41828a72817327fc0fa88790246250c05c8c550762348436d86d709b2313c62980ff05760ac45ac808917490ec609189430172315418881f5188e0ab41588d1717d62e9480482b5064e1e545398c530926208457b412382e207d205cc0b918a627fc0fa94d316b2063c57b9089189e1b842e184bc817327fc0fa8139188e048ca698beb056e2d6405c8c4f0bae2bda182c32d293a068ca698b5885cb0d341a982e51a890bf624b849e85df533476e4007800e0fc417642c182e2250a15bc2b717d50aee7648af6856f27fc00082b705763404a5682b10d0e2bdc0b8928f12210aee3ad9009284605c44a042b78622515c15882b70e521d74a1186f915e22e8c4108a6e856f0bac38e87b3056a03ac18882b128ae2bdc6958a4b1b022e92155c61f1fc9096e1d4859311b1074e1a89487069d0666629929d128504163038539222a42141d1835081f3097418f802881ef13b48d8825a81930bdc7a040958dc2374a02dc05b1cf9021e2d78175019216bc043809501ed032606481750b5d03262d781710192246a04acd85177216bc979871b1b960254699936717b102562d7809501ef05c448d40959b0a2ee404a808681932ee46c292f30e3a1d745eb8bd1056a340415682bb165e068c5c5409587622cba044c2ff0d420b042ce8329019207942ea927b0b52413404485fb0c0604140d281af00ba0adc0ba809501ee30ec49788c511ba25c44a7825107ca047477f40f7858203242ea83290b3a1a8493d85a9209a17ec08281e505fe022430181af056e05d404a80f70cf224ca07bc69b058203242ea83290b3a1a8493d85a9209a17ec08281e505fe022430181a5035e0adc0ba809509be017403080530332022c84b80f711a224ec45b859f07ca010454192a907ea065c2588215096603f449a83f7126e3d7c0e940f7a962259c3ac949a812b1674350832924f616a40f285d501920bfc16080890c0606bc02981a5209a066404585fd01ee136407c80951b7e1c6c39090090eea259c94e8599042a065c2c092a92156328c52d409581920adc0f286a10652175417f82c10b3a49ec2d480890c0606bc0d28175012903e615b81750b3a1a84194927b0b5207942ea80c905fe0b040448603035e069461d80f914fe0aac5f840f981ee175415b81751876136419481e50b3a1a8493d85a901920bfc16080890c0606bc826819901164fec38d872120121dd407c90ab181503e61d085d506521674350927b0b52032417f82c1209a066404583e5076503de15b81750b3a1a84194927b0b5207942ea80c905fe0b040448603035e069407b8c3b13d60aac4c940f7856e05d42ce86a1065249ec2d481e50baa032417f82c10112180c0d781a5209a066404582f51cbe03e416082b702ea032417f85d506521674350927b0b5241340cc808b03ca022430181a505ea397c0d78e6301ed0ade2ce86a1065249ec2d481e50baa032417f82c10112180c0d781a5209a066404582ef04ee) (ReplayFast.packedGroup 6 0x68c1c48061026602ec7f7807f01063fb40f1415f81aa333c03083bb02be02ec03f88531fda0b1c0f190f3210a0a220f1c39102ed057e053815f1fde115c45541a18abe06141e080d482bb03540ad803f02ba16720adc03f0a7a002467f815b0342042c1069062814301f42af818501aa0804004853d007e375c6679119009e01f40d181e3046e08c41c4855f030a01842ce8cff0342083483180a102150806004853d007e375c6679119009e01f40d181e31b560804107914d08a221ea107c07d0abe061406a4201801214f401f8dd7199e4464027807d0346078c11b82310abe0614030815d8012035482a812905c60064106815c83c70e24667855f030a0184318811304d21f941c884fb02e203540ba8083003202cc05d920f01bf00ac37540b382260ee41b140838036396c094808106aa43cc2ce407d807e375c03e823901be18c408982690b5201f429e803f1bae01846679119071208e406f8631045e02cc8de919d0abe146c1b6823526fa41dc3f2839109f605c40ba808321221baa089c4791f92106c18d408388b21f9c041810e81bf157c8c280b3237a01f41178235001200fc667853d0abe078c2d480830342083c8f7408384be33fc912407d801200fc6679119045202cc8de81130a7a375c027807d01be17bc2af81731986020c100818b1ac217342ed92b08403002401f8ccf223246f41db844f0bde0e242af81851bae35f49529195064e0984100855f066648641c886ec84c320d43c242018b3a04340b8820104d108a62af91848227002429e803f1bae333c88c80b3237a01f406f83890abe46142f7855f019e038e4a592990786117c1d18d1481bf17bc1c4855f00c212d41de84c1230a35043458685053a146c06f86050b2a18dc0ac86ec81bf4fdc065407d8bde157c03e8125230901f601f8ccf016617bc14f80df0536045c8de80090abe018400d807d010641c40718d7d254a044c8cb918503c7114422b8c9c822702f425a832b04f211240f1830f048211bc114816481c701f48dd87d905f2465c25a817681bf00fc29e800901ba1dac041907119fe044c0d040b3801200fc6679119067a038c059841f01be03743b585a904fd037e059803f199e44641c4804f0a7a157c0c28dd7066e08e411a822f034633fc0d085a919fe002406f90630fb20be4318818d042a0984214433780c2002401f8ccf01c602cc20f9119067a032c13fc55f00c20db405e8357010a36c425884c707221334237821d04f20e842f6831d07bd02ce88c83890abe06142ce804f001200fc667855f030a44641c4833d053e038c0308dd7256a33bc20e80e502e610bc11c822f03460cdc1b682e3072205d4059827f0962163c318847908532f4415882a917c9107666780610036459c04283fb22550cde667855f00c216a411c836d01ca115c05984b10b1e18c423c826881c7002401f8ccf22320e242af8185096612fc21583370b5208d4117859d01c605dc17182f905ee35f219bc55f030a44641c4842b096610a425f84970b3a17bc01f8ccf0abe14f495a829f231205dc32590930a360cdc0d0429f846a0a7c2f7441b9f92184c30c8f888723157c030914886c718c4134836d09ba22aa183c54d096e13e479384f1090215fc31386b3103a106c92b425580e201b400d418f8032042a090d2050ecd00ae0158121060e0c2401884f922261ada015c41d024200ac856803123aa3d5c0c786050b9e51a406880d302ea0d8c1c88d352556077405c8bd110e211e412a8fc887231314018402b883a0e4409085cf0a72034c066803312963584018802b09e603440ba849505824aac6e544e3920a205c460449585b2456c15293810a9110760188121060e10740188f57024203440188175092a0484068803102ea1dbc5aa82c0892b00c40b891d5092913160b891d5097a110424ac2c1056a2d5439f4441985227d42208c3c88b7258446189770883047c136402b806204841838cc100561076038807508b500ae018817102ea3d5c8ea812119820c2427d84dd083a12f406882c116aa110430286d9056a308460d8c29073a27d43718fbb1b8200aa220c441056a1de2234cc2d241a27c220ec03102ea1e8c33743ed8dea1784a1a436385621dba130c61d0c2e3c9409f8fd8842b388c0a3813b1e0106362348147262505ce00c80170195048618381210ada160429c842325d60fb427f8354824314ec01891d506120c1c34f812101aa027405880a907da116c0b984f3031a39cc99c841d0cb210b436a821526a6098428a80db049601848be907520a2372a130c3a9110612c4667824a831b14ec090803102e613cc06a83ed060e02a4058845b06860c2434f85990b720eec02084b107fe0ff4902851b06c6154c12541738a76048406a83ed060e00c405480b108b60c2481e86b70f4616e410886590cde220c0ef412180620c247ab817123aa0c1c1308173021e0fb4337818d092a173c0c78d6107220f0c8cb8605013207a49249115024112561848355237a12540ef43ed86120c1c058852882e70984184830702e61b041f684c506aa46f429485cb042d1316018830902e63d5c8ea83070b9e1ae40c7839101620f0c8cb8de10c0a0264271855b024349043308cef0b6a048430884c487db0c240c59095092a1d041aa42618aea4ce433183ed0b7205cc74985871d0a))))) (q (q (q (ReplayFast.packedGroup 6 0x1ca4206871d1ba2211c1fc45878b024a5c29540a98f0e0faa016c02d015203522c0c52b043a11bc017857fa9a609e2122c573048915ee903823c870b00c4377838486e73cf41b945798c464f7a2bac00f1d2d135e7278fcd05da3eba223c44709ad128683592c485530f6c15484a0896f12dc37084fa87e314d48f1437f87ee11ac3cb417b88063982024c6db1d92012410f817a80932ad40248d0082f70ab4188817b1d922b5c41c83f1023505eea2b88f08093052c34d82eb06221d6c0bd804906fd139e36d8c98870b0e1430284e687db0fb4a1642bb8a5e1622046c08d0aea369c15d8caa8aeb0d8c0508cb0811b0234657456d8f0a08ba2b4c2f5218a1fcc3ba859f0f5915961888812886f3c4c21b8fb4881f14bc207416da8ca242a08ec11d02d9156e0b782c28a9303548b285108a7711ac07a83f729721ca43c58410890b0c742d944278b5e121421345398af614aa270c7990d4e138424280ff0a56365c2d784278b56109a270c52b09c21b7469686231b31029e6bf93d723c5020e05380828a633bb41254529896a465a1dfc3bf0f9d1446318811304d1071601181c500d513f657f84fd163d0ace15984e489ff09a4018832b0b42139227ec59f1631139e2d88f8e8997531c077915889933d1c27c8f3e898b27c408e8be0898301d49a444bf8c5e43cc1d4c50f075200541b444b989b232fc39390aa82f34fc47fe408d9b460a946dc400d82f207fc478808d01da0032257ce451f760a941768fd322763e8a187c30f24ee22c46978996892f390c1768fa0892b2b1c3d18b06891f2bfca4d8b1e88f30ba49f0447789ba40ec85e8e6088e33ee47e182f91f2902ce28b850f0f5e02ca22fc32f0eba1c749798b0728ae31e21d4c51106920ea201bcc3b006e2b942d084b918c10dae1c491ab03a60daa22cce751fa20ebc7db44579c6e139c7214177862605da228d4d3047d113e2bc90b88893013c12540bfa00602fa21ec7f9099510be132811d095d10ae418871684474ae41114429855212ba213c5db000e043c77342ab8c3a0aaa20ecf0b086a3db220dd08527890c5618a88d5086e10cc78643f38c4650521f4c3e907e63a9c16e8ea087e7028417c8e9c87d33a9474f82e31d550f7680794010ee508d633d823487b319fc2f894c487af0ddc587438f805642ba09ac38f1c2a04d40a38f34871f0e3c1c68f3100060f2c0688e88871f04d479a838f1e620b7400143c189ba41ca1c7c003026a3cd40508e951e6d09ce17e8e60826b3bdc09a83971c2a04ec0a08ef31d86109407f81ac826b04d479b800305c644647984135826a3854139826308f61a62139c1351c2a152c8898ec31e720a2c13983e6826b04d400142978a620a5a09ac1351e620e5417641359d2a0e3c7798e15026a152c76143bd9c7a3f1419b8f9687772a9c54488df0b662a4a1d2cd2b0e5108b6311902e82cb02f40b2874304590e0e23f809484c3098434287848703108c12542f385ea0bcc478437f8c7a241a066c2d326d203321bec03303a50dee7348e71086a39521bcc4b309f90dde28684e905ba0cc21bac2ff04310dbe2d48df880d70dbc035437386de15921b8c36f0ad10d761b783f281730dbc1ae406780ce02e21b6c3e90171019603280b886c70dfc05c435b88e202e219bc37b01710c6e1bc80b885f30ddc05c42ed86ea02e2171c37301710b761b880b8859f0d6c05c42bb870602e2152c381017102861be80b880fb028403e416d89b205b208cc4e102310a8617b8284839b073437340fd8c4e03f206dc55301b50a7e18487de853b0c249f5429b857600c2144c3d7006109fe16782dc84c714bc2e042358d5a00c2118c795006108be184940c84530bfc2c5420f81f645c2106c0fb22a1081e07d91ca84031b6ca6341f1856a29f20f1cc8118522c3c8448c8883432c0c6378c69211230720c2c6751d1505de26d826a82e714bc317415f87ba123c1ec415d85ea1a6c3f6876482b710e40b9810c8267445c1fd90e4824f11dc05c40b3a07a44c435940ad815a11bc10e84db098620941f340ad89920aa417640a78faa10d42198f0881431c0c78d843d1fa9020e77e87d5086e3daa040c4b5078501f67888f9f086e3ea2030c65f0ca5013e01f853d001201842af8ccf030a01f402785ef01aa02841aa8081040e1f24056820d240a41c413182a527da05dc1c3836c810302840418009007e333c03e855f030a035402785ef1afa02040b792a503de02ea040c04f1afa14f401f80a100fa00241aa8ccf0abe061406a85ef00c245f41fd80b30036029c04081e302ee1f9425840b3824a3fba050c009007e333c03e855f030a035402785ef00c2375c05780b11cb60f041df8d7d016642a495280a108060db2050c1e32299020e004803f199e446403e853d0abe061406a804f0bde0e24030851b0106028405780b1013e396c1df8d7d03e2101425892a503c5028601f853d06aa02846be93db214a4624150815b0b39028629e803f06aa0ff400482070f9208346bb90710fa61672041c55f00fa061406a83b9084d01fe95886850c8649041d28e66809f01f401f8ccf22320e24027855f030a01840d180a1034201fc118823702b901fe29e803f0012446403e80a103420d5402781a30abe061403080d5194e084435a815f00fe049c053407f999e157c0c280d506aa) (ReplayFast.packedGroup 6 0x76e26e800683af11ec00341b78902001a0dac47f000d06762598006832f1b8400341958db6001a0c2c4df000d05d636b800682e313ec003416f89ee001a0b2c4f5000d057e279800682b312d4003414d871e1eba0a4c69d09b2052491086df0ffa1c6c3a6840b0f6504f600394c50b1a19fa08ed3270d95045634882ab28963f1a07fc4f1000d03e606980f7800e156425a8d1b0ec2146a078c0071cce05ea06cc007096a1cdc28d8593077e0f0a060c001012502ae00380ab096a030472d40c98162413469a8227064a06f2060d26521d902fe0ba8006813b0ca4207409383d647f203dd0ef1da500ee73b8006806305c4003402fa59a051ca3c402589f2001a00ac00709f2092a003c52b02de0b0c01d852b002a01ec0128031000e11cc32387070531001e295803b005e0054018800708520f82003c52b007600bc003801500f64d94154403b800e00540128269007613b4105859701fe0614161403b807600c4132800708a100ee003850700760054239852b02de0b0c003802504d23a2c05f871a807714ac0b782c3000e005403d81f3004a09a401d852b02de104c161403b8876142c1ed4007812600540128269006203fc161852b005e09e4003842708de0c643cc803b07d64e8c394900d267e211c266403ba8b61262003c0ff012614ac01782790586001c209846e800f03fc049852b005e001c018801504f20b0c1f084730076219c65f4007802a032401282690062043c2ed85af000e3bac767861f1dbd024e00a82e680770094237807b04d216642cf84cd0162053419e84bb288209e439e85e306da171200ac52b002a0094018856f002a05bc01d82c2802b005414b809d002a0c8c06c80c9296603b49c1828f0a220974049807b05fe00940188599018201042e8819d0a6503b636386c50c41027600a8323004a09a403d80d90192027406780d3052e52cc8ca86c515ea044c2a483810a620844146409d80f6510400a8323013a0654076819d04ba0a5a076c07b013a065c00a832305fe08640f482d7052d0276049807b05fe00940188217059214cc77740158126005403d82ff01920094018818b212a034c12a922725564ae47f7870a8127005406c807b05fe032401880b1012640740c592ab05a614ac84a833504aa489c95c8fef2272530c9de9302812714ac03d80b12882005406c82ff01920094018809d01320a5ca59825d063e217c3748159252a04549c180ed01260f8c3f084891f3e3f4c1e98eaa81db01ec05880c9004a09a4113811321de082201dc0d900f607b469587fd0e5203dc92d803a813b01ec04e81e905a603640128031052e52cc07c91950dd206d434191290b9a065ca34409d80f602c4a2082ff042600249528296802b03b400a801900f60bfc0088121001205440f392a501b2027480e81b681db01ec0f382ff013a40740a880d9004a0e1480c853681b301ec13b852a80f701ec295802f01fe0b0c06c803109ca11bc25c84c281b3009427f407b84f203c42d382c301da01ec01884e508de036407580f3027a0f9a078c16f01db01ec347802504d200c461d8243050218fc2d08f8d0ffe351a03dc4ef0a0a1a3c19d83cf00620f4401282690e721fe406285e3078e1ca4396816f0e3a403438282c305e63a2c6df87571aa64bc4206864d01d603b4078833921260f5419e836d023a057c03d82cf04f505763098f8e827b0094134831902ba408412b817f0541032609e80c905cd04f629581d702de04f416187990e2e13840458fda827b059409e81d703b2032417b822303b614bc2a9802500620a84145859d220e11f48d2416583ae076406482f70446076c2d6813d15f6059475b81411c0d05960eb81db004a09a401886170c3a19846e78e1102823afa09ec0eb02de0b0c06cc025006213941598a70819300c409e852b03ae05bc16181d9019203ac12e82f7050e193408181a301b200c40eb81a3027a14ac0b782c3004a076406480eb04ba0bdc143864d020613ac132831929661ba42a991a5063e06a429780fb1d8a4a9410781e10cba1a0c8ca882b022e44cc9c185dd02ca34d209ec52b03ae068c0ec816f058609e43cc813d08de409c953413d8f32075c0d1816f08de04f401285530f3d04f60188279004a154c22e81d703b604f408780070b5e176c66e8e02827b0c641618031067a081409e41d7852e009429585d303ad036606c826483db0094134803104ca10bc11f865109d50366012826900620ec2060c5990b22010480c40ad80a61fa2054cd871ec2070c0e781d1000638ac2548f92804b02a429c8024807710f423a4025843a11bc0548799004a03fc05640258a56156c18e814b015214ac3cc82f508ca0cac0fb87fd0e5215fc9108d5f19be4cec19085dd0ce200ec05e823d05b207b4162859914e24a7465f80d9004a1fac3fa92cf01810b163cc82f505ee1444334855301aa022c9fa8dbf0a361c9445487f724e107de17a82f70d361c748068dbf197e07dc16282571ab515fe3948cdf257a1692232c0a90f3215fc2e380b112964a649558d2b0ffa1ca49108d5f26761774338803b022e3a3c8a184648b0324fc319457f8a5616049b2857e8b031334697832a89c333c42cc842a87f317ac2f387da840b1334102832a8153160429586250f3205bc1618d97005e09e4270858708de0c640548d1728b6)) (q (ReplayFast.packedGroup 6 0x3a2099c527003d0296003801f010649cc01980770002034c06883b723fa32741ff8255014a0dbc87581f70c09001e2ee81ed006200e410880070266054e4b088c310b625da099c01f01a618a410885dd00723d440d3813308120dfc8d185e507ad04ce108801f01a600e40dc82230482054c39481331462508c644413382660c4c98d8a1a84830bdc9108a2e8447007c01c8f51234617941bb8b068373007c06880390ffa200c38e900d0e5e06e40a98dbf197e468c2f28b0703fe120a0dcc2f7145e52e464341a7817e30f405f8c3b0bba042c099c2f51c3a488409b94728107014c00f407d80fa0c5430f8082824f007c0198240820b2ce41568b4880bf0d6c5b5405796d22d241288a448073007c0ed80391afe098c8ed83fb24e60004146805f0266503c1d18056813b00ac99c8d7c80bf076c8ed8033063e088c7339052807300c400f803300be00e4046c3fb01c100e600f803300a601dc01c81a300be414c0d3917b0531017e00f803300a601dc01c81a3034e49cc29381db056605640f680c7017e034c00d8001080622ac64e83a322f6085c1bb803b05324454140828b06a6144c87081130c620a9a01cc01f03b600e415980d300be0fec88c92d480bf076c019835323fa143c4a5917b25a900e600f8033006200e40d680e122320a6201cc01f0066014c03b81db07f60a0c96a81ab22f5007e00f80d5007200c404683530ea2143c1258369268e017c2ce408d811a4464125408d811a5144082809c821702fc4fa409d813a3f0472382ed1f49041600f80d500723a5c297815f0002049c72d8105034a35d2082c01f01aa00e474b815f0002049c72d852f020a154c0d48584820b007c06a80391d2e057c000867d011a51441b38097025a154c0dc845d03b208440828693025a042c075859c8217035409383b9017e042c8ce87b705b20b2c20f82851b95049e0a783ff2299042e29780d5007200c42a9851b07fa4f6c8a6810b1a25023600f80d506ce025c01c80bf03b60fec1078001011a14bc74b813305763d548a683b90162084416a814f05be1edc67c8d1f0ede0ab459f8ad7101a303a046c001049602348a68296803f446400f40578a9e445200fc24b003e015c082852f025a1b342a981a30b0904160c682dd0f21027604e836306363e7204ece3505ba38fa02bc24b0a5e033c04e820b0556153c02b80fb008a04141519102820b076c0ce83fb0962021402b8e67020a1dac140409d849614bc00f80cf211e0d4c0ac8439013a252c1e1803b05320e8c2a78d15220502760ed908f03da14bc183832b013a1184093811714220ce41368c7a803f446412b800d003e391a12bd1190496007c06782571c5a38dc1e48e4484af0cec3158627253207b200fd1190496007c17240cb835a082c877401f803e0bb4067824b019606340a08fc11db2003401e82e70ed5032e3168fc0803f092c7c8801f092e032c3168fa481970b94125401f819e092c00f80690b063e44735824b1e7e0ae419d84ae803f3d8c7c8861d0b32033c735801f0a5e032c3158257033a05c494c9069066a3cfc21c8069043e050a065cf63019e39ac7c8861d0b32007c6c5852f0c66003402c855305ce032c6ed8585043e0b0c0e0814286cf06740ac91788483014c8b940b784822d7c05b8906869f0dac1a7836686d70d3c7f243679fd618547c6434f869e183430d8f8e869f3f9c3088f868677153422e4339a0220d6c1058c80847b0ad437140ef847a03bc8ae43358c460d42172c55308b90b1e1078366830f402c17240cd858e03320b9cc3b15ce24f46978c1a829b241c5bd8cb916c9019601880e0803b39ac1718e74801b00940188335049641a474b8173029a007401c84e9042e2bfc22b806500d20ce473880031db23ee40c3800d0e650ce624b82ed075e39aa19ac02501a60cd46bf906900663a4c274821715fe11641718e6b075e3e8219ac0d3004a39c46bf8334829b18b40a6845c866b3e447b78fb720d200cc2a280031d26379c23890670c361efc8d3432186b60624190432b8c5a162214bc2970aea419214bc32306ca00041fd81db033a023425883a906a218bc00782968647423c1a6809b069e143c31c824a86430d6c1ac8f90813b061404e42fb8a3617cc17d4297833a0a5c046801117090c7e0ac815120450aee0ed845d0576154218cc8c314e228ba111c2ab2526088a183c1db0c5a083c0f68676809f013c0ef42fda7124cba17cc2fd060e3eec17c8f96860f02841718fa285fb3f4c7d382dd1f89001e25b800682f705ec00340498092001a17bc4e7000d0b9e294800685cb0dac00342d788ee001a169c4cb000d0b3e81f8006858b405c00341818302001a161c4c9000d0ace1be8006855751b4003427384e6001a154c3d9000d0a861c1800685333984003429786f2001a146c3c1000d0a061ee800684f70e4400340818102001a13cc307000d09de1fa800684d319fc00342018402001a132c2fd000d095e172800683a7074c0034095812a001a121c793000d06ce0d98006847f1bc400341398272001a077c0ef000d08f6a638006844f39cc0034223870e001a10ed0f7000d0866699800684233494003420f9a42001a105c56b000d08263e58006840b336400341f79eae001a0f6cd45000d07ae6a5800683d3363c00341e7a3aa001a0f0c7e5000d) (q (ReplayFast.packedGroup 6 0x2f82141c2831e06184c78342838c2e187c78f4279864a122a13ac03303824492078c40301e240a401d40f9867e03e20b0c1610989017e610893d29be1c6c614900900bd096617988f31875089e1cc82630182001a10dd119067e0e2c2af851b0746070402a838902b20cfc1a0917d15ea031c106421582b2146c1d186d2841b076c997836101f62022104c1590a361734a3b41e98182121a02ac0550a0506a60a7852c831f03ec19f800082ef31944a68c5918ce281c2428c5a82bb3ddc0ae8f86825710747c04129886e3e92093c513266503f6a4d894c81d318d470b8579003d02ee2438006806b153401a852f01f603fc0db862b033a35fc74b83f30832003c02286ab01a900d601a862b024e0e640174035817618ac0ce8171098e129425181270afa0604018803501fa177408b812d1b56097407480eb287e3b1c87780d5285e0bfc9478581252a0c3405f803102521d14280815313222a8c0bb8aa4825302fc01882b513ea24f4a2e8c3a81d3049c1cc8ee8817702fc09440358a9a0c24015915f03d200d431581b9207a0b3405d8279025102ee05d802b22be00d4315854d037207a40748129841a049a05dc309006a18ac099820f211d02765ae8c60806b153422e802b22be07a401a8075210608bc33740358a9a117405d81b503ee00ac8af9047006a02748de40358256153422e80bb036a07dc01580350e46035201ac1b5006200d42ce9137285e440c89f812882570c242a6845d017606d40fb81db006200ac8af869f045e0a7418186630b2622ac39180d5285e086c7a081290b3902ee2a6802b22be0c2405d822f053a0c0c16786630b2604ac0af8dbb0fa60a12095c22f0cc646f205dc02b22be1534095845c806b00d40c780ba82570c2405281f703d21a7c337848d1b9601d40d18601035208243dd85930062096409584450b3a08540c682270c3a108413a84b082570a3c095926509590966184810f223e1674113812b059a039492b4253915a264c4c38d2f12f5090ea3580231eb5041e06980d1020d08b6069807304330dbc2d14097a2ca06dc04b404f809e092a0c0c259017e0604106c57d0cdd06060ca8259017e06040f58dca8303065431a85f5216e090c2cc8041030a00c412c80bf04321b240c081590b7e171c2e19259041a0c2c32482bc830306040ca8243030a087410c83970a6a459412983548303065431a85f5030a096405f8243043a05c411681811b95096612c8075050615f41218195030a08741c991651a690a0e0ca8185089e0aa2140c195030a0aa42ec923d0d2e1a541004259832a188c12c4267993a0d5212cc195030a0aa412bc0bf0581095639d882f1435094e21c80d4848702fc0ca8185048615dc154857d0581090e0ca8636848352ec57342358562246a116d1b920dd089692c82fa84470c4444e421185d20bac4ba41d3842e44bc9b541b9846a0b3a0d3c3f701ea29eca6f41878a9a1db20c1d3b91c6d050e2ef85e3121504ce0ed81b502e103be1db93c8803f04cc00f80ef05da392a099cfc71f3a0cdc71f40ef85c6007a060c0c1017e06dc212842327ca19ba060c0ff017e04cc0db800106961064060914d01de19ba099c2db059a34e433740ef884a108c0c1825306e903a624380a5814a03bc07480bf091a00940998e290c3a38fa099c1b70062043c01281330c3a248a099c1b70062043c01281411da1008e0118ddf0e6a0712074c0bf01d1021e1588086820b009431b40ef836e03bc018810e81df00940528e4f02823bc2074c02526ee19ba052c075017e19ba048c0e901220bb418d8fb922320292074d11901223e541b18497014b009426b4091a23238c471d82dd092e0094727408386ca076c04181d30022003c1b482590a1e0d348428242810712fc84c406980aa00cc0c3400d872e00cc13190c923fa143c8bd80250c6e0b4c006406781de17fa006c52f0a7a003406780d3205e024403382ed05c6392a033c34f00060ef471f806900ce0cdc7538f7101063f0a048c34f003e38ac00183bd1ec23e5474e806900ce020e1128142803f3eac1528e34801b40bc0038467001a0d24297853d0bca0d3c01c801f1f5e3eac7b68fb1058639bc0e382b88073000c6d68b18803f0b8c1e48fe6801b41a4817850f08ba0d3c63082170a1e1174018896f16320cc4286809105c639e2003c01f006600e40938f51000e41a419183511ff606740698377042e003431b8171030a08b41a78b18801b007c00380391ea2003401c801f000e3fec8348f5101a60ddc10b81a680bf30f4a5c89f4803711a46134007803e034c003929902be061401c8f51024e006c02f81ab0346486482e83ed05f1017e01c801f025a001c0699299003601b401991fd01a202fc02f82b71fde372a02fc039003e001c0af80d11ea2017c1ad850080bf02fc00f812700723d4406883e9020a031450d401b9bca007a003c01f00723d44093800705f200cc06883e900a601dc00d81a3025a0f341e98f91003b04fc786401b803e034401c8f51024e0be41f48321143603141e683d300be3e42003c1ed003e00cc069808300ee001c05282e70036007c069894b0382049c01c8f51006603441f483ab0266120c10b8377034e03a41a9851d2212007473840e980721fec1a480e8834f0d6c58740e9803e034c01c80f722ba099c32281a31ea6) (ReplayFast.packedGroup 6 0x384c7898f1d2226088402a8293021a3cb479781c11e5614842a3863b0c26159c31a87bf114217a464b401581f2005470990ad00433c4c1e580d11d0d005600980151e46018c1258063024d00561c58f13002607b40c283c91e56061c94c80cf07963a1a009c013067e0e241cb83950682384c07f8f131e4606dc69e8d3f002a45341338e571e521f147854015872a3c8c1c48f1300260eac78c83971c26011c0328ec10042019c202801500d61c3c3bf835d0c3e3c2a033c4a7072a3c8c1c48f130a8a004c1d58f1907923cac07f8165036e06d469e921b080e145c28c864300ce3cb4305852106e60d72009c3971c2603fc0b283891e260e547918f19036e06d469e8d3f03663bec1e583c91d0e3cac74884b1026237540e68013068e182c30c81f3080e406c79440659e320e2478983951e4606dc01e813107560e2478983951e46151478c81b700ca3ca428f861906ba1e043e181d506e1019601e80ff1a7a34fc0328c9c826306cc1aa8efb0a6a375430c8f28824f00bc7098f1907120a92086c18504420a4c365410593ea047c02b40ed817e02ec07686350cde15640dc4101927a2f9c61089f510b230ea07cc1db036a07b2076c57d0ae206e4337406d8002121c2128423083207a407f8031004a007c068803300da49cc0fa811512de024c0768fc701ef3eac1e58eb081db009406880ed1dc603cc1da8bd081db034c01281e903820b8c7518f6d1cde158c293869881273f347d782e31fc901c6003807100fa03fc07680f7194203e41718cab0126000a07ccca11962024c70c40f780fa01c405d8007018205fc0ef40ed80fa01c405d8007018203fc17683371b52369c0ef8093800e41a401f8093020901f605d8007018201f40ce80ff083214bc2b980fb0b320104258829500e2025c074d32501a901f605d800701d200d403e40e980e2024405d8007018214bc2b980fb01fe00c40768cf3016206a41ac8025059a0b6c06080bf0c6617740d280e91a722192074c93701d22b82076c0bb000e03fc20c80c10a5e15cc07d831f00e2035401280e781ce18ca074c9f110fa2d22073c239198501c605d8007018203fc038806d0832108c212927301ce14bc2b98d7f03ba03ec8a580bf051635740fa8359178603b4074869881db0ac457040e984de09c46758ce081cf02ec00380c100da49cc20c807101fe039c00081f481cf041400340c9815a065403b818103d209140c2832d019203a431a8201298a1b4429786951b960b44073818101760a24140865d1d0903a607381950302189c07440e7830202ec0ca8633006a18da064ca1b015a06140ca8077030207a435882a9025a08fc1ac82551e2502b65188a1b09a601dc05680af145e065c0f389ab0562275c14d82890372281c24385f719a22702057c22314620ac415689d713d220844d5849320061b0c0d18884815b0ad44c84077817e27d400382b51322016603a857d0892130202bd3d3187a20f44fa40438382005c093851700ae364c9ad8059037602b40214059802e146428b85131946039c1038059046e032202bc1c1002e049c0e5401780ae005c03b4057802a001c00a80570436092c2b8852f042a0ee4112833d038203b414d93c5015e02c46c9828b268e498a076c05704360cf400a824b0a5e07042b8821507720894057810f24da167203bc007002b005407680f7004a01dc31a40f7802e005607680570436005400f40ed83820e542a9914081b706149e54017817e005a03ec0250c65005e03e86ff00ae005c0d881af0352036c073c1c101cd036e06d81cf039204d2073cdaf0395005e37f833d0382039c9739263002e003c337825d26564fd4180810c81cf1bfc02b833d0382072c9ad8d9304ba02b417f803101aa00ac0ad9266815b0704231407d8dfe015c10d81c10cde1d8c03e8559015a4564302911b218603b408a40ad8382015c10d807d26ae00940e0805704361bfc03e85590ec602b40f5904720ba0452056c1c100ae086c03e9357036a1564a4f85fb280d01f63b1807d015a040471080db1ee502b61e486171c3d01f671381c303a2386c06d8e4880ef015c0e081cb067e364c05880f680af01f402b81c101f202fc0c08077011b0ad43b74057838201dc03e80f9067a00c411380bf011a09441268247168e015c4da8aad11f611ac268802b02c630ea046c0d1038201f407c806f035201dc10d808d041200c411380ad02ba044c0af80e704ea04c46b58317193a039436741318436070403b807d01f20344056808d0412089c19e803101ce09d40ae815f017e01bc0d4823d022604c46bd8f69193a10d420380e5050509d65ab8e991ed20f2c7ba40e78436070407c8113076e05740af80bf00de06a419f833d23be1a840fb8c9d083619bc20380e101ce4f52056c1c100ee02b2113c1c1017e12f2104c1c100fa0e5c07cc1e9000d02360e0822680fb07041138077038201f406092cb001901f600380bf043607048ef833f01a60344037807d1b2600c403b80f9094e100c046810724fe19ba07cc1db25a901f60ed815902e200ac10484550a2a00ec62486eb0aaa3a3a03bc1c100fa02fc019822700a601dc19f85f30c6249640d882c080fb031c05f81c10436089c0688275072e0cfc2d180f904f24b1c2ae807d050b100c16b407d825a01f415a82af17c901f603e82b5055e)))) (q (q (ReplayFast.packedGroup 6 0x45c00e8033006a00046b58e211ede01bc03981451d9600c40af80dd2162414c87785a304160fec18f868b00ad00e615a81c1002a12f401a8019006f093457340199dfe04fc7b74015806a00740088019049638dc6568023031a051471f8dfb0c5600c40af803d216243cc71e83d3002a37ca00cc035017e00040c0800d00ea01bc03980d301a201dc01b8039022e00642ee804d9c3a011e61e82b515490066000800d00ea01bc03980d301a200e436780e500323b1c0b7815f017e0074011866f04fe12c41cc8631052a48ea01cc035017e00040c0801d0046095c337804700720c548b0808d151d00e62368e8d0aba44148b18038808f0074011862b0c5201148c585550d4636bc890812f0a1a28f2022d1610fd100de0008075017e011401b82c0808b0004006816f02be00d400e8023008a082c1fd804d0b464b7c02386850d1a0e9c1a1851a809b0fec0cb818100320374092833d21e209fc2294045800201d405f8045024a0b02022c00100ea00d405f80450e9600ea023c001001a05bc0af84b105c2041a022c001006201cc8588075001a065c2538401020e0b6416592670cdd00de00080d3001a05bc0398181006a05ec14c84610556168c25384010d1a041c1b786d303de18240534035803a0094019c00d1c7d008e0008151029e168c655401f804a004a00ec13b003a070400f874b00ba00c406581cf1335007e0e78efe803b04ec031801d002600940c6401d8282018c018801d007e1c34771401d806205040a38011008e018c000802502be092c7b78ed91b4a368c297803d035a10b420f833d21e6007400f862d1f72008c6ec8002803f455c1059420803b00c40a38141004a3b6433580dd1b4636947b7816f02be02fc000857d003a1bac8c08fb919e2008c01b800304fa13f412780b7111a06442d4832904b500760158d51045d0056042876a802300540088e2b028e3e4200ac0251f3900460068025000201d47c891531f2600547cd8543003a3e64290863b01524b140088a850f7a02fc2359145231a0b0200ecf91006204fc0a28f0d1da610b40d640159f22000403a874b003900460008f9100de01d41058a8f028a01ec18a400f862a2a3a003c62b0fdd000688c8001000e0094006801e80030b94000852f000e03042b980fb083203fc0ce800f0b32025c31682950082003407484b0801f000429780070182003c00881d9042d00460589414801f001c01282e5000202fc007800703ae01f4006863301220044067805b1eda07f4737401185ca18cc003800101820b940eb803501fe14bc2b980fb001a035420c914d00020b9400381d700fa01946ce400f800e009429782e5000e00040eb80ff001e0aa40968014801f0004172800703ae18cc01a834b08460b1407f8031001a14bc060857301f6003c18580110be600cc11985a904764df2019c0d507720694055401180020b9400381d70c6600d4297800f01fe00c4478800d018215cc07d807d0832152c00880d5229a01946858ced01e614fa007c2e50002001c0eb8633006a03fc006852f018215cc07d8419001e004406a914d05b60b3469c4011819e111a007c52f05ca001c00080c103ae17cc9ed81a30d250006172800727fa098c3a880d5004a004407393fd0ea2003c022800702ca009424380ef0002110c00a4021a37a0fc410b400d801a015400680211f8251d4010800d1f8200c4003807300a50086006800700e600c40688021009a00cc028838d079605147d2405187960e3476b4033801a0344018800700e63aa40288021006601347414051801a0152019c00d01a20514757400d872e0054000806900660144939800d00cd01a600a8033001a01a403882e4806701442258032801b113400640558732001a029c1451dc60136763820f216100fe026824b0a5e001c7238fc11f4a011c1e48fdf00a63f7402a803f03c204cc0178ee9287e140202acf811c8e090c003404d809a00c402e8ee9035a083c87740538c4e014c184815902ad014e0b88185030d013609f80128043015407b8055002a014c9398273002601ac0368ea31d3600840268545079202e475a876900ea15648338daf1bce1a62036c06b00aa0054029927323be09cc03a806d11c20f2c0418f470a7a44142ac83cd1f61020e0e38109018a262a036c01500ea014c939805504e604ac30f83cb02521d249658699043e1502035c06b01a63942035c0550796034c7374055871a005201cd40b0af500ce16380ba802b0054019800700d601a4036820f0136432413191a3076606642f283ab0a3a144c08a80d101a6082401c82e300a901b600a806b00d2001c03882e500d901ae0038221215a0036107800c80d3001c88980011b3a3db47d987b91f561484033820f013643248d183b30756144c7a3809301a2034c10481fb1d4644247374067800e00cc05d841901fe01b40fa863680ab39e47f28eb11eba01e40ff8c9a80433abc21a8ea2802b00542b09119003d005600a8e4b000e152c48140158276004e78c8055004200546bf8013005d008602a801300ce008412540679e4601541c6812680ab005402a8f23054a0b8c0508e131e2601a478e4055802a34f469f8d7f0106384c1768f12802b005402a80671e260b741768f1d0f72384a033c055002a01968329451001e083c3a84055802a3c8c15282e30142) (ReplayFast.packedGroup 6 0x6c804801515d627e401587f9095644bc5a94015803a00cc005929903da006c801815907860e7c05f877d133a4d7c35f89dd0ce2005200dc0bf0e36355c61d802b04ed002e01980f5003a001c05f808b0162055438d9003006a002c00d899d241a2baa005c007003a00cc07a80350116055438d90032012034c000833f017e27cc61c94b9257a4cec6138be5022e0bf407d92210042002a00dc2f1000e007401980f5006a022c0aa87250fee1c6c80183b9013e034c000833f067a0d040ac80bf0eca30ec01b824b041a0e740d3801a806f034c0ac8001067a00cc07a803702be1a7c003801d006a022c0aa871f0f1a0ee4067834100620e2c001803b008212c40708e8107963b5201dc0f5017e183c30e803b045e193420a8417187a27d42488148807700c40878cee806f000401f838b022900d605880bf03ee30ec5388c350b422b9a019c001067a02fc00e8c208043076c1dc81af077d0076000833d000e02fc00e802114220dfc979871d0eba28a41118a1b28b203e406f89aa80430074000833d000e0084014c2e9017e325c25e888d18e6068c97986a916ed008600e82ad056a0ba4000833d004200a403a804f0716000c01992f118f62fd426d880f03462d92019c71b0e3a400c3ae93e1295a185c9108b2080532a1451e87d125e5008600e8007017e00ac05892990dd607b200ec2ad05620ad4000833d000e00c40c281f703da0074010837f10ca320450d8a8f190e00645ff4021800e000419e82b505620ab40fb818503da0074979871d0eba03d4018802129ce28a418c8a2f1322275c2d08d011042046a010c00700020cf415a82b1055a07dc0c281ed003a4bcc38e875d05d202fc9f08021097a12344468027992a20840d194948043001c000833d056a0ac415681f7030a07b400e92f30e3a1d7417493e106221a84a2c8249004236d458f802396f64a3c5eb4021800e000419e82b505620ab419f81f7030a07b400e80f50062012408180b11b8a021c38b80150df900760188a1118e62a145fa8bb918f200664108048802b00041a08159016202048cb8122801300c4462925b125d001e000833d02b2000419f80070c6218dc2ee815f032e009403b801900120d5c2ab838d01f600541b081a901b2136420084b1229a0e7c06a80bd07bd005603b80190bba00040c080bf0062016c06a808b0162017c00a82b5009e2a3a00ac0310002060408f90d31c3a40240a98c9909262c82004c0070c6e065c01280770c6217740008181017e092c03a8009002a047c0264015800201d405f85dd058219bc037927301a6000c00c818118d6005436f91c91c3a1c6c1e58117008a1d2405f8031042e0964978833111e1005605f803107760ad46164009800e18dc012824b0002056406991970b4601bc939815f00ea18c41a0818101e201fc1424007802a00042be80b11b26033c1ca80770756182c1c5800306ba1e0c389833f0ae203ec1cc8341006200fc0af862b000e0d140c4914d01c200241e680c3079638cc0e28f688013051c004401580020e5403b84d9073215f41a08159006203548cb801503a602640ad859c802b00041ca807700320e6406a80bd0afa005200cc001030202fc18e83111879005603b816b0e52081401880bf04b2005449e871d017e4bc461040158e521c7401882b50ef500461ca8114801f135408f8564801337d40a28df0800700d400e8001001201740018075030600c482982a30195000e004805d0006154c01a801d0002498c0de874b001e50841cc8182801f00d400e820b22aa0494018800f1c6e05140d68dfa801f08b400040098006000401a83990319000e01a80110032003c000824b00de01d48ef8009002a02fc06980231d1a000c010829902f6129c10c4003806a0064000824b00ea364c001800906f607e451e402388c20c54010ca3b151a093c5324011806a00041258075001e364c001806f001200443a5803101a2034c06580210d9e04b406b8291004605147db87dd0a8a148c250402380023b6476d8ee11cfe394c2a28523258a10cc0258079004e1422010c001006a092c03a874b00de003c01880cb01a603446c980090022082c8aa803b0806168c0838df924fe1fa438882ee801f00c40f98001006a092c03a91df0012003c001803700521d2c3358021075602c419e87111db6394c0688523221239fa010c0350496008c0698020804700ac01a824b003a00cc00a8023033a082c36780e502be034c0884029806a003c01b80310002092c03a91df0012005401e833d068600ac000806f00ea034406982c9042e03340cf87c1005100f608787111db204fc75c40378002092c037807523be0bfc090825f25723fbc14391a101620794109400f800200d41258075001200740118749006e11840074037806a00048ef853d049601d400e802300de36bc2ac85150a2e1d249ad80310012005495a80cb006e4f5201cc3a5284500de0158001153a4f14089833d0df5002600e8015006a008c00081c1006e00c40158039049604bc9ad806f001214f43a491210a2e14542ac80170ba246f4089820b192a25bc6408a291a560c54394812d2972508c05f80db187100e601b803922a600240e08035003a008c0c6935b00ba154c8904039806e070400e8015000635bc069936325cd00de05f81c1002a0ad401c84bd006e)) (q (ReplayFast.packedGroup 6 0x5403b802b0216001c5038a29002f080c4d54015945e067400081b7017e01dc00a86eb02e2131c00b810b000e0ad40578569130d005e00081b700ee28a200ac001036e01dc514810b000e005400b8a09040626b200bc001036e01dc003801500c2042c0188cbf0fee1c2415a8d0104a6005c08581a30085005e0038031061e515c4cb4015800e281c00a80eb0bf228ba00aca2f000206dc03b810b0b3e4cfc94e8a710fee022c0798709056a0ab4680801512fe271c0d189b0802b001c1f78089031625f2008c02b0d11001e00d8011017e005c61d8015000e166453880f51841005e000801701f206d40fb80070b86006c01586a7002a004405f86a504ee30844fa8c3d0cea529a00bc0070b86006c0158015002202fc00b81f7003e309c5708c1d294e1c6c8018011017e11a200fc011017e27d400b801b002202fc61081f7002a004405f801e802f006c00a8011017e005c6108c2913ea007e29d8c3c802f009400385b70b92004405f8269025a058400f400386ae0f2c00140158066004600d80070022170c02085990062005c00a803b00964e443f594cf12c1005e0208001002201443268031008a01d415688db125a4ac400b4051800e166402080110b86006c01885c711e225d401890bf0fee1c2415694ab056a02d40a6401180820044026c03112dd01060088041009a001c2e1801b005228a2026c0070b86172405f818502ea04f444640418022001c2cc8031000201040c0801b192a133c5384041800e16640008041009a02b419e804f14e232fc07a81370fd6064c63d404f990e508c3948ccd18f10136020801100360082020c041000203e405f86eb008b000407c81b503b6001c31680448083000407c80bf0dd60004068807501f206d40ed80070b3201040ac80770c520c4426c83b7071a0ccc00181890a2e005c1358aa2808b001c2cc804100024cbc0c78304807700c44ba4011809e00ec00880070b32088c02280b100a252d40264051807600040278159017e182c37581330062116a027c001055a0ad401d80110812182c003859900621a840c2804b0622011405885bb067e013411a88db125a489c04485bd22ba199a026c04b062201140188211055a0ac407a92f314e21c74011875d02f9012e018831901ea230a022c03104220114478945712e9011620480f508be29c41278b1e80870ab405f8c0d29ce3b24120403b8002001c2e4803b055a010c0c281f702ea04f40da8bfe80870ab415a860b002200ec015803127e2001c05f81e3044600f4197875d0e3a4bc411a88db125a06ac130403d849e092451e8ad703462ad201dc0070b920044018802b007600f400788f10a762c8201ec0311356088c461875f294d00ee218818502ea04f4096873b0025004601d80110056006c508800f160d008e0118c0c807700ec008c011003631e201dc001067a00ac01e803b0eb652b4583403b808a010c0ba80070d5e00ec012815f20064d2c00385b70d3e16640208001193a100400b856d15120d7c03a88830495011602181750056182c05f81a0808700ec008800102b204cc02187a318d5010e0ac800102660cf4636403b800200ec000833d0062043c008860b017e010c0228c6d033600ac581824f034205d47684045800206d402281f705622eea022c001036a01141588bbc808b0ba4018810f000209b454582b1093e01d45264043806200044a9895b036a00ac0fb83ac807b00ec00040118002004401dc33d14210046008801b867a0002008c0150622001c2cc8a71197e002e3f58137201205a2003c001001606d40db803b18d6000400581b70076284400381b5014a006c00880212846003c01e83a5160d00f601d8001000e002c012800d0086029416781b716121c54543403b800e002c00081b5036e009405282cf00360044010800d00860dfc01bcc8705d24bc439287f7055a1d945478bff10422c3a010c2e9145231cc978871b2012508c6404011800e02fc61a800b004a0044000401b800e002c018800112de0094008401580622562005c00b0062000419e8959006e00ec00d802103ee00041a0833f01f2002c0038031055a25bc4ba892d009202c400a40218016001c018803d09c60084a58403d801600c401e804500421e6a022c0310286242c0b680c5045500f600080f90016001c05f80312112037c478403b801600ec01889608077006c01b84d90296508c1fb846b023e1ca43958701087e0d5c00183c907960f143a68dc11a6233dc11c86cc806f002c01ac031118500860638001067e0d0400a8e6701a60bf407d8020806700c400ec0bf1279006e01880bf001624f200ac159232e0f0c73380e30d1a4902005c0010682001c0ac80bf003a00cc07a800b25320f0c8cb894b03da0e7c00a89f309b200d401b8c2700761c6ca53801a807702fc4f990090efa42ac61c811917c900d605f89f301ea1e243c790090e4a1fe4a539447169a2b948978bd0802b0004005929903da00cc00e833d017e005401a8c3b02ea110201ac0f5017e355c38f878d006900de1fb846b082100d61ce935918510056000800b129605648cb801d067a0d0405f8031002a07dc08c8100802b0004005929902b20f0c1cf894b232e00cc00e8341017e0054a53871b200630f43be935f0d7e2774338808e802b0004005929903da00cc00e833d017e) (q (ReplayFast.packedGroup 5 0x2600580310026000c3ad90030012003c4bb40098026002c0088007006248344a84003801600c4001801b12ea000c009800b000e00c4004875b0eba4024806949b0eed0026005803100260044a568d01001a23c2001c0110026002c0188003295a23c40048167001b08d40448906801300c40058001036a07dc4ba4003800206d40fb8011000e002c01884d900261d6c3ae90092082403488e8003002a253c00482bf00190056009800b000e00c407e4013809a002e00580bf002a004c61a40158016001c05f8c1a8027002c05f866d15ce0f941d080bf0056339461d400f8022136c2ef920d200e0e841f2880100062042006c3a11045002e00582ad056a000400781b5002a02fc01880190056005c375800d041e04cc774802f0c9e126c858810f005a004c00284388033001c018803d0032080c0bc8c66802f002c15682b1001e005405f80010056005c375849b02650066018803d02f22c8200bc0110056028c011400b800e0ac415a8001001e06d400a81f700162a8c6328bd71b6a080c9c18229163d002e00382b1001e0054008803100261d1c024800b03e220845d8400b80220c4417490c5001617e2009c0110622001ca2b82ad056202fc5f78b8b29760b042cf842a801f003c00b801505d202fc375802b00220ad41568019007a490a007c01500020034007801f005e004c0db802504a9007e000812d003e06dc012401f801a3ba48c3803e801f0ac400b8015002200ac00c800f28461ca438e92f30929006601580bf03c5005e00a81850036007c00c8017004b004418882b50562013ca2b80210b6600dc4324021950a2ee44108b068033007c148801500361a8400880070562006400794230e524024806875b091e11e412480231a56526c5d84019856a00440188865151e0064643401f802a006c00880bf055a372c0218db500722ffa00dc185000e0004184802b03ee05d40db80b3003604b400f82cf053e163408e401f801a00c40878902803705d400081f7030a0c9c11880a50a6a04f200bc21d00010056003801700220ac45e880150e361c74804875d284611e464080bf000206d464b888d097a07dc01340158022000435e801503b606d400d871b1ae20fec014401b800e005e7fa80eb05622f4415680bf181202746c084bc802b1af405f8001004206740db8015163200ac375800d007e09ec0b84015800e318405f8cd116ee22340d184bc802300440858035000201dc0da80c8802328a400a8a11000e00d407a80bf002e27b42fc80111875005e00a8a11006a001c97987250fee0ba400d8035000e28bc503802b002d006e8628a06802b00c44618001036e) (ReplayFast.packedGroup 4 0x200240db8005000606040088007017e00c415a82b1001a236c0f88a53008e0a2455181391a5e2a3c01c8a3c8013002c0028001000606040088007017e0ad400481db036a00340f88047150a4bcc0df871a801b000c02c80008013001400382ad05620ad4004800b00220c440008003030200c402781771a5e00342d9802117e9003600580090062001c0008003030205dc0028011009e34bc15682b5161e2194547882117fd002600580050002000c008802b0542065c004871b2012508c156886501da2ffc0d581b8801700140008003030200440188977055a534c4968907034621ca004c005000e4bcc5838dd118b1001600280330002000c0c08011000e02fc0188869187a30a418e811f28b652e40828e1d173a1ca4397802b05fe1c748068803187640ac6ab8757197e357c5a785250c760fe2002c0330002000c0c08011000e02fc01881b5012a30ec61e8173027230843b78d57171e0402001c0310006002c00e40038026002c008800700620024001894d12c2526c3939422800702fc00180090d4e1bac005803100260044188800103b606d4099826509361274158801528ae1fac15688f12012400c6b88931073600140b64009801600c400980030022001c00494ad11e200ac4a7800f12f1)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34127 : (runProg 6 (evenMask 217) (s34127,get4 s34127 0) p34127).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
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
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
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
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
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
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
  have Z2504 := (m.upC 48 0 [32, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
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
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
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
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4125 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4133 := (m.poolC true [13, 22] [16] 0 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4541 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4577 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4609 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4661 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4681 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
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
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6143 := (m.poolC false [6, 43] [60] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6267 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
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
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6627 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6639 := (m.poolC false [43, 54] [60] 0 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6649 := (m.poolC false [43, 63] [12] 0 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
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
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h28 h39 h46 h60 h64 h72 h76 h79 h80 h83 h88 h98 h103 h104 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u83 := posOk (f:=f) (i:=83) ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mpr h83)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u16 := (R u80 Z777 80)
  have u19 := (R u83 Z936 83)
  have u92 := (R u28 Z1413 28)
  have u29 := Z1466
  have u93 := Z1467
  have u34 := (R u98 Z1712 98)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u81 := (R u113 (R u83 (R u65 Z872 65) 83) 113)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s34127 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3884,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1117,(R Z5279 u79 79),Z1117,Z1117⟩,⟨(R u109 Z2121 109),Z5696,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2835,Z6760,Z2835,Z2835⟩⟩,⟨⟨(R u65 Z227 65),Z4595,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1352,Z5398,Z1352,Z1352⟩,⟨Z2279,(R (R Z5857 u60 60) u124 124),Z2279,Z2279⟩,⟨Z3037,Z7048,Z3037,Z3037⟩⟩,⟨⟨Z495,Z5109,Z495,Z495⟩,⟨(R u93 Z1532 93),Z5479,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2497 49),Z6156,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3333,(R Z7336 u88 88),Z3333,Z3333⟩⟩,⟨⟨Z894,(R Z5196 u79 79),Z894,Z894⟩,⟨Z1837,Z5587,Z1837,Z1837⟩,⟨(R Z2676 u124 124),(R Z6488 u88 88),(R Z2676 u124 124),(R Z2676 u124 124)⟩,⟨Z3694,(R (R Z7672 u64 64) u88 88),Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4215 u79 79),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1151,(R Z5303 u79 79),Z1151,Z1151⟩,⟨Z2172,(R (R Z5735 u60 60) u124 124),Z2172,Z2172⟩,⟨(R Z2861 u64 64),(R (R Z6821 u88 88) u104 104),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z281,(R (R Z4709 u60 60) u124 124),Z281,Z281⟩,⟨(R u83 Z1404 83),Z5414,(R u83 Z1404 83),(R u83 Z1404 83)⟩,⟨(R u109 Z2319 109),Z5976,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7139,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u12 Z522 12),Z5127,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u93 Z1581 93),(R (R Z5507 u60 60) u124 124),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2524 49),Z6228,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3455,Z7386,Z3455,Z3455⟩⟩,⟨⟨(R Z934 u81 81),(R Z5213 u79 79),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R u45 (R u39 Z1873 39) 45),Z5607,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨Z2749,(R Z6600 u64 64),Z2749,Z2749⟩,⟨Z3739,Z7777,Z3739,Z3739⟩⟩⟩,⟨⟨⟨Z88,Z4383,Z88,Z88⟩,⟨Z1203,Z5329,Z1203,Z1203⟩,⟨Z2214,(R (R Z5758 u60 60) u124 124),Z2214,Z2214⟩,⟨(R u113 Z2921 113),Z6863,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u39 Z315 39),(R Z5069 u79 79),(R u39 Z315 39),(R u39 Z315 39)⟩,⟨(R u29 Z1475 29),Z5437,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2363 109),Z6038,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R Z3234 u64 64),(R Z7187 u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u28 (R u12 Z579 12) 28),Z5151,(R u28 (R u12 Z579 12) 28),(R u28 (R u12 Z579 12) 28)⟩,⟨(R u98 Z1751 98),Z5530,(R u98 Z1751 98),(R u98 Z1751 98)⟩,⟨(R u49 Z2576 49),(R Z6354 u88 88),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3540,Z7533,Z3540,Z3540⟩⟩,⟨⟨Z989,(R (R (R Z5232 u60 60) u79 79) u124 124),Z989,Z989⟩,⟨(R u98 Z1969 98),Z5639,(R u98 Z1969 98),(R u98 Z1969 98)⟩,⟨Z2773,Z6639,Z2773,Z2773⟩,⟨Z3795,(R (R Z7802 u64 64) u104 104),Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R u83 (R u65 Z130 65) 83),(R (R Z4503 u60 60) u124 124),(R u83 (R u65 Z130 65) 83),(R u83 (R u65 Z130 65) 83)⟩,⟨(R u93 Z1287 93),Z5362,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2239,(R (R Z5811 u60 60) u124 124),Z2239,Z2239⟩,⟨Z2990,(R Z6973 u88 88),Z2990,Z2990⟩⟩,⟨⟨(R u65 Z441 65),Z5088,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1497 93),Z5458,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2420 109),Z6088,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3304,(R Z7270 u104 104),Z3304,Z3304⟩⟩,⟨⟨Z722,(R (R Z5180 u60 60) u124 124),Z722,Z722⟩,⟨Z1800,Z5557,Z1800,Z1800⟩,⟨Z2628,Z6396,Z2628,Z2628⟩,⟨Z3618,(R (R Z7652 u88 88) u104 104),Z3618,Z3618⟩⟩,⟨⟨Z1042,(R Z5249 u79 79),Z1042,Z1042⟩,⟨(R u39 Z2031 39),Z5657,(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨Z2796,Z6680,Z2796,Z2796⟩,⟨Z3854,Z7833,Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z4133,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1128,(R Z5283 u79 79),Z1128,Z1128⟩,⟨Z2136,(R (R Z5702 u60 60) u124 124),Z2136,Z2136⟩,⟨(R Z2839 u103 103),Z6770,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z244,Z4615,Z244,Z244⟩,⟨(R Z1356 u92 92),Z5402,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R (R Z2293 u76 76) u124 124),(R (R Z5861 u60 60) u124 124),(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨Z3043,(R Z7083 u88 88),Z3043,Z3043⟩⟩,⟨⟨Z505,Z5113,Z505,Z505⟩,⟨(R u93 Z1536 93),Z5492,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u49 Z2503 49),(R Z6186 u88 88),(R u49 Z2503 49),(R u49 Z2503 49)⟩,⟨Z3339,(R Z7341 u88 88),Z3339,Z3339⟩⟩,⟨⟨Z907,(R Z5201 u79 79),Z907,Z907⟩,⟨(R u98 Z1846 98),Z5594,(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨(R Z2680 u124 124),(R Z6572 u104 104),(R Z2680 u124 124),(R Z2680 u124 124)⟩,⟨Z3707,(R Z7678 u88 88),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z4241 u60 60) u79 79) u124 124),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1169 u19 19),(R (R (R Z5307 u60 60) u79 79) u124 124),(R Z1169 u19 19),(R Z1169 u19 19)⟩,⟨(R u98 Z2179 98),(R (R Z5740 u60 60) u124 124),(R u98 Z2179 98),(R u98 Z2179 98)⟩,⟨Z2868,(R (R Z6828 u64 64) u88 88),Z2868,Z2868⟩⟩,⟨⟨(R u72 Z285 72),(R (R Z4727 u60 60) u124 124),(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R u28 (R u12 Z1416 12) 28),Z5418,(R u28 (R u12 Z1416 12) 28),(R u28 (R u12 Z1416 12) 28)⟩,⟨(R u109 Z2323 109),Z5996,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3180 u64 64),(R (R Z7151 u64 64) u104 104),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R (R Z559 u76 76) u79 79),Z5132,(R (R Z559 u76 76) u79 79),(R (R Z559 u76 76) u79 79)⟩,⟨(R u93 Z1594 93),Z5515,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2531 49),Z6258,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3462,(R Z7391 u64 64),Z3462,Z3462⟩⟩,⟨⟨(R u83 Z970 83),(R Z5218 u79 79),(R u83 Z970 83),(R u83 Z970 83)⟩,⟨(R (R Z1920 u97 97) u103 103),Z5616,(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,⟨Z2753,(R Z6608 u104 104),Z2753,Z2753⟩,⟨Z3759,Z7785,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4435,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1210,(R (R Z5337 u60 60) u124 124),Z1210,Z1210⟩,⟨Z2223,Z5777,Z2223,Z2223⟩,⟨(R u113 Z2934 113),Z6870,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u72 Z332 72),Z5073,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R u93 Z1485 93),Z5441,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2383 45),(R Z6056 u88 88),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3255,Z7210,Z3255,Z3255⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5160,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u98 Z1755 98),Z5536,(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨(R u49 Z2587 49),(R Z6369 u104 104),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3550,(R Z7539 u104 104),Z3550,Z3550⟩⟩,⟨⟨(R u28 Z1003 28),(R Z5236 u79 79),(R u28 Z1003 28),(R u28 Z1003 28)⟩,⟨(R u39 Z1983 39),Z5643,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨Z2777,(R Z6650 u64 64),Z2777,Z2777⟩,⟨Z3813,(R Z7808 u104 104),Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),(R (R Z4541 u60 60) u124 124),(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1307,(R (R Z5370 u60 60) u124 124),Z1307,Z1307⟩,⟨Z2243,Z5839,Z2243,Z2243⟩,⟨(R Z2994 u124 124),(R Z7001 u104 104),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z455,Z5093,Z455,Z455⟩,⟨(R u29 Z1503 29),Z5462,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R (R Z2457 u16 16) u46 46),Z6114,(R (R Z2457 u16 16) u46 46),(R (R Z2457 u16 16) u46 46)⟩,⟨(R Z3311 u124 124),(R Z7277 u64 64),(R Z3311 u124 124),(R Z3311 u124 124)⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z5184 u60 60) u124 124),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R (R Z1814 u97 97) u103 103),Z5573,(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨Z2651,(R (R Z6462 u88 88) u104 104),Z2651,Z2651⟩,⟨Z3644,(R Z7656 u88 88),Z3644,Z3644⟩⟩,⟨⟨(R u93 Z1077 93),(R (R (R Z5255 u60 60) u79 79) u124 124),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u39 Z2036 39),Z5661,(R u39 Z2036 39),(R u39 Z2036 39)⟩,⟨(R u39 Z2804 39),Z6696,(R u39 Z2804 39),(R u39 Z2804 39)⟩,⟨Z3868,Z7844,Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4167,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1140,(R (R (R Z5295 u60 60) u79 79) u124 124),Z1140,Z1140⟩,⟨(R (R Z2158 u34 34) u46 46),(R (R Z5714 u60 60) u124 124),(R (R Z2158 u34 34) u46 46),(R (R Z2158 u34 34) u46 46)⟩,⟨Z2844,Z6775,Z2844,Z2844⟩⟩,⟨⟨Z267,(R (R Z4661 u60 60) u124 124),Z267,Z267⟩,⟨Z1360,Z5406,Z1360,Z1360⟩,⟨(R u45 Z2306 45),(R (R Z5867 u60 60) u124 124),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R Z3047 u124 124),Z7089,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R Z509 u76 76),Z5117,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u29 Z1556 29),Z5498,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2507 113),(R Z6204 u104 104),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3357,Z7364,Z3357,Z3357⟩⟩,⟨⟨Z923,(R (R (R Z5205 u60 60) u79 79) u124 124),Z923,Z923⟩,⟨Z1853,Z5598,Z1853,Z1853⟩,⟨(R u113 Z2714 113),Z6580,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3716,(R Z7769 u104 104),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4297,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u83 Z1187 83),(R (R (R Z5311 u60 60) u79 79) u124 124),(R u83 Z1187 83),(R u83 Z1187 83)⟩,⟨Z2189,(R (R Z5744 u60 60) u124 124),Z2189,Z2189⟩,⟨(R (R Z2889 u88 88) u104 104),Z6851,(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨(R u72 Z289 72),(R Z5059 u79 79),(R u72 Z289 72),(R u72 Z289 72)⟩,⟨(R u28 (R u12 Z1425 12) 28),Z5425,(R u28 (R u12 Z1425 12) 28),(R u28 (R u12 Z1425 12) 28)⟩,⟨(R u109 Z2328 109),Z6006,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3198,(R Z7162 u64 64),Z3198,Z3198⟩⟩,⟨⟨(R (R Z563 u76 76) u79 79),Z5137,(R (R Z563 u76 76) u79 79),(R (R Z563 u76 76) u79 79)⟩,⟨(R u80 Z1642 80),Z5519,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u113 Z2552 113),Z6267,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3467,(R Z7503 u88 88),Z3467,Z3467⟩⟩,⟨⟨(R u83 Z980 83),(R Z5222 u79 79),(R u83 Z980 83),(R u83 Z980 83)⟩,⟨(R (R Z1945 u34 34) u46 46),(R (R Z5622 u60 60) u124 124),(R (R Z1945 u34 34) u46 46),(R (R Z1945 u34 34) u46 46)⟩,⟨Z2762,(R Z6620 u104 104),Z2762,Z2762⟩,⟨Z3764,(R Z7793 u64 64),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4459 u60 60) u124 124),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1219,Z5348,Z1219,Z1219⟩,⟨Z2230,Z5785,Z2230,Z2230⟩,⟨Z2953,(R Z6900 u64 64),Z2953,Z2953⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z5077,(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨(R u93 Z1489 93),Z5448,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 (R u39 Z2393 39) 45),(R Z6072 u104 104),(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,⟨Z3261,(R (R Z7237 u64 64) u88 88),Z3261,Z3261⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5164,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u98 (R Z1761 u97 97) 98),Z5540,(R u98 (R Z1761 u97 97) 98),(R u98 (R Z1761 u97 97) 98)⟩,⟨(R u113 Z2604 113),Z6380,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3575,(R Z7543 u104 104),Z3575,Z3575⟩⟩,⟨⟨(R u28 Z1007 28),(R Z5241 u79 79),(R u28 Z1007 28),(R u28 Z1007 28)⟩,⟨(R u39 Z1993 39),(R (R Z5647 u60 60) u124 124),(R u39 Z1993 39),(R u39 Z1993 39)⟩,⟨Z2781,Z6658,Z2781,Z2781⟩,⟨Z3829,Z7818,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u72 Z179 72),Z4555,(R u72 Z179 72),(R u72 Z179 72)⟩,⟨(R u28 Z1322 28),Z5378,(R u28 Z1322 28),(R u28 Z1322 28)⟩,⟨(R u12 Z2251 12),(R (R Z5844 u60 60) u124 124),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z2999,(R Z7009 u104 104),Z2999,Z2999⟩⟩,⟨⟨(R u12 Z470 12),(R (R Z5099 u60 60) u124 124),(R u12 Z470 12),(R u12 Z470 12)⟩,⟨(R u29 Z1508 29),Z5467,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u80 Z2468 80),(R Z6138 u104 104),(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨(R Z3315 u124 124),(R Z7286 u64 64),(R Z3315 u124 124),(R Z3315 u124 124)⟩⟩,⟨⟨(R u80 (R u72 Z818 72) 80),Z5188,(R u80 (R u72 Z818 72) 80),(R u80 (R u72 Z818 72) 80)⟩,⟨Z1823,(R (R Z5578 u60 60) u124 124),Z1823,Z1823⟩,⟨Z2660,(R Z6470 u88 88),Z2660,Z2660⟩,⟨Z3671,(R (R Z7661 u88 88) u104 104),Z3671,Z3671⟩⟩,⟨⟨(R Z1091 u81 81),(R Z5262 u79 79),(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z2047,Z5678,Z2047,Z2047⟩,⟨Z2815,Z6731,Z2815,Z2815⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4187,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1145 u88 88),(R Z5299 u79 79),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u98 Z2164 98),Z5721,(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨Z2852,Z6800,Z2852,Z2852⟩⟩,⟨⟨(R Z273 u8 8),(R (R Z4683 u60 60) u124 124),(R Z273 u8 8),(R Z273 u8 8)⟩,⟨(R Z1386 u19 19),Z5410,(R Z1386 u19 19),(R Z1386 u19 19)⟩,⟨(R u109 Z2315 109),(R (R Z5872 u60 60) u124 124),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3051,(R Z7114 u88 88),Z3051,Z3051⟩⟩,⟨⟨(R u12 Z513 12),Z5123,(R u12 Z513 12),(R u12 Z513 12)⟩,⟨(R u29 Z1567 29),(R (R Z5503 u60 60) u124 124),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2515 113),Z6212,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3375,(R (R Z7376 u64 64) u104 104),Z3375,Z3375⟩⟩,⟨⟨Z928,(R Z5209 u79 79),Z928,Z928⟩,⟨(R u98 Z1860 98),Z5603,(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨Z2734,Z6588,Z2734,Z2734⟩,⟨Z3733,(R Z7773 u104 104),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),(R (R Z4357 u60 60) u124 124),(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨(R u83 Z1193 83),Z5318,(R u83 Z1193 83),(R u83 Z1193 83)⟩,⟨Z2203,Z5749,Z2203,Z2203⟩,⟨Z2893,(R Z6857 u104 104),Z2893,Z2893⟩⟩,⟨⟨Z293,(R Z5064 u79 79),Z293,Z293⟩,⟨(R u29 Z1470 29),Z5430,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2359 109),Z6016,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3208,(R Z7180 u104 104),Z3208,Z3208⟩⟩,⟨⟨(R u12 Z569 12),Z5143,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5526,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 (R u98 Z2556 98) 113),Z6280,(R u113 (R u98 Z2556 98) 113),(R u113 (R u98 Z2556 98) 113)⟩,⟨Z3493,(R Z7509 u88 88),Z3493,Z3493⟩⟩,⟨⟨(R u83 (R Z984 u81 81) 83),(R Z5228 u79 79),(R u83 (R Z984 u81 81) 83),(R u83 (R Z984 u81 81) 83)⟩,⟨(R u98 Z1957 98),(R (R Z5635 u60 60) u124 124),(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨Z2769,Z6630,Z2769,Z2769⟩,⟨Z3773,(R Z7798 u104 104),Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u83 (R u65 Z126 65) 83),Z4479,(R u83 (R u65 Z126 65) 83),(R u83 (R u65 Z126 65) 83)⟩,⟨(R u29 Z1255 29),Z5358,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2235,(R (R Z5799 u60 60) u124 124),Z2235,Z2235⟩,⟨Z2978,Z6950,Z2978,Z2978⟩⟩,⟨⟨(R u1 Z408 1),Z5084,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1493 93),Z5452,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 (R u39 Z2397 39) 45),Z6080,(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,⟨Z3294,(R Z7265 u104 104),Z3294,Z3294⟩⟩,⟨⟨(R (R Z695 u16 16) u46 46),(R (R Z5175 u60 60) u124 124),(R (R Z695 u16 16) u46 46),(R (R Z695 u16 16) u46 46)⟩,⟨(R u39 Z1770 39),(R (R Z5548 u60 60) u124 124),(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u113 (R u83 Z2614 83) 113),Z6388,(R u113 (R u83 Z2614 83) 113),(R u113 (R u83 Z2614 83) 113)⟩,⟨Z3613,Z7547,Z3613,Z3613⟩⟩,⟨⟨(R u83 Z1019 83),(R Z5245 u79 79),(R u83 Z1019 83),(R u83 Z1019 83)⟩,⟨(R u39 Z2000 39),(R (R Z5651 u60 60) u124 124),(R u39 Z2000 39),(R u39 Z2000 39)⟩,⟨Z2785,Z6666,Z2785,Z2785⟩,⟨Z3845,Z7823,Z3845,Z3845⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z4577 u60 60) u124 124),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1342,Z5385,Z1342,Z1342⟩,⟨(R u12 Z2260 12),(R (R Z5850 u60 60) u124 124),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3017,(R Z7026 u64 64),Z3017,Z3017⟩⟩,⟨⟨Z476,Z5103,Z476,Z476⟩,⟨(R u93 Z1528 93),Z5472,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u80 Z2480 80),Z6146,(R u80 Z2480 80),(R u80 Z2480 80)⟩,⟨Z3319,Z7313,Z3319,Z3319⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5192,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1827,Z5583,Z1827,Z1827⟩,⟨Z2667,(R Z6478 u88 88),Z2667,Z2667⟩,⟨Z3680,(R Z7667 u88 88),Z3680,Z3680⟩⟩,⟨⟨Z1107,(R Z5267 u79 79),Z1107,Z1107⟩,⟨Z2107,Z5692,Z2107,Z2107⟩,⟨Z2822,(R Z6752 u88 88),Z2822,Z2822⟩,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3885,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1119,(R Z5280 u79 79),Z1119,Z1119⟩,⟨(R u109 Z2122 109),(R (R Z5699 u60 60) u124 124),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z2836 u103 103),Z6761,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R u65 Z232 65),Z4599,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1353,Z5399,Z1353,Z1353⟩,⟨(R Z2290 u76 76),Z5858,(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨Z3038,(R Z7052 u64 64),Z3038,Z3038⟩⟩,⟨⟨Z502,Z5110,Z502,Z502⟩,⟨(R u93 Z1533 93),Z5488,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2499 49),Z6162,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3334,(R Z7337 u88 88),Z3334,Z3334⟩⟩,⟨⟨Z904,(R Z5197 u79 79),Z904,Z904⟩,⟨Z1838,Z5588,Z1838,Z1838⟩,⟨Z2677,(R (R Z6490 u64 64) u88 88),Z2677,Z2677⟩,⟨Z3696,(R Z7673 u88 88),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4219 u79 79),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1156,(R (R (R Z5304 u60 60) u79 79) u124 124),Z1156,Z1156⟩,⟨(R u98 Z2176 98),Z5736,(R u98 Z2176 98),(R u98 Z2176 98)⟩,⟨(R Z2864 u64 64),(R Z6822 u88 88),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z282,(R (R Z4711 u60 60) u124 124),Z282,Z282⟩,⟨(R u83 Z1406 83),(R (R Z5415 u60 60) u124 124),(R u83 Z1406 83),(R u83 Z1406 83)⟩,⟨(R u109 Z2320 109),(R Z5982 u88 88),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7144 u64 64),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z531,Z5128,Z531,Z531⟩,⟨(R u93 Z1583 93),Z5508,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2526 49),(R Z6232 u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3456,(R Z7387 u64 64),Z3456,Z3456⟩⟩,⟨⟨(R u83 Z967 83),(R Z5215 u79 79),(R u83 Z967 83),(R u83 Z967 83)⟩,⟨(R u109 Z1905 109),Z5611,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2750,(R Z6602 u104 104),Z2750,Z2750⟩,⟨Z3741,Z7778,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4395,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1205,Z5330,Z1205,Z1205⟩,⟨Z2219,(R (R Z5771 u60 60) u124 124),Z2219,Z2219⟩,⟨(R u113 Z2927 113),Z6864,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u39 Z318 39),(R (R (R Z5070 u60 60) u79 79) u124 124),(R u39 Z318 39),(R u39 Z318 39)⟩,⟨(R u29 Z1476 29),Z5438,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2364 109),Z6046,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R Z3235 u64 64),(R Z7203 u88 88),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u12 Z580 12),(R (R Z5154 u60 60) u124 124),(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u98 Z1752 98),Z5531,(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨(R u49 Z2577 49),(R Z6356 u88 88),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3542,Z7534,Z3542,Z3542⟩⟩,⟨⟨(R u28 Z1000 28),(R Z5233 u79 79),(R u28 Z1000 28),(R u28 Z1000 28)⟩,⟨(R Z1974 u104 104),(R (R Z5640 u60 60) u124 124),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2774,Z6640,Z2774,Z2774⟩,⟨Z3799,(R Z7803 u104 104),Z3799,Z3799⟩⟩⟩,⟨⟨⟨Z141,Z4507,Z141,Z141⟩,⟨(R u93 Z1292 93),Z5364,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2240,Z5812,Z2240,Z2240⟩,⟨Z2991,(R (R Z6974 u88 88) u104 104),Z2991,Z2991⟩⟩,⟨⟨(R u65 Z446 65),Z5089,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1499 93),Z5459,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R (R Z2433 u79 79) u103 103),Z6092,(R (R Z2433 u79 79) u103 103),(R (R Z2433 u79 79) u103 103)⟩,⟨Z3305,(R (R Z7271 u64 64) u104 104),Z3305,Z3305⟩⟩,⟨⟨Z741,Z5181,Z741,Z741⟩,⟨Z1801,Z5567,Z1801,Z1801⟩,⟨Z2647,(R Z6400 u64 64),Z2647,Z2647⟩,⟨Z3619,(R Z7653 u88 88),Z3619,Z3619⟩⟩,⟨⟨(R u29 Z1044 29),(R Z5251 u79 79),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u39 Z2032 39),Z5658,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R u39 Z2797 39),Z6682,(R u39 Z2797 39),(R u39 Z2797 39)⟩,⟨Z3855,Z7835,Z3855,Z3855⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4143,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1131,(R Z5284 u79 79),Z1131,Z1131⟩,⟨Z2140,Z5703,Z2140,Z2140⟩,⟨Z2840,(R Z6771 u104 104),Z2840,Z2840⟩⟩,⟨⟨Z247,Z4619,Z247,Z247⟩,⟨(R Z1357 u92 92),Z5403,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R (R Z2294 u76 76) u124 124),(R (R Z5863 u60 60) u124 124),(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,⟨Z3044,Z7086,Z3044,Z3044⟩⟩,⟨⟨(R Z506 u76 76),Z5114,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1552,Z5493,Z1552,Z1552⟩,⟨(R u49 Z2504 49),Z6198,(R u49 Z2504 49),(R u49 Z2504 49)⟩,⟨Z3351,(R (R Z7342 u64 64) u88 88),Z3351,Z3351⟩⟩,⟨⟨Z920,(R Z5202 u79 79),Z920,Z920⟩,⟨(R u98 Z1847 98),(R (R Z5595 u60 60) u124 124),(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨(R u49 Z2682 49),Z6574,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3708,(R Z7680 u88 88),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R Z61 u34 34),(R (R (R Z4243 u60 60) u79 79) u124 124),(R Z61 u34 34),(R Z61 u34 34)⟩,⟨Z1172,(R Z5308 u79 79),Z1172,Z1172⟩,⟨(R u98 Z2180 98),Z5741,(R u98 Z2180 98),(R u98 Z2180 98)⟩,⟨Z2871,(R Z6848 u104 104),Z2871,Z2871⟩⟩,⟨⟨(R u72 Z286 72),Z4731,(R u72 Z286 72),(R u72 Z286 72)⟩,⟨(R u28 Z1418 28),Z5419,(R u28 Z1418 28),(R u28 Z1418 28)⟩,⟨(R u109 Z2324 109),(R Z5998 u104 104),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R (R Z3181 u46 46) u64 64),Z7152,(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R (R Z560 u76 76) u79 79),Z5133,(R (R Z560 u76 76) u79 79),(R (R Z560 u76 76) u79 79)⟩,⟨(R Z1604 u79 79),Z5516,(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨(R u113 Z2549 113),Z6260,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3463,(R Z7394 u64 64),Z3463,Z3463⟩⟩,⟨⟨(R u83 Z971 83),(R (R (R Z5219 u60 60) u79 79) u124 124),(R u83 Z971 83),(R u83 Z971 83)⟩,⟨Z1924,Z5618,Z1924,Z1924⟩,⟨Z2754,(R Z6610 u104 104),Z2754,Z2754⟩,⟨Z3761,(R Z7786 u64 64),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4447,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1212,Z5342,Z1212,Z1212⟩,⟨Z2224,Z5778,Z2224,Z2224⟩,⟨Z2942,(R Z6873 u64 64),Z2942,Z2942⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z5074,(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨(R u93 Z1486 93),Z5442,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 (R u39 Z2384 39) 45),Z6066,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,⟨Z3258,(R (R Z7230 u88 88) u104 104),Z3258,Z3258⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5161,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u98 Z1756 98),Z5537,(R u98 Z1756 98),(R u98 Z1756 98)⟩,⟨(R u49 Z2589 49),(R Z6371 u104 104),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3555,(R Z7540 u104 104),Z3555,Z3555⟩⟩,⟨⟨(R u28 Z1004 28),(R Z5237 u79 79),(R u28 Z1004 28),(R u28 Z1004 28)⟩,⟨(R u39 Z1984 39),(R (R Z5644 u60 60) u124 124),(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨Z2778,(R Z6651 u64 64),Z2778,Z2778⟩,⟨Z3823,(R Z7810 u104 104),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),(R (R Z4543 u60 60) u124 124),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1316,Z5371,Z1316,Z1316⟩,⟨(R u12 Z2246 12),(R (R Z5840 u60 60) u124 124),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R Z2995 u124 124),Z7002,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z459,Z5095,Z459,Z459⟩,⟨(R u29 Z1504 29),Z5463,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R (R (R Z2458 u16 16) u46 46) u64 64),Z6116,(R (R (R Z2458 u16 16) u46 46) u64 64),(R (R (R Z2458 u16 16) u46 46) u64 64)⟩,⟨(R Z3312 u124 124),Z7280,(R Z3312 u124 124),(R Z3312 u124 124)⟩⟩,⟨⟨(R Z748 u16 16),Z5185,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R Z1815 u97 97),(R (R Z5574 u60 60) u124 124),(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R Z2652 u60 60),(R (R Z6464 u88 88) u104 104),(R Z2652 u60 60),(R Z2652 u60 60)⟩,⟨Z3649,(R Z7658 u88 88),Z3649,Z3649⟩⟩,⟨⟨(R u93 Z1082 93),(R Z5256 u79 79),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u39 Z2038 39),(R (R Z5669 u60 60) u124 124),(R u39 Z2038 39),(R u39 Z2038 39)⟩,⟨Z2805,(R Z6708 u64 64),Z2805,Z2805⟩,⟨Z3873,(R Z7845 u64 64),Z3873,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4175,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1142 u88 88),(R Z5296 u79 79),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R Z2159 u46 46),Z5716,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z2846,(R Z6778 u64 64),Z2846,Z2846⟩⟩,⟨⟨(R Z268 u8 8),(R (R Z4663 u60 60) u124 124),(R Z268 u8 8),(R Z268 u8 8)⟩,⟨(R u28 Z1367 28),Z5407,(R u28 Z1367 28),(R u28 Z1367 28)⟩,⟨(R (R u45 Z2312 45) u46 46),Z5868,(R (R u45 Z2312 45) u46 46),(R (R u45 Z2312 45) u46 46)⟩,⟨(R Z3048 u124 124),Z7091,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨Z510,Z5118,Z510,Z510⟩,⟨(R u29 Z1557 29),(R (R Z5500 u60 60) u124 124),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2508 113),Z6206,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3359,(R Z7369 u64 64),Z3359,Z3359⟩⟩,⟨⟨Z924,(R Z5206 u79 79),Z924,Z924⟩,⟨Z1854,Z5599,Z1854,Z1854⟩,⟨(R u113 Z2719 113),Z6582,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3718,(R Z7770 u104 104),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z4319,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨Z1190,(R Z5312 u79 79),Z1190,Z1190⟩,⟨Z2197,Z5745,Z2197,Z2197⟩,⟨(R (R Z2890 u88 88) u104 104),Z6852,(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨Z290,(R Z5060 u79 79),Z290,Z290⟩,⟨(R u28 (R u12 Z1427 12) 28),Z5426,(R u28 (R u12 Z1427 12) 28),(R u28 (R u12 Z1427 12) 28)⟩,⟨(R u109 Z2356 109),Z6008,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3205,Z7165,Z3205,Z3205⟩⟩,⟨⟨(R Z564 u79 79),Z5139,(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R u80 Z1648 80),Z5520,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u113 Z2553 113),Z6270,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3488,(R (R Z7504 u88 88) u104 104),Z3488,Z3488⟩⟩,⟨⟨(R u83 Z981 83),(R Z5223 u79 79),(R u83 Z981 83),(R u83 Z981 83)⟩,⟨(R (R Z1946 u34 34) u46 46),Z5623,(R (R Z1946 u34 34) u46 46),(R (R Z1946 u34 34) u46 46)⟩,⟨Z2763,(R Z6624 u104 104),Z2763,Z2763⟩,⟨Z3765,(R Z7795 u64 64),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u83 (R u65 Z117 65) 83),Z4463,(R u83 (R u65 Z117 65) 83),(R u83 (R u65 Z117 65) 83)⟩,⟨(R Z1224 u8 8),(R (R Z5349 u60 60) u124 124),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨Z2231,(R (R Z5786 u60 60) u124 124),Z2231,Z2231⟩,⟨Z2964,(R Z6909 u104 104),Z2964,Z2964⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z5081,(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨(R u93 Z1490 93),Z5449,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2394 45),Z6074,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3263,(R Z7257 u104 104),Z3263,Z3263⟩⟩,⟨⟨Z671,Z5172,Z671,Z671⟩,⟨(R u98 (R Z1762 u97 97) 98),Z5541,(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,⟨(R u113 (R u83 Z2605 83) 113),Z6382,(R u113 (R u83 Z2605 83) 113),(R u113 (R u83 Z2605 83) 113)⟩,⟨Z3589,(R Z7544 u104 104),Z3589,Z3589⟩⟩,⟨⟨Z1008,(R Z5242 u79 79),Z1008,Z1008⟩,⟨(R u39 Z1996 39),Z5648,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨Z2782,Z6660,Z2782,Z2782⟩,⟨Z3830,Z7819,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u72 Z180 72),Z4563,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨(R u28 Z1323 28),(R (R Z5379 u60 60) u124 124),(R u28 Z1323 28),(R u28 Z1323 28)⟩,⟨Z2253,(R (R Z5847 u60 60) u124 124),Z2253,Z2253⟩,⟨Z3011,(R Z7011 u104 104),Z3011,Z3011⟩⟩,⟨⟨(R u12 Z471 12),Z5100,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R u29 Z1509 29),Z5468,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u80 Z2471 80),(R Z6140 u104 104),(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨(R Z3316 u124 124),(R Z7308 u88 88),(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩,⟨⟨(R u80 Z819 80),Z5189,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨Z1824,Z5579,Z1824,Z1824⟩,⟨Z2661,(R Z6472 u88 88),Z2661,Z2661⟩,⟨Z3672,(R (R Z7662 u88 88) u104 104),Z3672,Z3672⟩⟩,⟨⟨Z1095,(R Z5264 u79 79),Z1095,Z1095⟩,⟨(R Z2056 u8 8),Z5689,(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨Z2817,(R Z6740 u104 104),Z2817,Z2817⟩,Z3877⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R Z4195 u79 79),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z1146,(R (R (R Z5300 u60 60) u79 79) u124 124),Z1146,Z1146⟩,⟨Z2165,(R (R Z5722 u60 60) u124 124),Z2165,Z2165⟩,⟨Z2853,Z6802,Z2853,Z2853⟩⟩,⟨⟨(R u72 Z275 72),Z4687,(R u72 Z275 72),(R u72 Z275 72)⟩,⟨(R u83 Z1400 83),Z5411,(R u83 Z1400 83),(R u83 Z1400 83)⟩,⟨(R u109 Z2316 109),Z5954,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R Z7117 u64 64) u88 88),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u12 Z517 12),(R (R Z5124 u60 60) u124 124),(R u12 Z517 12),(R u12 Z517 12)⟩,⟨(R u29 Z1568 29),Z5504,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),Z6214,(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩,⟨Z3451,Z7377,Z3451,Z3451⟩⟩,⟨⟨Z929,(R Z5210 u79 79),Z929,Z929⟩,⟨Z1864,Z5604,Z1864,Z1864⟩,⟨Z2742,Z6592,Z2742,Z2742⟩,⟨Z3735,(R Z7774 u104 104),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4367,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1194,Z5321,Z1194,Z1194⟩,⟨Z2205,(R (R Z5750 u60 60) u124 124),Z2205,Z2205⟩,⟨(R u49 Z2895 49),(R Z6858 u104 104),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z298,(R Z5066 u79 79),Z298,Z298⟩,⟨(R u29 Z1471 29),Z5431,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2360 109),(R Z6026 u64 64),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3209,Z7181,Z3209,Z3209⟩⟩,⟨⟨(R u28 (R u12 Z573 12) 28),Z5144,(R u28 (R u12 Z573 12) 28),(R u28 (R u12 Z573 12) 28)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5527,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2557 113),Z6284,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3495,(R (R Z7511 u64 64) u88 88),Z3495,Z3495⟩⟩,⟨⟨(R u83 (R Z985 u81 81) 83),(R Z5229 u79 79),(R u83 (R Z985 u81 81) 83),(R u83 (R Z985 u81 81) 83)⟩,⟨Z1960,Z5636,Z1960,Z1960⟩,⟨Z2770,Z6632,Z2770,Z2770⟩,⟨Z3774,(R Z7799 u104 104),Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4487,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1278,Z5359,Z1278,Z1278⟩,⟨Z2236,(R (R Z5804 u60 60) u124 124),Z2236,Z2236⟩,⟨Z2979,(R Z6951 u104 104),Z2979,Z2979⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z5085 u60 60) u124 124),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u93 Z1494 93),Z5453,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2398 45),Z6082,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3298,(R Z7266 u104 104),Z3298,Z3298⟩⟩,⟨⟨(R u80 Z708 80),Z5176,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u39 Z1772 39),Z5550,(R u39 Z1772 39),(R u39 Z1772 39)⟩,⟨(R u113 Z2615 113),Z6390,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3614,(R Z7551 u64 64),Z3614,Z3614⟩⟩,⟨⟨(R u83 Z1025 83),(R Z5246 u79 79),(R u83 Z1025 83),(R u83 Z1025 83)⟩,⟨(R u39 Z2001 39),Z5652,(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨Z2786,Z6668,Z2786,Z2786⟩,⟨Z3847,Z7825,Z3847,Z3847⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z4579 u60 60) u124 124),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1343,Z5386,Z1343,Z1343⟩,⟨Z2269,(R (R Z5851 u60 60) u124 124),Z2269,Z2269⟩,⟨Z3018,Z7029,Z3018,Z3018⟩⟩,⟨⟨Z478,Z5104,Z478,Z478⟩,⟨(R u93 Z1529 93),Z5474,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R Z2482 u104 104),Z6148,(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3325,(R Z7319 u64 64),Z3325,Z3325⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5193 u79 79),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1828,(R (R Z5584 u60 60) u124 124),Z1828,Z1828⟩,⟨Z2670,(R Z6480 u88 88),Z2670,Z2670⟩,⟨Z3682,(R Z7668 u88 88),Z3682,Z3682⟩⟩,⟨⟨Z1108,(R Z5271 u79 79),Z1108,Z1108⟩,⟨(R u109 Z2110 109),Z5693,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2828,(R Z6756 u104 104),Z2828,Z2828⟩,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4123 u79 79),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1120,(R Z5281 u79 79),Z1120,Z1120⟩,⟨(R u109 Z2128 109),Z5700,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R Z2837 u103 103),(R Z6763 u64 64),(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4609 u60 60) u124 124),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1354 u92 92),(R (R Z5400 u60 60) u124 124),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R (R Z2291 u76 76) u124 124),Z5859,(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨Z3041,Z7054,Z3041,Z3041⟩⟩,⟨⟨Z503,Z5111,Z503,Z503⟩,⟨(R u93 Z1534 93),Z5489,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2500 49),Z6178,(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3335,(R Z7338 u88 88),Z3335,Z3335⟩⟩,⟨⟨Z905,(R Z5198 u79 79),Z905,Z905⟩,⟨(R Z1840 u34 34),Z5592,(R Z1840 u34 34),(R Z1840 u34 34)⟩,⟨(R Z2678 u124 124),(R (R Z6492 u64 64) u88 88),(R Z2678 u124 124),(R Z2678 u124 124)⟩,⟨Z3704,(R Z7674 u88 88),Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4227 u79 79),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1158,(R Z5305 u79 79),Z1158,Z1158⟩,⟨(R u98 Z2177 98),Z5737,(R u98 Z2177 98),(R u98 Z2177 98)⟩,⟨(R Z2866 u64 64),(R Z6823 u88 88),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨Z283,Z4719,Z283,Z283⟩,⟨(R Z1409 u92 92),(R (R Z5416 u60 60) u124 124),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u109 Z2321 109),(R Z5984 u88 88),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7145 u104 104),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z554,Z5129,Z554,Z554⟩,⟨(R u93 Z1590 93),Z5512,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2527 49),Z6240,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3458,Z7388,Z3458,Z3458⟩⟩,⟨⟨(R u83 Z968 83),(R Z5216 u79 79),(R u83 Z968 83),(R u83 Z968 83)⟩,⟨(R u109 Z1906 109),(R (R Z5614 u60 60) u124 124),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2751,(R Z6604 u104 104),Z2751,Z2751⟩,⟨Z3756,(R Z7781 u64 64),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4399,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1206,Z5334,Z1206,Z1206⟩,⟨Z2221,Z5775,Z2221,Z2221⟩,⟨(R u113 Z2928 113),Z6865,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u39 Z320 39),(R Z5071 u79 79),(R u39 Z320 39),(R u39 Z320 39)⟩,⟨(R u29 Z1483 29),Z5439,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2365 109),Z6048,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3242,Z7206,Z3242,Z3242⟩⟩,⟨⟨(R u28 (R u12 Z581 12) 28),Z5156,(R u28 (R u12 Z581 12) 28),(R u28 (R u12 Z581 12) 28)⟩,⟨(R u98 Z1753 98),Z5533,(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨(R u49 Z2578 49),Z6366,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3546,Z7535,Z3546,Z3546⟩⟩,⟨⟨Z1001,(R Z5234 u79 79),Z1001,Z1001⟩,⟨(R u39 Z1978 39),Z5641,(R u39 Z1978 39),(R u39 Z1978 39)⟩,⟨Z2775,Z6644,Z2775,Z2775⟩,⟨Z3800,(R Z7804 u104 104),Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u12 Z150 12),Z4511,(R u12 Z150 12),(R u12 Z150 12)⟩,⟨(R u93 Z1293 93),Z5367,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2241,(R (R Z5814 u60 60) u124 124),Z2241,Z2241⟩,⟨Z2992,(R Z6975 u88 88),Z2992,Z2992⟩⟩,⟨⟨(R u65 Z447 65),Z5090,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 Z1501 29),Z5460,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2435,Z6094,Z2435,Z2435⟩,⟨Z3306,Z7274,Z3306,Z3306⟩⟩,⟨⟨(R Z745 u16 16),Z5182,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R (R Z1812 u97 97) u103 103),(R (R Z5569 u60 60) u124 124),(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,⟨(R Z2649 u60 60),(R Z6458 u88 88),(R Z2649 u60 60),(R Z2649 u60 60)⟩,⟨Z3620,(R Z7654 u88 88),Z3620,Z3620⟩⟩,⟨⟨(R u93 Z1070 93),(R Z5253 u79 79),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u39 Z2033 39),Z5659,(R u39 Z2033 39),(R u39 Z2033 39)⟩,⟨(R u39 Z2801 39),Z6684,(R u39 Z2801 39),(R u39 Z2801 39)⟩,⟨Z3861,(R Z7836 u64 64),Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4151,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1138,(R Z5292 u79 79),Z1138,Z1138⟩,⟨Z2152,(R (R Z5705 u60 60) u124 124),Z2152,Z2152⟩,⟨Z2841,Z6772,Z2841,Z2841⟩⟩,⟨⟨Z256,Z4651,Z256,Z256⟩,⟨Z1358,Z5404,Z1358,Z1358⟩,⟨(R u45 Z2302 45),Z5865,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3045,(R Z7087 u104 104),Z3045,Z3045⟩⟩,⟨⟨(R Z507 u76 76),Z5115,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1553,Z5495,Z1553,Z1553⟩,⟨(R u49 Z2505 49),Z6200,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3352,(R Z7362 u104 104),Z3352,Z3352⟩⟩,⟨⟨Z921,(R Z5203 u79 79),Z921,Z921⟩,⟨(R u98 Z1848 98),Z5596,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R u113 Z2708 113),Z6576,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3710,(R (R Z7681 u64 64) u88 88),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4247 u79 79),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1174 u19 19),(R Z5309 u79 79),(R Z1174 u19 19),(R Z1174 u19 19)⟩,⟨(R u98 Z2182 98),Z5742,(R u98 Z2182 98),(R u98 Z2182 98)⟩,⟨Z2877,Z6849,Z2877,Z2877⟩⟩,⟨⟨(R u72 Z287 72),(R Z5057 u79 79),(R u72 Z287 72),(R u72 Z287 72)⟩,⟨(R u28 (R u12 Z1419 12) 28),Z5420,(R u28 (R u12 Z1419 12) 28),(R u28 (R u12 Z1419 12) 28)⟩,⟨(R u109 Z2325 109),(R Z6000 u104 104),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R (R Z3182 u46 46) u64 64),Z7154,(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R (R Z561 u76 76) u79 79),(R (R Z5135 u60 60) u124 124),(R (R Z561 u76 76) u79 79),(R (R Z561 u76 76) u79 79)⟩,⟨Z1606,Z5517,Z1606,Z1606⟩,⟨(R u113 Z2550 113),(R Z6262 u104 104),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3464,(R Z7396 u64 64),Z3464,Z3464⟩⟩,⟨⟨(R u83 Z972 83),(R Z5220 u79 79),(R u83 Z972 83),(R u83 Z972 83)⟩,⟨Z1928,Z5620,Z1928,Z1928⟩,⟨Z2755,(R Z6614 u104 104),Z2755,Z2755⟩,⟨Z3762,Z7789,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4449,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1214,Z5345,Z1214,Z1214⟩,⟨Z2225,(R (R Z5780 u60 60) u124 124),Z2225,Z2225⟩,⟨Z2946,Z6876,Z2946,Z2946⟩⟩,⟨⟨(R u72 Z380 72),Z5075,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R u93 Z1487 93),Z5443,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2385 45),Z6068,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3259,(R Z7231 u88 88),Z3259,Z3259⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z5162 u60 60) u124 124),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u98 (R Z1759 u97 97) 98),Z5538,(R u98 (R Z1759 u97 97) 98),(R u98 (R Z1759 u97 97) 98)⟩,⟨(R u113 Z2602 113),Z6376,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3559,(R Z7541 u104 104),Z3559,Z3559⟩⟩,⟨⟨Z1005,(R Z5238 u79 79),Z1005,Z1005⟩,⟨(R u39 Z1987 39),Z5645,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨Z2779,(R Z6652 u64 64),Z2779,Z2779⟩,⟨Z3825,(R (R Z7811 u64 64) u104 104),Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u72 Z173 72),Z4547,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨Z1317,Z5372,Z1317,Z1317⟩,⟨Z2247,Z5841,Z2247,Z2247⟩,⟨(R Z2996 u124 124),Z7004,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u12 Z460 12),Z5096,(R u12 Z460 12),(R u12 Z460 12)⟩,⟨(R u29 Z1506 29),Z5464,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R (R (R Z2459 u16 16) u46 46) u64 64),Z6134,(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩,⟨(R Z3313 u124 124),Z7284,(R Z3313 u124 124),(R Z3313 u124 124)⟩⟩,⟨⟨Z750,Z5186,Z750,Z750⟩,⟨(R (R Z1817 u97 97) u103 103),Z5576,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨(R Z2653 u60 60),(R Z6466 u88 88),(R Z2653 u60 60),(R Z2653 u60 60)⟩,⟨Z3651,(R (R Z7659 u64 64) u88 88),Z3651,Z3651⟩⟩,⟨⟨(R u93 Z1083 93),(R Z5259 u79 79),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z2042,Z5675,Z2042,Z2042⟩,⟨(R u39 Z2807 39),(R Z6712 u64 64),(R u39 Z2807 39),(R u39 Z2807 39)⟩,⟨Z3874,Z7846,Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4179 u60 60) u124 124),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1143 u88 88),(R Z5297 u79 79),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R (R Z2161 u34 34) u46 46),Z5719,(R (R Z2161 u34 34) u46 46),(R (R Z2161 u34 34) u46 46)⟩,⟨Z2847,(R Z6794 u88 88),Z2847,Z2847⟩⟩,⟨⟨(R Z270 u8 8),Z4671,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u28 Z1370 28),Z5408,(R u28 Z1370 28),(R u28 Z1370 28)⟩,⟨(R u109 Z2313 109),(R (R Z5869 u60 60) u124 124),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z3049 u124 124),Z7093,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R Z511 u76 76),Z5121,(R Z511 u76 76),(R Z511 u76 76)⟩,⟨(R u29 Z1565 29),Z5501,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2511 113),Z6208,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3372,(R Z7370 u104 104),Z3372,Z3372⟩⟩,⟨⟨Z926,(R Z5207 u79 79),Z926,Z926⟩,⟨(R u98 Z1858 98),Z5601,(R u98 Z1858 98),(R u98 Z1858 98)⟩,⟨(R u113 Z2720 113),Z6584,(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3719,(R Z7771 u104 104),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4347,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u83 Z1191 83),Z5314,(R u83 Z1191 83),(R u83 Z1191 83)⟩,⟨Z2198,(R (R Z5747 u60 60) u124 124),Z2198,Z2198⟩,⟨(R (R Z2891 u88 88) u104 104),(R Z6855 u64 64),(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨Z291,(R Z5061 u79 79),Z291,Z291⟩,⟨(R u28 (R u12 Z1430 12) 28),(R (R Z5428 u60 60) u124 124),(R u28 (R u12 Z1430 12) 28),(R u28 (R u12 Z1430 12) 28)⟩,⟨(R u109 Z2357 109),Z6010,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3206,(R Z7169 u64 64),Z3206,Z3206⟩⟩,⟨⟨(R u12 Z567 12),Z5141,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R (R Z1654 u88 88) u92 92),Z5521,(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,⟨(R u113 (R u98 Z2554 98) 113),Z6272,(R u113 (R u98 Z2554 98) 113),(R u113 (R u98 Z2554 98) 113)⟩,⟨Z3489,(R Z7505 u88 88),Z3489,Z3489⟩⟩,⟨⟨(R u83 Z982 83),(R Z5224 u79 79),(R u83 Z982 83),(R u83 Z982 83)⟩,⟨(R Z1948 u46 46),Z5632,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2764,(R (R Z6627 u64 64) u104 104),Z2764,Z2764⟩,⟨Z3767,(R Z7796 u64 64),Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4467,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1227 u8 8),Z5351,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨Z2232,(R (R Z5787 u60 60) u124 124),Z2232,Z2232⟩,⟨Z2965,(R Z6924 u104 104),Z2965,Z2965⟩⟩,⟨⟨(R (R (R u72 Z402 72) u88 88) u104 104),Z5082,(R (R (R u72 Z402 72) u88 88) u104 104),(R (R (R u72 Z402 72) u88 88) u104 104)⟩,⟨(R u93 Z1491 93),Z5450,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2395 45),Z6076,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3292,Z7260,Z3292,Z3292⟩⟩,⟨⟨(R (R Z693 u16 16) u46 46),Z5173,(R (R Z693 u16 16) u46 46),(R (R Z693 u16 16) u46 46)⟩,⟨(R u98 (R Z1763 u97 97) 98),Z5545,(R u98 (R Z1763 u97 97) 98),(R u98 (R Z1763 u97 97) 98)⟩,⟨(R u113 Z2612 113),Z6384,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3591,(R (R Z7545 u64 64) u104 104),Z3591,Z3591⟩⟩,⟨⟨(R u28 Z1009 28),(R Z5243 u79 79),(R u28 Z1009 28),(R u28 Z1009 28)⟩,⟨(R u39 Z1998 39),Z5649,(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨Z2783,Z6662,Z2783,Z2783⟩,⟨Z3842,Z7821,Z3842,Z3842⟩⟩⟩,⟨⟨⟨(R u72 Z186 72),Z4567,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨Z1327,Z5381,Z1327,Z1327⟩,⟨(R u12 Z2255 12),Z5848,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3012,Z7016,Z3012,Z3012⟩⟩,⟨⟨(R u12 Z472 12),Z5101,(R u12 Z472 12),(R u12 Z472 12)⟩,⟨(R u29 Z1510 29),Z5469,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u80 Z2474 80),Z6142,(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3317,Z7311,Z3317,Z3317⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),(R (R Z5190 u60 60) u124 124),(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨Z1825,Z5580,Z1825,Z1825⟩,⟨Z2664,(R Z6474 u88 88),Z2664,Z2664⟩,⟨Z3675,(R (R Z7663 u88 88) u104 104),Z3675,Z3675⟩⟩,⟨⟨Z1099,(R (R (R Z5265 u60 60) u79 79) u124 124),Z1099,Z1099⟩,⟨Z2083,(R (R Z5690 u60 60) u124 124),Z2083,Z2083⟩,⟨Z2818,Z6741,Z2818,Z2818⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4199 u79 79),Z35,Z35⟩,⟨(R Z1147 u88 88),(R Z5301 u79 79),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u98 Z2170 98),Z5732,(R u98 Z2170 98),(R u98 Z2170 98)⟩,⟨Z2856,(R Z6805 u64 64),Z2856,Z2856⟩⟩,⟨⟨(R u72 Z276 72),Z4691,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨(R u83 Z1401 83),(R (R Z5412 u60 60) u124 124),(R u83 Z1401 83),(R u83 Z1401 83)⟩,⟨(R u109 Z2317 109),Z5958,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7137 u104 104),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u12 Z518 12),Z5125,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u29 Z1569 29),Z5505,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨Z2522,Z6218,Z2522,Z2522⟩,⟨Z3452,(R Z7382 u64 64),Z3452,Z3452⟩⟩,⟨⟨(R Z932 u81 81),(R Z5211 u79 79),(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R Z1869 u104 104),(R (R Z5605 u60 60) u124 124),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2743,(R Z6598 u64 64),Z2743,Z2743⟩,⟨Z3737,(R (R Z7775 u64 64) u104 104),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z4369,(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨(R Z1198 u88 88),(R (R Z5324 u60 60) u124 124),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2209,(R (R Z5751 u60 60) u124 124),Z2209,Z2209⟩,⟨(R u49 Z2901 49),(R Z6859 u104 104),(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨Z300,(R Z5067 u79 79),Z300,Z300⟩,⟨(R u29 Z1472 29),Z5432,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2361 109),(R Z6028 u64 64),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3211,Z7183,Z3211,Z3211⟩⟩,⟨⟨(R u12 Z574 12),(R (R Z5145 u60 60) u124 124),(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u98 Z1749 98),Z5528,(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R u113 (R u98 Z2558 98) 113),(R Z6290 u64 64),(R u113 (R u98 Z2558 98) 113),(R u113 (R u98 Z2558 98) 113)⟩,⟨Z3528,(R Z7531 u104 104),Z3528,Z3528⟩⟩,⟨⟨(R u83 (R Z986 u81 81) 83),(R Z5230 u79 79),(R u83 (R Z986 u81 81) 83),(R u83 (R Z986 u81 81) 83)⟩,⟨(R u98 Z1967 98),Z5637,(R u98 Z1967 98),(R u98 Z1967 98)⟩,⟨Z2771,Z6636,Z2771,Z2771⟩,⟨Z3793,(R Z7800 u104 104),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u83 (R u65 Z128 65) 83),Z4491,(R u83 (R u65 Z128 65) 83),(R u83 (R u65 Z128 65) 83)⟩,⟨(R u93 Z1281 93),(R (R Z5360 u60 60) u124 124),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2237,(R (R Z5808 u60 60) u124 124),Z2237,Z2237⟩,⟨Z2982,Z6952,Z2982,Z2982⟩⟩,⟨⟨(R u65 Z434 65),Z5086,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1495 93),Z5455,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2409 109),Z6084,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3299,(R Z7268 u104 104),Z3299,Z3299⟩⟩,⟨⟨(R u80 Z711 80),Z5177,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨Z1789,Z5552,Z1789,Z1789⟩,⟨(R u113 (R u83 Z2616 83) 113),Z6392,(R u113 (R u83 Z2616 83) 113),(R u113 (R u83 Z2616 83) 113)⟩,⟨Z3615,(R Z7556 u64 64),Z3615,Z3615⟩⟩,⟨⟨Z1031,(R Z5247 u79 79),Z1031,Z1031⟩,⟨(R u39 Z2002 39),Z5654,(R u39 Z2002 39),(R u39 Z2002 39)⟩,⟨Z2787,(R Z6672 u64 64),Z2787,Z2787⟩,⟨Z3850,(R Z7826 u64 64),Z3850,Z3850⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4583,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1350,(R (R Z5387 u60 60) u124 124),Z1350,Z1350⟩,⟨Z2270,Z5852,Z2270,Z2270⟩,⟨(R Z3020 u60 60),Z7039,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨Z491,Z5105,Z491,Z491⟩,⟨(R u93 Z1530 93),Z5476,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2490 49),Z6150,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3327,(R Z7334 u88 88),Z3327,Z3327⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5194 u79 79),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1835,(R (R Z5585 u60 60) u124 124),Z1835,Z1835⟩,⟨Z2673,(R Z6482 u88 88),Z2673,Z2673⟩,⟨Z3684,(R Z7669 u88 88),Z3684,Z3684⟩⟩,⟨⟨Z1111,(R Z5273 u79 79),Z1111,Z1111⟩,⟨(R u109 Z2115 109),Z5694,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2831,Z6757,Z2831,Z2831⟩,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4125,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1127,(R (R (R Z5282 u60 60) u79 79) u124 124),Z1127,Z1127⟩,⟨(R Z2133 u97 97),Z5701,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨(R Z2838 u103 103),(R Z6767 u88 88),(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4611 u60 60) u124 124),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1355 u92 92),Z5401,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R (R Z2292 u76 76) u124 124),(R (R Z5860 u60 60) u124 124),(R (R Z2292 u76 76) u124 124),(R (R Z2292 u76 76) u124 124)⟩,⟨Z3042,(R Z7067 u64 64),Z3042,Z3042⟩⟩,⟨⟨Z504,(R (R Z5112 u60 60) u124 124),Z504,Z504⟩,⟨(R u93 Z1535 93),(R (R Z5491 u60 60) u124 124),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2502 49),Z6180,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3337,(R Z7339 u88 88),Z3337,Z3337⟩⟩,⟨⟨Z906,(R Z5199 u79 79),Z906,Z906⟩,⟨(R Z1841 u34 34),Z5593,(R Z1841 u34 34),(R Z1841 u34 34)⟩,⟨(R Z2679 u124 124),(R Z6570 u104 104),(R Z2679 u124 124),(R Z2679 u124 124)⟩,⟨Z3706,(R (R Z7677 u64 64) u88 88),Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4239 u79 79),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1164,(R Z5306 u79 79),Z1164,Z1164⟩,⟨Z2178,Z5739,Z2178,Z2178⟩,⟨Z2867,(R Z6825 u88 88),Z2867,Z2867⟩⟩,⟨⟨(R u72 Z284 72),(R (R Z4723 u60 60) u124 124),(R u72 Z284 72),(R u72 Z284 72)⟩,⟨(R u28 Z1414 28),Z5417,(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨(R u109 Z2322 109),Z5994,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3158,(R Z7146 u104 104),Z3158,Z3158⟩⟩,⟨⟨Z558,Z5131,Z558,Z558⟩,⟨(R u93 Z1592 93),Z5514,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2529 49),(R Z6246 u88 88),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3460,Z7390,Z3460,Z3460⟩⟩,⟨⟨(R u83 Z969 83),(R Z5217 u79 79),(R u83 Z969 83),(R u83 Z969 83)⟩,⟨(R u109 Z1917 109),Z5615,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2752,(R Z6606 u104 104),Z2752,Z2752⟩,⟨Z3758,Z7783,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4419,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1208,Z5335,Z1208,Z1208⟩,⟨Z2222,(R (R Z5776 u60 60) u124 124),Z2222,Z2222⟩,⟨(R u113 Z2933 113),(R Z6868 u64 64),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u72 Z329 72),(R Z5072 u79 79),(R u72 Z329 72),(R u72 Z329 72)⟩,⟨(R u93 Z1484 93),(R (R Z5440 u60 60) u124 124),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2382,(R Z6054 u88 88),Z2382,Z2382⟩,⟨Z3245,(R Z7207 u104 104),Z3245,Z3245⟩⟩,⟨⟨(R u28 (R u12 Z585 12) 28),Z5159,(R u28 (R u12 Z585 12) 28),(R u28 (R u12 Z585 12) 28)⟩,⟨(R u98 Z1754 98),Z5535,(R u98 Z1754 98),(R u98 Z1754 98)⟩,⟨(R u49 Z2586 49),Z6368,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3547,(R Z7538 u64 64),Z3547,Z3547⟩⟩,⟨⟨Z1002,(R Z5235 u79 79),Z1002,Z1002⟩,⟨(R u39 Z1980 39),Z5642,(R u39 Z1980 39),(R u39 Z1980 39)⟩,⟨Z2776,(R Z6649 u64 64),Z2776,Z2776⟩,⟨Z3811,(R (R Z7807 u64 64) u104 104),Z3811,Z3811⟩⟩⟩,⟨⟨⟨(R u12 Z156 12),Z4519,(R u12 Z156 12),(R u12 Z156 12)⟩,⟨(R u93 Z1299 93),Z5368,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2242,(R (R Z5815 u60 60) u124 124),Z2242,Z2242⟩,⟨(R Z2993 u124 124),(R Z6979 u88 88),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u65 Z452 65),Z5092,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u29 Z1502 29),(R (R Z5461 u60 60) u124 124),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R (R Z2456 u46 46) u64 64),Z6106,(R (R Z2456 u46 46) u64 64),(R (R Z2456 u46 46) u64 64)⟩,⟨Z3310,Z7275,Z3310,Z3310⟩⟩,⟨⟨(R Z746 u16 16),Z5183,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R (R Z1813 u97 97) u103 103),Z5571,(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,⟨(R Z2650 u60 60),(R Z6460 u88 88),(R Z2650 u60 60),(R Z2650 u60 60)⟩,⟨Z3642,(R Z7655 u88 88),Z3642,Z3642⟩⟩,⟨⟨(R u93 Z1076 93),(R Z5254 u79 79),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u39 Z2035 39),(R (R Z5660 u60 60) u124 124),(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨Z2802,Z6694,Z2802,Z2802⟩,⟨Z3866,(R Z7839 u64 64),Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4163,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1139,(R Z5294 u79 79),Z1139,Z1139⟩,⟨(R (R Z2157 u34 34) u46 46),(R (R Z5706 u60 60) u124 124),(R (R Z2157 u34 34) u46 46),(R (R Z2157 u34 34) u46 46)⟩,⟨Z2843,Z6774,Z2843,Z2843⟩⟩,⟨⟨Z265,Z4659,Z265,Z265⟩,⟨(R Z1359 u92 92),(R (R Z5405 u60 60) u124 124),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u45 Z2303 45),(R (R Z5866 u60 60) u124 124),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R Z3046 u124 124),Z7088,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨(R Z508 u76 76),Z5116,(R Z508 u76 76),(R Z508 u76 76)⟩,⟨(R u29 Z1555 29),(R (R Z5496 u60 60) u124 124),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2506 113),(R Z6202 u104 104),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3353,Z7363,Z3353,Z3353⟩⟩,⟨⟨Z922,(R Z5204 u79 79),Z922,Z922⟩,⟨Z1852,Z5597,Z1852,Z1852⟩,⟨(R u113 Z2713 113),Z6578,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3715,(R (R Z7684 u64 64) u88 88),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4251 u79 79),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u83 Z1186 83),(R (R (R Z5310 u60 60) u79 79) u124 124),(R u83 Z1186 83),(R u83 Z1186 83)⟩,⟨Z2185,Z5743,Z2185,Z2185⟩,⟨(R Z2887 u104 104),Z6850,(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨(R u72 Z288 72),(R Z5058 u79 79),(R u72 Z288 72),(R u72 Z288 72)⟩,⟨(R u28 (R u12 Z1421 12) 28),Z5422,(R u28 (R u12 Z1421 12) 28),(R u28 (R u12 Z1421 12) 28)⟩,⟨(R u109 Z2326 109),Z6002,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3195,(R Z7157 u64 64),Z3195,Z3195⟩⟩,⟨⟨(R Z562 u76 76),Z5136,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R (R Z1630 u16 16) u64 64),(R (R Z5518 u60 60) u124 124),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u113 (R u98 Z2551 98) 113),(R Z6264 u104 104),(R u113 (R u98 Z2551 98) 113),(R u113 (R u98 Z2551 98) 113)⟩,⟨Z3465,(R Z7397 u64 64),Z3465,Z3465⟩⟩,⟨⟨(R u83 Z979 83),(R Z5221 u79 79),(R u83 Z979 83),(R u83 Z979 83)⟩,⟨Z1940,Z5621,Z1940,Z1940⟩,⟨Z2757,(R Z6616 u104 104),Z2757,Z2757⟩,⟨Z3763,(R Z7790 u64 64),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4457 u60 60) u124 124),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1216,Z5347,Z1216,Z1216⟩,⟨Z2229,(R (R Z5783 u60 60) u124 124),Z2229,Z2229⟩,⟨Z2952,(R Z6877 u64 64),Z2952,Z2952⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z5076,(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨(R u93 Z1488 93),Z5447,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2386 45),(R Z6070 u104 104),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3260,(R Z7235 u88 88),Z3260,Z3260⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5163,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u98 (R Z1760 u97 97) 98),(R (R Z5539 u60 60) u124 124),(R u98 (R Z1760 u97 97) 98),(R u98 (R Z1760 u97 97) 98)⟩,⟨(R u113 Z2603 113),Z6378,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3561,(R Z7542 u104 104),Z3561,Z3561⟩⟩,⟨⟨(R u28 Z1006 28),(R Z5240 u79 79),(R u28 Z1006 28),(R u28 Z1006 28)⟩,⟨(R u39 Z1990 39),Z5646,(R u39 Z1990 39),(R u39 Z1990 39)⟩,⟨Z2780,Z6656,Z2780,Z2780⟩,⟨Z3826,(R (R Z7814 u64 64) u104 104),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u72 Z174 72),Z4551,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨(R u28 Z1321 28),Z5376,(R u28 Z1321 28),(R u28 Z1321 28)⟩,⟨(R u12 Z2249 12),Z5842,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R Z2998 u124 124),(R Z7008 u64 64),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z465,Z5097,Z465,Z465⟩,⟨(R u29 Z1507 29),Z5466,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R (R (R Z2461 u16 16) u46 46) u64 64),Z6136,(R (R (R Z2461 u16 16) u46 46) u64 64),(R (R (R Z2461 u16 16) u46 46) u64 64)⟩,⟨Z3314,Z7285,Z3314,Z3314⟩⟩,⟨⟨(R u80 (R u72 Z817 72) 80),(R (R Z5187 u60 60) u124 124),(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,⟨Z1818,Z5577,Z1818,Z1818⟩,⟨(R Z2654 u60 60),(R Z6468 u88 88),(R Z2654 u60 60),(R Z2654 u60 60)⟩,⟨Z3652,(R (R Z7660 u88 88) u104 104),Z3652,Z3652⟩⟩,⟨⟨(R u93 Z1088 93),(R Z5261 u79 79),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z2044,(R (R Z5677 u60 60) u124 124),Z2044,Z2044⟩,⟨Z2809,Z6724,Z2809,Z2809⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4183,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1144 u88 88),(R Z5298 u79 79),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R (R Z2162 u34 34) u46 46),Z5720,(R (R Z2162 u34 34) u46 46),(R (R Z2162 u34 34) u46 46)⟩,⟨Z2850,(R Z6798 u104 104),Z2850,Z2850⟩⟩,⟨⟨(R Z271 u8 8),(R (R Z4681 u60 60) u124 124),(R Z271 u8 8),(R Z271 u8 8)⟩,⟨Z1376,(R (R Z5409 u60 60) u124 124),Z1376,Z1376⟩,⟨(R u109 Z2314 109),(R (R Z5870 u60 60) u124 124),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3050 u124 124),(R Z7094 u64 64),(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨Z512,Z5122,Z512,Z512⟩,⟨(R u29 Z1566 29),Z5502,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2512 113),Z6210,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3373,(R Z7375 u104 104),Z3373,Z3373⟩⟩,⟨⟨Z927,(R Z5208 u79 79),Z927,Z927⟩,⟨(R u98 Z1859 98),Z5602,(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨Z2731,Z6586,Z2731,Z2731⟩,⟨Z3724,(R Z7772 u104 104),Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4349,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u83 Z1192 83),Z5317,(R u83 Z1192 83),(R u83 Z1192 83)⟩,⟨Z2199,Z5748,Z2199,Z2199⟩,⟨(R (R Z2892 u88 88) u104 104),(R Z6856 u104 104),(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨Z292,(R Z5062 u79 79),Z292,Z292⟩,⟨(R u29 Z1468 29),Z5429,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2358 109),Z6014,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3207,(R Z7176 u88 88),Z3207,Z3207⟩⟩,⟨⟨(R u28 (R u12 Z568 12) 28),Z5142,(R u28 (R u12 Z568 12) 28),(R u28 (R u12 Z568 12) 28)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5523,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2555 113),Z6274,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3491,(R Z7506 u88 88),Z3491,Z3491⟩⟩,⟨⟨(R u83 (R Z983 u81 81) 83),(R Z5226 u79 79),(R u83 (R Z983 u81 81) 83),(R u83 (R Z983 u81 81) 83)⟩,⟨(R u98 Z1956 98),Z5633,(R u98 Z1956 98),(R u98 Z1956 98)⟩,⟨Z2768,(R (R Z6628 u64 64) u104 104),Z2768,Z2768⟩,⟨Z3771,(R Z7797 u104 104),Z3771,Z3771⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4469,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1254,Z5354,Z1254,Z1254⟩,⟨Z2233,Z5797,Z2233,Z2233⟩,⟨(R Z2970 u60 60),(R Z6931 u64 64),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z406,Z5083,Z406,Z406⟩,⟨(R u93 Z1492 93),(R (R Z5451 u60 60) u124 124),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 (R u39 Z2396 39) 45),Z6078,(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,⟨Z3293,(R Z7264 u64 64),Z3293,Z3293⟩⟩,⟨⟨(R (R Z694 u16 16) u46 46),Z5174,(R (R Z694 u16 16) u46 46),(R (R Z694 u16 16) u46 46)⟩,⟨Z1765,Z5547,Z1765,Z1765⟩,⟨(R u113 Z2613 113),Z6386,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3595,Z7546,Z3595,Z3595⟩⟩,⟨⟨(R u83 Z1018 83),(R (R (R Z5244 u60 60) u79 79) u124 124),(R u83 Z1018 83),(R u83 Z1018 83)⟩,⟨(R u39 Z1999 39),(R (R Z5650 u60 60) u124 124),(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨Z2784,Z6664,Z2784,Z2784⟩,⟨Z3843,(R Z7822 u64 64),Z3843,Z3843⟩⟩⟩,⟨⟨⟨(R Z191 u76 76),Z4575,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z1341,Z5384,Z1341,Z1341⟩,⟨(R u12 Z2257 12),Z5849,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3016,Z7017,Z3016,Z3016⟩⟩,⟨⟨(R u12 Z475 12),Z5102,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u93 Z1527 93),(R (R Z5470 u60 60) u124 124),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u80 Z2477 80),Z6143,(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3318,(R Z7312 u104 104),Z3318,Z3318⟩⟩,⟨⟨(R u80 (R (R Z826 u76 76) u79 79) 80),(R (R Z5191 u60 60) u124 124),(R u80 (R (R Z826 u76 76) u79 79) 80),(R u80 (R (R Z826 u76 76) u79 79) 80)⟩,⟨Z1826,(R (R Z5581 u60 60) u124 124),Z1826,Z1826⟩,⟨Z2666,(R Z6476 u88 88),Z2666,Z2666⟩,⟨Z3677,(R (R (R Z7666 u64 64) u88 88) u104 104),Z3677,Z3677⟩⟩,⟨⟨Z1105,(R Z5266 u79 79),Z1105,Z1105⟩,⟨(R u45 Z2084 45),Z5691,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2820,Z6748,Z2820,Z2820⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z4203 u79 79),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1148,(R Z5302 u79 79),Z1148,Z1148⟩,⟨(R u98 Z2171 98),Z5734,(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨Z2859,(R Z6820 u88 88),Z2859,Z2859⟩⟩,⟨⟨(R u72 Z277 72),(R (R Z4699 u60 60) u124 124),(R u72 Z277 72),(R u72 Z277 72)⟩,⟨(R u83 Z1403 83),Z5413,(R u83 Z1403 83),(R u83 Z1403 83)⟩,⟨(R u109 Z2318 109),Z5974,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7138,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u12 Z519 12),Z5126,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u93 Z1580 93),(R (R Z5506 u60 60) u124 124),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2523 49),Z6224,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3454,Z7384,Z3454,Z3454⟩⟩,⟨⟨(R Z933 u81 81),(R Z5212 u79 79),(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1871,Z5606,Z1871,Z1871⟩,⟨Z2748,(R Z6599 u64 64),Z2748,Z2748⟩,⟨Z3738,Z7776,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z4373,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨Z1202,Z5326,Z1202,Z1202⟩,⟨Z2211,Z5752,Z2211,Z2211⟩,⟨(R u49 Z2907 49),(R (R Z6862 u64 64) u104 104),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨Z314,(R Z5068 u79 79),Z314,Z314⟩,⟨(R u29 Z1474 29),Z5434,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2362 109),Z6034,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨(R Z3232 u64 64),Z7184,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u28 (R u12 Z575 12) 28),Z5146,(R u28 (R u12 Z575 12) 28),(R u28 (R u12 Z575 12) 28)⟩,⟨(R u98 Z1750 98),(R (R Z5529 u60 60) u124 124),(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨Z2575,(R Z6292 u64 64),Z2575,Z2575⟩,⟨Z3531,Z7532,Z3531,Z3531⟩⟩,⟨⟨(R u83 (R Z988 u81 81) 83),(R Z5231 u79 79),(R u83 (R Z988 u81 81) 83),(R u83 (R Z988 u81 81) 83)⟩,⟨(R u98 Z1968 98),Z5638,(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨Z2772,Z6638,Z2772,Z2772⟩,⟨Z3794,(R Z7801 u104 104),Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4501 u60 60) u124 124),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u93 Z1286 93),Z5361,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2238,Z5810,Z2238,Z2238⟩,⟨Z2989,Z6956,Z2989,Z2989⟩⟩,⟨⟨(R u65 Z440 65),Z5087,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1496 93),Z5457,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2411 109),Z6086,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3300,(R Z7269 u104 104),Z3300,Z3300⟩⟩,⟨⟨(R u80 Z712 80),Z5179,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨Z1799,(R (R Z5556 u60 60) u124 124),Z1799,Z1799⟩,⟨(R u113 (R u83 Z2617 83) 113),Z6394,(R u113 (R u83 Z2617 83) 113),(R u113 (R u83 Z2617 83) 113)⟩,⟨Z3617,Z7559,Z3617,Z3617⟩⟩,⟨⟨(R (R Z1041 u88 88) u92 92),(R Z5248 u79 79),(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨(R u39 Z2003 39),Z5656,(R u39 Z2003 39),(R u39 Z2003 39)⟩,⟨(R u39 Z2795 39),Z6676,(R u39 Z2795 39),(R u39 Z2795 39)⟩,⟨Z3852,(R Z7829 u64 64),Z3852,Z3852⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4587,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1351,Z5388,Z1351,Z1351⟩,⟨Z2273,(R (R Z5854 u60 60) u124 124),Z2273,Z2273⟩,⟨(R Z3023 u60 60),(R Z7045 u104 104),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z492,Z5106,Z492,Z492⟩,⟨(R u93 Z1531 93),(R (R Z5478 u60 60) u124 124),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2493 49),Z6154,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3331,(R (R Z7335 u88 88) u104 104),Z3331,Z3331⟩⟩,⟨⟨Z883,(R Z5195 u79 79),Z883,Z883⟩,⟨Z1836,Z5586,Z1836,Z1836⟩,⟨(R Z2675 u124 124),(R Z6486 u88 88),(R Z2675 u124 124),(R Z2675 u124 124)⟩,⟨Z3691,(R Z7671 u88 88),Z3691,Z3691⟩⟩,⟨⟨Z1114,(R (R (R Z5274 u60 60) u79 79) u124 124),Z1114,Z1114⟩,⟨(R u109 Z2116 109),(R (R Z5695 u60 60) u124 124),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R Z2834 u103 103),Z6759,(R Z2834 u103 103),(R Z2834 u103 103)⟩,Z3883⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34127 ok34127)
