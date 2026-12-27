import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H2_R1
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
private def s34224 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309861) (lf 8707908139066776682552) (lf 57349)) (node (lf 8412526040113757855906) (lf 109958679560227) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 4362592311) (lf 7527082324569524437036) (lf 4362592311) (lf 4362592311)) (node (lf 1827031) (lf 1130531062973005892) (lf 1827031) (lf 1827031))) (node (node (lf 2751537157) (lf 3195235) (lf 1153056760509939822) (lf 2751537157)) (node (lf 11068532865973856059428) (lf 7527028270378879615000) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 7047028807) (lf 1135002771931398190) (lf 7047028807) (lf 7047028807)) (node (lf 15638257863) (lf 8560027915313891016712) (lf 15638257863) (lf 15638257863))) (node (node (lf 14161191059) (lf 89620399128600) (lf 14161191059) (lf 14161191059)) (node (lf 101716973740197) (lf 1008889886931681304) (lf 101716973740197) (lf 101716973740197)) (node (lf 7449747527) (lf 7896161332227578953792) (lf 7449747527) (lf 7449747527)) (node (lf 131407344877742) (lf 8560117989505461846028) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 3825410071) (lf 95665028358190) (lf 3825410071) (lf 3825410071)) (node (lf 3825639465) (lf 954848890426392604) (lf 3825639465) (lf 3825639465)) (node (lf 135804116164807) (lf 1130534357749841932) (lf 135804116164807) (lf 135804116164807)) (node (lf 860217) (lf 7305658340891777351716) (lf 860217) (lf 860217)))) (node (node (node (lf 1597579) (lf 3375413) (lf 8781541999571487998020) (lf 1597579)) (node (lf 8486285992611741450374) (lf 112163273179212) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 17248559295) (lf 900814490990870572) (lf 17248559295) (lf 17248559295)) (node (lf 1925349) (lf 1130537660848177232) (lf 1925349) (lf 1925349))) (node (node (lf 900812294652502148) (lf 3506545) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 8707709974640019669132) (lf 9297933715856727310360) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 128106595147913) (lf 900818889037381684) (lf 128106595147913) (lf 128106595147913)) (node (lf 7047028777) (lf 9002839845076273135624) (lf 7047028777) (lf 7047028777))) (node (node (lf 117108257235091) (lf 900805692213452828) (lf 117108257235091) (lf 117108257235091)) (node (lf 9002857885867424759956) (lf 7084324429206577840156) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 7584096337) (lf 9298122893429356281928) (lf 7584096337) (lf 7584096337)) (node (lf 16443662515) (lf 9076842996352382992396) (lf 16443662515) (lf 16443662515))) (node (node (lf 101715094462601) (lf 1135006073083625524) (lf 101715094462601) (lf 101715094462601)) (node (lf 7084382990303170461848) (lf 7895990182247599030312) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 712777) (lf 1130504671472320532) (lf 712777) (lf 712777)) (node (lf 9445872513900345000124) (lf 9002902910864219226148) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 11074084997) (lf 3547567) (lf 8781587036667273412678) (lf 11074084997)) (node (lf 12416524455) (lf 117655261069379) (lf 12416524455) (lf 12416524455)) (node (lf 97926090784102505085681668) (lf 7896017207143898185774) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7852597349) (lf 140753461166107) (lf 7852597349) (lf 7852597349))) (node (node (lf 112710479093899) (lf 3359103) (lf 112710479093899) (lf 112710479093899)) (node (lf 16040452239) (lf 7896017195049270280216) (lf 16040452239) (lf 16040452239)) (node (lf 15772246155) (lf 7896071254737473241142) (lf 15772246155) (lf 15772246155)) (node (lf 1941613) (lf 9076689871766028861448) (lf 1941613) (lf 1941613))) (node (node (lf 7822230220957885309074) (lf 1134996726765027356) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 135802102669491) (lf 7379508363183486566428) (lf 135802102669491) (lf 135802102669491)) (node (lf 123159329734856) (lf 1008922872280514644) (lf 123159329734856) (lf 123159329734856)) (node (lf 139104664461493) (lf 8781541969884674048014) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 990895282651824268) (lf 900825489529700416) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 1548467) (lf 7379562412976084877352) (lf 1548467) (lf 1548467)) (node (lf 1827037) (lf 140754333909014) (lf 1827037) (lf 1827037)) (node (lf 3162371) (lf 8707691956389057855526) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4764852231) (lf 3359055) (lf 9076870055333542608976) (lf 4764852231)) (node (lf 8560118005452542083208) (lf 6420169582758764707864) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 5839069255) (lf 7896107279136445759534) (lf 5839069255) (lf 5839069255)) (node (lf 16443547845) (lf 6051198663690790535176) (lf 16443547845) (lf 16443547845))) (node (node (lf 1006739465) (lf 819744752580083736) (lf 1006739465) (lf 1006739465)) (node (lf 12148170899) (lf 9298023787849274884120) (lf 12148170899) (lf 12148170899)) (node (lf 112713566560397) (lf 8265105215404137693238) (lf 112713566560397) (lf 112713566560397)) (node (lf 1135037413930598572) (lf 9076897037348888281096) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 14429659287) (lf 963864884029186092) (lf 14429659287) (lf 14429659287)) (node (lf 9076653868811560468630) (lf 7896071240443822080028) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 134704470319253) (lf 1130517864806744072) (lf 134704470319253) (lf 134704470319253)) (node (lf 7986667575) (lf 9076861015148939018260) (lf 7986667575) (lf 7986667575))) (node (node (lf 303139) (lf 105564055928896) (lf 303139) (lf 303139)) (node (lf 4094074909) (lf 8265096200508301541416) (lf 4094074909) (lf 4094074909)) (node (lf 6241820701) (lf 1130533259983028262) (lf 6241820701) (lf 6241820701)) (node (lf 3457297) (lf 1153056755678101542) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260711) (lf 1153049060304551992) (lf 77978150488493595035746308)) (node (lf 1368103) (lf 1135017068199903304) (lf 1368103) (lf 1368103)) (node (lf 516151) (lf 9297969755648862617644) (lf 516151) (lf 516151)) (node (lf 141302345474257) (lf 1130538759554515012) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 92919001325703) (lf 3211625) (lf 92919001325703) (lf 92919001325703)) (node (lf 11611234469) (lf 756688307798474776) (lf 11611234469) (lf 11611234469)) (node (lf 57729796874309) (lf 8264961099116549947444) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040911015) (lf 7305658325498614562824) (lf 16040911015) (lf 16040911015))) (node (node (lf 945853788350218387) (lf 1134990677303123992) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 134702322573477) (lf 6641584557038233780252) (lf 134702322573477) (lf 134702322573477)) (node (lf 1504262754050588742) (lf 8265105220901695832128) (lf 1504262754050588742) (lf 1504262754050588742)) (node (lf 62129856946281) (lf 9076626823570268815372) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1677893641) (lf 819754099167117364) (lf 1677893641) (lf 1677893641)) (node (lf 3825541145) (lf 9298122869240100470812) (lf 3825541145) (lf 3825541145)) (node (lf 135804116066455) (lf 1130493675953225742) (lf 135804116066455) (lf 135804116066455)) (node (lf 2056427) (lf 7305739405685070168100) (lf 2056427) (lf 2056427)))) (node (node (node (lf 872488965) (lf 3359031) (lf 8560226106682844512324) (lf 872488965)) (node (lf 22542605918217) (lf 963886874261880899) (lf 22542605918217) (lf 22542605918217)) (node (lf 17248559289) (lf 8265060173910305767468) (lf 17248559289) (lf 17248559289)) (node (lf 1925351) (lf 1130533264412213352) (lf 1925351) (lf 1925351))) (node (node (lf 13624254603) (lf 3375481) (lf 13624254603) (lf 13624254603)) (node (lf 11142112669538808283150) (lf 7379481339386699038744) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 128107132035209) (lf 9298077846437966217268) (lf 128107132035209) (lf 128107132035209)) (node (lf 128108541542600) (lf 7674728314962298044424) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 86321931657349) (lf 918841536836894748) (lf 86321931657349) (lf 86321931657349)) (node (lf 1499191) (lf 7895981168451274506268) (lf 1499191) (lf 1499191)) (node (lf 5436448841) (lf 8265096220299510841420) (lf 5436448841) (lf 5436448841)) (node (lf 2007157) (lf 1153051256375050252) (lf 2007157) (lf 2007157))) (node (node (lf 101165338640532) (lf 900827140072210486) (lf 101165338640532) (lf 101165338640532)) (node (lf 864792845495894168) (lf 7084360464600666636328) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 794709) (lf 1130531059751780372) (lf 794709) (lf 794709)) (node (lf 25636552814) (lf 9002947946860493013028) (lf 25636552814) (lf 25636552814)))) (node (node (node (lf 13221601413) (lf 3260741) (lf 9076843028238220197958) (lf 13221601413)) (node (lf 128105521160359) (lf 1135024766928781398) (lf 128105521160359) (lf 128105521160359)) (node (lf 117111747322053) (lf 7084369475098456277038) (lf 117111747322053) (lf 117111747322053)) (node (lf 7315693637) (lf 140753998102555) (lf 7315693637) (lf 7315693637))) (node (node (lf 112711552835717) (lf 3473791) (lf 112711552835717) (lf 112711552835717)) (node (lf 11745468585) (lf 7379517368183718068248) (lf 11745468585) (lf 11745468585)) (node (lf 44535388872717) (lf 7527172402059630149686) (lf 44535388872717) (lf 44535388872717)) (node (lf 68727060930605) (lf 9002947931467330224136) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1237015) (lf 819747502097350696) (lf 1237015) (lf 1237015)) (node (lf 135802102669479) (lf 8264952078723155656732) (lf 135802102669479) (lf 135802102669479)) (node (lf 14295916691) (lf 9298167937122211463254) (lf 14295916691) (lf 14295916691)) (node (lf 1135041812513980596) (lf 9076861011850404134926) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 14899396750) (lf 918839888039215168) (lf 14899396750) (lf 14899396750)) (node (lf 1564843) (lf 7527172394363048755240) (lf 1564843) (lf 1564843)) (node (lf 1827027) (lf 1130512369127571492) (lf 1827027) (lf 1827027)) (node (lf 3318163) (lf 7305793449980110340134) (lf 3318163) (lf 3318163)))) (node (node (node (lf 9597689991) (lf 3539279) (lf 9076870068527682142312) (lf 9597689991)) (node (lf 11745468587) (lf 7379400274593406222360) (lf 11745468587) (lf 11745468587)) (node (lf 127008023044231) (lf 7896125293534955274286) (lf 127008023044231) (lf 127008023044231)) (node (lf 1892455) (lf 8559955857719852957704) (lf 1892455) (lf 1892455))) (node (node (lf 5435940873) (lf 878307490654584856) (lf 5435940873) (lf 5435940873)) (node (lf 1482805) (lf 9298059816646293913624) (lf 1482805) (lf 1482805)) (node (lf 130306960662733) (lf 9298167919530025418806) (lf 130306960662733) (lf 130306960662733)) (node (lf 1135037413527748780) (lf 6789068428839538032652) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 12282159251) (lf 94565516730412) (lf 12282159251) (lf 12282159251)) (node (lf 31339772813337) (lf 7822320292945868685340) (lf 31339772813337) (lf 31339772813337)) (node (lf 1098999269653364932) (lf 1130537656016338952) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 1112522164304265398) (lf 6125057705276382412822) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 1400995) (lf 1135012667535679552) (lf 1400995) (lf 1400995)) (node (lf 8389107741) (lf 963862686750916648) (lf 8389107741) (lf 8389107741)) (node (lf 15101305045) (lf 140754334040102) (lf 15101305045) (lf 15101305045)) (node (lf 3293461) (lf 9076680890955053170744) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 1335429) (lf 3375405) (lf 9076870042139403075640) (lf 1335429)) (node (lf 88859811120682653817520134) (lf 954875276826345539) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1581247) (lf 7379562415175108132908) (lf 1581247) (lf 1581247)) (node (lf 1153045214564942032) (lf 1130533262130511942) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 110511187370117) (lf 3244397) (lf 110511187370117) (lf 110511187370117)) (node (lf 130303739125901) (lf 6715389545532692463640) (lf 130303739125901) (lf 130303739125901)) (node (lf 7047094345) (lf 7822284277342989189172) (lf 7047094345) (lf 7047094345)) (node (lf 9076870068535266164902) (lf 9076545756577952743432) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 46732801155093) (lf 783712101566103580) (lf 46732801155093) (lf 46732801155093)) (node (lf 101716973625493) (lf 7822176177757792567324) (lf 101716973625493) (lf 101716973625493)) (node (lf 1504262754050555918) (lf 9298167925027583557696) (lf 1504262754050555918) (lf 1504262754050555918)) (node (lf 1657386792662171728) (lf 9076689873965052117004) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 1677893641) (lf 954862087988478004) (lf 1677893641) (lf 1677893641)) (node (lf 101717107974297) (lf 6641602578033813061672) (lf 101717107974297) (lf 101717107974297)) (node (lf 1108003719927611542) (lf 1130512367651176462) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1711436585126035516) (lf 9002839860469435924516) (lf 1711436585126035516) (lf 1711436585126035516)))) (node (node (node (lf 1409392645) (lf 3359035) (lf 8707908145663846449220) (lf 1409392645)) (node (lf 57727112241161) (lf 116559172206676) (lf 57727112241161) (lf 57727112241161)) (node (lf 614467) (lf 963864885774172204) (lf 614467) (lf 614467)) (node (lf 1990891) (lf 140754334580840) (lf 1990891) (lf 1990891))) (node (node (lf 909820592747806859) (lf 3219847) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 11142328850567594819598) (lf 8264925054926368129048) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1044945627757707400) (lf 8265105214304626065460) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 128108541313192) (lf 9002893888271801679880) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 117108257235077) (lf 963856087936163868) (lf 117108257235077) (lf 117108257235077)) (node (lf 65424633159703) (lf 6641611578635998052380) (lf 65424633159703) (lf 65424633159703)) (node (lf 6510223433) (lf 963882477960216652) (lf 6510223433) (lf 6510223433)) (node (lf 8389566549) (lf 7674521152677973508110) (lf 8389566549) (lf 8389566549))) (node (node (lf 1286173) (lf 1008906383028650038) (lf 1286173) (lf 1286173)) (node (lf 499755) (lf 8264952085320225423400) (lf 499755) (lf 499755)) (node (lf 696345) (lf 1130538756333289492) (lf 696345) (lf 696345)) (node (lf 210014640652350) (lf 1153049058962374692) (lf 210014640652350) (lf 210014640652350)))) (node (node (node (lf 7231862348606289805445) (lf 3211591) (lf 1153056757825585222) (lf 7231862348606289805445)) (node (lf 15637749925) (lf 1135030262339436640) (lf 15637749925) (lf 15637749925)) (node (lf 117111747289221) (lf 8264961095818015064110) (lf 117111747289221) (lf 117111747289221)) (node (lf 6778560549) (lf 8707493781512778776584) (lf 6778560549) (lf 6778560549))) (node (node (lf 918828891447050372) (lf 702645109250031640) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 105564794618024) (lf 819738702581776408) (lf 105564794618024) (lf 105564794618024)) (node (lf 100344237589254090412032012) (lf 9298059833138968330294) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 110016382146554406048989228) (lf 8781695088973470040072) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 10256777044238889312274) (lf 1008913530189774888) (lf 10256777044238889312274) (lf 10256777044238889312274)) (node (lf 105015642742935) (lf 7379517370382741323804) (lf 105015642742935) (lf 105015642742935)) (node (lf 1744981) (lf 1130481580922486792) (lf 1744981) (lf 1744981)) (node (lf 1135041811574325428) (lf 7674584206371291693076) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 237593) (lf 954868679756505152) (lf 237593) (lf 237593)) (node (lf 2056363) (lf 900812291967615016) (lf 2056363) (lf 2056363)) (node (lf 2056403) (lf 1130537657895387172) (lf 2056403) (lf 2056403)) (node (lf 3482023) (lf 8560226090190170095654) (lf 3482023) (lf 3482023)))) (node (node (node (lf 10134610055) (lf 3359067) (lf 1153056760107286632) (lf 10134610055)) (node (lf 15772016811) (lf 8264843990133075312664) (lf 15772016811) (lf 15772016811)) (node (lf 8486466154191170060422) (lf 7896161322331974303790) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7986864231) (lf 6124994647185017716744) (lf 7986864231) (lf 7986864231))) (node (node (lf 663565) (lf 918841536568459288) (lf 663565) (lf 663565)) (node (lf 64325255864357) (lf 918817894384107544) (lf 64325255864357) (lf 64325255864357)) (node (lf 121509793800333) (lf 8265042170506912530496) (lf 121509793800333) (lf 121509793800333)) (node (lf 62129856897071) (lf 7674584201973245181964) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 14429642887) (lf 819750800632234030) (lf 14429642887) (lf 14429642887)) (node (lf 4362543159) (lf 9298059818845317169180) (lf 4362543159) (lf 4362543159)) (node (lf 9003002017000365523092) (lf 1130484879725854732) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 974965) (lf 8560036930209727168534) (lf 974965) (lf 974965))) (node (node (lf 88255274414894044227608610) (lf 918844288233209928) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 16980123837) (lf 1134999473396514856) (lf 16980123837) (lf 16980123837)) (node (lf 14832804045) (lf 1130531062167699512) (lf 14832804045) (lf 14832804045)) (node (lf 3391773) (lf 8781541992974418231352) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1335431) (lf 3359023) (lf 1153056756886061112) (lf 1335431)) (node (lf 100617059360903) (lf 1008918473160097859) (lf 100617059360903) (lf 100617059360903)) (node (lf 1581121) (lf 8265006130714777223212) (lf 1581121) (lf 1581121)) (node (lf 827427) (lf 140754334302278) (lf 827427) (lf 827427))) (node (node (lf 900803497552822404) (lf 3375473) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 12684992653) (lf 7822194189957278826520) (lf 12684992653) (lf 12684992653)) (node (lf 128106595147973) (lf 9298023803242437673012) (lf 128106595147973) (lf 128106595147973)) (node (lf 7047258185) (lf 7674674271766769500168) (lf 7047258185) (lf 7047258185))) (node (node (lf 83418980840614172431630340) (lf 819740898585133084) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 134702859460757) (lf 9297915703657241051164) (lf 134702859460757) (lf 134702859460757)) (node (lf 7583965261) (lf 8265096218100487585864) (lf 7583965261) (lf 7583965261)) (node (lf 7986913395) (lf 9076734909961325903884) (lf 7986913395) (lf 7986913395))) (node (node (lf 466969) (lf 1008905279020490804) (lf 466969) (lf 466969)) (node (lf 106115288703145) (lf 8264916056523206393896) (lf 106115288703145) (lf 106115288703145)) (node (lf 712789) (lf 1130534357884059662) (lf 712789) (lf 712789)) (node (lf 141304224653533) (lf 7674728330355460833316) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 4630683653) (lf 3350935) (lf 9076861041537218084932) (lf 4630683653)) (node (lf 57728185999369) (lf 1008923970718318659) (lf 57728185999369) (lf 57728185999369)) (node (lf 1663171) (lf 6715425586424339398702) (lf 1663171) (lf 1663171)) (node (lf 1990819) (lf 1130538762238869612) (lf 1990819) (lf 1990819))) (node (node (lf 3020136461) (lf 3441021) (lf 3020136461) (lf 3020136461)) (node (lf 12819226791) (lf 7084360455804573614104) (lf 12819226791) (lf 12819226791)) (node (lf 630859) (lf 1135006070466281524) (lf 630859) (lf 630859)) (node (lf 15906726091) (lf 8560181037701221892104) (lf 15906726091) (lf 15906726091))) (node (node (lf 117110136348821) (lf 1008913529384468508) (lf 117110136348821) (lf 117110136348821)) (node (lf 93696104703966975552176150) (lf 8264925057125391384604) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 123159329734856) (lf 1135019264605814860) (lf 123159329734856) (lf 123159329734856)) (node (lf 139104664576213) (lf 7674674275065304383502) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 103364630315148) (lf 100063074869302) (lf 103364630315148) (lf 103364630315148)) (node (lf 516123) (lf 7896026211044618059816) (lf 516123) (lf 516123)) (node (lf 761931) (lf 1130504671606538262) (lf 761931) (lf 761931)) (node (lf 141304157438144) (lf 1153056755543883812) (lf 141304157438144) (lf 141304157438144)))) (node (node (node (lf 2617319431) (lf 3375437) (lf 9076843033735778336848) (lf 2617319431)) (node (lf 12416524425) (lf 138546787516483) (lf 12416524425) (lf 12416524425)) (node (lf 8412634141899923931268) (lf 7822284274044454305838) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15638241445) (lf 8707502788712033533960) (lf 15638241445) (lf 15638241445))) (node (node (lf 385039) (lf 774708756306296856) (lf 385039) (lf 385039)) (node (lf 12886311080) (lf 7822284261949826400280) (lf 12886311080) (lf 12886311080)) (node (lf 114912724082885) (lf 918834387058524214) (lf 114912724082885) (lf 114912724082885)) (node (lf 139104127590605) (lf 9076861008551869251592) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 100615582834835) (lf 1135014319756378152) (lf 100615582834835) (lf 100615582834835)) (node (lf 9076653869361651925158) (lf 819740901605031964) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 64327135043605) (lf 1130494775062216712) (lf 64327135043605) (lf 64327135043605)) (node (lf 974935) (lf 8560181044298291658772) (lf 974935) (lf 974935))) (node (node (lf 532505) (lf 963877535526600768) (lf 532505) (lf 532505)) (node (lf 4362575917) (lf 8265060171711282511912) (lf 4362575917) (lf 4362575917)) (node (lf 6510321741) (lf 1130511269750145062) (lf 6510321741) (lf 6510321741)) (node (lf 3211529) (lf 9076861025044543668262) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13355901063) (lf 3490139) (lf 1153055660864077932) (lf 13355901063)) (node (lf 24741897609229) (lf 6641584554839210524696) (lf 24741897609229) (lf 24741897609229)) (node (lf 57729259987013) (lf 963865985285799982) (lf 57729259987013) (lf 57729259987013)) (node (lf 7986798631) (lf 6125057697579801018376) (lf 7986798631) (lf 7986798631))) (node (node (lf 1543675923) (lf 1008889885857439768) (lf 1543675923) (lf 1543675923)) (node (lf 93091568025198314593337380) (lf 954846691403137048) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 8707800064226900869260) (lf 7896125303430559924288) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7449960495) (lf 8707610877302113878028) (lf 7449960495) (lf 7449960495))) (node (node (lf 1253401) (lf 954858784151855150) (lf 1253401) (lf 1253401)) (node (lf 35737953542185) (lf 918820093407363100) (lf 35737953542185) (lf 35737953542185)) (node (lf 5839052823) (lf 1130512367516958732) (lf 5839052823) (lf 5839052823)) (node (lf 974905) (lf 9076861016248450646038) (lf 974905) (lf 974905))) (node (node (lf 99517413531813) (lf 963880277192015939) (lf 99517413531813) (lf 99517413531813)) (node (lf 12684992669) (lf 8264925065921484406828) (lf 12684992669) (lf 12684992669)) (node (lf 14832738461) (lf 1130538758749208632) (lf 14832738461) (lf 14832738461)) (node (lf 3178789) (lf 8781587028970692018232) (lf 3178789) (lf 3178789)))))) (node (node (node (node (node (lf 155653) (lf 3326245) (lf 8781695115361749106744) (lf 155653)) (node (lf 8412490009117514285188) (lf 109962102440008) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 4362592303) (lf 7896017206044386557996) (lf 4362592303) (lf 4362592303)) (node (lf 1843297) (lf 1130533261996294212) (lf 1843297) (lf 1843297))) (node (node (lf 2751668233) (lf 3228003) (lf 1153056760912593012) (lf 2751668233)) (node (lf 11068532857727317475340) (lf 7822176175558769311768) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 4899528713) (lf 7379517383576880857140) (lf 4899528713) (lf 4899528713)) (node (lf 15638257831) (lf 9076536749378697986056) (lf 15638257831) (lf 15638257831))) (node (node (lf 12013723795) (lf 83570400452632) (lf 12013723795) (lf 12013723795)) (node (lf 101716973740181) (lf 9298167903037351002136) (lf 101716973740181) (lf 101716973740181)) (node (lf 5436399631) (lf 8265096213702441074752) (lf 5436399631) (lf 5436399631)) (node (lf 16040935598) (lf 8707691942095406694412) (lf 16040935598) (lf 16040935598))) (node (node (lf 204823) (lf 107214061568046) (lf 204823) (lf 204823)) (node (lf 3825639449) (lf 9298113862040845713436) (lf 3825639449) (lf 3825639449)) (node (lf 118211661586583) (lf 1130537656284774412) (lf 118211661586583) (lf 118211661586583)) (node (lf 1693418338862825528) (lf 7674593222366639472676) (lf 1693418338862825528) (lf 1693418338862825528)))) (node (node (node (lf 1597587) (lf 3391797) (lf 9002902928456405270596) (lf 1597587)) (node (lf 8486322021408760414342) (lf 1135019267223158860) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12953559225) (lf 9298059827641410191404) (lf 12953559225) (lf 12953559225)) (node (lf 1990885) (lf 1130538760359821392) (lf 1990885) (lf 1990885))) (node (node (lf 1006739467) (lf 3391859) (lf 1006739467) (lf 1006739467)) (node (lf 1433647) (lf 6641611576436974796824) (lf 1433647) (lf 1433647)) (node (lf 128107132035269) (lf 7896125296833490157620) (lf 128107132035269) (lf 128107132035269)) (node (lf 108807456308923179341512744) (lf 9076626821371245559816) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 99516339626131) (lf 900827138327379996) (lf 99516339626131) (lf 99516339626131)) (node (lf 9002839869819446395028) (lf 7379472334386467536924) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 794705) (lf 1008916275210747976) (lf 794705) (lf 794705)) (node (lf 16577880275) (lf 8781713105571002810380) (lf 16577880275) (lf 16577880275))) (node (node (lf 101715094446217) (lf 864791194952532022) (lf 101715094446217) (lf 101715094446217)) (node (lf 864792845495992488) (lf 8264925063722461151272) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 5839069209) (lf 1130511268542185492) (lf 5839069209) (lf 5839069209)) (node (lf 9445872513899808129212) (lf 8560226089090658467876) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 13221568645) (lf 3178821) (lf 9076734941847163109446) (lf 13221568645)) (node (lf 11342766217) (lf 117660831318102) (lf 11342766217) (lf 11342766217)) (node (lf 97926681079912863791333380) (lf 8264952088618760306734) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7047258181) (lf 140754334629998) (lf 7047258181) (lf 7047258181))) (node (node (lf 112711552835723) (lf 3383707) (lf 112711552835723) (lf 112711552835723)) (node (lf 96218744414351) (lf 8264952076524132401176) (lf 96218744414351) (lf 96218744414351)) (node (lf 1053954476615417994) (lf 8265006136212335362102) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 68727060930667) (lf 8560226073697495678984) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 7822230218758660702340) (lf 1134992876326379548) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 105015777091751) (lf 7527082315773431414812) (lf 105015777091751) (lf 105015777091751)) (node (lf 5839167571) (lf 9298167936022699835476) (lf 5839167571) (lf 5839167571)) (node (lf 139104664330421) (lf 8781587005880947834894) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 12819030159) (lf 900825483422752832) (lf 12819030159) (lf 12819030159)) (node (lf 1548459) (lf 7527136365566029725736) (lf 1548459) (lf 1548459)) (node (lf 1810643) (lf 1130494776941264932) (lf 1810643) (lf 1810643)) (node (lf 3187075) (lf 8781478932684030279718) (lf 3187075) (lf 3187075)))) (node (node (node (lf 2617434119) (lf 3408207) (lf 1153052360450097232) (lf 2617434119)) (node (lf 1400875) (lf 6641530511643681980440) (lf 1400875) (lf 1400875)) (node (lf 98531217821732469624815622) (lf 900815590502498350) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16443547813) (lf 6124985639985762959368) (lf 16443547813) (lf 16443547813))) (node (node (lf 122893) (lf 819738699561877528) (lf 122893) (lf 122893)) (node (lf 16308936883) (lf 7896107267041817853976) (lf 16308936883) (lf 16308936883)) (node (lf 130305886871693) (lf 963870383332311094) (lf 130305886871693) (lf 130305886871693)) (node (lf 1067481769849749676) (lf 1153056753664835592) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 100615582834823) (lf 1008900885470511148) (lf 100615582834823) (lf 100615582834823)) (node (lf 1515577) (lf 8265006121918684200988) (lf 1515577) (lf 1515577)) (node (lf 134705007206597) (lf 1130531058946473992) (lf 134705007206597) (lf 134705007206597)) (node (lf 135805928259798) (lf 1153052356423565332) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 319523) (lf 105560633008192) (lf 319523) (lf 319523)) (node (lf 8389107765) (lf 954855487496159272) (lf 8389107765) (lf 8389107765)) (node (lf 8389369933) (lf 1130534359494672422) (lf 8389369933) (lf 8389369933)) (node (lf 3178773) (lf 7305793459875714990136) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 1106053) (lf 3309863) (lf 9003074058645175894072) (lf 1106053)) (node (lf 30239724216359) (lf 1135017065582231619) (lf 30239724216359) (lf 30239724216359)) (node (lf 516143) (lf 7379517379178834346028) (lf 516143) (lf 516143)) (node (lf 1153045214564942032) (lf 140754334285892) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 110511187370119) (lf 3309929) (lf 110511187370119) (lf 110511187370119)) (node (lf 11611234445) (lf 9297915701458217795608) (lf 11611234445) (lf 11611234445)) (node (lf 7047028805) (lf 819754095744565300) (lf 7047028805) (lf 7047028805)) (node (lf 16577781959) (lf 7674593206973476683784) (lf 16577781959) (lf 16577781959))) (node (node (lf 1220629) (lf 756694358065217564) (lf 1220629) (lf 1220629)) (node (lf 134702322573461) (lf 7084306414808068325404) (lf 134702322573461) (lf 134702322573461)) (node (lf 1504246260973486094) (lf 963875880890449984) (lf 1504246260973486094) (lf 1504246260973486094)) (node (lf 62129856946257) (lf 1153022669072302092) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 3825410069) (lf 864790095440904244) (lf 3825410069) (lf 3825410069)) (node (lf 94298575369917379513745432) (lf 1008892085954936860) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 1108007568553951430) (lf 1130494775464869902) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2072701) (lf 7674674287159932289060) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1409359877) (lf 3424567) (lf 8707800059272789360708) (lf 1409359877)) (node (lf 57727112241189) (lf 963886881576763476) (lf 57727112241189) (lf 57727112241189)) (node (lf 1153027620231151800) (lf 7896161321232462676012) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1990887) (lf 1130534363923857512) (lf 1990887) (lf 1990887))) (node (node (lf 11476787339) (lf 3424633) (lf 11476787339) (lf 11476787339)) (node (lf 11142328850567594852390) (lf 7527055291976643887128) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1044949476249747652) (lf 7896161325630509187124) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 128108541542568) (lf 8560172030501967134728) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 99516339658901) (lf 954852741669879836) (lf 99516339658901) (lf 99516339658901)) (node (lf 34638441930791) (lf 8264916049926136627228) (lf 34638441930791) (lf 34638441930791)) (node (lf 62128917192781) (lf 954875278705459276) (lf 62128917192781) (lf 62128917192781)) (node (lf 8389566579) (lf 9076870017950147264524) (lf 8389566579) (lf 8389566579))) (node (node (lf 101165338640520) (lf 918841538581725238) (lf 101165338640520) (lf 101165338640520)) (node (lf 864792845361676440) (lf 7379508369780556333096) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 6510256153) (lf 1130533258775068692) (lf 6510256153) (lf 6510256153)) (node (lf 210014640652350) (lf 9076734923155465437220) (lf 210014640652350) (lf 210014640652350)))) (node (node (node (lf 11074183301) (lf 3293509) (lf 1153049061244076102) (lf 11074183301)) (node (lf 128104447402121) (lf 123156241973344) (lf 128104447402121) (lf 128104447402121)) (node (lf 125907840344261) (lf 7379517380278345973806) (lf 125907840344261) (lf 125907840344261)) (node (lf 7315693605) (lf 140754334695542) (lf 7315693605) (lf 7315693605))) (node (node (lf 112711552966797) (lf 3506559) (lf 112711552966797) (lf 112711552966797)) (node (lf 12953444525) (lf 7527091320773662916632) (lf 12953444525) (lf 12953444525)) (node (lf 59928820162573) (lf 7896107283534492270646) (lf 59928820162573) (lf 59928820162573)) (node (lf 62129722466349) (lf 9076734907762302648328) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 47832447000599) (lf 900812295390167080) (lf 47832447000599) (lf 47832447000599)) (node (lf 135802102669463) (lf 810733702350274588) (lf 135802102669463) (lf 135802102669463)) (node (lf 16309215443) (lf 1135024762163953750) (lf 16309215443) (lf 16309215443)) (node (lf 1135041812513849524) (lf 1153051256509267982) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 14899724438) (lf 918839882200670272) (lf 14899724438) (lf 14899724438)) (node (lf 2056383) (lf 7822320299542938452008) (lf 2056383) (lf 2056383)) (node (lf 1827019) (lf 1130517866685792292) (lf 1827019) (lf 1827019)) (node (lf 3350935) (lf 7674728331454972461094) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10134560903) (lf 3424597) (lf 1153052362060709992) (lf 10134560903)) (node (lf 11611234443) (lf 7526974227183351070744) (lf 11611234443) (lf 11611234443)) (node (lf 1035945575462789314) (lf 8265060175009817395246) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7449944167) (lf 8707529810309797806088) (lf 7449944167) (lf 7449944167))) (node (node (lf 663567) (lf 900803493190197272) (lf 663567) (lf 663567)) (node (lf 31339638579237) (lf 7822338305145354944536) (lf 31339638579237) (lf 31339638579237)) (node (lf 121510062301325) (lf 7527172407557188288576) (lf 121510062301325) (lf 121510062301325)) (node (lf 1957999) (lf 8559955859918876213260) (lf 1957999) (lf 1957999))) (node (node (lf 14429642899) (lf 107213927350316) (lf 14429642899) (lf 14429642899)) (node (lf 3825655861) (lf 7896107269240841109532) (lf 3825655861) (lf 3825655861)) (node (lf 990909030104334484) (lf 1130538755527983112) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 135805122822326) (lf 7674584207470803320854) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 1466531) (lf 1135014321366990912) (lf 1466531) (lf 1466531)) (node (lf 12953559221) (lf 9298122875837170237480) (lf 12953559221) (lf 12953559221)) (node (lf 15101305037) (lf 1130511270958104632) (lf 15101305037) (lf 15101305037)) (node (lf 3162391) (lf 7674737348549831868472) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 1597573) (lf 3391789) (lf 1153052358839484472) (lf 1597573)) (node (lf 88859811120685952352403462) (lf 963882476215304259) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12819292335) (lf 7527136367765052981292) (lf 12819292335) (lf 12819292335)) (node (lf 140752589668560) (lf 1130534361642156102) (lf 140752589668560) (lf 140752589668560))) (node (node (lf 110512261111941) (lf 3309933) (lf 110512261111941) (lf 110512261111941)) (node (lf 12684992677) (lf 7084324427007554584600) (lf 12684992677) (lf 12684992677)) (node (lf 5436416009) (lf 7896071253637961613364) (lf 5436416009) (lf 5436416009)) (node (lf 1908841) (lf 1153012773199069192) (lf 1908841) (lf 1908841))) (node (node (lf 46732801187861) (lf 878297595318222876) (lf 46732801187861) (lf 46732801187861)) (node (lf 134702591025317) (lf 7895963154052764991516) (lf 134702591025317) (lf 134702591025317)) (node (lf 1504262753647902734) (lf 918844282663174216) (lf 1504262753647902734) (lf 1504262753647902734)) (node (lf 1657386792662138960) (lf 8560226075896518934540) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 3825410069) (lf 954870335466537012) (lf 3825410069) (lf 3825410069)) (node (lf 106115288719529) (lf 7379472340983537303592) (lf 106115288719529) (lf 106115288719529)) (node (lf 1108007568553853078) (lf 1130517865209397262) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 14020088509751603462204) (lf 9076626836764408348708) (lf 14020088509751603462204) (lf 14020088509751603462204)))) (node (node (node (lf 2483134469) (lf 3391803) (lf 9003056050843736145988) (lf 2483134469)) (node (lf 31338833158153) (lf 116555749425219) (lf 31338833158153) (lf 31338833158153)) (node (lf 680003) (lf 9298122878036193493036) (lf 680003) (lf 680003)) (node (lf 1925315) (lf 1130534364192292972) (lf 1925315) (lf 1925315))) (node (node (lf 1155085) (lf 3375485) (lf 1155085) (lf 1155085)) (node (lf 11745452199) (lf 783709905562746904) (lf 11745452199) (lf 11745452199)) (node (lf 1044949476249747592) (lf 963869283820683316) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 128108407095464) (lf 9076680864566774104072) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 117110136316053) (lf 963877533110681628) (lf 117110136316053) (lf 117110136316053)) (node (lf 93694038668630720082395158) (lf 7084333436405832597532) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 7583965257) (lf 9298122895628379537484) (lf 7583965257) (lf 7583965257)) (node (lf 8389566517) (lf 7674584203072756809742) (lf 8389566517) (lf 8389566517))) (node (node (lf 1946329101) (lf 1008906378532118582) (lf 1946329101) (lf 1946329101)) (node (lf 499739) (lf 9297969753449839362088) (lf 499739) (lf 499739)) (node (lf 794697) (lf 140754333892628) (lf 794697) (lf 794697)) (node (lf 141304224555201) (lf 9076861023945032040484) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 1105927) (lf 3260743) (lf 8707908152260916215888) (lf 1105927)) (node (lf 101716168319113) (lf 1135030259721961539) (lf 101716168319113) (lf 101716168319113)) (node (lf 125907840311429) (lf 819750797209681966) (lf 125907840311429) (lf 125907840311429)) (node (lf 15906709733) (lf 9002641686692668473352) (lf 15906709733) (lf 15906709733))) (node (node (lf 918828892453707914) (lf 878287699444989976) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 11678351528) (lf 9297978751853001097240) (lf 11678351528) (lf 11678351528)) (node (lf 100344827885064449117683724) (lf 7822338321638029361206) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 110016824868412175078228012) (lf 9003056017858387312648) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 84023517546404981246148614) (lf 92369916395560) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 135802505322663) (lf 7822239228152575868956) (lf 135802505322663) (lf 135802505322663)) (node (lf 7852433477) (lf 1130484879457419272) (lf 7852433477) (lf 7852433477)) (node (lf 2023543) (lf 8707691946493453205524) (lf 2023543) (lf 2023543))) (node (node (lf 4362313753) (lf 954870336271843392) (lf 4362313753) (lf 4362313753)) (node (lf 1126004373065187498) (lf 9298059825442386935848) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 2056395) (lf 1130538757407031332) (lf 2056395) (lf 2056395)) (node (lf 3547567) (lf 8707908129171172032550) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11208351879) (lf 3391835) (lf 9076870070726705397868) (lf 11208351879)) (node (lf 15771984011) (lf 702645112269930520) (lf 15771984011) (lf 15771984011)) (node (lf 1035945575395639430) (lf 8265096203806836424750) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7449927751) (lf 7231799291609604079624) (lf 7449927751) (lf 7449927751))) (node (node (lf 663561) (lf 954846689523949592) (lf 663561) (lf 663561)) (node (lf 64325255864341) (lf 9298077831044803428376) (lf 64325255864341) (lf 64325255864341)) (node (lf 130305886822541) (lf 900825486107148352) (lf 130305886822541) (lf 130305886822541)) (node (lf 925807) (lf 8781388846397831544844) (lf 925807) (lf 925807))) (node (node (lf 14429905047) (lf 864786796906020910) (lf 14429905047) (lf 14429905047)) (node (lf 31339772715033) (lf 7822338307344378200092) (lf 31339772715033) (lf 31339772715033)) (node (lf 1098999269653250196) (lf 1130494775330652172) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 7986913337) (lf 7305739397988488773654) (lf 7986913337) (lf 7986913337))) (node (node (lf 88255274378863047984037892) (lf 954873077803057219) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12685058221) (lf 6715398563727063498796) (lf 12685058221) (lf 12685058221)) (node (lf 16980353237) (lf 1130533261190987832) (lf 16980353237) (lf 16980353237)) (node (lf 3440925) (lf 9002902921859335503928) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1597575) (lf 3408175) (lf 7674737355146901635140) (lf 1597575)) (node (lf 127005875364007) (lf 1008918479804039244) (lf 127005875364007) (lf 127005875364007)) (node (lf 1441187619047702584) (lf 7527172396562072010796) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 843843) (lf 1130531063778312272) (lf 843843) (lf 843843))) (node (node (lf 900812293645844612) (lf 3408241) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 15906218125) (lf 7895981166252251250712) (lf 15906218125) (lf 15906218125)) (node (lf 110514274869385) (lf 7527172400960118521908) (lf 110514274869385) (lf 110514274869385)) (node (lf 7584161865) (lf 8560117987306438590472) (lf 7584161865) (lf 7584161865))) (node (node (lf 83418980840616371656237060) (lf 864780749122306076) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 134702322458773) (lf 6420241642551826022428) (lf 134702322458773) (lf 134702322458773)) (node (lf 663629) (lf 954873079682203720) (lf 663629) (lf 663629)) (node (lf 13651122103080490516530) (lf 1153035863212032012) (lf 13651122103080490516530) (lf 13651122103080490516530))) (node (node (lf 3825410057) (lf 1008913530995081268) (lf 3825410057) (lf 3825410057)) (node (lf 106115288703129) (lf 774711502401011752) (lf 106115288703129) (lf 106115288703129)) (node (lf 5839167513) (lf 1130537656418992142) (lf 5839167513) (lf 5839167513)) (node (lf 141304224653501) (lf 8560172045895129923620) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 4630814725) (lf 3375425) (lf 1153051260133146692) (lf 4630814725)) (node (lf 89464347826474012186542088) (lf 1008923977362178134) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 1728707) (lf 7084360467899201519662) (lf 1728707) (lf 1728707)) (node (lf 8929278100447367282850) (lf 140754334613612) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 5167620109) (lf 3473789) (lf 5167620109) (lf 5167620109)) (node (lf 11745419407) (lf 7379508360984463310872) (lf 11745419407) (lf 11745419407)) (node (lf 876619) (lf 7379562420672666271798) (lf 876619) (lf 876619)) (node (lf 15906726059) (lf 8707754990291166740488) (lf 15906726059) (lf 15906726059))) (node (node (lf 117110136283269) (lf 89620667564060) (lf 117110136283269) (lf 117110136283269)) (node (lf 93696104730989123407757334) (lf 783712104586002460) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14027423944) (lf 8265105231896812109908) (lf 14027423944) (lf 14027423944)) (node (lf 139104664576181) (lf 8781478919489890746382) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 120956816359564) (lf 107214598438966) (lf 120956816359564) (lf 120956816359564)) (node (lf 417835) (lf 8264961092519480180776) (lf 417835) (lf 417835)) (node (lf 761883) (lf 1130531059885998102) (lf 761883) (lf 761883)) (node (lf 141304157438144) (lf 7305739406784581795878) (lf 141304157438144) (lf 141304157438144)))) (node (node (node (lf 4764803079) (lf 3391821) (lf 9003074071839315427408) (lf 4764803079)) (node (lf 15637881001) (lf 138551552344176) (lf 15637881001) (lf 15637881001)) (node (lf 8412670170696942895236) (lf 7896071250339426730030) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16443613413) (lf 9002650693891923230728) (lf 16443613413) (lf 16443613413))) (node (node (lf 11745222795) (lf 878296495538143256) (lf 11745222795) (lf 11745222795)) (node (lf 1466419) (lf 7896071238244798824472) (lf 1466419) (lf 1466419)) (node (lf 130306155323595) (lf 7896161326730020814902) (lf 130306155323595) (lf 130306155323595)) (node (lf 139104127590573) (lf 1153051256106614792) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 118207768879251) (lf 864785697394393132) (lf 118207768879251) (lf 118207768879251)) (node (lf 9076653869361651925142) (lf 7379562406379015110684) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 102762974726246480931749908) (lf 1130504670667014152) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 974903) (lf 9076734914359372414996) (lf 974903) (lf 974903))) (node (node (lf 794649) (lf 1008911880586788928) (lf 794649) (lf 794649)) (node (lf 4362575901) (lf 918826690477129768) (lf 4362575901) (lf 4362575901)) (node (lf 8389402717) (lf 1130512369261789222) (lf 8389402717) (lf 8389402717)) (node (lf 3260681) (lf 1153051258119880742) (lf 3260681) (lf 3260681)))) (node (node (node (lf 13356032135) (lf 3318163) (lf 1153056760375722092) (lf 13356032135)) (node (lf 59926403964965) (lf 6715371531134182948888) (lf 59926403964965) (lf 59926403964965)) (node (lf 40136939708425) (lf 9298122879135705120814) (lf 40136939708425) (lf 40136939708425)) (node (lf 6912794663) (lf 6789140484234552836104) (lf 6912794663) (lf 6912794663))) (node (node (lf 3422740499) (lf 1008895936929988632) (lf 3422740499) (lf 3422740499)) (node (lf 93091568025198314593337364) (lf 8265105198911463276568) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 8707854109071898132620) (lf 8265060184905422045248) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 909359) (lf 7231952416195958210572) (lf 909359) (lf 909359))) (node (node (lf 13745439023113) (lf 1008901984982138926) (lf 13745439023113) (lf 13745439023113)) (node (lf 35737953542169) (lf 9298077833243826683932) (lf 35737953542169) (lf 35737953542169)) (node (lf 7986667543) (lf 1130517865075179532) (lf 7986667543) (lf 7986667543)) (node (lf 958569) (lf 9076870023447705403414) (lf 958569) (lf 958569))) (node (node (lf 125906229469349) (lf 963880284506996808) (lf 125906229469349) (lf 125906229469349)) (node (lf 16980091053) (lf 783720900679024684) (lf 16980091053) (lf 16980091053)) (node (lf 16980353181) (lf 140754334187576) (lf 16980353181) (lf 16980353181)) (node (lf 3195173) (lf 9002947957855609290808) (lf 3195173) (lf 3195173)))))) (node (node (node (node (node (lf 155655) (lf 3162407) (lf 9003056044246666379320) (lf 155655)) (node (lf 8412526037914533249156) (lf 109958679560259) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 532543) (lf 8264952087519248678956) (lf 532543) (lf 532543)) (node (lf 794705) (lf 1130534361507938372) (lf 794705) (lf 794705))) (node (node (lf 4899282953) (lf 3309923) (lf 4899282953) (lf 4899282953)) (node (lf 11068532865973856059404) (lf 7895963151853741735960) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 57729259986953) (lf 7822239241346715402292) (lf 57729259986953) (lf 57729259986953)) (node (lf 16577847527) (lf 1153011673687425032) (lf 16577847527) (lf 16577847527))) (node (node (lf 14161207443) (lf 107212585173016) (lf 14161207443) (lf 14161207443)) (node (lf 134702591025331) (lf 1134990677303492632) (lf 134702591025331) (lf 134702591025331)) (node (lf 7449747471) (lf 954868681635692608) (lf 7449747471) (lf 7449747471)) (node (lf 16040902830) (lf 8781478918390379118604) (lf 16040902830) (lf 16040902830))) (node (node (lf 31337759301641) (lf 1135002774548742190) (lf 31337759301641) (lf 31337759301641)) (node (lf 4362543145) (lf 8265105201110486532124) (lf 4362543145) (lf 4362543145)) (node (lf 135804116164759) (lf 1130538755796418572) (lf 135804116164759) (lf 135804116164759)) (node (lf 2072827) (lf 8560036937906308562980) (lf 2072827) (lf 2072827)))) (node (node (node (lf 7158066364012550996100) (lf 3424565) (lf 9076689904751377694788) (lf 7158066364012550996100)) (node (lf 1384489) (lf 1135019264605519939) (lf 1384489) (lf 1384489)) (node (lf 141300197728441) (lf 7822338316140471222316) (lf 141300197728441) (lf 141300197728441)) (node (lf 1876163) (lf 140751447654427) (lf 1876163) (lf 1876163))) (node (node (lf 9597722763) (lf 3424627) (lf 9597722763) (lf 9597722763)) (node (lf 61026049810471) (lf 6715398552731947221016) (lf 61026049810471) (lf 61026049810471)) (node (lf 114912455598217) (lf 8265060178308352278580) (lf 114912455598217) (lf 114912455598217)) (node (lf 128108608430249) (lf 1153022668803866632) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 117108525670547) (lf 918823944650850332) (lf 117108525670547) (lf 117108525670547)) (node (lf 9002857884217955877012) (lf 7527046286976412385308) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 925777) (lf 9298167929425630068808) (lf 925777) (lf 925777)) (node (lf 16309182643) (lf 9003074034455920082956) (lf 16309182643) (lf 16309182643))) (node (node (lf 828746454143238280) (lf 864791188510081078) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 864792845495992472) (lf 783718701655769128) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 712729) (lf 1130512368053829652) (lf 712729) (lf 712729)) (node (lf 9335178535360133824700) (lf 8707800041680603316260) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 10000375941) (lf 3195205) (lf 8781695123058330501190) (lf 10000375941)) (node (lf 15637749927) (lf 1135024764781297750) (lf 15637749927) (lf 15637749927)) (node (lf 97926681115941660810297348) (lf 810743597954924590) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7047258149) (lf 1130538762775740532) (lf 7047258149) (lf 7047258149))) (node (node (lf 95118293049477) (lf 3408255) (lf 95118293049477) (lf 95118293049477)) (node (lf 131403384938639) (lf 810731503327019032) (lf 131403384938639) (lf 131403384938639)) (node (lf 1679437) (lf 864791191529979958) (lf 1679437) (lf 1679437)) (node (lf 68726792478765) (lf 8707800026287440527368) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 7822230220957683957892) (lf 1135014318951071772) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 135802505339063) (lf 7822230220953321111580) (lf 135802505339063) (lf 135802505339063)) (node (lf 14430150867) (lf 1135023662652325972) (lf 14430150867) (lf 14430150867)) (node (lf 134705544077493) (lf 9002947934765865107470) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 14966513807) (lf 900827140743299136) (lf 14966513807) (lf 14966513807)) (node (lf 2056381) (lf 8265006128515753967656) (lf 2056381) (lf 2056381)) (node (lf 1810635) (lf 1130504672546062372) (lf 1810635) (lf 1810635)) (node (lf 3195139) (lf 9076626837863919976486) (lf 3195139) (lf 3195139)))) (node (node (node (lf 4764917767) (lf 3457359) (lf 9003074085033454960744) (lf 4764917767)) (node (lf 3154485291) (lf 6715317487938654404632) (lf 3154485291) (lf 3154485291)) (node (lf 127008023060679) (lf 9298059828740921819182) (lf 127008023060679) (lf 127008023060679)) (node (lf 15369543845) (lf 6789068426640514777096) (lf 15369543845) (lf 15369543845))) (node (node (lf 5435940877) (lf 864780748853870616) (lf 5435940877) (lf 5435940877)) (node (lf 12282388627) (lf 8265042148516679974936) (lf 12282388627) (lf 12282388627)) (node (lf 130306155323589) (lf 9298122883533751631926) (lf 130306155323589) (lf 130306155323589)) (node (lf 1135037413930401964) (lf 6789041407241773760524) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 118207768879239) (lf 1008900880973979692) (lf 118207768879239) (lf 118207768879239)) (node (lf 35737953558581) (lf 864776897878818844) (lf 35737953558581) (lf 35737953558581)) (node (lf 121510330671253) (lf 1130533257969762312) (lf 121510330671253) (lf 121510330671253)) (node (lf 135805928259766) (lf 9076897043945958047764) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 1351843) (lf 107215269527616) (lf 1351843) (lf 1351843)) (node (lf 4094009373) (lf 9298113868637915480104) (lf 4094009373) (lf 4094009373)) (node (lf 6241755165) (lf 1130537658029604902) (lf 6241755165) (lf 6241755165)) (node (lf 3195157) (lf 7674728341350577111096) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 1138821) (lf 3326247) (lf 9076861034940148318264) (lf 1138821)) (node (lf 88858040197222780681601030) (lf 1135017070347386952) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12953575607) (lf 7896026213243641315372) (lf 12953575607) (lf 12953575607)) (node (lf 123709958095056) (lf 1130517868967493702) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 110512261111943) (lf 3342697) (lf 110512261111943) (lf 110512261111943)) (node (lf 15906218155) (lf 6420241640352802766872) (lf 15906218155) (lf 15906218155)) (node (lf 4899512329) (lf 7379562419573154644020) (lf 4899512329) (lf 4899512329)) (node (lf 16577781927) (lf 8560036922513145774088) (lf 16577781927) (lf 16577781927))) (node (node (lf 29139004497941) (lf 878294296783290396) (lf 29139004497941) (lf 29139004497941)) (node (lf 103916265447589) (lf 7379454319987958022172) (lf 103916265447589) (lf 103916265447589)) (node (lf 12322920481182422974478) (lf 9298122889031309770816) (lf 12322920481182422974478) (lf 12322920481182422974478)) (node (lf 62129856913489) (lf 8560172032700990390284) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 204821) (lf 900827139937992756) (lf 204821) (lf 204821)) (node (lf 106115288719541) (lf 9298167905236374257692) (lf 106115288719541) (lf 106115288719541)) (node (lf 999917328870719638) (lf 1130504671069667342) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 1711436585663037500) (lf 8560118002699601379364) (lf 1711436585663037500) (lf 1711436585663037500)))) (node (node (node (lf 2483101701) (lf 3473719) (lf 8781587035567761784900) (lf 2483101701)) (node (lf 31338833174537) (lf 1008922871206674499) (lf 31338833174537) (lf 31338833174537)) (node (lf 565315) (lf 8265096202707324796972) (lf 565315) (lf 565315)) (node (lf 1892547) (lf 1130537662458789992) (lf 1892547) (lf 1892547))) (node (node (lf 13624270987) (lf 3449251) (lf 13624270987) (lf 13624270987)) (node (lf 11142328842320922066958) (lf 7822203197156533583896) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 936859236700815496) (lf 8265096207105371308084) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1049465172316979368) (lf 8707745983091911983112) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 117108525703317) (lf 954848888547205148) (lf 117108525703317) (lf 117108525703317)) (node (lf 31339772698647) (lf 774704905331245084) (lf 31339772698647) (lf 31339772698647)) (node (lf 6510223437) (lf 9298113888429124780108) (lf 6510223437) (lf 6510223437)) (node (lf 7852679253) (lf 1153052355886694412) (lf 7852679253) (lf 7852679253))) (node (node (lf 101165338624136) (lf 963870381587324982) (lf 101165338624136) (lf 101165338624136)) (node (lf 516157) (lf 7527082322370501181480) (lf 516157) (lf 516157)) (node (lf 696393) (lf 1130534358286712852) (lf 696393) (lf 696393)) (node (lf 25636552766) (lf 1153035864822644772) (lf 25636552766) (lf 25636552766)))) (node (node (node (lf 13221666949) (lf 3342661) (lf 9076861042636729712710) (lf 13221666949)) (node (lf 12416524453) (lf 123152819290179) (lf 12416524453) (lf 12416524453)) (node (lf 117111478853765) (lf 7527091332868290822190) (lf 117111478853765) (lf 117111478853765)) (node (lf 7852564549) (lf 5460866824533992112136) (lf 7852564549) (lf 7852564549))) (node (node (lf 774704907278172292) (lf 3539327) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 12953444521) (lf 7896026202248525037592) (lf 12953444521) (lf 12953444521)) (node (lf 59928551661581) (lf 8265042165009354391606) (lf 59928551661581) (lf 59928551661581)) (node (lf 68726792233005) (lf 1153035862943596552) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 10256632912558071889926) (lf 918826688060915747) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 100617327796375) (lf 9297969746852769595420) (lf 100617327796375) (lf 100617327796375)) (node (lf 14430134419) (lf 1135030259722092640) (lf 14430134419) (lf 14430134419)) (node (lf 1103514964915290292) (lf 9076870019049658892302) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 14899724430) (lf 918841539252813888) (lf 14899724430) (lf 14899724430)) (node (lf 1466539) (lf 7896107275837910876200) (lf 1466539) (lf 1466539)) (node (lf 2056415) (lf 1130531060825522212) (lf 2056415) (lf 2056415)) (node (lf 3416479) (lf 8560172046994641551398) (lf 3416479) (lf 3416479)))) (node (node (node (lf 11208302727) (lf 3424599) (lf 9076897090125446414440) (lf 11208302727)) (node (lf 15772000427) (lf 7822122132363240767512) (lf 15772000427) (lf 15772000427)) (node (lf 963880284776317062) (lf 918829989012013102) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7047274567) (lf 9002677715489687502856) (lf 7047274567) (lf 7047274567))) (node (node (lf 106505) (lf 900827138058944536) (lf 106505) (lf 106505)) (node (lf 31339638579221) (lf 7896125281440327368728) (lf 31339638579221) (lf 31339638579221)) (node (lf 130306155323533) (lf 7822320312737077985344) (lf 130306155323533) (lf 130306155323533)) (node (lf 62129856929839) (lf 8707529812508821061644) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 118209782145171) (lf 1135001675037114412) (lf 118209782145171) (lf 118209782145171)) (node (lf 35737953558569) (lf 8265042150715703230492) (lf 35737953558569) (lf 35737953558569)) (node (lf 1098999269653364884) (lf 140746615382024) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 1112522164304265398) (lf 8560027923010472411158) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 1351717) (lf 918844280247222307) (lf 1351717) (lf 1351717)) (node (lf 12953559213) (lf 1008898683024703528) (lf 12953559213) (lf 12953559213)) (node (lf 16980386013) (lf 1130512370469748792) (lf 16980386013) (lf 16980386013)) (node (lf 3277079) (lf 8560181064089500958776) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 1138823) (lf 3440941) (lf 9076897063737167347768) (lf 1138823)) (node (lf 100617059377319) (lf 963882483530252364) (lf 100617059377319) (lf 100617059377319)) (node (lf 1564855) (lf 7822284272944942678060) (lf 1564855) (lf 1564855)) (node (lf 140752589652176) (lf 1130537660177088582) (lf 140752589652176) (lf 140752589652176))) (node (node (lf 110512261243017) (lf 3342701) (lf 110512261243017) (lf 110512261243017)) (node (lf 11611185293) (lf 7379472332187444281368) (lf 11611185293) (lf 11611185293)) (node (lf 7047028745) (lf 8265006135112823734324) (lf 7047028745) (lf 7047028745)) (node (lf 7584161895) (lf 7231952413996934955016) (lf 7584161895) (lf 7584161895))) (node (node (lf 83418980732527781374738436) (lf 810737553593761820) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 134702591025301) (lf 8264898035527627112476) (lf 134702591025301) (lf 134702591025301)) (node (lf 1712209) (lf 9298077857433082495048) (lf 1712209) (lf 1712209)) (node (lf 1657386792527921232) (lf 8707800028486463782924) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 3825410057) (lf 963869282075697204) (lf 3825410057) (lf 3825410057)) (node (lf 106115288719513) (lf 7527046293573482151976) (lf 106115288719513) (lf 106115288719513)) (node (lf 9076798001593970114710) (lf 1130531059349127182) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 141304224719085) (lf 1153022670682914852) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 4630618117) (lf 3473723) (lf 9076843027138708570180) (lf 4630618117)) (node (lf 57728185999397) (lf 116561319690324) (lf 57728185999397) (lf 57728185999397)) (node (lf 1614019) (lf 1008900882047959084) (lf 1614019) (lf 1614019)) (node (lf 1925283) (lf 1130537662727225452) (lf 1925283) (lf 1925283))) (node (node (lf 42333143932939) (lf 3391869) (lf 42333143932939) (lf 42333143932939)) (node (lf 11745452175) (lf 9297942723055982067736) (lf 11745452175) (lf 11745452175)) (node (lf 1044949476249731208) (lf 1008905280094470196) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 7449976939) (lf 1153029265873731592) (lf 7449976939) (lf 7449976939))) (node (node (lf 99516339626117) (lf 1008895937198424092) (lf 99516339626117) (lf 99516339626117)) (node (lf 93696104730989123407855654) (lf 7379481341585722294300) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 7584096337) (lf 1008918474234003532) (lf 7584096337) (lf 7584096337)) (node (lf 7852433461) (lf 7231952417295469838350) (lf 7852433461) (lf 7852433461))) (node (node (lf 85837127663780156267462668) (lf 1008913531129298998) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 516147) (lf 7084369471799921393704) (lf 516147) (lf 516147)) (node (lf 794649) (lf 1130493676490096662) (lf 794649) (lf 794649)) (node (lf 17249042656) (lf 1153051257985663012) (lf 17249042656) (lf 17249042656)))) (node (node (node (lf 1006706695) (lf 3293511) (lf 8781695128555888640080) (lf 1006706695)) (node (lf 128105521160357) (lf 1135030264486920288) (lf 128105521160357) (lf 128105521160357)) (node (lf 8412670172896167502018) (lf 7379562416274619760686) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16443580645) (lf 9076428662987640897544) (lf 16443580645) (lf 16443580645))) (node (node (lf 918828892453707908) (lf 756694357796782104) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 12886327468) (lf 7379562404179991855128) (lf 12886327468) (lf 12886327468)) (node (lf 100344827939109294114947084) (lf 7896125297933001785398) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 139104127639725) (lf 9076842994153359736840) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 10256777044238889312262) (lf 107213658914856) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 135801968320663) (lf 7896026204447548293148) (lf 135801968320663) (lf 135801968320663)) (node (lf 5704818709) (lf 1130485978969063432) (lf 5704818709) (lf 5704818709)) (node (lf 974963) (lf 9002839851673342902292) (lf 974963) (lf 974963))) (node (node (lf 532509) (lf 963875884313002048) (lf 532509) (lf 532509)) (node (lf 1548349) (lf 7822338313941447966760) (lf 1548349) (lf 1548349)) (node (lf 1126021967398977738) (lf 140754334023716) (lf 1126021967398977738) (lf 1126021967398977738)) (node (lf 3383707) (lf 9076843010646034153510) (lf 3383707) (lf 3383707)))) (node (node (node (lf 13355835527) (lf 3440987) (lf 1153052362329145452) (lf 13355835527)) (node (lf 8633859947400709554314) (lf 9297861658262689251352) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1646665) (lf 9298113871936450363438) (lf 1646665) (lf 1646665)) (node (lf 7449927719) (lf 7305586267904576503816) (lf 7449927719) (lf 7449927719))) (node (node (lf 1225023080049508360) (lf 963853888912908312) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 64324987297813) (lf 7896161310237346398232) (lf 64324987297813) (lf 64324987297813)) (node (lf 8707854109071898132676) (lf 9298059838636526469184) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7584210991) (lf 9076536751577721241612) (lf 7584210991) (lf 7584210991))) (node (node (lf 118209782145159) (lf 900815587818102830) (lf 118209782145159) (lf 118209782145159)) (node (lf 3825655849) (lf 7896125283639350624284) (lf 3825655849) (lf 3825655849)) (node (lf 1761367) (lf 1130504670935449612) (lf 1761367) (lf 1761367)) (node (lf 974953) (lf 8560172038198548529174) (lf 974953) (lf 974953))) (node (node (lf 88255274414891845003001860) (lf 954873085252239432) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12685058205) (lf 7379481350381815316524) (lf 12685058205) (lf 12685058205)) (node (lf 14832803997) (lf 1130534360702631992) (lf 14832803997) (lf 14832803997)) (node (lf 3473693) (lf 1153030368606601272) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1204363) (lf 3457327) (lf 8560181070686570725444) (lf 1204363)) (node (lf 6715398561535624495238) (lf 112161125695564) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 12953575609) (lf 7822320301741961707564) (lf 12953575609) (lf 12953575609)) (node (lf 106994141370981130044981282) (lf 1130533262801600592) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 7379454317793297612932) (lf 3457393) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 103915460010125) (lf 8264916047727113371672) (lf 103915460010125) (lf 103915460010125)) (node (lf 128107132035271) (lf 7822320306140008218676) (lf 128107132035271) (lf 128107132035271)) (node (lf 7584161833) (lf 8707691939896383438856) (lf 7584161833) (lf 7584161833))) (node (node (lf 86321931657363) (lf 864776894858919964) (lf 86321931657363) (lf 86321931657363)) (node (lf 6936804533563976614036) (lf 6641602571436743295004) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 7583965257) (lf 9298113886230101524552) (lf 7583965257) (lf 7583965257)) (node (lf 16577896691) (lf 8707908114877520871436) (lf 16577896691) (lf 16577896691))) (node (node (lf 84122774184073) (lf 98966986162228) (lf 84122774184073) (lf 84122774184073)) (node (lf 101716973658265) (lf 9297933724652820332584) (lf 101716973658265) (lf 101716973658265)) (node (lf 6510272585) (lf 140754333843470) (lf 6510272585) (lf 6510272585)) (node (lf 9445872513900345131228) (lf 7674737337554715590692) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 9463472261) (lf 3408193) (lf 8560226107782356140102) (lf 9463472261)) (node (lf 11342766245) (lf 117655261069347) (lf 11342766245) (lf 11342766245)) (node (lf 1613893) (lf 7527082325669036064814) (lf 1613893) (lf 1613893)) (node (lf 1876069) (lf 1130537662861443182) (lf 1876069) (lf 1876069))) (node (node (lf 5167751181) (lf 3506557) (lf 5167751181) (lf 5167751181)) (node (lf 16040452263) (lf 7527082313574408159256) (lf 16040452263) (lf 16040452263)) (node (lf 15772262603) (lf 7527136373262611120182) (lf 15772262603) (lf 15772262603)) (node (lf 15772246187) (lf 8781541966586139164680) (lf 15772246187) (lf 15772246187))) (node (node (lf 6641530511650192507012) (lf 85769423708188) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 101717107957927) (lf 9297942725255005323292) (lf 101717107957927) (lf 101717107957927)) (node (lf 15034097868) (lf 963886876006727764) (lf 15034097868) (lf 15034097868)) (node (lf 134706483601589) (lf 7674728318260832927758) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 120958896808084) (lf 1135007172595253302) (lf 120958896808084) (lf 120958896808084)) (node (lf 11584834534455200006170) (lf 819747498674798632) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 680011) (lf 1130537656955863062) (lf 680011) (lf 680011)) (node (lf 17248813248) (lf 7674674288259443916838) (lf 17248813248) (lf 17248813248)))) (node (node (node (lf 1543626759) (lf 3457357) (lf 9076861048134287851600) (lf 1543626759)) (node (lf 15637749897) (lf 6198808653873847435288) (lf 15637749897) (lf 15637749897)) (node (lf 8412670172895966150788) (lf 8265006131814288850990) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15906676933) (lf 9076437670186895654920) (lf 15906676933) (lf 15906676933))) (node (node (lf 11745222791) (lf 783715955561054232) (lf 11745222791) (lf 11745222791)) (node (lf 3691421747) (lf 8265006119719660945432) (lf 3691421747) (lf 3691421747)) (node (lf 114912724082829) (lf 8265096208204882935862) (lf 114912724082829) (lf 114912724082829)) (node (lf 139104127393965) (lf 9076870015751124008968) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 10268893319) (lf 900827139401121836) (lf 10268893319) (lf 10268893319)) (node (lf 9076626847213796245654) (lf 7527136358968959959068) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 134704470319301) (lf 1130511267736879112) (lf 134704470319301) (lf 134704470319301)) (node (lf 7986667575) (lf 9003056024455457079316) (lf 7986667575) (lf 7986667575))) (node (node (lf 794689) (lf 1008911876090257472) (lf 794689) (lf 794689)) (node (lf 8389140541) (lf 9298077839840896450600) (lf 8389140541) (lf 8389140541)) (node (lf 6241820749) (lf 1130517866820010022) (lf 6241820749) (lf 6241820749)) (node (lf 3293449) (lf 9076870032243798425638) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1122313) (lf 3514795) (lf 9076897093423981297774) (lf 1122313)) (node (lf 59926403915789) (lf 7084306412609045069848) (lf 59926403915789) (lf 59926403915789)) (node (lf 5436416071) (lf 1008901981559586862) (lf 5436416071) (lf 5436416071)) (node (lf 16040927463) (lf 7305649318299359805448) (lf 16040927463) (lf 16040927463))) (node (node (lf 10134659219) (lf 1008889885857701912) (lf 10134659219) (lf 10134659219)) (node (lf 93091568007182266614972436) (lf 963853890657894424) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 8707854107422429315212) (lf 918839884616663104) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16040935654) (lf 7305739392490930634764) (lf 16040935654) (lf 16040935654))) (node (node (lf 1677910037) (lf 1008901980485607470) (lf 1677910037) (lf 1677910037)) (node (lf 4362543157) (lf 7896161312436369653788) (lf 4362543157) (lf 4362543157)) (node (lf 65426780905495) (lf 1130531059214909452) (lf 65426780905495) (lf 65426780905495)) (node (lf 7852597305) (lf 6789149506826970382372) (lf 7852597305) (lf 7852597305))) (node (node (lf 99517413499013) (lf 1008916274136809539) (lf 99517413499013) (lf 99517413499013)) (node (lf 16980091037) (lf 9297942734051098345516) (lf 16980091037) (lf 16980091037)) (node (lf 15101321431) (lf 1130512371275055172) (lf 15101321431) (lf 15101321431)) (node (lf 3227941) (lf 9076734934150581715000) (lf 3227941) (lf 3227941)))))) (node (node (node (node (node (lf 548871) (lf 3211559) (lf 9076843020541638803512) (lf 548871)) (node (lf 8412526040113556504708) (lf 109964249923656) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4228309039) (lf 810742498443296812) (lf 4228309039) (lf 4228309039)) (node (lf 141302345490641) (lf 1130537660042870852) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 79791760605869319544422404) (lf 3178857) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 11068532865973856010252) (lf 8264898033328603856920) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 5436416069) (lf 7896026217641687826484) (lf 5436416069) (lf 5436416069)) (node (lf 16040911047) (lf 6789149491433807593480) (lf 16040911047) (lf 16040911047))) (node (node (lf 14161436819) (lf 1134996726496591896) (lf 14161436819) (lf 14161436819)) (node (lf 99517816152213) (lf 6346436651858344083484) (lf 99517816152213) (lf 99517816152213)) (node (lf 7449665551) (lf 9298113881832055013440) (lf 7449665551) (lf 7449665551)) (node (lf 131407344877742) (lf 9002839847275296391180) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 1677910025) (lf 1135014320159031342) (lf 1677910025) (lf 1677910025)) (node (lf 4362543129) (lf 963856089681149980) (lf 4362543129) (lf 4362543129)) (node (lf 135804653068487) (lf 140754333827084) (lf 135804653068487) (lf 135804653068487)) (node (lf 2056435) (lf 1153012775078117412) (lf 2056435) (lf 2056435)))) (node (node (node (lf 1089541) (lf 3473717) (lf 1153030369411907652) (lf 1089541)) (node (lf 31338833174565) (lf 1135019269370642508) (lf 31338833174565) (lf 31338833174565)) (node (lf 17248559293) (lf 7896125292435443646508) (lf 17248559293) (lf 17248559293)) (node (lf 1876131) (lf 140754334384208) (lf 1876131) (lf 1876131))) (node (node (lf 11476770955) (lf 3252619) (lf 11476770955) (lf 11476770955)) (node (lf 61026049777679) (lf 7084333434206809341976) (lf 61026049777679) (lf 61026049777679)) (node (lf 128106595131529) (lf 918833287546896436) (lf 128106595131529) (lf 128106595131529)) (node (lf 128108474212521) (lf 7305793433487435923464) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 117110136283283) (lf 918820090991370268) (lf 117110136283283) (lf 117110136283283)) (node (lf 9002857885867424645268) (lf 7822194192156302082076) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 62127843418185) (lf 1135017065582559304) (lf 62127843418185) (lf 62127843418185)) (node (lf 9224480056519836713138) (lf 9076861010750892507148) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 84122707067016) (lf 900819991971561526) (lf 84122707067016) (lf 84122707067016)) (node (lf 833265998702641304) (lf 6715425583125804515368) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 6510256201) (lf 1130517865612050452) (lf 6510256201) (lf 6510256201)) (node (lf 7986864191) (lf 8781587017975575740452) (lf 7986864191) (lf 7986864191)))) (node (node (node (lf 11074117765) (lf 3227973) (lf 9003056051943247773766) (lf 11074117765)) (node (lf 101716168335497) (lf 1135024762163740739) (lf 101716168335497) (lf 101716168335497)) (node (lf 97926681115943859833552900) (lf 9297969756748374245422) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7852630117) (lf 140754334679156) (lf 7852630117) (lf 7852630117))) (node (node (lf 112710479093893) (lf 3441023) (lf 112710479093893) (lf 112710479093893)) (node (lf 8781505959233624260750) (lf 7084369463003828371480) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 59928820162629) (lf 9298023804341949300790) (lf 59928820162629) (lf 59928820162629)) (node (lf 68727060930637) (lf 8781587002582412951560) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 7822230220957885309060) (lf 774711505823563816) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 101717107859607) (lf 7896017197248293535772) (lf 101717107859607) (lf 101717107859607)) (node (lf 16309199059) (lf 1008923971792142422) (lf 16309199059) (lf 16309199059)) (node (lf 1135041812513980628) (lf 9076734911060837531662) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 12751913102) (lf 918839882200645667) (lf 12751913102) (lf 12751913102)) (node (lf 1564851) (lf 864783494948585512) (lf 1564851) (lf 1564851)) (node (lf 2056413) (lf 1130511269615927332) (lf 2056413) (lf 2056413)) (node (lf 3260675) (lf 1153022670817132582) (lf 3260675) (lf 3260675)))) (node (node (node (lf 4765048839) (lf 3490127) (lf 9076861061328427384936) (lf 4765048839)) (node (lf 7181033515) (lf 7084252369413516525592) (lf 7181033515) (lf 7181033515)) (node (lf 118210990497927) (lf 7822338317239982850094) (lf 118210990497927) (lf 118210990497927)) (node (lf 9003074085041038983332) (lf 7305577260705321746440) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 122889) (lf 864774695835664408) (lf 122889) (lf 122889)) (node (lf 8929043885775664726162) (lf 900803495874592792) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 114912724033677) (lf 1008906379606097974) (lf 114912724033677) (lf 114912724033677)) (node (lf 9298226494919463764140) (lf 8707502790911056789516) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 118209782161559) (lf 1008913530458210348) (lf 118209782161559) (lf 118209782161559)) (node (lf 31339772813353) (lf 9298023790048298139676) (lf 31339772813353) (lf 31339772813353)) (node (lf 134704470204565) (lf 1130534357481406472) (lf 134704470204565) (lf 134704470204565)) (node (lf 135805928128694) (lf 1153055654958497812) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 1368227) (lf 1135012670153392192) (lf 1368227) (lf 1368227)) (node (lf 8389107757) (lf 8265105207707556298792) (lf 8389107757) (lf 8389107757)) (node (lf 8389369885) (lf 1130538757541249062) (lf 8389369885) (lf 8389369885)) (node (lf 3277077) (lf 8560172056890246201400) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1204357) (lf 3457321) (lf 1153051259327840312) (lf 1204357)) (node (lf 88859811084653856798556166) (lf 954875276826345507) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12953575599) (lf 8264961094718503436332) (lf 12953575599) (lf 12953575599)) (node (lf 140752589668572) (lf 1130531063107223622) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 92919001325701) (lf 3178861) (lf 92919001325701) (lf 92919001325701)) (node (lf 95119232770189) (lf 6641602569237720039448) (lf 95119232770189) (lf 95119232770189)) (node (lf 57729259970569) (lf 7527136372163099492404) (lf 57729259970569) (lf 57729259970569)) (node (lf 15503777959) (lf 8707610875103090622472) (lf 15503777959) (lf 15503777959))) (node (node (lf 46731190542357) (lf 774708756574732316) (lf 46731190542357) (lf 46731190542357)) (node (lf 103916265447573) (lf 7527028272577902870556) (lf 103916265447573) (lf 103916265447573)) (node (lf 1504262754050588686) (lf 1008911877164236864) (lf 1504262754050588686) (lf 1504262754050588686)) (node (lf 62129722695761) (lf 8707754992490189996044) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 31337759285257) (lf 918841538447507508) (lf 31337759285257) (lf 31337759285257)) (node (lf 101717107974313) (lf 1134992876326748188) (lf 101717107974313) (lf 101717107974313)) (node (lf 1108007568553951382) (lf 1130511268139532302) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1711436585662906428) (lf 8781478931584518651940) (lf 1711436585662906428) (lf 1711436585662906428)))) (node (node (node (lf 4630585349) (lf 3277113) (lf 9002947964452679057476) (lf 4630585349)) (node (lf 57728185999399) (lf 1008922877850550356) (lf 57728185999399) (lf 57728185999399)) (node (lf 581699) (lf 8265105209906579554348) (lf 581699) (lf 581699)) (node (lf 1892515) (lf 1130538761970434152) (lf 1892515) (lf 1892515))) (node (node (lf 13624500363) (lf 3187075) (lf 13624500363) (lf 13624500363)) (node (lf 11142328850567594852366) (lf 7895990173451506008088) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 8560226109437932765320) (lf 954862084565925940) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1049465172316979368) (lf 8781532959386884407304) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 99516071190661) (lf 963859940924637212) (lf 99516071190661) (lf 99516071190661)) (node (lf 65424767508519) (lf 9297933718055750565916) (lf 65424767508519) (lf 65424767508519)) (node (lf 7583965261) (lf 8265105227498765598796) (lf 7583965261) (lf 7583965261)) (node (lf 8389566565) (lf 1153056753933271052) (lf 8389566565) (lf 8389566565))) (node (node (lf 237595) (lf 963877534855512118) (lf 237595) (lf 237595)) (node (lf 499763) (lf 7822230227550390878248) (lf 499763) (lf 499763)) (node (lf 5704851481) (lf 1130537656821645332) (lf 5704851481) (lf 5704851481)) (node (lf 25636487230) (lf 9076843009546522525732) (lf 25636487230) (lf 25636487230)))) (node (node (node (lf 13221798021) (lf 3162439) (lf 9076870049835984470086) (lf 13221798021)) (node (lf 11342749833) (lf 123158389456992) (lf 11342749833) (lf 11342749833)) (node (lf 125908377247941) (lf 7896026214343152943150) (lf 125908377247941) (lf 125908377247941)) (node (lf 7852564517) (lf 6789032397843495747592) (lf 7852564517) (lf 7852564517))) (node (node (lf 918820095354028164) (lf 734172511369134104) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 12953428137) (lf 8264961083723387158552) (lf 12953428137) (lf 12953428137)) (node (lf 100344827939109294114947140) (lf 900819988549009462) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 110016824881924623630630988) (lf 8707908112678497615880) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 10256777027746147745798) (lf 918841537642201128) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 135801968418983) (lf 7084369465202851627036) (lf 135801968418983) (lf 135801968418983)) (node (lf 8929188018558074372242) (lf 1130480481410842632) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 9298262528114529304756) (lf 1153052356020912142) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 122058542596238) (lf 954868685058244672) (lf 122058542596238) (lf 122058542596238)) (node (lf 2056371) (lf 8265042157312772997160) (lf 2056371) (lf 2056371)) (node (lf 1728715) (lf 1130534359360454692) (lf 1728715) (lf 1728715)) (node (lf 3449251) (lf 8560181054193896308774) (lf 3449251) (lf 3449251)))) (node (node (node (lf 13355786375) (lf 3473751) (lf 1153055660595642472) (lf 13355786375)) (node (lf 11745452171) (lf 7895909108658213191704) (lf 11745452171) (lf 11745452171)) (node (lf 1035937878814244998) (lf 9298077843139431333934) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7047274535) (lf 6051207670890045292552) (lf 7047274535) (lf 7047274535))) (node (node (lf 5435924489) (lf 918817891968114712) (lf 5435924489) (lf 5435924489)) (node (lf 31339638464533) (lf 8265060162915189489688) (lf 31339638464533) (lf 31339638464533)) (node (lf 130306960629957) (lf 7896107289032050409536) (lf 130306960629957) (lf 130306960629957)) (node (lf 7584211047) (lf 6789140486433576091660) (lf 7584211047) (lf 7584211047))) (node (node (lf 12282159239) (lf 1135014320024813612) (lf 12282159239) (lf 12282159239)) (node (lf 35737953558553) (lf 900805694897848348) (lf 35737953558553) (lf 35737953558553)) (node (lf 1098995421161226388) (lf 140754333794312) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 7986913385) (lf 7305658333195195957270) (lf 7986913385) (lf 7986913385))) (node (node (lf 29140078370853) (lf 918844280247222339) (lf 29140078370853) (lf 29140078370853)) (node (lf 12953559197) (lf 9298167911833444024360) (lf 12953559197) (lf 12953559197)) (node (lf 15101304989) (lf 1130517868027969592) (lf 15101304989) (lf 15101304989)) (node (lf 3375389) (lf 8707755016679445807160) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1204359) (lf 3457325) (lf 1153055657374416952) (lf 1204359)) (node (lf 100616656707719) (lf 1008918477656555596) (lf 100616656707719) (lf 100616656707719)) (node (lf 1564847) (lf 7896071249239915102252) (lf 1564847) (lf 1564847)) (node (lf 843877) (lf 1130538759688732742) (lf 843877) (lf 843877))) (node (node (lf 756688309476966532) (lf 3285391) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 15906218149) (lf 7527046284777389129752) (lf 15906218149) (lf 15906218149)) (node (lf 114912455614661) (lf 864790092018352180) (lf 114912455614661) (lf 114912455614661)) (node (lf 7584161893) (lf 7305739390291907379208) (lf 7584161893) (lf 7584161893))) (node (node (lf 83418980840616371656237074) (lf 819744752848519196) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 103915996881045) (lf 756690506821730332) (lf 103915996881045) (lf 103915996881045)) (node (lf 6510223437) (lf 7896161336625625464904) (lf 6510223437) (lf 6510223437)) (node (lf 1990771) (lf 8781587004781436207116) (lf 1990771) (lf 1990771))) (node (node (lf 204809) (lf 1008905283517022260) (lf 204809) (lf 204809)) (node (lf 101717107875993) (lf 7895981175048344272936) (lf 101717107875993) (lf 101717107875993)) (node (lf 6510272597) (lf 1130533258372415502) (lf 6510272597) (lf 6510272597)) (node (lf 141304224719037) (lf 7305793448880598712356) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 2483200005) (lf 3522875) (lf 1153049061109858372) (lf 2483200005)) (node (lf 57727112224777) (lf 1135023665269669972) (lf 57727112224777) (lf 57727112224777)) (node (lf 1630403) (lf 9298167914032467279916) (lf 1630403) (lf 1630403)) (node (lf 1990851) (lf 1108015258624950299) (lf 1990851) (lf 1990851))) (node (node (lf 42334217674763) (lf 3416479) (lf 42334217674763) (lf 42334217674763)) (node (lf 16040452267) (lf 6715425574329711493144) (lf 16040452267) (lf 16040452267)) (node (lf 1663051) (lf 9298167918430513791028) (lf 1663051) (lf 1663051)) (node (lf 16040960235) (lf 7674737322161552801800) (lf 16040960235) (lf 16040960235))) (node (node (lf 117108525670533) (lf 1008892084880957468) (lf 117108525670533) (lf 117108525670533)) (node (lf 93696104730989123407855638) (lf 7895990175650529263644) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 123709085556937) (lf 9298167931624653324364) (lf 123709085556937) (lf 123709085556937)) (node (lf 68727329169461) (lf 7305739393590442262542) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 103914386137229) (lf 100066497790006) (lf 103914386137229) (lf 103914386137229)) (node (lf 516139) (lf 7379517376979811090472) (lf 516139) (lf 516139)) (node (lf 598041) (lf 1130494776001740822) (lf 598041) (lf 598041)) (node (lf 17249042624) (lf 1153052357497307172) (lf 17249042624) (lf 17249042624)))) (node (node (node (lf 1543577607) (lf 3342663) (lf 9003056057440805912656) (lf 1543577607)) (node (lf 128104447385737) (lf 138549404860528) (lf 128104447385737) (lf 128104447385737)) (node (lf 7822338331541218279556) (lf 7527136368864564609070) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15638241477) (lf 6789041405042750504968) (lf 15638241477) (lf 15638241477))) (node (node (lf 1171471) (lf 878294296514854936) (lf 1171471) (lf 1171471)) (node (lf 12886327464) (lf 7527136356769936703512) (lf 12886327464) (lf 12886327464)) (node (lf 100344827939109294114897932) (lf 8265060179407863906358) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 130307900154029) (lf 1153049057083326472) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 10268893331) (lf 1134999476013858856) (lf 10268893331) (lf 10268893331)) (node (lf 7010591510958326464662) (lf 8264961085922410414108) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 7852433429) (lf 1130493675550572552) (lf 7852433429) (lf 7852433429)) (node (lf 7986896983) (lf 9076626827968315326484) (lf 7986896983) (lf 7986896983))) (node (node (lf 794653) (lf 963875879145463872) (lf 794653) (lf 794653)) (node (lf 4362575925) (lf 7896125290236420390952) (lf 4362575925) (lf 4362575925)) (node (lf 1810525) (lf 1130504672680280102) (lf 1810525) (lf 1810525)) (node (lf 3178761) (lf 1153049059096592422) (lf 3178761) (lf 3178761)))) (node (node (node (lf 11208417415) (lf 3473755) (lf 9076897092324469669996) (lf 11208417415)) (node (lf 1417261) (lf 6346436649659320827928) (lf 1417261) (lf 1417261)) (node (lf 4899528773) (lf 8265105211006091182126) (lf 4899528773) (lf 4899528773)) (node (lf 7986798663) (lf 8559964864919107715080) (lf 7986798663) (lf 7986798663))) (node (node (lf 1204243) (lf 963877532842246168) (lf 1204243) (lf 1204243)) (node (lf 93089501971846011145191444) (lf 8265096191712208519192) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 8117504253868195217548) (lf 7822338327135587500096) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7584210991) (lf 8560036924712169029644) (lf 7584210991) (lf 7584210991))) (node (node (lf 7896026202252887867526) (lf 900827139535339566) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 3825655833) (lf 8265060165114212745244) (lf 3825655833) (lf 3825655833)) (node (lf 7986667591) (lf 1130511268005314572) (lf 7986667591) (lf 7986667591)) (node (lf 7986815033) (lf 8560181045397803286550) (lf 7986815033) (lf 7986815033))) (node (node (lf 88255274414894044026257412) (lf 963880282359513160) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 16980091061) (lf 7527055302971760164908) (lf 16980091061) (lf 16980091061)) (node (lf 16980353229) (lf 1130537659237564472) (lf 16980353229) (lf 16980353229)) (node (lf 3211553) (lf 8560226100085774745656) (lf 3211553) (lf 3211553))))) (node (node (node (node (lf 1335435) (lf 3522863) (lf 8707755023276515573828) (lf 1335435)) (node (lf 8486322024707362447522) (lf 112157702848579) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 141300197744825) (lf 8265042159511796252716) (lf 141300197744825) (lf 141300197744825)) (node (lf 1892581) (lf 1130534362313244752) (lf 1892581) (lf 1892581))) (node (node (lf 900812294652502150) (lf 3482023) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 130303739076749) (lf 774702706307989528) (lf 130303739076749) (lf 130303739076749)) (node (lf 114912455614601) (lf 8265042163909842763828) (lf 114912455614601) (lf 114912455614601)) (node (lf 62129453998121) (lf 8781478916191355863048) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 99516071190675) (lf 878307490923020316) (lf 99516071190675) (lf 99516071190675)) (node (lf 9002857885867424759972) (lf 6715389547731715719196) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 663625) (lf 8265105225299742343240) (lf 663625) (lf 663625)) (node (lf 16443662547) (lf 9003056020057410568204) (lf 16443662547) (lf 16443662547))) (node (node (lf 101715094462613) (lf 107214464221236) (lf 101715094462613) (lf 101715094462613)) (node (lf 106115288604825) (lf 7379481348182792060968) (lf 106115288604825) (lf 106115288604825)) (node (lf 794711) (lf 1130494775867523092) (lf 794711) (lf 794711)) (node (lf 9445872513900345131196) (lf 8560181053094384680996) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 10000343173) (lf 3522881) (lf 8707800060372300988486) (lf 10000343173)) (node (lf 101716168335525) (lf 117658683834454) (lf 101716168335525) (lf 101716168335525)) (node (lf 97926681115943860034904130) (lf 7822230230848925761582) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7315726437) (lf 1130538762373087342) (lf 7315726437) (lf 7315726437))) (node (node (lf 95118293049483) (lf 3539325) (lf 95118293049483) (lf 95118293049483)) (node (lf 12819226767) (lf 7822230218754297856024) (lf 12819226767) (lf 12819226767)) (node (lf 13758980235) (lf 7822284278442500816950) (lf 13758980235) (lf 13758980235)) (node (lf 9224444023324234301610) (lf 9002902895471056437256) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 7822122132367603810436) (lf 107212853608476) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 101717107957911) (lf 7084360458003596869660) (lf 101717107957911) (lf 101717107957911)) (node (lf 15034097864) (lf 9298122900026426048596) (lf 15034097864) (lf 15034097864)) (node (lf 139104664461525) (lf 9002893891570336563214) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 120958896808076) (lf 900825483422728227) (lf 120958896808076) (lf 120958896808076)) (node (lf 1564861) (lf 9297978760649094119464) (lf 1564861) (lf 1564861)) (node (lf 1558296054108602394) (lf 1130538756467507222) (lf 1558296054108602394) (lf 1558296054108602394)) (node (lf 141304157438144) (lf 8560118003799113007142) (lf 141304157438144) (lf 141304157438144)))) (node (node (node (lf 2617368583) (lf 3490125) (lf 1153051260938453072) (lf 2617368583)) (node (lf 128105521160329) (lf 6346382606463792283672) (lf 128105521160329) (lf 128105521160329)) (node (lf 1630279) (lf 864786793483468846) (lf 1630279) (lf 1630279)) (node (lf 15906676901) (lf 5534689829625983565832) (lf 15906676901) (lf 15906676901))) (node (node (lf 95667109314694) (lf 878297595049787416) (lf 95667109314694) (lf 95667109314694)) (node (lf 12282405043) (lf 864774698855563288) (lf 12282405043) (lf 12282405043)) (node (lf 130305886871749) (lf 954863184077553718) (lf 130305886871749) (lf 130305886871749)) (node (lf 1135037413930598604) (lf 1153052355618258952) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 12282175639) (lf 918841537910636588) (lf 12282175639) (lf 12282175639)) (node (lf 9076653869361651826838) (lf 7822284264148849655836) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 117112149942421) (lf 1130512367248523272) (lf 117112149942421) (lf 117112149942421)) (node (lf 7986896951) (lf 9076843000750429503508) (lf 7986896951) (lf 7986896951))) (node (node (lf 1297089473536032792) (lf 1008913531800387648) (lf 1297089473536032792) (lf 1297089473536032792)) (node (lf 4094074925) (lf 7896161319033439420456) (lf 4094074925) (lf 4094074925)) (node (lf 8389369941) (lf 1130531060959739942) (lf 8389369941) (lf 8389369941)) (node (lf 3326217) (lf 1153052357631524902) (lf 3326217) (lf 3326217)))) (node (node (node (lf 2751537159) (lf 3162467) (lf 1153055660998295662) (lf 2751537159)) (node (lf 11068316684945203691532) (lf 7379454317788934766616) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 44535120453641) (lf 9298167915131978907694) (lf 44535120453641) (lf 44535120453641)) (node (lf 16577798375) (lf 7674584199774221926408) (lf 16577798375) (lf 16577798375))) (node (node (lf 12013707411) (lf 1008913529116033048) (lf 12013707411) (lf 12013707411)) (node (lf 93091568025198314593222676) (lf 9298122867041077215256) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 8707854109071898083468) (lf 9298077853035035983936) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 131407344877742) (lf 7674674273965792755724) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 1677910025) (lf 1008913530592428078) (lf 1677910025) (lf 1677910025)) (node (lf 31339638497305) (lf 8265096193911231774748) (lf 31339638497305) (lf 31339638497305)) (node (lf 12618104419007622332438) (lf 1130533258238197772) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 958521) (lf 7231871364596804927524) (lf 958521) (lf 958521))) (node (node (lf 6641602578041397330052) (lf 1008916280780783688) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1564735) (lf 7084360466799689891884) (lf 1564735) (lf 1564735)) (node (lf 1843423) (lf 1130517868833275972) (lf 1843423) (lf 1843423)) (node (lf 3260709) (lf 1153035866164822072) (lf 3260709) (lf 3260709)))))))
set_option maxRecDepth 524288 in
private def p34224 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c4436087130d2e1a5434e88c90fa2219440e88c50f9a228c3c587850a22143c25b85bd09761f0c62a897703aa434459a81cb07fa17540b081570f4a422438f854e8f8710bc15882af03c6019c1dd82650da6223c3e1880510fe084430e875b0ef61c6a397cc6301b2102c37d87af118223243ea87d1107622cc40e88650a22143c2dc84bb0e5e33cc15783b108360dc486d8cce8e5f281450087b31a4e0ac4157867b076209943c787910e5e1cac368861d2126223a641c73307c61e3a359c5370c0e17ac64687b3214a320c5b7908f07de441c0df84dd18422dbc1f781bd1a4e280c166842917a21acc65081ff07021ccc0f78f911b8a17542b0871f0e95320e2f586070a6e26fc64687b3214a320c1f582cd08520b2c3588515226205e488651318de614548a2869d225e1de4898514597a645145c94c838c0e14dc4df8c8d0f66145464182cd0596451c1c4910ca28f2eac1c1910c9907320c2f586070a6e26fc64687b3214a145421382cd08520b2c35891470d3a2c345e98b93221a441c0df86f3116a1b240bc80a109da039c74e5147a19244c628a9147220e06fc05084ed2261451e5b88b230de6451687688b4a27f1adc3704c83991a109c3038537137e32343d98515227e0b34165914519060e045db514586ee443289fc537191a429428a913f16a21d6c89782cd161944fe89f81790bd6181c29b89bf191a1ecc28a908f059a44328a1c75b225d44fe2f58537191a1ecc8528607137e44fc8479107037e13b416684290d620284898869d17a629fc5c986c9032e3a72898d0011d36065c8988a94a27f2d045a886f308121d6c16e913f0f5144868908710a283209445688b8a27f072c46381490f9e20ac19b513d8d0a44b43b2513b8d0a1bf289cc67f0d5141f63ad907ca26f19543a4862b0d5144d630f8764a2671de489251318d922ba2359cb6f037a04ac09c8ae70b62346a358c6b10c3e1aca897c69d2249429664687b3137e14dc30385eb214944b631586310df944ae30f86210df944a63428764a24f230434e87d511321c4a892c6f32216448e38991219182230c44c511f8de6446a88ec7d511821eba888c13b223942968888a03140e349c0e883e915ce43240e581cd01b643cc66790a502ae10243d6802511821f5445990cd21ee1ca43988ca11a3604cc88ec4510ae5446e87386c911764466388889d8fa22272873c3e521cd444628a81d12221445e20490cf86d6433a88ac7ad222742644595111859a0b2c886c1cb0de6443446087d511321c4c388869d17261b245e9510f918a426c87b510da14a442e37987a8a1ef0f8487b50a58eb21d6c8528ac902c2332a852d0c902e62b8a646c9bf0a6e181c2f585150f6e42940ea8c8ca12b1bcc8854c8d93822714679909503a21bcc65d8ad508121d6c0e581cd01b643cc0ab87af0292058401288c1118e33bc3ea87cf113220ac389869d1782023c2cc878119da0cdc09882dd035a0e7464650a58f0a42944e089c516b60ff40df81bd220e4432852d0a5221e434c20286f30f5e072c86488c1118e05245a887d50f9e1d6c1b8883b1056106c1d78336a21f1e1487783fd037e06f48839105221b137406085d5020243cc012510b98161eba852ca03140e42945b75109879a0b1a883c0c7037d44160f481eb07a542961fe81cb039a036c06e81bf214a06f2881c1030049440625f85d4a1ff089416c50fd8f0a0fec36e87a4a1f71a7438950f9834e0c0c0d550f78bce1ccc3c747f1916e1fc287ad0dd083543ce06e81cca1e304140e54823916e208a877c43908761752876c0d70399032606481fd054143ae84e8714a1d31b2414250e78bce1b243c850e585be4382871c3dd07b62dc2870c26907e60f4a86fc37d0e66106c3c690dda13620f284ac1d121922b5245ac3e70d921c4444c889b0faa1f3443088b52129436e0ec90c915cd43661c3837d1575435e1fa90d5825606f2869c1d903aa29a2868c1d91551433e16e8336a19b179c3c750cb826606b2864c15f0395431e12d82d6a18b195435450c38bce0fa43bb87730e2642743c750b78cc2116a625c7f90e0b22bc40247038e0618a438249bf882a17ac29b842107fe26fc6798ccf03aa0dc420b8b6f18c6423c37d8c210f5e0f64605c8cd107f106c3e9c7d3107d26fe2f5853708420ffc4df8cbb03aa105c5a88c4b211e036437b8c0b0f5e0994858481f8fa6207a4dfc5370a2a108485b85eb07fe13144df8371083620ec860c7d5118242f285fc6f50eb61eaa85ec6f30eb61ea24dfc3ff07960efc4df89c3082e31543db80d90dee1d6c3c587af1182231446487d50f9a1f4444c88a3103a21943888713055e143c360863f0d2a099413383bb0b7a1e943698729111e1c6c85dc7c310fe187285bc5eb0a6e0ffc1d890b7217a0f6c20b90bb18a942f61ff8417166a42ee06c86f7216542e644f88c8a16f423c20b82d4a16b058c0d550b38f5e42c615790af919242b644f881ca1571bcc3d750a98dee1eba853c2af113220664618818a14b031c851c0fd004942862a2856ca13f1c443c8909d9136426e45b88b4a133230c4605097918223243ea87d11166219484ac7910b72143a849c8af10fd424646088c31075423e065908d87f206fa845c6310c420ff42fd81bd21121e94095874ca11304b40de5087812a06b2842c6f70e25) (ReplayFast.packedGroup 6 0x22c441c887b1102215c4058463041e15d415187690c621c5c380861d0d6a3e9a93dc42f0cee15dc2315279857a45d293bc259014149d62ba8766900b078c4025265846219bc0c380870fbe1f7441c887b111a202c351870924ca3e9a939c29924e30a2c1e9526f94022142936c4291f5949ae43d880aa4d305e40d18f5124cf15e407c924ca4cb078c1089251041e0ca47d582a324c71a1489486310dfd49861a58faaa4bf00ac7a880fd005e3e6421a8029004e372c0738f33014a00940f581e9036e070c1e941b7853206dc906525d8c621d1a92dc42d0c9a154c222459385d21d322c8c5910b92164a8a2c07b228949662a2858ea4af15542225255a492492c0a950b7886a42da929c05702a6000c0435251866248ea927c7810ef63e2c18a8fa8805300b40148ef0a49b10bc231814f249748e442952498cee15f42315247810e0d7e43d87dc86bb0d741e3835ea48b00f48f852438caa1aba8cac1e1232949063a382e30dd148ee0f1923aa47f078c116820f247b46d4043523b8cde018c108446b886e11aa91cc8970fd90c9e03a846e86470c9c1e08322a46f17a491ac5fd0c1926fe03d89bea4670584300858ea46304b42fa856ca45f14dc3a5522d8946195c354522b807a025c00a80d0a453079402381fea44f0e241c28ab88ea303f409e474b8bd21832374c7510c461d2a372c6e90c421b92912c5370bd613fa911c5e3017a135c3668285244322ec40bc89f102d487e39987351a0d4876292851b15e1486e3db8612a433099415752178cca081a90ac55f0ba9484e37992118a4a22d2907c5350bb6427a88fc525223d483605280cca4171c743a452098e3a19843a45207877e48162ff81cca40717b43db5201817a3c5284fc6c9213d47fe379909ea3fb104c1ab5103a2060f4a8fdc61f0c421bfa402c80501b2083a8fcc85b116e218a8f6c5a914d93fee05e8b76902747b440941f39ff6415c3bf8ff680670784019827d03e53fee3c0877b1ff547de38e9128a3eb03f40a151f3814a037a8f8c0a501a147be2e683d28ed71c743a647678ece18ac3b551ed916e2312878d0f10ba9478609291e0a3d71bd48f4c52f2315479e06f826b014a0a8230ac4350bd217ac22e46138c2a17043094841919a20de1de8841106d479619b91e3918e20ae456882aa3c317d40de51df8c3e1bfa8eec4350cca4594092845ca3b71d943b183550b1947661a5858ca3af0d2c3b25187a30e47560ee81db03ae299a8e9c5ff0c19474605280ce8e4f151c39351cf860604f28e6c1e904d600928e5c67d0df947261978210a38f006431d51c5857a1a2438050158ef61e0480a51c381e63c628e0c6870df946fe217806708c546f61608702a3770b7c1e951b9809a04fa8dbc1e70d1218ea8dac7050fad1fee3fd91b391621f628d8c705110d46be42788af0fad46b63988dae90d722b443551ab8c761e1c39185d4a35319f435548ab8806106a3e7c7cf1155469e2168442a34b22bc42751a3865e2eda8d0c1e103e5467e0ea81d115bd46760358098a33719f435451978f0e465a8ccc42d0c86122422151978e3e17528cac2ef0c8a00dc0fa51938e861e828c8c0fd027d463e0b080d58c02073a069c0d3001a0352864c41521911cfe39f87390c7546363ac87a889af0f9c366879089a7134c2dc84d6a317178c363909ea31317040e65187a30e29c40ea8adca30f07440ec8b628f4717dc3d151858a42051e379906282830504007814684a7079402086630626094c10240a18142002c04f518380d6027a8c0c54d0046005c2c7858d0d1611ba8bfc079086e1624239c68b08e545f632b84548493079c1a38249044545ee32281f28fd3079c120834704451f263e487e8a2f3127435851778aba158c2ea517583ce1a0c1228220a2e7195435551718d161c741a58768a2df17c427d516d8eea3f128b5c2df06b13ff68b58ff70eea3ff28b5c7810ef241628b4c0fd02ed20be44b882ea2cf125c8a45165886a07940278024a2c7139429e51618a8a17528afc4992299457632e84ef08b9456e45887e4a2b336642ea51578cca013c22c515590f6212a8a9c8b10ff5454638e8768a29f12748a6c6812291200e07f83d28f971f2c401514b85720acc1e9446d886e11b28a4c43708dd451e0f39146a28b10dc8a2514784461a0c34784b0a1731bcc28887af10cb42e443251458d1e11ba898c68d0445443629b860ca1db17bc84650db87f24222868c137024a0092861c12102620092852c6310e9142262fa9088a12717c42b5508f886e11ca693c4370d1e11ca430c8c310c1229e42487e7912e1f9a448c8a7112133ce38e8746991b353436e8c3497eb1e143d14a01916221124dfc68f044525de44888a7108d1f463e88864918322dc40948a38bf221fe1f781be903b212c43d88008fe717e484747d5904a22b43f947cd8c3a424c42147c382c206aa397c5fb10fd1ace42288b1111112ee29b86070a2a26fc35984c50e5e17ac25d87b30e0612ec4bb84c50dea102c06c87af1182231446487d50f9a1f4444c88b31146207443287130e220abc288850f0d3a1a5434b83b104ce16e42de87c30ef61e3a4bbcc6521da1bcc45a8bf5211e2cd421482cf173e1ac434e912f2186400a25dc7b7098a12ea43fc3fd037d12ee87684bb080a102c62a44bb8de61ebc46087d51132)) (q (ReplayFast.packedGroup 6 0x1a04250846e8ae7079c4df456f804e010c92d8f98868b00fc04b42fd8ade170c2b9411580ce0d1207dc5750aee49840bb40b59f4600a473f825f1f3a10bc7b580650af203ec0f1867b08c6214445888450f8a1f9417e8097004e00fc01e8f511de203e42aa8009022a02d422042fd80ca49a207dcf9d1ed615e40328fa3005239fc12f842f1f0603ec0f386830446068c19483491ea23eac07c9254847700d407c85550366045207dcf9d1ed615e40328fa3005239fc12f8363085e3e0c0f3868304460ca41a48fab0b224924542885304761dc444b880f1f521fb444f8153104e03ec07c82fd1ea20c54560445b886a116a38bc88108c518662fa81ba8c2f1de43bf8fab1f5219fc8b944438072155407c844502a6210c145c8af0fd500a67d1819708860a2c01487171f4a19248af44439f1600a414586192526039c799929524be021c7c187dd10f6202c22180811ed6185c7d54619845a1dac7c14617a5261a0421b86190c2e162423884991f3219347d4871d0ed20ca41aa8f8300b248f4108476b8d0218f494244438c32185c168c32d04210a2e0cb8f9d00b600a403e8dcb05a208943b58f83045a3e2c07380ed1e663bc405287cd1f564afc2218f6b0c5a18bc7d684290d620b5c16c828b09591f361128f9d00b618f430b807d0cfe4abc3578fa5095a191c7d4871d254e3d4493391d71ed51be615a83d28887089431e86aa85a33e7402d80290c2e4ae4168430f861e0c0c1e942d18052185c1688f8324f245d21a2d27b11020202168c05b010e1f5c45788051e664aec05284428103078c8e440298052110a03fc6b50da100a60148081044a1be47c181e305a21a049548f9900fe3eac33c80e71e66029406f8fab05823e9c355842d0caa194c7d48fa50e32496c35a87cc80ff00a411282d125523e6437c8f83045a3e2c03f807d252e212c43d880b09e249b434081e323e60a8c15f82c11f4e19d4950821306520e8c1d48769068a162487c42d180521be47c1822d1f16020c03f822500fa372c7ce80e71e6602941688fab257e3dac7d684290d624a3416c82d7095a18b4317828b85320a2c15f804922054afe21783310afa492442988970fda0552168cf9d045a3e2c11282d0a51b1aac358865709590d166e58341a4e60b62168c67f254a02946e5832906820d1493982d108460f4c15a80de85a319fc33d842f03c60b441518213101a20e442b92a1251a118a37cc029044a079c34186f9044100a6014929580b2015494a8f82888703b477841c384b61ac2014c1c31f3a4a4c0148fab0ed63e0c33c81e3032e021c3ee887b101608441978f8b08861c5c7d252938d0210dc0179292a52b3ccc92fc2bb22e9070e02d80291f561dac7c1926b1ed6497c0148fab00b61dac7c1926b1ed6078c33b8dcb01ce03b47998ef1014a4aec0438179032a06247c58f51008a06dc07e81c3252a21520e1c42f08c615d40e180df02ee0ad419f83d2a577078c3ee929590f6202c107927d8546037a935c42f066249249418881a4d621523b5d1750df30aec278c0e71e6500a633f84f10ca64a147c186ab04b63e2c37c8f9d00524a5237cc67f09e2194c355825b1f164a147c180590df21dac001925f25751dae02c927e8df31f643ef87dd116220e443d888110ae202c37c4581803a003c06644f19f4a1dac7c1805924fa3e7401492951f16065c2218086805310dc33f8dcb004e00bc0148f990cae126423884590b02161c270c4f109c2175294ac05903364a54043529d8cae4a7295ec5810ba949f63b58f8300b23e9433d927d032e021c95cc00324be4ae47b552bb9ed6066c33d8059257315e4926527f832a021a93ec7dd24fa21ec194927ea51719ec217832906964a0c7b5880d0af220e442b84628ed719fc6e581e725163e74122822104464aa41a4834f06aa3e647c58f6b085a00bc0cd8057010e1f6445888450ed6496c2228fa90aa2195438e874707ee452a945c1e70cfe091494552b7856a0a340558274a56b016c93d52b3869e0d4c1e952b19162220430e52af8ca60894956c67f0d554aae0f38222a2bf457c7cc52a98d02126432b86aea54f159c18a874ca54b4a843b252a3a4da0ea2950c6230d551c5e34086530e2d4a7e0f18059239319e48e4529d89321aa294dc34904454a66216802f088949fe4059282a2d3067c8b446f98cf6078c10782a3085e1be238bc25b0d551be633f927f0c621c5c30e86f90e023e9a92ed25d0dbd186e38e87950e8d110e3ec88b1108a186c8a684991f3210b401784450886496c2aa92970aa213347d48f511f563bc418a8331008a3dac0cf91f4a52f10b494b461b80b2078c3ec87dd116221ec422880b0422186c33c8fab229a12647cc9297805e111492d85550ed63ea418a8f50a52b1f6445888450fba21ec40580590ef23eac94b8329065a4a542c48f6aa52f078c108820d0cea0a8c3818fa6a52b1a0421b84710ed2126438e8f9925223ea2949cf99093211ba8d9d1b310894a46017925a8ed700bc222925b0aa23ea432a876aa50f1dfc7d48655250d4a3e89586aaa51b15d43b1528b844249e693c82bb1f4e141c79952898e3a1d8a943c683250b0914355528383c619ec10842498d060922940c42f24ea118a93ec67f24f949fe21781e30cf6084423183290aea1da293ec67b03c610bc3ec87df0fba) (ReplayFast.packedGroup 6 0x223e0c7c10011439631886e0a19b1a1c2354fad8bde474a7d5c06725053ea624192b4864f10dc1934fa783ca485a393c7870e4d00ce32580328f471e143d14f9d846a46527c1c43522b93cce21a917c8fd301dc3f4427583d209d2110c1e70441087e0f3821e898710e4261420783ca081a102c1e5040908060f2820084070794101421d83ce087222bc43508ad117621a845c8d7f1e2435f47a18f0a1e823cfc7850f3d1e763c2879c88e310dc23842e783d60b9a2a7c43b0a9d07fe0f281fe8f4b1e143d2487587d2433222cc43508b1115621a84548adf01dc2b747ed8d161fb2124c077049111160f49254848f01cc92f40fb886a455a05ac5f721f901862738458805300a47ce824700ce3e0c07d80b500d6111443a80611e66025c0068f998576037a222c0291f3a091c03384451f053e2e2a2858a90eb02d407d81a110e93dae0ab80249ea3090c04d4ef1834209648c14029816a00a43c087750ef63e2c7d58fa90b1245c2573c30b07a51fae03681e704860aec11040b590ea03ec05a811923ad053624d9148816b3dac0c18f6b1f0621d405a8f51029a2b9a239c259012d02d6031824701f6053403780fb04b202d404b414d8052018c12380fb1f4e126c7cc847500de10dc0d18f5101f23e9442188af0fd63bc40a6833108e63eaa0a6c06302993bc62ba814e816b03ec021803d1f5a3e6405a8ef09f5b03ec014802700863e64427c48b109d3e9e031824701f601bc8a480290d1647227d2c039109d39fe34391489b971adc36f4ae781f600a43c0924f1f162b047d648b185ae438416c488d88264392123cf9d01f600a434988b109021e043ba877b1f163eac7d48fad034604646e58f830956223494582250141046603682470231203641c880c9583096421483aa85a308bc16849bf8b86162a458c0291f3a19b407d8f5110ea12043ba8fab1f5a22c444681a124d23daa458c029090219b4217832906963dac2bc88272496118a446c0fb04b210a41d4484580d2186a3eec06b0fb91f968d886a28fbb05dc00780968c37025c00680de8adf079c1aa9130888b090c07dc0291cfe03ec1188f830ade00a473f80fb04623e0c11c8f8b044a04648e4422383ce088c110833d229504660f38ac081f739fc01484951cfe04647c1805902323e0c22288750fba39fc2ba80290eea1dec7d58fa91f5a162438e8f6b01f63d449278dcb1f32190c01792651f4a196c3ca87488233111443a8241137d03ee0c3871d005200ac8ba80fb01f21f643ef8329116220e489488450fca22347d3866b109e3e6408c8fa50c7e1c2435141198cc2186c3ca855124120ba408c484f885a190c92b444590ea1f742ba8e7f00523e74217866d00b6118c428884f116222bc42287d70ef63ea48ba8f5100521dd47d58dcb1f32190c01780870b6211123eec8751cfe00a434987750ef63eac7d48fad0e3a4a1c7c181e30cde01649468f6b06964544894868b1f4e3e7425985071e6601c48b48f51032245d43ef87dd107221ec446880b041e1bdc351863f0c863e947cc879517a22b9c1ce9208a51b00a43ba8fab0ef63ea49438f8300b2061c9469175010e3d440178dcb1f314a3601492871f0619bc3ef87dd107221ec42b880b24760ca48a8868b1f3a457e217915ea50f1a341a49150a4f3465c2ea81050a9d49b615d91f2a42b01ec6934101820217522b2c5652429499e0f182a7041d498621684448423078c10842d183c619bc16852558d764ada924c3f707a548f632d861aa3af4724014487590ea00a207dc05722ea03ec413510383ce440a4dfc02903ce26fc1a491c98eea3eaa8bac02b1095457e2bc846290eb1e047c5486d8b7e21b44568874a2070d1c4df50f9815217527d1c075211d372e38e8661254d2b06346929a912f1ae42ea484b8312021a418d1b3010d209e07c817d02a5161e2c392bc8fdb10dc03c858908e11f162f8856c89e30974356446f886e11ba014c7c51f461a040148475086e13c4237c06f08dd13c673f87c509e21f140148475229a3e8a3e2c7c51f4600a423a81c28f8b3e740148fa31f16120c3e28e7e8fb7230c41883bc81f71fb444b87da805300a407d806f1cfe13c603a84f08c2f1a0494e40fb8052014c7d18f9d085e03ec30b806b00da097c7b58f830cf649a42bc846310a6225c3f6818302aa0ca495147cd81f205f42aa80390231185e7d180290c2e01c479980fb1f3a141c7d3867d04b64a3a30bc6171ed63e747c1867b03c603ec21780530af2118c42a887b1016096c3e68fab0662084c7d682a3101f10a416b47cd8cfe4a3230bc56f1cfd03ee07d8f8b0e2e023430b471784ba1ac207dcf8b1f3a014c73f87171f0603ec7b5807109e103ee2bc80fa8e2f4a1c7c540fb885e08b407d456f80e613c207dc67b0e2e027e196928280533e8c0148e7f0ed6027a05ac8a70475027e0148e7f1f463e7421787cd04be203c04f8097094e003c013803f007a3e647a88ef10aaa02d412480fb1f06019c33d846310a222c4422856f088211147d484c5099a18f47d286ab0c521b7c3ca8fac816b00a473f8fa30f9a097c4078097007e3d4404f84a71f323dac0be80b4901f3e8c0148e7f0f9a097c0bc81a1104e026c253880e904f00a473f8fa30f9a06840bc8043101f02d47cc48058e3a1d923e6cf8b0f8b097430b476b886e))) (q (q (ReplayFast.packedGroup 6 0x6847b08f790882214430d88490fce08ec79384eb20ce1284826867b22bd186e3f1900d00d202dc1128443012e068c7b0855500721f2423a886724c2419c32887cb1f6511063f1900d00d202dc1128443012e06847bc81a31ec21f2423a8a0122b6110411d8f2688870d1c7ec87c9016e01a400680411f6608ac83384a10952413482e850101be0b0483943478fc640343e48475016e089403482470fd60aec833868f043a190c8268329068e3de430d8065085a068c7b0857908851f8e05b822500d238e43f18fb300821f2c833822f1fb21fac15d861f043a080c10282df05260a243ffc41507a51f2e05b822500821f24254865920ba080c14a92bc8f9302dc11280690136009c020803f007a3ecc7b08f270ca21f243e5900d0fc708d41139067048e3f623e5cef11ef2155411d88a724c11f26034848b20ce121c23b905d229e41323e0c4c50a7502de960806925923d843e59067048e3f64967903900721554963800d008200f47d98f270ca2203c0508179016e403417781f50ffe1f9c0d9811a816f19442aa8039085a078c7788f7901f2018c11d87e30f921f9c3e088011092468405b8446901f01a423a84a124c2203c82652c780d2026c23a92c6a59f010c253809a8f9701a42758f270f0240343e590392597010c04d84a501e241723e5d2c91ec213ac79380310916190c43392c7109a01043e5907b1f664684214827705b14b26034803f0136025c23a81a3258e403481c84a70f02419a963c06925964b24833824704ba3f6404d84a10952413496780a524fa210c2208f61033a3de42c88579258e0d8c1ae832d1771110601c8555088249842628651248a0a547d952c989d64b24967d2bd20b94b26964904d00d2127c96852c9a59619b496491a522be3de40d092baa59701a4961c097258309749619066901f49f442144eb807a0294275905d25824b2c407824304b2093c7ec8fb30cde4b5481c8489259d4b5624892d4a5af1df483b52d58c8a19bc80680690d462224443915324fa3e748268f610936472480a480fa59613ac82e92c1014a00f4034809b08ea4b547d98645101e40e421a849b209a19b43518887234a49f48af8fd91ef2079c15d92a70439203e96a8fb300d200f404d8475259613ac82e92c1101e4b3c7ec86690fd54b56034803d013611d496584eb20ba029414a80d10406187c22587eb2072203c7ec52cb814a00f403482252596025c7d982952452034406692d382560fd4966c5f9037913ae052803d00d24b34112809725963ecc14a922901a2033409583f509d606f2965c06904564b2a966c069007a4b34968d2c301354b3e01d86450d4622245009153234e4684262827724894b360528069007a127c252904d20724b2493e92cba4da3f62964c0691086219c9618f61012e1e04963c1a320194b1616080dea587096495d52c180d24b02407c66f101e4af404b92c3258245ea961c889110e280438288671ec2068c0ce900d05a23de2960c70d20e64afe16091f2a57b03c4793480f808200fc01e8fb31ec23c9c8b69183109a1c343e5907320f63e74160900d04b2203a95dc78120194ae6115822f1f66403495bc253256b1dec83b52af8cde08c410744ff80b208c48ba44f989f2171427f52698e0a49f47d5801d24d149f633d80670e0a49f41075151858a4542953c1690049460e8c1916ca2bf01948af429187a60a4494ac6bb25290ef640b83bca5470b7c18e52a18d1a0882138c2710c754a763cb86e8a537159c22e52978c521b7a94ac0a704e94a4e2da859f15f94a3e89591a8a51b19f49435199898e4662945c2a305a54a1e32986aaa50b06cc52e5283867e05da168c06305a149e601e8096a4df17a42b5526b8bd613d2934c32902ed49960938108a2db00d48b6525f8c9a498292bc3bf06c14956021865708b1493e33f86ae9ea301b47a8524d87de06f2925c411038d48fe17081088497092c036809aa44719fc9445217a4de118a8eec5cb0c19455e121806d22ad476e22c84570cc215b28ebc5ff0391473e7cf87811f1147262b390b6a36301bc236511180de444215cc1c70572105410e5195897e02c28c9cdc90ba9002691c8008a3071acc8bd517da2f6190c01c8889140249828bdc6430d4545c64408faaa2db13248cc51698cba11628aec5ef0375455e15e91518d120882898c68f08e144463408470888705f42215107a1de49e287ec68d23b5088e1208222a1e7019492650e980b248fa11dc18d047542e61f39222a117013c8ee4fa58f0245b2461c521217122de3c4908a915f0f9c8744061886a0182239c06908e522b633e84f0914b194c942489f80ce49aa04fc067013d221607f91ce910707848bd487d8f0a464a43dc5f1222121e62fc910683e307840f841f783c207da0fac1e103e906d60d781b4887f10b421f4441885a1102223c42d088d084e0f18212841b078c1064463885e118a107c1e3041d21de20b90f290cf122c7d2483590fa20d242fc87d10cd20e643e885e8fbf20e43ef485590f6215242ec89f10b91f8644f87e08e3722b438d4825915a2092419c8b710651f1e45b87c690b722dc42d4871918621c2414c8c310511f0645787c08e37229438d461d910a1872439c8830c3916fe43b85be90e321c42df483590f216fa419c8730b7d0ef641a83bc8f8f20cc1de40098f8e) (ReplayFast.packedGroup 6 0x90416c41e1806e419c71c8295047a080c0f0866325ae40323efd073006e419c33580091db202947cc905d0fbe49f4016802f00563ecc81c8f6109ce4744845807122be3de293ec7df014a002476c805b20e600dc833866b0446065c8af80871ef21f5c03880df24fa472615d8fd88fbf3e6482e80091db2016c11188570fbe213401b906700123b64016802f00563ecc81c8f610cca139c22e8567256945e632b84a300c1453e02691c880c30124030514d90ba16fa12ac2550cb2451e1888204910b0bc444250f380f24532863c651234d235e37d820e91ab1a0487948858c9e07d2426c197010d0cf60768f26806f00dc14cd2c11e4d0a4e25e86be82a70b7c1ad403780123b649678037004e00b48a78fb2806f4b3c96a82bf044641cc0048ed9006e3f6433a82930fae021c23a8153209a1a0419386ad1e9219641538fb325a2083a149d0730cea0a4c80692cf057e088c3828c61041e3de415182a705a63d2414a829900e2479a01bd2c7259e41cc1238f490a0e00da15fc0091db2016402a8fd9048e3d22149d2c7259e4b5411180091db20cf414980270092011c02290391f663d84328823b109a1f7c442808714fe016c24e904c85274b3c963833d25aa088c83980091db20afc7b0802b11aa2a2453f84a3093a40e4826855500b619cc541808705fa1f5c32a87050d561a0c37b829291ab0afc442c0091db23d8401592cf258e4b541119073034e45e43588249209a11d47ec805b0a0e021c7a487d7014a01c493e42bf8fd6221496792d50446002476c90c705b202fc8a388d711aa29f407381dd1e922a1c06e82bf0bfe009407e81caa28f002476c82951f6600b40cf92d91ef1221696392cf25aa088c0048ed9110a067c7bc9147052a3ecc01692d980123b6402b92c7259e4b54111907322f21ac482684750ce649c604391af22bd451e16c82d3241a0334069841d072a005405384e70d62451c163488580123b6471c8a5d110a039c0ea8f4914fa06dc906841d24e14b5600481971db14b3e12d900d259641cc1228fd90cea002476c805904a23ecc12d900d04464b441078c6105460a9c7bc92cf1e914b460048ed9005a202c1af808708ea054c968904c82a7002476c815308f6012481c52d180123b64340832725714b3e03891f2a59700240ca8ed8a5930cb45db52c780123b64079905c9f3314048394293841e3f62111d07300123b6471c82250526002c7cc906725823c9c0238fb3045208cc7ec900d0d06088c211829905b14b0e11286b0a58300240768ed8a1e712741934f99801600340048ed9046208dc7ec8fb3008e3c9c879904d0a0e3e647a450f380123b6496092c2852741cc87982931e4d0cf623a86b08527002476c833d209a0a4c961c0e11e910a4e960829320cd4b0603a822500123b641188fd905760d0e3478220867b08940048ed91c72141c7a4829320ce08c411c82371fb240347d9807305760874110833d0686187c1028203061a4af614483d2852708940048ed91c72091c7ec8229045a3ecc8068659040a080c149828906020f4c15f841d218d054e0048ed908ea11fc23d8152a1e7002476c90f31f6608a47ec823720ce002476c82472573039c7a452b78a0e3d228abc00902fe3b62879c22500123b6495b900d21e63f641189156a56f08940048ed90472455e833914f852a110a879c2251c7207860f08295040648a430f86210602088c8a58015043e09d41a183d283c30c340f0409d80da02727cec03905de07d2630c063065a0842456c66304091f2e2e0858e8ed704cc850461b80d6068404e44438cb2080a1a3c5e90ad60a762e4860c8477155493041e1853a07fa0a9d05d2072195c03040f98cca081205bc8410f5500de8bc904c801300dc7ec915720e602dc7a480090ed5028e02184a5013501763328202801300dc7ec915720e6090c03680b71e920024793803d0136127c282905c801300dc7ec82430ae60ca4036823b1ec202dc7a480a300620d1c24f9131013602842ba8043008205e40b390391f663de421681e100ba03e40048152868f02dc7a4905d068e00de05b8f49006e419c22184a90942186a3e4c2950405110e221806b258202dc3e58f48888700dc8338f79088608ec7b0817d01f21f2433d88a78af243ca01bd2b9006d203e03581a1012d00de95d80b71e9208ec7b092c1006e4adc7d9403780be00dc4078f9d1106403413b87eb05b1203e33787f90e0a083c151878105ae40343f5c42920f5186e30d904c8fc701040ff47c988ea02dc7a4805f04763d843e49067090219bc245904d207201bc021809b044a0964127900d1f663e743fc8705041e0a9c73f90728f9311d405b8f4904ba1f2481c8477209a01bc3e5c09b007a038c79347c984ba11d405b8f490cae4b3c456806f20e61dae283904c847700fc11d8f7900d60674961461b8a06417211dc149016e08ec82e861b20ce12a48eb853e8c37186c82685790292164411d905d016e3d240c184810cda457c8798851000628043b584a52072190c8d384c523ae14f23b5c1c7082e0364630461b8476417401f806f093e4b0404d44eb80de128404d4443a09a1106037876a868f3f648ab850520e508ee05b80eb1e9102de03480b7044a08ec81c92cf20ce13ac9658f26847702dc11280690f9211d43f1900d068e3f6422180970346)) (q (ReplayFast.packedGroup 6 0x44563ac9114974b1bec5d252718f5e2194287526d8d7a130a92fc75b0e6210243d6911310e949262ef87310f1d46ce25c84d4a35f1cc443a4139827206f28cdc75b2101459637d8b3aa2af1b345c751118f9e231a851d1132019232e41a88caa0ef1bec63150678bde4932826c7610f5940e684c900d88121d6c3d64fd98b9215a27d9c5fd0c1d3e6608981b49ef317a4307486988121d6c88a8c82903f207c4344f6f8d1611ba41cc83911793c9e33182009db3130c2ea4e758ada15a471bc04d22d1213e32d8749103718c436f47eb809607fa23fcf030efe3c92195c65904010b162f7887e857f17bc0df429980f211b213cc40d072a10aa12ac25504f2019c0328e7084f3095474480631ce9095602b805900b63dba0f0c059090619ec04391af08c505fe32c8041040500262509110800300047cc817f0532078412a904d001219ec1228fd8801309e47bc80011f32078412a904d053205fc8b2824704b600247ec900d0fae1c1404f427988fe213c16280011f32078412a904d057e0a640bf916501ae1bac71b807100121f643eb91530e0a46840fa83df048e096c95f8fd9201a3c9c7d5820f05d609e4195881a80130024162829902fe096c3f5900c88ff078400082990cfa18f4354400980023e640f08255209a0a6433e800908fe3b62427cfb30002078414c86592335164e03890a283c311d415f81e1109e0b1614c817f00123b6401682511f65078614c8593093241343eb870503c20afc8b28f9900020a8c1628fd91ec319ec10748a78e9a1d1c16f92488b270a640bf86a708ea000433e91651f32002476c9039005e0b0412d8251201a3ecc32887010c621fac3ec8a0122a6498444281f50aa2164c83b47eb857e45940048ed92596021a15fc2bf05310cf607f82e68533419c95d82991f6609340bf4299a0ce45947cc80d700021bac0048ed91c6e00b43f5904d00b6121414c80731fb20cf44538086867b191401687d90fae454c382888303ea4abc1ef82650679229e7cc807122ae3de214cc2991f324afc00047eb9f32000403a92c10fd5213e8b28009109a3b6219ec66f00b24abc10882dd080e206a0bfc0011f320b047cc817f00ea002476c80df014a0cf23f5d2bf1e4d05fe42780091db205fc7d9802d22ca229c3fc91a104ee00043f58f98914f41340008f9922a23f6433d80091db201648b288a690371f1c40d82ae909f05fc7d9864520ce000431e91a88fd70b04169425580ea39fa0bfc00100123b640bf825508ea39fc826848520ce19f432c86ac84ab213c7b087df20ee002476c80011f3245447ec80590fd641340bf8e7f04aa1dec8334255809645940048ed90932095481c900d22eb00bc0cd91039062496a427c7eb209a000434391032072213c83386590d55213e0048ed900023e648a88fd900b2459401591752366213a881c17f0fd641340008e7f009e199424c820520ce1dec83b831325751fae00087eb220548b62ac925e8fd71fac7b087df25691fae3f580011f3245447ec867b00123b6402c91650056021c3eb88a78e0a083c15187028fd7002476c87eb032a40323f5c0091db21fac18881891ec11fae0bc87eb075505fe0048ed91f3201c47bc817f114d47263e885be914f00047cc91511fb201d4826867b00123b640388f792392419c242922d0006229a916c0091db2121433d805922ca49c28e4c659235200028b2cf990002002476c822522a23f6411491651f6545460399150a2cb089400080091db208c4881d0670cb246a2845c2e903e941ee1678206a0e7011c101505d88420f4a7ccc00925723b6201bc665006d11fe23f847b20ba48b481c4f498096095271cc6010399349e1e9884b8e420b9a3efc04b0cc60c6c10245678092115a11fc665009e1172111c02f010d07863818000836f18c4310874c829f0aec16940f7847e440a029c24d0626081201bc04f08b5000614c803720ce002476c849500123b6400080551e9201647ec805324d9000696a803720ce03dc7d986450002088c0048ed9010e1f643eb91530e0a220c0fa827720f6053c7ec92bb08523e620a7d073006e419c335822300123b64957821105460dac16a8429201903de11180091db206dc7b080f71e9201548ba80f703c23d2207bc1b71ec2011c0f280010fbe413421b803720ce088c0048ed9014a01d401280f70ace349c04387d70e0a0a2c425857502d6053c7bc4d2780123b6402b80591ef23f640b58d268acf00240c48ed8836f1f7c8268567036e3d22425c07500123b6406f908f05461a3c84541b7808e10dc0f28075014a009407f8e3901be105c0db86f88acf00240738ed883c3002476c8055008e00dc83390730fae1c140f08fd9051f0a9c95740018fbe41340048ed9005e40e40168fb30cca212c82e8001006e419c83985051e92029403a80df05460a3c4438705255e4722147c0091db200ac7b0802f207200b47d987df209a1994425905d20e614147a480a500ea459407f80df082e00dc833870d004e19ac1118e390d46190483b856706361ba410383fb051e0f4a425c49700c11f7e3ef80270092011c02290391f66212c7b0417b82f6021a425c22300123b6402d927d06be212a93ec03720ce41ec321822300123b6440588011f3a220c806827708520b6416a82410546422e9578fd88fbf41cc3ef92b69f33) (q (ReplayFast.packedGroup 6 0x135c45d942190ba46caa0fc5f9038150660de9419037d09c6882827107a550760238442a83701d42585419808a0342a0bc1bf037a01148f8541585c60f4aa09c43709555046311861f0ed1503e1e9910504da18eaa06c1cb039a01c406f540b812e12ba95ec3f306024af2a04c04908b9501e00e81769897312c0fa54058e4618eaa01c06d043950061dd82aaa7ff02ac13a53fd88920bf29fdc30107a54f962fa93e4a7f302f48d9c51b23650a163668284852709b414953f78a4a1c423e4c0470f914fd61fa8138a7e71b1c29790eb267f1b1c99f53f1854209a416b4285817a0a129dbc3f503794b5e20592d6a2231024888433b88f20cea440c67b11014e8633793b6a4ff01649d05183890649fa244c489230542a620590a8a7df15149b845d98a2e1762996c38126594bb61fd92eca5d70fcc97544ff892a13fa147c059051d08ee01c823aa507040c941504d88124132863c03b218d1ab612286ac9ec3019c7b0539b8cc64e6a948c48d252148b601c922ca63f0f9c98f41398bea04e29f6c4112409437e1ee90dea02b1dd480a53db87de42229bdc30b27b54a6e330929a80bb013c02e534187e24d0212bc5fb26f505fe12b817ea4ab129c92a513180f644c27d3c04f1f4d4fae2089386a7d317fc30753e7837e4e5406853e5837a06fc05290d0a7c708548fe530187f24c029f0c40525ad4f7e0af841506ad4eae1ee9248a42f1b743d144ef8082093c9df44df89be13bc2ea433b805e190c336833b010e1f643eb8a01234a49842cc93aa867719b401786430b62169490b926086730cec1da8338a7bb0ecc2df53db81fe212a957c059255d4a6e026929aa7b301ac07e819d02ed22068af888118c1497632d925ca7af0ba437447e58fca083a923c25b2559471e00d91c6831f3e740c7924710013e763288f9ca7ab190c8d353d3892e4f4627280fa853f011c14f53cf88521eda9e6c04b277d4f2e02793be89db0a6c27680d2a793059c0d446ad8d061ab29e3c19d012d4f1694682c6853f197c14f8202914b1a0c45253c38936026a9e0c6530dc54efe14b934480a7198c02953bd989646829ddc03d01354ee60298205062215b29dbc63f04621a8a9dac5e707d21e421a1c07b06851ab632986aca767061c2bc81e0a747197402184a527454ec634186aaa75f063c1778abaa14b4294370537980964de29d6c04d0ea14eae02d8462a75310d421b84b0a74f163c84753a586921d929d1c4e508b149fe02d823324fd4e86116927ea73f0cbc5d3539d8eb6084243ec5f307ee21f29cdc31304014e6632e865b0ad14e5e2fa80ad014a17541e281bea72b1cbc022936282e305ac0b88024a72715142b5537986364de23a0c435087213d22ecc5d923651cee39d87410c754e1613280d927094e4620a860102e6072a9c7c62b0c3e1d329c6c4b5095a1a04847538b882a057c0e353898c0205840e453878c0205840e5538588161bec8595383882a05bc0e35381818e0702143c5cf0b96163a141c28707620a0a9bfc4110f794df60eb891aa6f70ff43d0531d8bf64c729b1c5fb26c545061ec932085ff450417f53798cc6081a9b2c5fb26c918660968618a68f0fd49a353778de642029bac5ef0c1d4dce25d853aa6e304b42b5536f82ca06aa9b6c3d706fa20fa9b5c6cb26d3146498253678bde435a9b2c12b26c5232e3ac85430972177446587aca6c70ff40de533581664cd29b0c6fb055d4cb639983e70d921e3445c88bb104a205c996535f883642443d6535d8bfa4d6e3db860ea6b340343ad91e4a6af1ccc39a8d1ca68317b49a050b18df642c43d850b984ca42e29aac73705f54d4e0f783810d3a10a47c6535185b60f4a9a7c3f117e94d361f5839b08554d2e039821ca10b1a7484253498dd6462a9a3c12b037114ae363852b22414d1632f8202a6870d9c79d481f855e207c28753418f662fd299fc5e30f214cf64608284a6770fac21553398e66420a99bc07704394cd61ef82dd06ce07bc17b8815050d4cce32f82008553082c154533185f240e4410532f8bd23eca996c1ef05020eec17c532b85ba0dac17c53298cc6197c3d25327831a0bea992c287102a0bfa991c81505094c861328284a63f1b342f18792a63b0ff45fa531b8a4a1b2498244d78bc6135a98cc3fd211120564128814a62f1b2c982c40526094c5620d883b21324bda989c21923f94c463ac930f880a1eb2986c52f0e214c2e06c8f4ea61307e418e48bd8cba116a41ac8351179085e10b8356a60f0f7487a878ea60b1bcc89053039072133a8f1c761066e478c3d653018bde43b40de8045017e047401252f385ba1a261f192f2843f1a2410f52ff8bde06f2888c75b0f5a44443c152fd8a76183297dc54902114be687a92c6a5ef1d643d652f58cbe0812979c2fb104a22e43c752f18d3a1c52977c39f011206aa976c72f0bf60a6c5fa52c18a5e4b02975c1f9063d4ba62a2858ca5cf082c19a52e5821606f2971c2dd0eb6082c19a882b25c3231c80652df8972143a96ed1dd09f54b6e0998320a5b31a743c152d78dea448240dc62310354b5629d8612a5a30e0439a869d20094b3e398873319394b2e856882ca58f177c64152c18d8e448689087aea57f17fc86440b78ec20b7405b50778de641da95dc68b08d54ae64328508a56f12e493852b5a32e1d3293ec6fb0f5d) (ReplayFast.packedGroup 6 0x140a8559182222dfa287c4b90a36143a3eac1130fa9563e37d86f318f9563636394bc854b0f840d78acf05ba43dc15288b2ab17052c8f1558985ca0d6aac3c40b0f590a963ad82a4ab0b31fc67494ad1a99560e2928508ab0341346a3557f88ea14fa89ecd0f19860dac3ad86f3203244f4809557d86ca339aa63c6c10e521e921dec6810c750bb620a94c684ff0bbc17683bd04fd1fbe1ef87eeaaf704340898af6aaf31c749c78764903f099440f557782fa42faabac6c10d961e8c5bb5573918a42a2ab8c40b08123142ab7c7ad0eb2351aab6cc0f06ca30629f1c2e527c555ae2a4854705cd1fd620386f5016d1fbe3f787f50fb6205c1dd82eb04fd478e20491e2a14b196c8524e8da716057c74693dea843508445d55698cb20812158c6f520250ab615883b70559559e88a90f6aacb1954355862b0e9105f616e88c5118e208c41582fb02fa0cdaab1c03f0279558630f8748aabf055c1734f0b9e1648a47ca555d82060b9a07cc04f01f1556e32a8748aab355646448379198555661b3836d19291f563ea82faaaaf003c00b8096aaab179c3445553808e22b2aa8c49f0b19553e00f8011019d55361fb94c10855552e2928c34a93f1d6ca4f47a98eb242643d455499986544468755479dfe3a640708f38aa8b101485554df87ee537c3d255438642012c18f55418a4a146c69a553f802a002c068553d8a4a54c2a9dc02100260332a9acc35181e54d45cc553987ee1d0ca9bc5f30f4954d634e9110aa6700f47a855318eb64492a97c0d7242554b661a8c0f173254ae2929142a127114409d9092aa3f105ca8f55298be213f42e78570aa4f1bcc5275525a7160aec9ef55238de614943649120aa43010c27c551fa9320374a8f54e9a9d23372a8fc06b038d5476a8280410639546e31586aaaa332c04a8bc5b11a8154563668d34aa27259c0b88c2eaa231024a6d550f84de03048ca550d84f61e32a85cb0101062fb2a84c44921254c4e0b79312aa0f0f9c36488af24421e32a82c31d29c6080aa81c65f0dc154063b087b085870b0c8fe54db8de6536aa7fc5450be211242b454fd8c521b82953c16f254d50563c39414a2c317c48b054fb8016037a7fdcffb165602ec61454c1a982095aa7cc00d28195376a6e8b02a9ef49e401e8015019953d654e8083173153ce5678083177534ee2d88d3aa9e34bdc57d4ffb81723feaa38c20b28e153be39590baa70317e41fa9380a9db1c7489a8746a9d72b742d28d08a9d3177ca73c52523fd285e50b8a1b004941cea719073063953964599248a9c70c743318320a9c301e40bb481f8816036437d851b0972207a10bc415042d1ffe16f87fe8f27178c3638792a9bf0c7c32f942ea9bb020c5f75295a52a0f4aa6dc5252241536632f913ea9af4264854511d88164472a6ac81926c1534e84c927d881649f2152c407213220a415287daa9a301a404b5361881603649b054cb8dea102ca6554cf8816533637a82aea9970abc85688c92151532620881cc850b0f9c98f92210509531e3008173039d522634587649d1b52241ad4e87986e02e45c64e799d0e39e411a8e8ca98b17442e3856aa98703bc72b54c1862a4d8aa5fc5d5015a5032a5ec52f25ad52ee1f99363062a52d2a34d279007a51a2a5cc5fb26c60c543d254b78a364adaa5ac5fb0e5e0a6c3d254b3956216c463954b1816217143d254af852a0c720b1c163262552b620390bea95718b431986fca953104421554a786ea0e2456754a584da1bfa952c67f2549528e2e580bf0161528629291272155527e3ac8ce0a93b0b7c1ab549b839601c40e6413587e604d406281b8a933025c93c803f0371525e4599495a1324132a49d1f3038d52463a3831ea8cb00f404c4e93a8ca3a4aa47c8910da152366fd8e31046a3752a45cdfb1c6208e46b754898d1a01cc11054878cfe1d92a42c06923e5520e299869b0e2552062a785d4a8ff21d43be8712a8fb1ed49a652c18dea4b02183c30707a551ee17083d2a8f3102ca3854779f8e3a4c1198f86a8e31beca385475841651cea3190af24f951c63d588c9215a518aa37c06b02ed51b64158338a54301b4950546b80da4aaaa34c015019d085e0b78216a1c3105c87054638df6518aa33c83b213249f2a32ce8504563b5aa31c0d9056151860bb945f85c203f418e545d85c20c7aa26d44d19d1516e1ee878ea8b30f6c1ec8b2a854b0a943d5545782c206a2a2ac1330645514e3658d36a8a314bc69753fd8e864ff2376c2670dda0abaa27c3c9054151365f7820b18fd512e2e1858ca89301a403881a682371a6c38a411782ca119c2c840038236000c08b54418b86173c27e50d587e6105c9a390d5017e03142e085c710ee5104012426d8f1209b41e94f6b82ba3daaa23c0690135511636482650501507e065941ea5f7055c97d54438a3e11842854f4188c23d02918c1ad035201ac04d43358a8a48c2152c3bb054a0cd2a20c2e121c150c606e9430a70304d49c0543f86e22d5aa1ec1cd014a5032a1dc747064125de4bb86d0a873048c09a8024a84302eca1053f98bc61b349fc54378ab245f2a1ac171039550ce25f940c84e30f341e18270a863036c01250f1839643c40bb542f863e0c840258202a85b292c527863aa8571b2461454298a4a4bc2a13c2e1004950964da836d12a1508e2f186cd017a))))) (q (q (q (ReplayFast.packedGroup 6 0x42be1ca9391071a42bc3f9910f18865634652510f87c63a1c88795c518d5443e20592c115de169469750af854a1e3420590af14e216945c250af83a2566488994f0a0e705441f694a89e1742bc1564e87974647ac5ec47f598a247ac66b437fa15a2324ac2427fa4420a0a0a8c151027210449f5934d06fe09fc1cf87670fea30dc65b8ce917de1d6c0f7869d1f720cac83847f586c61fd460287332a691fd636490732a22322213fc37f02a210449a693eb027210ac1ea83ef04fe30dc65b8b8d1d0e33a46a481af0fea31fc1668bef03de3c2a3fac2650fe909fe208842b07de0dfc0a8934d27d604e413f8c89196230143f78b4884ff04e4208842b07de0dfc0a893eb04fe0b4c8878b99181e30bc1b382dd0de6404c8f182c12b2d443e3649511223e2d5a13fc139082210ac1f783d506fe05449f582cd04fe2cac5fc8edba21e42a213fc27f223a2ce463b87efa92e439a13fc6c92ae22d5c62880b90bce099413f913e86ff05441ca815f04f20f049ef952505a6090c0d54151827205441bf83ef29521fbc76d92e517de54ac67452e5aa5a1b24a8883e70d9232249fa94e89db74e441c68cb125ca2ec24b1c52522491fbe09c815106fe0fbc169951f29520d8c20893270fde29545288b0329ba33a416e86f30a4a052c6a48601039607340b582c128623b1c43c853c8fdf0fbc169951f29520d8c2088edb12c62a74a7a8c0f0fde0b7437988a310f2562c76f80c12a260b040e34edb8d9254441748bbb29e607bc76d93331d094c9e9c892e120e62fbc6a492e58d3a477e29291dea5c32e64aa58c2f0d3a477e3ac9124a0e70f8c36486f30a4a536c45a8711076e038c6b6d33d11350dfe83991150d920dfc6b682a5071a20926b6d073055e4cb488a4825aa22085a1bfc2af222a0f9c364841108560fac15281ef2b720dfc53885e729cd0abe54381d116290546208813902a20abc6028cb707ce0b3488e8c42855f0e6499d42a5958607445a4415182720a941f794a9059a09641b183932ae2054461b8c7f19d256141ef82650dea0b7446488cd106e42b46b680e7055d05461f783e323be314455882dd02a21ccc9708c73104a17d497282faa3bf0f8c96091df223a2a743999576a23b1bd4364911d1022226499080f10e21477e6078cd704ca1ccc45180b32a0d0a96208813920e60a948ef8217084604e488a90730d920b343c686f5227e0da488e8a711166439a8efd073027244543648393059a1e34205913f23be55ca89fc2b1227e403a88aca9d03a22caa152c42b059a0d8c1c982a50f1941ce58181d117191e3659c81d115610a961f18217054a2cac851878c854b0744152421796ae07445674139a0e60fb410b81389033059403481aa842f10449f595c92a162e2a09cd0730596085c1f68b01082207442158b8b103232d409c9516903335343f98d350bc60d8c2088c7d08160fb45f683e3222a339c10582dd1032208499381bf037217d408593551a814c9e5278a4b018a02fc99393318c0250d2993cc7d19ce0d8c5808d470df6052a88acd4d2722351c88a8c82a0e7085c5f68d4d186a4c9cae383ef04f2339c9988cb5073604ac9a3934d078e41ca998d3db1a820f9c0f7873706ce0b7499855c987de09e467393db1a82353420893eb269a32d43ad87670dd21cdc84155c7a64e30d410b8bed171610449f580b9269a32d40f7950b07820b4c211952519ce3c2e1b38f0aaa3300f40d2550ba69a32d46a6827919ce443cac05327960207445c583ef264e32d409c9518a64f2c040e88b8b1a9a085ca8582d307de547c3f788a3186a2fb417481ef24523a123f7c6e52856550429e8ec4842f0b3c6a68c35042e0fbc3f7839f29511fbe6a6821707de0f9c58094a906c60e4c1cc8ce7196a0b74399903910424c9a10bc3e7171610440d781d10172179c580839f27d64d342158cb507820b3463e840b04ca09fc10b8ce705ba2104ac0427f835e1fbc13f81b4842f0e7c208815f042e524c381958f1e09571634e93f2ab871fcc652509d96c63444379852521ee427487d55c1a3d22f62adfc22b1d8555eeac8957b14e1564608695909033102c40c9462ab7b180492c552997da07bc61a4fa79e4e4ccc9148fa70fd654a2addc731195956e680793331f29205679393330f3d0be63d086c10e520a0c40a82f88f1b1b243c65453a856514c61b41bb818e06eaadbd395286156d614d82d4aafb55f465a471d900a1c74ab051ab8d1646aaa19c5cb28651e36399878cab671bec28755b1a6f20982ad7d2ed05a955de3ad9576ab5b4d8c9ca8142a52b4c7412b83fd0f0a1044a54872f26c60e4c9bd82cd059e4a52a0fc3f907c64cfc9638cfb1a0604b4a0f5445a1364cfa8efc6c907ce426ca2285bb0f2144fe89f86b723bd511613283e711821f1c1759444ab5714f436390631b97417c8958dcaaa2b50ac69b8c370d963532a15d5150d8e50aaa8ad5151869485e1fd9216ab530fec1e94215842a0e5c9ef55a18be213f4ad084faab4f197c36f55a58d36343a378c6f10d2a1c4aab5d56b07a5568e00e801701bd22564068894ab43112429f559f8c421d22acec7351a85566e022813cab3343dc58151e585ba0be20a5c4092a021d840a591e4ab2f05240e35595a70e1d9aac9c62f0c6a1bf20aac01d001e033a0a8c7370bbe0444344400582aa) (ReplayFast.packedGroup 6 0x51c9f582170f461b04379852529b61c4420488990f52338210bcffb01a6550429e8f1a82a304e410b92ed042e0b2c3c6840b059e443c09c8147042e0b2c3c6840b0dea05441c682a505360abe36094da85370e3420882cb07e24d3c3cf85c10be6072c0a0957b271e0cfca528f62842f04e40a38151042e087c166872f01664c7436094c126c6095c1d3810b0e520d8c9c894db076e0eb41da829b15861694658429b85f64c8c970421fa52a0b4a10bc139028e0fc488a8217059a087c41283f1222a087c1578151071a0a9440a869d03de3ec47da94db251a194c7db92470f4e3ee210fc6c12aea1b2c3d181d115dd085e09c9115028e0544169878d07260e6437a840b04ca085c152875b295a0b741ef88cd106e39049318e48828f04e41f8814704f2339c204815106c60e7c1cd8bed0eb6087c165947118f9087e65a8bed07e2051c13c8ce7186a2054a94821f263a4d8c39786c102164cd210fcc3507be0fc40a3827919ce0b745c593eb01721d9c77a80d30bee0be43d1415187e252a20a3c3f1160210440e8842b17160d8ca608257263a4bb49b1872f252a32d439486c1186a042c059952907be4c9209cc139028e0d8c0a88d4d1a2207540ec8405171a2c0c10f87f321b634dc6a1852f0bba0a6c20b93870a7a42ac25c8d491c4a23142a1883285373444202837905ae0d8c1ce8cb72b0a0f5c605421f880a30dc1ec909482a3051c1b1813902a2087c20283dd2129087e14d8139028e054429287f5043e20d482f8ecd01ae4e2a10fc7f50272051c0a885250de6087c19987f32b551fd609c829b082e051c0a89187270e34245b185250de6446c60c87f519861d8489282c90d3a2f123fac39707222f1484e8c94853704e40a38363053610141ee841b107642643fa43338272087c3f983328feb42ac0a8429b8272051c0a88c5d08160b5414d87f3258233ea14dc139028e461c5b185e705360de61cb82d68537330c16b839d10d232520a8c3631a1e076420283dd1602054420b9387181655ba0a8c3dd080a0d8c63e94670835051e09c81510536051c52a8a511a2207542028b8d0fea149485594db119a1f4c1bc87f30592435429e8bef1ffe3f7caac437994aa30dca2983d925a6106c65b836506f233a45f7814ba716052c10a47f5828e04e468881d5171a05442028c7f0dea0b543f98d370a5e036495b47af8cb61d3a158c73702161a220a3c7f50536054409c82b1082e1ebc1ee82c9107e0fe43f995410a7a389c7ff9105028e509486a95590de657020a3d38b0582051a41fc151080a075414d8b150a4a42ac7ef88cd1db620fa3d7c2b10536105c9c381510272342429287af178a3f7c6618761225d3f7e0af938b0de60aec1608fdf06ba404c11790818ea6449241ac417270e34244ed89df0fe6436c86a8cfb0a7a340c64a85e3097238942a18835283d1ebe15882c90fe916e63b38ee285631fd42dc82b103aa1c0cac787af2b1e50fc8094edb96ae0db458a42b182a204e462e82b12b1a33ea158c1390b7231740a88cc30fea1fcc5b187030562149437a94ad118a232484d889d28fd16e63fa829b02a2057c20a938b01ae1c0cac78edb03aa16e43d7c7f32a8214f483145b9880a1ebc46490ad118a426c1ee8b3928c6149493882090b7252743c7873316913b6e09c829b02be10543fa815118ba102cac690a928e633ec46282090fe6426ca4e8b6310ea1ccc64a41bb8bf204a40dd4e8782b24f8a3fac13905360544743905f03aa3b6c1ee84052156536c46687f5107d41ce605904ca0bf306436495489d0f3a1c09c829b02a24e2c86480d701b6170476681d51db6417ca9283c12832052e0f5814aa0bf4c6c4b34edba6362caa766d21318313a1e09c82d48feb1b24a15956d25a6301214dc139053634440ec8b0286ff1bcc95b429b82a204e48c3821f0fe60ccc363852f06fe14f482f83f905920a6ca8f8f1b01da3b321bfd58d18ba0764558433399f60764577421f82720ccc60c821f0d921bcc29283b70e2222d444d80e3118222ba199c1d926362a7210fd5231831054609c8d0f1496293c0ea81d9080a2e2c580815119ce087c3f9833321aa550429e957d1ffd0cce86d8d4107f235346878c7d055632d4095934721ae02fc2e094af078e5032155c3dd06ca4b1c86e88aa843f339c6a68d0f07ba30d416a8417270e5604a1188cd1a6a1f4c969957d0835054609c8d0f03b22c040ea8b8b1a9a4e448648d470b82435c65a81510fe6436c69a95410a7a35042f184b91c4a4b1c2a1883482a34e2c6a68a4f149630d49c2942318fa34d4a92814b87820b9443c9430827304e40a89073043e0b2c63f840b0dea0d8c20882cf17de1fd4674944d0556052c581839b25c632da155cc7f07760dfc155414b8816052c1998d488feb0e549c88b030b4a352210fc13920e6054416582cf215e55c410f87f31d0e0e6c9f593db0dd21fd462192c119491fd63b383e30fea1d6c99c4e878fe655c47438edb18864fd4a594edba5822bbc65293f50b6234a2743c7f307c61fd4743947518d6563c8f4421faae20d8c887839b27d61d9c76d8c891762310c3ad820b0dea3f8410f90809db73b6c6288ba30d3a1ccc8884edb8ece1bd476d913f8eb6447638190809db73b6c5ab510f842e1e34a3a82ae866718040e581cd0292035c19992cb0559)) (q (ReplayFast.packedGroup 6 0x4fbe2ff841103954f8e017864924c14f8618995529103089c4404e85a8ee08b41138e84a7330bbc1788f66a6e3155c5d7535586521c147d5533d80d2026299dc29500b94ce614a941ca37f12a4278467b8cf646fa817c2f1205d07de01d81f6a66b54a465a5331844e3a2a993c4cd04fa3002992c3ef0f4d41e62e785c50ad140ee81d9078a64717c42b4424b807e092a990c06d04413f6e8078fb5044e3f6a223c03b110a2074223503b8aa640ea98ac3eb21aa10aa5cec6cb17394bee2089330a5cf1ecc3d052e58bd2428244bd3990dbe1e2444b52e385ba562a96dc2df07224b6a970c68108d54b661eb837d115121061328841215108060ff82010016187c95552cb87f652d2960c13327f949a62fa93708677016c19d5183805a460a932c3ef2951498e09092faa48f17a49f45241805a00a28f5c07124d1466e18f914f0639169e1f3878e8b3b16744fd859713e916762ce85a7145546263b1835ca283198422e4e5d81e603ac72e4f479d96039c7a3447180f211c289ec0150016033288ac68f0c753a6e68385971a190c6e2fd936306364372279c4f31d35443e2b7858a8d7f08dc1148fd084e709cc35f50dd87ee1e9286ac3c7077e0c7a85fc01d001e0342474c1dd11d142be2fd87a49e3702ac1e947278a923c6a171c2e30e4d427621d86370c5a1d942c55095a87206f282fc43b0c6e18b43b28594a02717ec39780a527cd3ffea17862b0e8d3fee32a8659063d29760ed81d714b93f7e32b845a9f7f1d6c5aa473b87ee1cec3d24fb98bee13d27dbc13f2a090b8617083cf05c652027ccc5f909e93e1692083229efb15ac2b6874508b13d8e1ce8133210d3c6e17092648e4f1cf43934ef5826604ec04b4b0b83ba075c5854edb87e6503a766c65d08a93a6e32e94089cf716d473d4e8780de010404d4e7b8b3e16a457a430d861a4fea73cca7b06e229f2720c19d039538967128e491c8208ac11b8e789c93389411c822f1cf1390673d82311ef938967128e41044e08cc73c4e419f7e08a474d4e259f1a3e141168e809a6f167c2d48d0099d305842c64cdd80e201cca4e4cc387b20f744b64cb1a20a509c1e94c5d8c56187c3a34c0b83ca07ac31c862729212fd620392e6978b538ca1d4b63802a501a474c1db11d1149e00b800b0289046e293811a9153101498a483f8c6e18943a64837a642204c854428191820a0241ac7332aa920b691487eb037120961a7914a902b42243a648118cc61d223fac7f52b3a32da3fac7332b751ea62fa93ee831f00bc0c747a78bea06fa3d1c0c5025206e23cfc93503aa276a3cec93903aa277a3c6c737022639b22eec03d23a116e600694fa8a8706840e543978082025a1bcd0ef280a1752199c6610e9d0abe34e83811f190a965c681d51a2109b668781d51715051e1b59016827314f478a40b78272051c97680b6843f0364ad940b78272051c10f931d0d82095c05b840529b61cbc0599363023a4e541fe87851496293c61a826d18fa0b6c20b95b726f6071c1e9826f1ed509b6132914129aa20420a3c0b7080a075409c8b8b028e0fec90b8b770a5e09b420b853d0de6536c83186c1058246245fa426d816e07545c58139028e485c5bb852f07f6087c2028b3904da43245ab8371295a232446690ad0fa6106c1d8936084db17045fa86c127c1051e05b81d5171624d449c8147043e101409c8b2b28b209b4a6d90ab0d8255d436588cd07ee2ddc3e98b490bee106c3ce8365054a2d5a10fc0b7080a07640a38139230e2c04157931c816f04e405b92ed028e343c09c80b7242e33ec29783fb230e2d8c0d780bb0bca087c66184090666105c9c386f309723424a8088c510b620cc26a85430d82340c2f98bf48667051c09c8d0f016e0fec90b8cfb230e2d8c05d85e5043e330c204852f18ba1bd4a5e90bf0eb61b0446288c711922fd43f8882b215a22742f982170e26340c5e286932b4a0be46788c95012a0e740fc826104120ab406b80e7271216e217cc3e105f1087e9c590c901ae17045fa86c10de646cc10ad1f90a1d02de0a38d0f0272306405b83fd043e552409c80b7028e276c4ef821505aa0b6e9b1811d2b6e4e2a10ac147272253aa05bc14716c630641f2918704da105c9c38d090272343c37982151986102416d83f7192a06bc05b876105b21d9caa4913d04f609347dc42f98bc23e6216dc147230e09b409c8d0f042a306410f9548842b0b6c1e0821505b10b6e86485c113b6277c3d082a5a716057c20b938705b20aec1cb8e8706ba50c4911808f2b620692136c14705a9087e36086cb0f4633ea10bc20b06ea50049734151843a500c03b81a4828f04e41f8815104f2085c1659571242e051c3c2841108564d341b1839f043e1b0414683d305b609b43ad82a510961e842e085f30396052419b882b1052231c4549587174631cc96c873518850a9600e801702ae037c0e3426d98a252f466b421f87e21044215839f06c609e49f58767269a4bb41658785269e1e7c2e085f30e524e3c0e581cd0292067c0ab80d710960f4c13682630dfe087c6218c890dea466a10fd571043e0b743ad8337105a20a485688a9299a4b645d1421f98a22d5c66e86f502263d8a10bc13902a2087c10b429b8eb62eea10fc25707e209e49b1937b0f0a1044a54821f07a6067c15a81c6842f04e41f8815104f2) (q (ReplayFast.packedGroup 6 0x36c499c84fca7a700ac2e985c709ee0a7c27a46998d32357c2498e0c8d33120c23e8d60800f4f4c34c8007286f358c2418e0ea7a7001c34c84950902357a929d2531abe11e46ae539d871603ea34cc699079601a42e6888f80d6073a368c02b0d611a6602084750056026a0c8c49108fa383a003c475005606447438006871700ac2e985c727964cec27d4191892a50bca1b8e010b9a10dc0f285c70f12174c33291ab1c5e08f46ef802b01f206443b88e2c83230ba401587df062636a46f88191045a0e2a12ac7770ede37ac02b8e0680a71ad438486d0800f50bc6b18699285e358c9288053286e3574a0f85cd086e07942e387890ba619948d58d6b047a356423a8669285e358c12a888f0e0a1a84003939c80a70794a1b8d5d0cca08f46ac81e3283e1a1c6b385cd086e171c3c485d3235635ac3348475009e50bc6b184911ac24f4c12a8d6511221ad443987191ad2014c3bb8d5a84ab507c3438d6701f61314015805d04ee50bc6b193d31aca095403f5437891650daa1fc77d1bdd50de015942f091a358c23a8e86a85f079432c83bca83b1e04a02c77b1bed4ece6f88deb1bee36843879436a22b00bc8cc423d8f121e1c21b9114805708f4015424d8f0e1a341aa876c805709340155379886e1e242e985cd0b8e07943ba8de72356198c3bd8de4a5031e1ca44527580ae35a2928c4911ac145c63bd8e069b1b1dec70a40578f0e1e1402b48118fae469493a867a830f1e1c3c28e170ede385402bc313102100ae128818700ae00ac3c4878703ca36348b884370c76198c71692510b121d8a928c7731c5d45c612881871b1a507c6ef824f044a383ca019171212b1e1c3b187650aea0ca46dc4d8d9b1a061c128802b0c5a187c8b8868b0d0a36dc7158e0f008e0a5410390950a0e365284ac295008e0f142e381e500e2029484a920ca2e3061c128805722531de47175103859e1eda6dfc7591c9536e68b8867a9b1b061c12782511ac50ef63c48787086e0ef244fc4c51063011c14a91f08cf31e242e985cd0b8e38246fe84372355083e418929883f71e1c3c2874683f3140471e41878f02015a0c2cdb11c2105ee3bb800080af00ac1278d5b1bae015c6f5941f02f637b434086871be237d40fd941f0d0e37d43408df100f2013c21a81e5030a221c445870506be0a3c6c684ff1b4203f401280a5030d0616a0f86811be212540fc417b82f609446f8417b80ae37aca0f8669049e356c6eb802b044a05ec0c241f9a74207e20c2c4850f121e1410793a1030a37ca107c059110e1c1410782a30e0637d42838d8d00e247cc0c3c0ed1ae905ee6d88df30e1237d4342940480af015c6f682511be2093c6ad82250675015e3c4878703ca10dc02b8df10cb20ef202bcdd70056093c6ad80571bf219e421b8225091e05ec3438df5030e45ec0fdc70903f336c46f9418780b2222c1af8197044505ee3c4878703ca18ec0fd910280af1e1c2c4868b0ec500ae127822507960f3c1ab825100ae356c6eb8df11b720164337817b1bf2227c0158deb03f2222c1af8187044507e63c3917b1b6244a46df8df28057093c6ad82511be208943c387850ef637dc01581f9102100ae2e681e5086a171c3c485d30cca46ac6f693791b4200ac9d9489f891e12146f58ded0d16507a0bdc24f00ae356c6eb80591b7209446f8822524a2202c1af889f092a1dbc6fb93791b4200ac0bd51038f0e1e143b788111bed227e12880571be208941278d5b052e37cc24a863f1bae36e49288705110e1d4c337889f0d460b446dfc7091be920be26691a680af1de402b438ba53e2024417832f0f0a0e2c20c87b71c6136de0768d7c9b631e243c2818485a31e248e042558f121e143848d65030b0a5ca81405784a20f3c1e58357049e08943c3825500ae52246b54057886e1e242e985cd0b8e07941688ddf1b6e379c02b81850d1646aca0f86631bb23794a0e822285a30164881868b1c5e36fc168818510160d7c24a8db08447123c111510380b210dc3c4878703ca507c31d8663220650fc3b687870b9a17443b2858ea2074a046dd8e011c5a06140179102a83b1f645009290a50312542468e0084ab09441e783cb06ae093c1129281283e516412a5253890a123c6fe425584aa1e1c92987651ad5494ea179253283950be3c387651b7d494e196818524a6027c1688e0ea4a71e1c404880b24720d7c92980870aea00bc3b68e08a83b1e1ca175281849e095412883cf07960d5c1128669289a377c6ac8db71bb6379c242941d0fae4694940541d830a121407680871ae600ac14a8d9f26f25072a26c24f04aa0944112944d0d0a38bc6b58dbf1c2e1214168818510160d7c6d8c0ed010e1df46c2802b1c8a0a549bc8db0a89b09441e783cb06ae1a442e685d1289951c63ac8c4ea8cf382c23d8d6e935f1d644d7489f9bae36e46f6889f1bf15166a2c8d5d090637f2a2cc477091a357aa29c787290d51362c68766a87f1df4722543b9c461ddc6f754359bf61ddc725542f8eca379aa13cded00ce375aa12c61f0ec5507e3c4878703ca10d4332863a887f191c2a984c7087d50763be8de4a81f1df471a54098cda19bc6ed54078f0250163ba8df8a807383c700847b1ac5190632186411c0d500601b8537047d4b9e1f892e6827f04fc9a68144a7fb0fbc0dc53fb862248a23f2c66f0fc9) (ReplayFast.packedGroup 6 0x1042a1847283f71c1c7024039807200ac0fd8d77053e380c19d8da30096084c9e98295175a34fa0fdc03903f63804015833b1b46012c1098dff27a64efc70184cb109107ee01c821327a61e243c2865903f6190636f8e028677084c01c93d30f121e1419d95a71c050cee10980391bfe4f4c003802b0f0a0cec5e98bc90d9a132c5c982951aed0cee01c81fb1c0219b400382131bfe117c257833b0c3e198c3208e090d6642546ec46b39c0e380408581190efa4eca320c03903f6524219dc1fb0072380419d82551c110cee01c82131bfe1e243c381e5067618ec34281f88677084c01c8dff27a600ac4a784cb0f9235da0fdc03904264f4c01587890f0e1e140f2865903f6382433f863b12b2253c363895483f700ac00380390cb24ec43ad87591b7237620fcc5011c0900e610993d3085e001c01587890f0e1e140f2833b007207e432486410cb207ec2638bdd129e25348d3863b108619a433e867f17b61c2c3618e3f0eaa42ea0fdc6410cb207e419d810b04264f4c01586b3298a07ea359c10b0b8e1e142e885711c4215643e68be50d8e2f8a320c1f9067600e4085821327a6001c01585c70f0a174432086630ae21d7c33686b31c4215645f28bd50d8e45f2359d1990d6635c23afce1b1c5a131c2ac8bd48c8307e4324833b0072084c9e9842f000e00ac3c487870f0a07943208e1b098e2f744a7894d234e2f6c361863b10861c2c33487051c5642ec8db86851bbe38bc3af8faa8c8307e410993d30056190426388498e1e2f6a320c66d03f2192419d803904264f4c217800700561e243c3878503ca1f243208d7b0e12133401a8e1f17ba253c4a688430d8618ec85d86850eaa388a320c6490cda1a8c4448a01233200d46bd41f984264f4c3c4878503f2569c70e41f9a8ea0cec08594c50426117c003802b03f21a4c2558555179507e619d810b298a084c9e9845f000e00ac0fc8a3d0ab22f2c255864d109107e601584c917aa156471a81f9251a38b219dc02b0b8e174419d87df0ad219026b8c66d0e1e45ea51ec02b1c6a0a7c6c1482f852a48aa320c02b06761f7c10993d308be001c3c286411c4228f46ba8d7b105e12bc6b8482f80561f7c71087851b5a20bc70e4dad8cb251ca6bac02b04260a7c69f8e1c9ae32f2c3988bd29a7f084c9e9845f000e00ac3c287c9052a19642578bd317921b345c94a3d8c820cec025821327a600ac51e8d7b052a2eb60ff922b0256034a51ec64104264f4c19d864d1c3a00ac3ef8e210f0a20be26687cd97ba1cc45ea4035806a20ba326c7890f0a569a320c33b0c82131c26487cd0c99212632c802b0f9235fa3e6c04b005619643e4802b277e35fa326c4c9098e00ac3ef864d0f9a00ac3ef829f1be6503c71447cd9aea360c3be8d7c8c9b00ac3ef821308be001c3c291470622197c71a864d295d190610993d3005619045ea464da94a12ba320c02b04264f4c4a780071792117c3c487870b9a17440f284ab0cb218ec33f858b0b322f5a19dc21327a600ac6d38641298a0cec5ea802b0f0a2f7402b91ac8c8300ac26384c91b560a7c6b8433b84264f4c6d3833b0f0e1e143a382131b4e117c003802b0f121e1c1e28785079e07946d78321295e081400980410c7612bc280867d1b590cee01583c50b8e1e141e785d10cbe198ca718dab1b5e15c42638bd517ba1cdc5d642f38cfe4252109d47505e645c42e885c70ad20bcc1098a3d08be001c015833b0c8219345e584b1008252cc3bd866d1b5e219c42191a522be203c6de464d8aa615546b494b31b5d1906a0e82f3842628f422f8007005617342e385d11c0251d42b48e2d0aa62f2c258864d05e61f342c68dbb0af22f7a179cdf11c5a0f141e78da906420bcc5d74213947a2124700845f0c8212c400385c70f0a1744a3a85691c5a4d5c3bf85530ee232746f88e2f0622084a424c64108be1e1c2e685d10ef61dd4a3a8d691c8a08c487e8de48c8351d451e85c70ba215a43208e011c5a19343f3c77f1be11f36035802b033a0e5a326c5530c9a117c00385cd0f0a1744a598da9047621243f394c10b1a36ec2bc87cd0e6634faa60c0410056203a320c5d10b8e15a40208007005619b4320877b1c0e53048af8dbd101e5072a60c00710a2280411d94b59b5e52cc3c08df6a96700aca5253a58f0e1a349d242139c0236a491688430e0a4694a5986690d1a1a146ef8e2b00ce19ec2ba82130ecd52ce3c387630eca15d41a4867b1bbd084e19486fb042552be5e98bcb0e6e2eaaa52c0410622068caab8142a8eb198ca3a549184aa3802a44c7850f6952066ef875307960f3c6f88359045a0cbc5de547f8f124712a3bcdb11ac9451e02591469a8b12ec3da4a3da8ee1964217802b0b8e1e142e88db123521aac9d886690cfe51fca3a8569290e1ad4a409489147a38247228de70aa64a440f18d4529de210aa44c6490c8e381a51ec6b50b9a117c2e8867f0b1619a421785771f5228f442a87550c39521e71a87710001520632c94771b6200ac8d486ab0cfe1bcca3f529f845a4a7aa3fc007005638147198e3f005e19247d488511402496c11d8e3d0fbe36b25cfcbd10dea2e7aa3bd4770da312a436854778cb200aca3b8d690d5619fc3b88d6aa8ef1964a3ac02b0f0e1e143ef94c50e8d51ce3c487850dbd001e00384750da1513601585d30b8e)))) (q (q (ReplayFast.packedGroup 6 0x356c395927480f7015428a93d3106214146a8405380f6014c331917100a6198c02a84c700f61c2c070c0550a2a4f4c2e885c70ad234ac2a985552969014e03d80410056080c14a803903ca084c020802b040609dc2e6843703ca171c3c485d3235618fc02a84c700a6224c8aa916d0eea361203dc04100aa1c2c35a80070056380432484c700f6080c3e482770d8635f203dc6631c5a015470084c70c9210b435a851527a6001c2e385d10ad2154c21f8a0f108601ec85d86750ce21dfc6ef8e2f023237c203dc5530f0a1cac6964055807207e403d805501c2383c07b8d6281c350bc3688d5e80ab01ec0c28039000e00ac02a8dfd1c1e10b4324865901c23d2402b8da51c2a48b442186ab04a719a433e867f0d06384c70b8ddb0d6a1c640f190ba81c300e46f680e10cfe1de470b40e1807237b432c81850f121e1c0f2863b01c2196401c8dfd005651343e4894f099a35e2070c02b0cb200e41168ddb048e1f246c880e11af1015603d942f00aa094c6f8822d1bbe50bc01583430576039c6ca4253a85e01ec71881878f0a4f3a02ac07b285e38040fc8185000e00ac02a80571c5a38042e387850ba215a42a98bcb17ca38c42148be30f761b1c29b8bd480ab00bc324942f000e00ac6f880551bbe016493f91750fb238b450086630fbe00d411d87c91dd50156a178df1000e00ac0f28343047a0aec3318d951c5a01548ba407b807201ec0c38dfd05a238120c3c07b03f2061c129425580d64f1a129c03904a609543c4834884a71e24129834981ee47046b3418780f600e40c38e13005e00e4003878928fe376ca0482531bda1ddc70b86850dfe0a8c0cd90e884a700e402b8d8c830f01ec0c3805705a21dec71e4223846201643f2418780f60b443c08df480f707e403d818704a619ac0c2870906921564500861d030a18fc01c800703ca1a3c11c86a3110e222c382835f0446381c331823d0cf24a7c6ec42238c7e001c01a8007005e4f5426282390336219c93f822300aa11cc6c188311b3511ce01581e50cc61f7c239468f805637ac6fb88670fbe368230ec1f9030a061c03d825306921564500877d252237aa2acc66b0e1218fc00381e511121a8c9d082391bae08f4331940486931e046ad407b830e094c0c287090c7e001c01583491112221c500870500ae01ec2ac8d5d1ad200d49168d4f0c3a354a2acc0571402061431f8007005615641478dd91bca00d49168d731b3e187614a93fa8ab306143758a010c3a19ac35a863f000e1a3c0f1823100b2084419485588d1f37646c5803500ea47cc6b9461d8c7e001c1e883cb05460b1c9578dd9006a00bc6b9889f27a9156650081850c7e001c3ba805725023824722842d27c61cb4958434980ae061400387750ef635a472293a1274a37920c3c253030a1c2431f8039000e37f46af83490ab2280444493a11bb64e940c34559800e00ac01a8d79052a4f849148e15062248b46d24349805e19ac384863f000e37b411c917b1112222c500835f006a4f546bc84c51062364402a81950445094e01c80f704a609563c08dec84a700e41298d8c81ef00ac12a407b805617342e8868f0ae601ec07b8349274d11ce11e8d9e830b00e423981848a87472c7094473a85e0cec6d88e28867736c43bd94751c69095624f8e868427095433c41f980723834a178e1b03f200e4706942f1c3610dc3c485d30b9a171c0f286632356015ca1d41f98ef6388201cc02b04264f4c19d864d08e600e46bd8047040620c46c985072256387a01cc21327a600e40fc833b0a86386c3598e210c9a11cc70e866d085e001c01585590fd60c44a1f45598c8600d48aa84cd1c42171c3c285d11b4e15c42ac8c25141e34b4362872b0c3911ce13b81f904260cec2a18e1b0c86001c70e84731c3e1ad438482951af61334361c977006911ce19d821308e60a546bd44738676084c2a18e1b0072117c0158789238a37741188d6108e6038c6c946b38c86001c01587890cc619343e48e1d1af6133401a884711221b0c13b80531c3e47146ee8231045e1aca361c6630056080c9cd80411bde08e46b046b39ac2094c6f7454384264f4c32c94730cb20cec0fc8213000e00ac3c4878703ca38742a18e1f0ce61ad4359863b0cfe1a0c7118ddd0d864ce46bd46c383c6192421780351086469485d87570cf51ace19d82131c3a150c70f86b503f2192432c80070056004c22182770f9235ec2668035108e1bcca4745438f12472a19dc7890a86472c0fc833b098e132410993d30c9a35fc41885031b2d0cee2a1833b237a140c6ca433b84264f4c22f80070676150ca3f821327a6193401c87850e1e378471d822f279e37ca320d3d30c99150e280821303f24f4c2a18e2b0cb219347198649000e00ac3e48d81006a210c8d2802b0cb21f246c085d30b9a171c2e8864101ca4562320c02b0cb2001c1238de300ce49ec9568e3e8a8707e4280821327a6193471984c708be001c349870f067712ac68941ff852a20bc0ff90d701a507e610993d30f121e1419d8e010cb2190419d8e01042637fc3c481f90e16472c70241f9842637fc0fc833b1c0219641098dff27a61e243c381e50cfa18ec2a18d77099628822a1c02b06764ce47004473808201a4255809a8677084c6ff8039005617341e585010a0638146c791511bb208bc1188deb1aba) (ReplayFast.packedGroup 6 0x19c6243848b08ee15742578475086e13c47078563207913c6316862509e115762ae84af086a09743388477090240da338c437086a409c245904a8cd717fc9ba4669886a10ec937464d886e10d4326901d0922406a326c48108fa40a2323c5ff0ba9190e20b93868c8317040de461d8cea31822b1c4550a7d1576009801b08ea026c257c435086e12bc2ac8475087d15662418495091a40722a1c47709023aaa282c6330c5a189431b942d14361b1c52a44af8c4a18b423a84370a0a11dc2574539942a290c3638a488a0b18943168475086a10dc75384810d523aaa27fc48b1d7112be24586a91d71122616480de88e717b436f4455887210ec30386090ba9110e312862d237d10fe31686250d510e2e2f3930327690dbe20b81ca8693167c51543438a2e1484510433b89521ac2190c111021a2c42147cbaf1612043c53c42538c8a1a8a111c74325b5084e1f386c90bb61e420fdd2bf2b2903be32d87952415014e272865b08aa158c2ae8795112e181c29c403980722fb434d8bce80731a743508d22806b00ec930402b8bda4b9a003c039000e00d4a0f802b01f203bc6f783131c421dec3b8805281df1de43c080539c4619fc70d4007805600d407c80ef062607ec00394890d62078a003c03501de00ac07c83130fbe507c00384a50946125c0298035094607eca44817a83ff15e46e041fb8056001c01a80f901de1f7c18981fb01f6125c25184a5283e0f142e380530ef21e047178da91ac606f40ca81ad0d1a4cec6ef8d7d045a4a12029cda11be2356c6f694070d1a375c27f823100a507ee2e685c703f312ec30741e39bf605ee3c08e3081df00ac01a80ef0cca451c2e385d10ada500401b84a5094608fc273817b0f0a1dec3da8e4682f736dc6b140ef806a03bc01b84a301c3507407040ef806a03bc251817b280a37c20bdc03501de128ca0e817a830b35ac2bb8d5e82f71dfc71640ef805600d407c83c5079e0c84099800701f603bc070817b280e00ac0508007030a08e40cd8a7e830b00d4a0f868d0d0a00ac0038d5928ee359c117870917a105ee3c28d451bf503be015803501f20f141e78321026601749e880a1283e19a4003942f0cfa19fc34180ef1ab637b46f98df51bf2375c21786b51f52078c4288df70c8e1c6495840ef879e0f2c33f868306b203dc02b80ef176e29fc5cf836f05962f0207bc5cd0ba2162c6ac8d6b1abe0cbc2bb8cca81df1a0c33f822d0ef2379a070c7e71c5901ee3c08df2809f384c2bb8e3e8073013c0708039006a199421a802b0f12174c2e685c703ca4f2c7088df3285e46ac03d40e1807200d4a0f802b2796013c07085011c6503866f9867d0d0a01ee0bd8e28809f00d428a838b009e08fa029c7d726aa204201cc0530a2a00d4a0f939d0072129ca17867d00ab357c2808d66807314542e685c70c1a00d428a838b047e013c02a941f0f0a1ed401c8685286a38c202ac0350a2a0e2c11f939d00a6199421a87890ba617342e381e52356126c02794071ac5014e03e8515006a507c9ce838b047e013c02a870b00ae12cc343805280af19f433f8e3f0ef237d202ac0350a2a0e2c11f804f00564e7402a941f0cca10d42e685c703ca015ca17867d0c1a00e202bc07d0f12174c2e685c7096608f48d594811c5d015628a85cd0b8e183401a802b267600d42e385d300fa1454349870f0d8200ac3c284fb047e013c3da948b00a9013e01a8665009e00ac2e385d1277101565ed84cb1b0d014e387870b1c5500e63c287b51c86140470c403580aa145401a807d007250bc02984b52289014e0298039285e00d402a851527a603a40778d95106235f2029c185006a015428a93d3000e00ac3c4870f0c7e014c6ec82312742088c44382a30e0a015c2658d770f9220c430f8d8f051e07ea02bc039285e00d403e80550a2a4f4c003802b096a2f22029c055030a1c3c01c8035000e4454500888927424de201cc0550a2a4f4c01c80530c9a3842029c0391bfa014c707864300aa145401a807d095e10b49e9800700561e243c284c7222a34544f68bc9108608e41188ded1bb6015c8e28e151c261ad433594ee80a700d401c8dfd005e0154003802b0cb203847088649098e469c423889100a609dc03d91a91c2501ee385807e80a700e46fe805501c238442638035005e001c32491a710861c1432c842d00561e243c381e50656110c009863b0cfe1a0c1298e171bb6385494f83131bd900d60298039285e357c0bf82771bfa196402a851527a6001c015878903ca19343e48e111af219242638035108e224403d870b0a8501ee3c4878700fe384c33e8a210c75014e02a803900a6357c03d80f11af101ee02080550a2a4f4c01585c703fd014e029833b00f5038602a85150c8101ee02980550a2a4f4c3268e2880a710dc02a851527a61e243c385c70ba20794029807b01c2380471584c70d0e18ec3318e2d0ad2154c28a85cd0b8e18343028d2881c3038470281e50f0e1e2421b86870c76198c8b840e181c2015428a93d301d603c46cc88311b01038602a84c70e1e07943c38789086e1a1c31d866301c101ee02984370f121e1c0f28d631ace1a1c31d86630ef635a2029c05500561ad438580531ac6357431f866b098e01ec6a7848922da210c42388910d9e14146a880f71ab20aec1a140f79aba10b40f1822f2176)) (q (ReplayFast.packedGroup 6 0x99417546b38c4a18dc3a493f50e8d0f961f286898f6a02da278c7310a7a416a1f2c8ff03a6277c13a89390d1e18042d28a3a83a70f940e9899b08321acc31286370f3a07649fa88ff26ca04ac3dc87471ecd0f961f28a5503a6266c278936508321e722b8c4370c0205849c8905e89e3076447f43e583a6266c20c879d27ea0f920e9c1d314aa1ccc278893903a629542f386b306fa20d41da930689e3074c17486250c6e10d421d81d911fe13c409685f50e9215c2278ca2f03a6295439b85df0d660df434482dd136a16649c88a3a83a7074c34783fd03b2180447f8a3b2112166451741d39272074c47f83d706fa13c430088a9147513c63c282e90d66008c00990c921de1c3c2f98a2f107e051439a84f11ec90f963988a2e85d70b344bf427584ea10a405b427587ca25fc13a899b0c6618b43128637285a1bfc37a82eb059e254435583810d3a400a175c3e512fe18dc312862d0c6650b437a840b0dfe09d44cd83e1036206bc0098967040e54ec05c8f051de60bac42042af8c6e18943168633285a254435581ef055d0f961f282cd12a10f961f282250c6618b43128637285a1aac34e95270dfa41aa1f2c275059a266c4a883810c4a004c10286330c5a18dca1686ab0d3a10a41658f8d03de259a13ac6c512a20fac0d881af0c6600841668411059e259ca9d827507ca02e431b86250c5a18cca16897f0dfe1bd42058d8126a22102362c72d145e074436288fe8e5b1acc3aa81d111fe0e6c09993eb0e5a06923aac2250d6610dc00d80130876025c77a839b03521b3c396c15f147626d4387875d06ea3d5a395c7c91c491ace359818d11fd1c661fe81c08e1f18b431b876489a74cfc36388bb10ba134a278c70f0c0213c2387d0c90eb626d2383c5d70dd71cc498346d18f7a02da361c37504163f1235ac3e325f11ace35a843708761b3c21a86c324d21acc51746b5886a10ec3688a2f24d21ad2368c43708761acc367c60119d11b169f586b28d6b042c3128637086a24e43ce839b0d6a266a361c6c30f391ad60898a2f05fa1ad43a446c39272110c4ff810b0c5a006c009863700424fac84381a9147625440af89b50ed24aac3ae83751f8a06cc1058f0912fe0b2c06646b5886a10ec2f9856a8d67166451d468f8f0a17ec877467985be0e3420683568cd31d8c6df44f18eb228ea027c4f1009d191e2f693e8891318b431286aa88ab038c0738e50887f39640768ee6809f10fc52d8443140e10dc21a804f095a115429b86fb1442260ca11896b0c8e19a448281d9091119a62f784370876435c86d899f146a4b1c45990990bfe33a495f8a43209a26ea323c93f03aa122616589e4809f10fc2218a07009e18b431284a9091211fc482448983a23eb449f4455887e296c2218a070c6618b437e804f0c4a10dc00d8435004212b429b8a21284625ac35591031dbe039c2448f4e887f18cc31686fd009e1a4c221843f0a2a191c3348a0d144e12a4379868f0cf2359c22a468f9dbe19e607387130a1e217c45046698886013c319862d0dfa10fc32386250dbe19a400980210bde182437990750d8e27c42548edf019e03b479646698bfe18cc31286470dbe10fc31686fd009e10e421d85d5000e145434984430c5a189421b84350de6384c7028e331b9e1b1c86391bf108644946b391a51f51191e21f862d009e189429b86a888ff0254355443f886e10d421f84ad009e11ce312862d04ba1aaa21fc43f009d0ac63798e32809f11fc2f691d308fe1e1422182b1009e271422a847288ff0ac4027847e8563013c3198625086e10d425884ab0a6e13c436f82b10c8e27344f586c70c6618b437e86f320ea38cc22a46478a6e14542028647144e12e4379927101ae03649028417130d191e0ec81d507ba1014379954523d2233449488f10fa617fc8649367012a106c4d5898f06ce253a1b6c3dd267e22cc84c9544856327945108a5b0bc610d421d942312d607640ea8905127e4afc9349367012a17bc1fc89bb146a267c4aa81bd06da0b7415844f18bda1e1421c843b0c8d11fe2218625086e10e431b843b138a28340ec81d50bfe23b449190c9213a4d9c2f789a90ece27ec4c687490baa1d743998e4488e7110c0ea85ff26ea248a027c4f10c4a008c0098637009e184c33493ed0bfe104493291d10c1e10ac2f685e908e60fb41f5813f0e9e19e452d8a27128a25bc05d86cb08fd19e63128013040e193421a903b1f6a403c9cc89928ce33ca40718f4a8cd3013c2b1c5eb27d1013e221804f0a7317ac25d91d2809f1ecc27884430c66189421b8637086a1b7c02784ab140e28344f886c723a617a43a389f50e62402c3c09064809f115421087b30c66189436f84f1086e006c0098637086a00849f693ef258a158c25880df059a0b2c04b819d02c207ec3348747290e14e4027864d0de6296a326c64d14421b344b5464d8d8e1b244af45638c66189436f8443140e28344f886c70abb01ec71444f189e210a430944f1886e004c21a842909e212c412c880f27dd13c62218013140e4fb42ff860f0bda17bc2f58473141a474449189f10d8e02ec79444e98bfa1632257c4111c7111ce319862509d211ca221c67109e2157421a84430ce212bc2408e0108aa55fa257c4750aba19c421a84371bfa158c3264443888612ba326c67109e311d425784f10c99) (q (ReplayFast.packedGroup 6 0x1c6ea87890f0e17343c285d10cfa096c4a58bd3248618ec723863d0cae382c01a88510cf637a4129c249274a165201ac03b1402454c01a873703e908f60ff8e3102f6096c5e641ff86be05ec0038dd503fe08ac11b8de9023235ba0ffc1e31c3212040bd93a51bd2425430f823d0ece0ca41a581ff1b7108f60f18e1904a6390c24080071baa19b40bd85cd0ba215d42c6867b1de208f40168d6e84a7078c70c87870b9a17441298de921fa0d7a129c35f000e37541158481086908f60038dd50f121e14428885522a6222c441825304ee1c243708e3a83c7078c72585cd07960f3c2e8823d1c160d546e0858f0af644c46f483610662332c245848d1c6200246b7435583c6392c3ba90f31c6108f60f1823d0d020d521afc7751c950d561aa8e4a847b078c725823d06ab1dd4718423d8f121e1c32b91c72291078e2e683cb0fda072a0bdc17b1bf6078ca2987791c9505ee0f1835f03ce0d5470c823d1bf6001c6ea817b1ade08cc01686550cae391c705888510024554948435580260d7c0f387890f0e0d5471886830c760914221435588be0d7c3c385cd07960f3c2e8835521fa0d6a1aac35f06aa50d21afc3291bf6001c6ea817b1ade08cc1e583cf1bd20d641ab87ed1c323eac1af880a888737ec0038dd502f635bc11983c5079e195432b8ffb1c8e519c1788baa86bf0d7c8c143498026079c3c48787090211dc7188e0b0d06195c31d41c1800e375423e848108ee389c7188e0b22f24e8c6c380331c7505ee6fd81c104ba05ea0e0c5cd07960704034888e83830d246fd80071baa0f142e383cf2776026c6c3803f1b660c740e082ef03662c221a4c3491bf6001c6ea83d10ba60f142e383cf044a092ca4682271b660c746f482ef2a6601b43568d87014638ec15084fd264e382a21dc03f00d6067404c43499bf60d240bd44358d0a42521a4c013086a37ec0038dd50f121e1c1e285c70f0a0f3c2e8825d069237a4113894b0872392c33f863b0caa3fec32b8e470ad252ba21cc3cb079e1d4c1ac91a2869354cc3568348886b389c21a84871c1510d6713843504ba010c23e84eb1c3110d62488e308497001c6ea84351bf6523411982271ade092c6f44435844a001c6ea84351ade08dc1148e311bd2092421bc5cd0796072a21ac1a301410d2671d8e27000e37541e885d3078a171c27d8d870542132c13e8c1a868715142b4432183de0a0a175c2eb14fa0df453c42eb87060e1c5d4428f86420a3a0a9c12b2611013e84c9310804710540af839102a5004e009804f03ba008a009c34300260bac21a843b009e008c93489d30ae2165c4ec43438026247c0eb870e85d71c3c00988e8855f15f472540218b8e1734308401b8b825032009c01b00264f6c027802327d60aba009c01b0026013c01181db0fe6013c0118343120a52ac31686370a7a1bcc8c287b50d1e18043b1843711ed006e02780230036008213ac38d22d5006e00982cb05d618b400d834904421d4c9f5827509e10d26167801285d70bac316863727d61d8a175c013009e008c16586c5009e008c316862500260b3c35582eb08721a741a44439a9561bd483442eb809e008c0eb893e8043076c359401380360bac0098443012e008424493a9087111ce7498229046e3f5a221c2eb009e008c16681db11b64e1446f4439809e14fa175d3eb009e008c17593db03ae167c499434983ae2432175c023055f16a41a44275872a057c1ae41d383421642010c021055e074a010c1d30042013c0118439086a0bac7cc86c103b6013c0118523120a4b5c46f82cd08fd074e221804f0046008413a82eb03a6076c30088ed27b6167221bc75920c10086027802308e614c4239862d0c4a1d04357874104ba10d42838633205610dc81f84731d8a11ec01046338c664f043a0c6330c4a1b8c2838473086e10d481f902b20a611e4010c9f112ba004c01080d12401141e239844312ba27c43658a0688e710d4a098435086e11cc25644f79e2a03b47624275809e008c27b85c70f0a18cc31286e10e8209d227bc5cd09ee1e1402786330c4a1b8428383c50b9a0f2c2e3801b087210d4010875509fa54ec06f853f2752072c0de819d059a52623aac04f0a791b9e20586fb01b249c2283c6e70f0a013c3da94ab086e367470c85071c851b9e31686250036008406f82cd0d5513de1e581cc84eb18cc3c286250dce171c13a84f71c391cb688984d68993132478e470f809e008a362c1d712251ace0eb88d28a6314b429889f08c9b41bc3ba90828a0b141432690710ee64022326c76f0efa4062282d01721061ddc83744f78c9a296c4b786cb144d11fe3168625086e006c009843508fd13c63ad89ae88ff1aaca0543e5a4a6500a157c437086a0aba175c6330c4a10e421a953b09ee13e42fb86e0855f12b43168625086e10d423f84aa84eb10e421a851509ea0d0a0e9c5f921dd008e05b81d313be09d449c83e527b628bc31986250046006c0098021149e0abc50b852f05d6295435986df0a0a13c2175c1d313be09d449c83e527b60fbc01085fb26ca4f9c41f92ca855f293c0e989df04ea24e41f293db07de189400988a325a61fcc2fc80b3133620fc4b3820707be0bac52a87a50d8220dc4bf82cd08520aba175ca4f03a6277c13a89390fe6259c1f293db145e4b4c4cd8735114602cc996950712a2) (ReplayFast.packedGroup 6 0x1fb41ab8d55065a2e9a03dc0350f0a1ed402b86930476001c04f826101022f443c28bd3006a1e242e685c70c1a12ec5e486c700f61b7c32d941c8103001c08c80811b8904660038235045e370a07bcf6f0b19027e02b823b000e0f142e38785079e174404f843708760c7407b9406822b1e1c2e387850ba21d2437486610ad503de37492090ad5027e11d941d00ad020611a822b1bad015e040871700ad021e043809f18021b1c603409f8d9a1b246534087995230243658cb880af020411d8057010e1ac204ecd6b000e355c6ad83cb079e35641ac8227273d021e6ad80070f0e0f141e58785079e09140438d692ab6431418e867f0d02453c1ac945901ed021e3bf8d5a80af020411d86b1048a08940038087013e015c04e8dd0813f001c6e18dc507a20f2c1e78493091a120c0148dc71b922354168865702320ef46c482c71b9e0d646e982a7065e25c204ec0071b8601646e285d30b9a171c2e891751b8e195c04e9193022a0bcc6e9409d800e370c6e283cb079e04641de83591ba60cbc4d34087810208ec3588245044a00b404f8057010e04640c0809d1bf205ec6f3409d810e1a043bc809c830337dc6f28e4524fe46d494f411987960f3c3f6835728a502760168df71bae016404e87d910990276009864f0f121e1c3c28a0122a6496c8d08deb04ee195c04e863b1be6280c3648a08810f00b42e683cb079e04646f68dd7284e065c0e581cd03c2021c2ba85770fae47ac6fc93df28a5046601681191c2a376c0bdc8850ff649fa08cc02d00b6460c3ec87d722a64694442927b1bca0bcc7224057810200d411d8785218a1edc02b82cd20ed027e040809f28b21a648bc848301da35e204fc0810d02185c193848d01ce363a04ec6530dc1020600980071b9a08ec6f887890f0e0f2c1e7809d1ac608cc016809f04c2377c02c8119286e05ec7178359065e02044a4880722a6221471681810c761a1c71586f3290106063c28bbf000e3734016863d0cb6468471486c9177905ee3c383cb079e1fb434583570ec9046611d809d013e377c00382611be237346b1823307960f3c21c8e2f02321fb46dd83572591046611d8df1013a027c6ef80071b9a358c1198261087238bc08c8515224a2f4208cc7892276070204fc5cd0796072c6f8809f0fda44a204fc07703ce001c6e68d63005a37c411987851c1e016ca1b809f02f2021c3ec8a0122a62214716817b1c02194408c929882f7001c3c383c50f0a0f3c8a78661063a1d2204fcdf1286e358c04f80071b9a37c41e283cf02f6453c18f8e2d05e2066c55d417b800e37346f883c5079e0c749d78da8813f004c6b18e0f00b6001c6e682330b9a0f2c70083e5031e36a407e80ed1afa011401280a50399027611d817b013a06440038dcd1be2377c113919d001e00fc0218da91c023e743fc8705234a027ca3791290aea1fb470784770cf5027e6f880071b9a377c11383cb079e0ca41ac8fab0fda383a04ec17b000e373411d8df1078a0f2c1e78dbb03020ba418f831d229e00fc700809d0ca200ec1ab8ddf044e018c0fa87f90e0a020404f8e2f2502383a0c0cdbb02f6001c6e6823b1be2060417882ef1c5a36a48a7803f1c0202746ef8099000e37340378e0f08ee220204ec243013906060bd823b0302064612180a0830336ec6f883cb079e0d5c6ef832d03022ada0bdc23b02f6386c0038dcd1be20f142e683cb0b8e0f3c21b819d063a36a40de860d05de181464f8b49032206cc3f68d7d1c5e54cc6ef8359065e32220bdc0071b9a37c41e283cf04920b440378e2b049605ec18f831d025e453c0ce8f51013638046dd8ddf044a194401d867518963182125c0071b9a37c42e683cb05de39046d4417b878a171c2e88437033a36a40de817b1c0215ac2aa86f3195d092670780071b9a37c41e285c7079e174421b819d063a36a40de82ef02f638042b584770aaa32720bdcda9000e37341e883c500864e8c0bd8e2909ce35f415081b304fa2c7211dc187006907fe0038231046e370a0f1c49524a1070670d8e2b0a02383a0bdc5c70ba2476a08cc1f50aa24f5a032c6fb0de631e201ac0071baa078c70c81ff1c6200d41258db300ca382c32884770476210c8d281191bd2019c33d927b0aea08f4725411982f6078c70c81ff1c6200d41258db3000e37540328e0b0ca211dc11d8843234a07046b785550ba2171c2b5824904a604646e082af1a2d07060038dd504523ea46f493a51c95019600981e31c3207fc7188035044a05ec32b924f1c9619dc1258db3000e37543c487870b9a17442c58577038201944fb88530c7648e43418de90452019c6b780430c3637041988826838307fc7188035044a078c70c848308fa35bc19d8e26806b07fc71881e302f617342e8803528a6476411e403583c617342e8858b1c960d2c01a81ff1c62078c70c817b0382370472583cb079e120c1a48d6f1bd20d8412f83311771070601a81ff1c62078c70c817b049237a43ad8fab100e454c24181c11add0d2e0ff8e310aea36fc11ec7870cfe1d8a01ac1ff1c6200d411e8e430cfa15d43c38668847b08f43798bd0847b07fc718825b02f500d60ff8e3103c638640bd823d006a390c339806510ae20341298de900ce235a129c5cd0ba2094a032c67b08c637a403282491b8100d6009823d03fe38c40f18e1902f6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xbe017820e8ae3003c00581768a87120c2a1436986d24b8a12ac03f04a90bce2b882f284eb103413a43438bd20d0a111c3f704450cee12e833a8daf194ca3941f78ca207da0c8c3c90321138e1a58b5884a7138c12942938dae0a4a3b7c0071b851dae0038dc88ed3001c6e7475f800e355a3abc0071b991d560038dd28e7f001c6ea417d86d605f2387d49b21e1085e20382168dd7001c95e468f8816518a342c40b21610c36003830c8cf70d8c724419187a2064233bc5490ad518ce172815923f918b638793870c5a1acc31992bf13aa05244d1836586d60d92330c7852b5118ee0a4836585ba478a067c7b70103020431d8571019e4dfc98e40cf8102033c1b289db0c7615c4360859d93c214d420b859c86cb18ec2b880810d0a077420b841526ca265c4bd89b107ae0d94455867b107518ee06780810c5b1e7c0ee937c8b3b25cc96b89e0810302042b884170b3a18b431d81d9120118ee040872f0c720ff43178571082a1d94316859d0dd618d437f84190c76237433b86f5202256d4a5c83a48c770764316459d8c5a106404083fd0ae2167420b92cb05a918b6040857107fa18b43d9863b26ce42242ce898b139e1cd431a862f0c724afc20b89a30eca1bfc2c7907c8c7718b43d980810ae218d4317863911ca105420b89a30eca1bfc2c7875b06ee40441d294bb05a918b604080cf0ae2105cad7459d8c4e18e49b388148b1f278437a8972819f1e1431d40818bfe033c2f6878503d207ac0f2860f0f66163c1fd82a107a61b0404083ff03aa536c4f0458f8f66033c3c282d5082e44141ea83f72b2618cc2ff862d0b1e2784472891b12b61bcc86481fb0172268c3ad8f2a8b1f075446790c902c21adc33040cf8f0a00440f481eb003e03342c780cf07f61ecc39f851509760f4c20b84150c5a1a3c2ce88e48d1f1a3c0ea893b0e831a6ca98473f8b1e004400f80cf019a1b742f6873f0c1a172c3038fb88e7f17fc008801f019e139c306473b9d1208ac75c47198bda474a040c6c1123624ec04093050dba1464492470f8d66262a356c39b0d591bae1c3837111c11b160b995bc8d6f0df41b889888d67075404046af803e5032356c1eb03ca1aba33bc75b11c11986454892e8103020446784190c59164e1158d5881032504356891706e2020449783dd115111fe2308f10810305844a086ad08fe24d42ed8661122e164c3948731125604cc317867705fa02040d345938bb60dc4200930688ff25043178627003218e42fe847f0bbe178c2c9892b124a1d24099854525d254248a4447f8bfa1ab448b83711282100431786270c72198423f87470eca496223fc47f0dd624aa330c6ad122e0dc44a08401122a198498345938bfa175c2ef892b25d20d0c2c992348d5f0c740998c0a8d5b1ab49c8892e8d5b4afc2cf89348d331d2c2f48fd88d1f075448b468583b2077447d467ba9a625ea33bc62f0c721d942c846738bf61c62336c75b137919a625282fc8aab155452b86cb1445155636686c9143914c62aa87330a61198639989408c9f26743998a568c7710441f891048c6f06340cb81991cc9060e0c681970306397a319c5ff0032007c8eb81cb082e037a312c62d0c4a2392316c1d903a2246a312c1d5119d186e31a86270dc2079448a893b08aa243c0f78fb48c2f17ac96e46118292478a2cec97313c218d43178019003e17ac8e980df0e0214dc9c480d90dee27048a48f4113a911564a086c9121d10fe22a843e8b2718bc00c91668b1f004400f80cd242e553a2bec5370c2515c63c283fd22090346008801f019a4b34068455593421cd451b45318e622642283c9470172242a27dc51925bd13ce3a1876a89e31a047d144eb8ef21dc480544cb8a863a9a244c0150016033a23fc13325c911ee2d084ba88c7105c90243bd8a3e1184288434b877a33141a581dd19cd110e3f982d48873105c02c434b877a331421c83bd198a4d9c64583d70bde26dc1be85ff0c1e1edc179841718a60d2c455443983b22b4221bc3d9115110d632a8cf2877b26dc1de83e587de17bc15f835f03790ef61de8ce6831f0734a4d818e877b0ef40ed8ad0877b0fbc84493eb19be165c671435fa7de0cc49f643558ada4eb42b4434ba9a620ea02cc5ff240a004c0e5402d805a08a402c93bd04210d26048808b00490cc6052804500250cbe0e683bf037d0bce2f685ff07fa06f415f9395240a072c052801285b701d423642af8d6e1a1c04e42a79cba3d1a138c5fd1f15012602484f308ba19843d242538d7202a426140138026164a126c01325f5092e0098eda8493004c39d414b8026052a121c013196108ee009943883c7004c95341e180263daa0e0c01305b5066e00994308323004c138418f80264f920c0c013260105c6009817082f7004c861414d8026434208cc0132399027e009873e813b004c31d402580260092040c06f029901ee0038df91ba60bc47224057a1a62b540e88b5a80a7001c2ba85770af2374c1268db4806b00d402b823b00a601863c385cd0ba243f4a034053a28a00d602b8693047600d400383d1078a0f3c040809f04c201ec0f1811902f6027424a8d571ad2122c6ae8661229e014c030831d1aa635946a782a105de09f45c8417b892a356a08cc4951ab1027600383cf078a1ca418f869304c202041e584951aae0bc4240809d1abe) (ReplayFast.packedGroup 6 0x8ec2ff874b125914c6313853110c6193a313c3b30c4e22cc430864f8bc2191e11d893c8c4f08ec2ff874b249224b22dfc5090a1a27a42df8fad123916fe286842d086610c40d785e710e2216431389cb0a3616fa313c5ff0bd618322f0c42f08621bccac1438b885a10c4297838a8b7f02ec26845098c7217fc219842f0862278c37985250a121f44464910b217a42ac3a989a507fe0ee43ac82f30b7e275c48e85e102e6189a286c5150a6e142c28686398f66191a286c42f0862272c4f186f30a12218c3e888c90a1a179448e82f307fe42aa286c85b085a10c429884d1035e02cc397891c8a1710b421784310a1627a44e5863913c5142e219842f0862142c5128a1f04761bcc4938509035e179c8e4450b885a10bc21893ed0a1a035c2f280bb09a22164430850a8c73178c36386f3099e47e4284450d84761434379893c8a1b10b4217843104764fb44a1893d01ae178c363850d23f2133a2bfc433085e1d642bf46358de61494938462faa8a1bcc95c462da29a1342313d25913a1189621984310bbe21c4a72461b8bd644322cec5e70bc6249a2c7c6c727690e2e363838a8aab1804974440787d646ea017c651091a00ba154c407055114c621884331065141e2f687a48a0b17fc0f181ca890b0f6420d44738bb621a222ac3fd202510e676e9011045a3f721f2c26f01610de6026845a8287009409e8143017e1e9a1afc04b2ad10d6613482c686930f1c8844331a156149489142b18cb61ae404e401180220cc2157c0110691093600882ae8497004421c405980220162124c01106bd063e008818e847700441f240138022004a0f5c011049907a6008824883cf00441bc41e5802208ea0f1c01103c5078600881e0838300440e0419b8022066a0b8c01102e105ee008817a829b00440a641818022060204fc011013d0276008809c804b0044012414b8b82072a068c40b2165033e2f7923481034354720832280f70994a67404f9d0a3f1c7ca82291d49007e2398e931f0e08c47d84019a756013c45940118102189c31c801f14ae00444f081dd03aa0764525893b12024d9c95f899d0c9e1d244db86b708021ad49838a310bc618640968a1d05fa139c90d40118102007c52b80191496004449d81d10bfe4fbc48090c902c226dc51f904d118a426c43a864f07d61ab2008c01f0102006452583ef00f624042089105019e4fd400883991815033e3138639133a1d2432783831bee10a4723407ba7b628c42cc93eb147d00660eb81db127624049f593db147e165c518401192a64fd45188a570c4e004400c863926ce240404b8411010644143a387311ad1007e0678081003e18d4317807b01a2261437f86f513ce189c31c81dd03b22944359890726ce0fe4844874f0f6e14c483f40d193ce18d431781e703d2105c37e86f32a8a0b1c46480d70fa213ec51187f30d6501ee0678081003e279c16c82d512da330c4f384050a4a4c14aa281dd03b215544668a510d66241c0a587d326ce1adc20d401f819e020431a862f03ce007c528807b12ae0344169840f0dfa1bcc0eb894107de1f5c3cf40d18102033c03d895707da0b2c4c284110fae1f3203dc081019e007c52882cf082218bc31381e70c7207ac0eb81db1282241c1f780d1073e4fac9ed93df220a1d3c4d08a450eda26f43b0807a803f104404080cf003e0b344c282cf12da09944c2840b0dea079c0f593ed01ae533c85688c9295a1eac4de875307260d6200fc0cf010218bc0088639003e07944a081d1120e4fac20893ed257e29144de824b05960b044b680cd01721db43b086f31e55092e04089bd12ae18bc0f38639130a0b4c10583ed220a1d8c3368de683cb033c1f782c503ca10441698081130a255c0f5873f24e507961f785ef003e103c1659105283200d42e685ef2219033e04081e50f6e033c0f280810c6a18bc313863903d60ac4359862508aa105c37e862d0de6390c12544558c6a18bc38089730032007c2c780df26150ac604081e5019e18d431383f90fe61b7c33580b703ba02dc4e486c71c76167488240cf8562033c33580cf03ca02dc2ed853503ba256c1f386c923fd033e0f280ce8563079416a80810c4e18d4370862f0022006400f80cd05621efc359895b12361b2405c90e7117618943f0889d082e48149c380d7211e1494a1180f51e1e3c5438a89c9090a12ea158c6b30c4e18d4370895b12361b2405c8f2883cb0204158842703ca0fb41f786270c6a1b84008801f019a006406f9207016e19c40eb845483cb0ac41f683ef07d6109c21183bf01020b3431a86270dc2004400f80cd03ce07942838fdb0c361b2431786270c72075c0e880b711b207ec35587490a09141e4a385070d923ca2158c411220a173415886ae8faf10a43eb473f8f9a10a439f42b18102189c31a82cb0dc210440f391050b9a1f6415894c905821bcc3b442b18b9a0b2c166894729921b2416082b08fb30204313863505961b8416684290e7e38ec36489468e7f18bc31381e71bd21cfc11586ab1c611f5e0f38011220a17346f4873f039608a44078d6e8f9b18d431781e70dfe1bd43cfd1050ed31da46fa82271bc503461fa812b01a24d1a3cec4170cc11e462b9910e8efb17dc3d2435186a20d341e9477780f2423a320c64103951b8e31886e28eeb125c193477387fa42ba107c3950ecd)) (q (ReplayFast.packedGroup 6 0x335466d8737050916ae3ad837126bd156e15d835c8a2f0b7ca92451386ea082c2688fc48a0b0b7c74644d1a696087403b924a8867105c23181cb02ae066a15fc5ef057e06f402284150a0a0294902442fa6c60044397438b90721762197c6fb0a2e4ada09bd363023a1cbc9ca862d01820782092c0d72711046e09281d7023604dc4ee81d502490ac63ad90ce826f046c092813703a223f209bc11b0866046c52687590bc221948854125826e046c49b842f065e04943c285fb07fa095c98e838b10fa422439c899911fa0e0c2d285b7147227f42a286010dbe175415884650aaa3fd40b983a487170cbc08d8137126e049412b931d0cb628b42d8859911fa28e49b293910e9a55e438f9232824b046c09b8a53024a28b42d887310b32177c47e8a39270e13449c883ff13ba26cc1b89306824b04dc08d8a53126e049451c87590b4a23f484484d1025a0f041df83f907ea18644ee926312ca2664987838b0e66231450c909b263d049609b811b065e24dc300855b031e277439f88fd0b6e0e1c4fe873f0c02063c2a285f527ea04949c886ff0ad60e949049018865f04dc08d851314a624dc2d58a2d0b62166447e8a3926c605843008129023a0cba2d5c11b026e24dc2898a5307fa422447e85a50b6e28e421689fc8ab704dc08d87530eb656f40b989b28a2704dc08d89370f161ee426888fd0b62169451686b71471134609b811b126e4f6c516859908674fac51c44318822180435c84ae865f0cbc0e4438b8376030406381e10c5d0cbe08d842f0862035c0cd8512839f18040b881ce826f04dc19781dd12390cbe09b832f27d6167c498432f826e16d44684137865e04dc1c543b989ce1672063c0c1018e009219ac6550ca61dca197c32f077210cc2da8909066a1ea42a293f5241248ca219d3190b6a16cc19783b911d610b6092936287730ee42da859f263223d21dcc59f148d0e2e2cf83b8865f04dc2cf832f14260e2c0ed81dd11ea275c9ed92d314524b1c4ca438b8bb610b421988b910d60e2c06380c103b6077447a89d727b64b4c3238a29132a042c39b855a8717228c37e432f8c0a176c21684310716258419788bb10ba1344059908d0bea0ee62d48a28865f18141c5896107f2176c2168431065e1344059908d037217d451485ab258e23d40958994865f176c219843110b2217484c887127ba0ee43c787710f5904de09b832f0e7f42241df9386865f16a41974701814a069ca24803d00490cbe09b81dd27d6274209bc5b50e0104963008545024a04dc197939702e200942338554865f18042a285f5039207341978171079643e238cc26501a10e2e366838a8e0318040ee88e7031e16a447946ff8bea428237ec1dd13ad144e289897c8dc31f44464927c8dbf180425784110e5e4d8c35cc01103951ade300818e8d5b15340b58123247d144e37d927d10ca144a327c1e1038d191e0f0814a8c5f51240e3462d882e066c0e3444588220fbc98e929525da111416983d301fe066a312c7bb016d063e1f78411031d16761fe85fb009219cc026929b08ba19743b9457f83c64f620a5c41102964932284c0d727d9046e2ce862502364fb49f7823b01ae0524498857f10de1f4408d89310a12248421894428c4b046c3178509138616844eb459d8c5e14242ce86250b42270a312c59d035e4fbc0a486250bce17fc28485d70b42282a2cec11b0b3a4afc4d686b71481167608d859c8c4b10cc218886d0afd16760e888f4899f12f404e438b885a10c42f1930309ad046e31285090bfa046c2f792fc823718942fe862f0a1210b421984310b3a046c48e89c3139606bc29480bb0c59046e2fe86250bae046c0e8864f07164fac484438b87164fac477411b8bfa18942ce85091242249c49e811b0d821b1c9a08942823714a42168431099e216c44d811a8baf17b43d9860e8b3b175c307862f0b3a1ecc48e85e5139516762ce89430bca2892312c6470d5a18bc312939127d61adc48c81d111c5189648e81d111ce4e1c1ff86248d5b17f42f5860d0c8e145411d86ac8d6f102431246ad8c5e4e444d285090e82270a323c62f13c6191c327c1d127d6240a317c62f03b21ab4481462f8c5e142432789ef0d6b17fc0fcc5eb03f21832359c17b004a11442b5462f8a3a18ba357c0350ba918be21784310c5d1ab62848a050a3e10c42ff90c913721b9c4c0841708c64e1c06b8a412886219482646718b1a19b634583268c9f17fc32785090f821d2a125c3f921da02fc0de80c50495193e33685ad0a12193c28484310b3227e40ea93871242105c7d689750a2a1b9a336c50913e610c429486e712f216dc2d0841711e64e1c514464f8b5a16c4475437d8e660df42f193068b7f010c03780988a6348d490186128a13142421885310a2a14dc2df8a1f03aa24f43278a5905e6105c37389808c9f075449e85ff08621b9ca11898112d2105c23181cb0c4f17bc1fc90ed002206f22dfc509080a1892298c5310b7e1c647d689428c4b42ac43285e08a6314c42f491d28a6314c428483dd0b7e18947d6892d11a24eac9c392bf117e105c48c87d312220dc445546259f5a24c42cc892c8b7f0754284453183b21422286c51924e11426284850b8bfe186a284c5090a1a16fc2988a2514b214bc28545318a6206bc1f486250bfe1d2c30d8a11071628ca298c5310bbe) (q (ReplayFast.packedGroup 6 0x1ca41be44518bb20a14172807b0562009c2f593ef0bfe0b2c9f680db03c2055c43b8525091e491c359817b08a20df40fc872910ea22ec44e80d7059a10a426981ad0d3e00f438a86c12881123e14282b105ca17642ff80270c36149403d93ef05320b2c20781fb27da036c16682b50d62123a269d213172d123e2ff861b006a17ac9f781e102ae4fb406b92bf27d207e48e9842708520f4c247852b05ce21d439288bb0baa1f8426c855901ea02e42d68c2a891f035c170812f09b206b42ac804101021ca443a88bb0fc203d405c81b3101e1a6c7af40278bb20a14172807b05624fbc9f680db03c2009c95f840f036205e40fd85e101a61b9441a81b10fda035c15183e90fb24ed47948001117610a416082bb10021f847818f231df24fcc29784d301ea1bbc24790e88bc30b9416582b1850a1d3c03d85d90bfe4afc15885e103f20194292911b0e823032158c5d9050a0b943a785ff0c3600d49f78149257e4fb4208807b07da0b3c41f88390a5621d44598829101631e46718cb308160ac241cd2bf0bfe17aca0680ad015655ac2ea480b8a5621d445988bb213220a444e8839189e3104405911690731bd441c94ad21f614cc665483f859e17fc30d85eb27da10441cd883f219653e4a23483f87da1044a0680ad01560b841e9483997be2ee48d7911329591d3e17282850bb210449f692bf03f61d3c63c8d3119c642e43ad8c31059e4d2c5f4837504163f8441bc4291f891d3e14282e5082217640fd92bf0e9e1b943ec8001101652f4400474f850a0b942ec807b27da035c95f83e9059e1d3c03291e918d233544008833841651e23a7cba10f562f5a03dc28505ca01ec11d93ed01ae2e1c90982cb165101ee14285d905ca08ec9f692bf166e2e1c06b8b550dea3efca5688c7119220ac856821700f62c4c1678b288dfb1bf459b42e58e9e0754172437d88a20bf2172c74f0bb20a141be82e507ba17fc20b92bf039a072c20280db03c206ec2d58b548e9f1764142837d0e9e20cc5b085ff082e4afc0e681cb1982036c0f0900d118a426c43a90f7235e1ca4649887b1a0120ce3a7828506fa1fcc60b88331a151d3e67c874f16c21e7c685474f99f21764142874f1a1520d661894231a6120ce3f292128e9f4d9c64983e30bde178c363933f11762174a1191b30e9e305a172d2bf05ca34c45ba8cd526ce092c2008ca30fb2437a172d2bf28460b942008b5504963032172c3dd257e0b945c38b55267e0dc487a42e5a6ce092c1728c028f3f0fa42f386c728424cfa37ec6b916e9196e1df943c8b674e1435c86fd182d0df614285d906fa16cc0ea8b37170e1bd495f87b70ece3efc88e45b3850a176462d8d0b0dea4afc66087b70ece44fa1bec7b70cd60a12172c37d184d0a1634482e5083216cc0eb82850cb51ade09881a88cb70b2c5c38b290c4b1bcc32d452b8e661cc465542858bb20b9420c85b310224f6c20782cb106251f429583b708120a12172c62503ba1adc17285d88d6f20cc3cf81d5170a1adc63b483383ba1e7a3d1c3f90f4520c61f788328a5714aca118d310fb2536a295cc31184e1bcc29542e59a12075c5b08831182e508c67c81bb25a6324c2398cc102be16a43168d0105ca498a418d0db1a6d16ce3cf85b30d1118168739221115d16ce0eb860508222cdc2ed85d9170e1ed4854934d0b662312302c6050bb24f6c41885a918e120c69c28830906743243fd938a906316a4615482fa4ca209e1cf82d2902b031c45146058fe6181429e87b50e060194831479f98b61e7c68481d716c21d1e3a38c5a902317e445181bb249a030408e81e10c59203e3ad8c0c901b03e427e480b8eb651c2400c75b19a91fee2e094168fdb1fb405e80bb16511fb661380b916e91f9e29a94508fb31b1c3648c268c4f04a406293fc8bb3176431387d915fd1f9606b84628fb3076468681d104762e223e6c0a11c49189e2ec87cd0c4e1f6457681d514de1fcc54d9385155e118c06b921315f91f660ea8a6f28462a6c12587d78d722aba125c5ef0495046e448811a8f9b0764313411b823621ca3d4c0d70292475a313c5d90c4e2b6c3d48afd047629bc165911f15351ea631385d915b62abc57e87cd0f5229bc2ff840b0dea1f5c9178af5235e535c45947d795c61a6c19847cd955e2bb49f680d70f551ea635c8aed0fe64e1454d46278c4e1ea40e885d90f9a17642f58b870bfe4fb49f780d70a4a1bcc45a8b2905960fb4292807108222cdca06943d25ae02b40558b630d82479c27e8007059e101c07c47cd970e2dd43e0d3ed01ae1bcc25c84fb0c6a218c1d694448f571bd4363852f23161c441d883ad214d1ea631381d116c11e9e25185688e9f02cc84646278bb21d3c11d8d0b0476118c2ff84170396189ca978c168e9f176411d8c5b04761d3c3cfd385182d1db61fa82be8e9f08ec3a3c7f30d7233e22ecc5d90e8e1d2657d81d91a111d1e2ec86ff83b6077456d46fd8fe633e2370c19b2a1d17662ec86888d6f1adc3f98d2f0d731b8410f46b7a70a30ba30ccafb03a22e122ecc6190bb2076c57e86f305962a6c32dc3e7241d191e451887923c203040f1862c8c5f50543b146198bb2076c557840b03ae29bc2918afd0dea4b5c29586c915da1fcc54d46058a6a14b469845e198624e1463c45d983b62bfa2d9d09b19062d1a142cc0d190e) (ReplayFast.packedGroup 6 0x4d40dc908d0096171c15083d310360cf20a1c451028e180436f8411039605ac25793eb0c06050c371859482871044a4d83f901be50f4006814327f91b8e3008411039605aca4d8135023250f443f93fd0b8e0c3a2cac7b524c90c9635c8af2816302fc05885c52119051e22881dd028e076c3f98ad70d722a9a129c6b915ad054e03a8024828f4e2406b9387078e0584228873f272218040ee81530dc60c949c493910e7e180430181470f721cbc40c91f2828f094c0a34325a70e0f1c3d1938902c21cfc1fc93910c020c920a9c1dd0c06054c3de839d04a60774390870108e616a4683415382a6180c2ca41478dd2051c390c5a9197d051e0a387018b5232422cac7f30f7a094c37485950e02051e90f81468e0331246628cbd0f56331a2cacc8f192e32643d58c3a864b0e8c356936521ae04ac9a385c3017e009403a859529da0a5419246e38d5a04ac380934684a717ec397931d04ae094c36d92b482a70fe40a9445188a2105c9c386030596461a228c451059e07748ea81d72712035c9c383ff02c218045b281d703ba16a45af92e908be230a30ccf6f24b1176637d8f0b24f9114622891d52712035c585939103ba075c5a78b3305531d6c8068375118e232441590ad17ea0eec1544451a72218049f58411039605240eb81db14ba2984532875b08a240322d9cf0b2151111601382e50f661b8c2228d470bb2186467083952716057c3a385b305760b341ae872117cd18666a385b3059a2f9c3a391428bb30b9401387b3088a03fc30c44458dc6009c17280ff088a075c5948b870a6a17641ca938b02be4e1459b82cd05762c4c1ae87218d3a42022eccb870a6a0fc45aa8fbf201a231c46487cf113a16a45be85f3270a2cdc16685d91625111607f84448dc70b94165802705ca1ecc07f86e31a8e31dc37a840b059e52845f346e3859e075c5c38b3716261bd48548535224d11160eb81db14dd0cfea0c80a7026f0f4c9bd833d0ee6188c37140ff804e17ec17283f104761044926887f272a1d1c19f9089050a03fc09b82b103820b34316953f0a7a16743b3819f033a4e343588ffc81ff0cfc172823b004e17ec208924d0e8e21fc032870301fe005405280c1292614f40ce87e481ff009c1729395067e03fc20883f1050a078401292ef05a503fe17280270f0a17ec208924d272a0fc419f82852112435c43f80bf25da078407f924b08524b2c9398073271e212c3909188867f009c17293950bf621fc926841107e21e1419f80c10e924a54215954d088a0e9c0f1924a8e930b9411d80270f0a17ec208924d272a21fc19f80c10e9e0fc43c193f523c205343eb819b0c5a4e0c03580770fb21d223f2cf4301ce3b1a3ecd12d067a0adc1e947498ece1d243a38429059a1f645f38ce10eb610e23ecc1db25262b348a18a848faf16cc0ed8a9b270a2aba3c1c2e5047611523a4c74903b61bcc6a347498de62bf222ace7b1a762bea19fc74f004e1e142fd82e5082221fc11d83f108aa506485f953f2496029c0bb83d3080e0d4419f8749059a0b1ca8f882d225646a47128be703b62a123a4c74903b634bc617881f18ed1d3e172823b004e1fcc29e92ed04760b2c3f9874700ca1c0c3a4842903323fe207fc02501fa03fca4982690cc11d1e29185251a8d1d067df8f2e85cb0b943eb874f257e1d1c2ff87830c361f640ea8b8716aa1d045b547d98fae1d3c17285ff0e8e1e0c30d92bf1a16330467787418a4a1d023c1c74f0f0607545c38b2926d62dd23ebc02705ca1d1c38a82d48e8f0b942ff87470e9e4afc3eb81d5170e2d5420085250fb2186c3a08b6a8fb32e1c5ba84b90d7218d43f28b368faf4afc2ff8d0b198214943c1861b0e8233ba3c1cd0b0a4a4afc6608cf90972102431a86e701ae118c62d474f8e9e07540ec8a6e8e9f2d840e88ada8e8f009c17287f30e5e02fc3a381d925964bb438a93630bfe17b43c287950e9222dc08e84c3232e175498c854e8e931f5c57647478e2a1d1a391c537089212b238ac41705e517661ba87148b671d3c61742e5804e17642d98d091a8e0b943918c2f0e9204dc3a7d38518ed1d2669787e7262d1c8e3f982b11a5e1ae463b4641818a00922d9c5d9004e07740eb8d0b16c214d42d98c5b056204dc3208c1719f2232437986cb223119060e086408e2b1a7497894c70f051bfe37b92188ddf1c8c082854e8c8342f466045e18db61b5404e45d98dfe1d222d3c1db15b514ae37b84fa89a71d6c660448f8eb6338a1bec75b17710b960ee81d517090ac620b826907f21e8c142862d03360784a5181cc850b055c08e8640804f0a1401382b1186617646a585ff257e339420485252a62536c34d86cb1a42186c6994285804e352417280270bb20ac46198d491a964e1463d8535050a204469988310de61b2c672840922410ac61be82cb004e352c2ec82b106fa31ec9f792bf059e05246728beb295a1d6c228c20b06ea51b4463437d804e3434158837d03aa092c5c4437d804e343463d837d03aa2e221bec7f30d7234ca158c0271a920ac43f982e583ae2e22142c02705090ac601382850596009c69986b918f50a166a481dd1a1906d631190e480f717ac30385370d5d009e2ec82e5050a4fbc15893ed01b6078495f807b07d2179c01382cb08a2338c618900d017223143f8909b036a46bc2d3810b1a7a)))) (q (q (ReplayFast.packedGroup 6 0x1fcc9c28a9289830fac0ed886f098204d4393938514bd21be43293f51cf51f1626087278bf2493421881be820b1c9c09381050f8921962da859f14dd217e2da91ec90ab167c2d48b7c891f1d64247483d8b3e0b9241dc5b923e11f6e567876115f50f7e16e83df107a1f6c41191e48d6717c435947db907620f43ed909b2a190bfe963873702260bfa27cc38305f505660ac9588899f13e48b7844f099d207e1e0925682130f0408447d59d3a06247a947c18f821f5411782391d1d1f567e9822d1d9d1ee63ea87b9116d1f56243849109263aaa3e0d0011d3a08c47e047a99d86120475b475d809a1162396c0fd237111560bc8454827b002c09e46d984ca1a12339c1e526c5179630086728a3308c474f450f871a0b7c7fd86ab276219fc13a417d82fa1eb2286c6f30e3111562d2845489ab005c0058fb683d31b640f4404787fa17ec9948046890b19c49c44403a71e4a2210bc6f5042e52b21ffc40520e50db61f082f90e6a1f5208fc11f025e009210ac8b9042a4fb406b83ff27220db45788acb08062bcc9098a9705960b3c55582a915010db61ff840304764e4426a84850f820b2c1b64485890a222a26ad3ed01ae4e44582887b15a51216ac6885521462a92201c5fd0bad0ffe31c802707fe2bc4579823b14d60fa420885ff27da4fbca4d80d70eb2487437992132216425c54b88c50d820fb484d82cb23ce43dca068007157a02ac3ff8b6287ff18e41ff8b05113e0db21ffc6390f824fb406b88cf1112442c43284fa86ff44bc54542738e5a4bda10ac8b9042a09cc5788ad703aa29ac12583f9057e2aac2018337159509ce45c827315be1ae43798aa708c6035c449850f08121f4456388c92722463417242739172085413981d5111e29ca139c6b906fe105c20a870311420ffc4578aa504e643b437980d70d8e475c55a864105ca15d43ae8767202252ec1d2433786e252b446687d3119242b4463882b0eb622ac1d883af299e1ea419b437f86fe48121ffc40509721bcc28642f383aa29b210ac8b9042a0bcc578836da8462a7a179c21505e62a4c4378ad685e70854179931b152d0bce1b68215842a2bc456f8a9f160a07545398715103e2aca10ac21515ae2a5c57981d514d61c541798aab07fe1054a6b84851595085610a8ae110be4da210ac51915261b2c05e8215103e2a9a10ac52f0e2a118c53380d709721bcc2f2821509a9146616a846306ff146406b840506fd121641d8371090923463b3906090df1e2c437484d8c02213245ccaef0da2234435c88b8842f232485688c71056085a468cb0115de2a74365852f017a1bcca6d8711076e0eb46b648cf8eb22bfa461c5e90ad922fe1e1826f283122e61658ab08db70fec36d86550f4922de814848d1d85132e2ac84ca916b299c56c8113157122be9b48aa685d70bac1c0922684e709cc55348a1954e0754530489f8596222a449c4b90a19223e125888b8d722aca444c6f316090c86364821324420c82441c5f30e86537a440c38d2545219e137886690fb4e548fa936290ef21dc26081db03ba2b5a260c8770982076c578887d026a2a5c36f853515e6084c36488bb059a22749788a8090fb076c43b81d714d521de0ed86010982105c0e680d710fa4e440b584b903ae508c4409395160a21dc569488194e621dc532487da72204d454f8a9110f712e443bc4090c6921ce0ee8a9290df508c5704867882646ea260c4c110ce076c5554867898204d40ed9385152d1306260886710de1b7c0ed887183ae2982437c867026a076c55a9423151921b60eb8a6290cf219c260486b83ae29d2434c6cb22ad219e25780d7065d217642e84c290bf1b1c3658aa090bb1af41e9432f88160cba18bc40926b10c1e18b8306880f103420345bf893616fa42dc06924f10a3e0bc828e90af035c068440388061004626485594c22ad42c78ab290a7551459d4851821e3242426c171039513060ee84c08ce705c40e444c1826a076c56b8aa7103e2a4a139c3711549081e2608272808f081c02580470ce52126340858a908f20044058096908748249c9480f901e1642420c1a1033e01440a3483f86121d3241cd38f0d5520d6232867f0b2120a625984ad0cae46a2408c6232269203e2a58764901b151440588010131202e021803f0ad52006035806f25d11f9e0d6929b09611f9601487d98fb23a641148fbc8fb308cc99847d7808645023e7c0290f9e08d41138fd08f9f3fdc1158fbc8f97187c94b40b184d602c2144c00707da0a2482e47b9892a122c75444f38be613ca064c3f301911d16345867f09651c063a287008f3b15142c5807924b10c4e18993f08f071a042c841e98bee07a2338c1610c0219c491946e384d21e7236ac04322d1059637180c30049056e0b2815b0f0506de36a81b70ee505d605684c282db05d40b680248f57487c64c8731192114b629a852d19f90dde1bb8bb48f071654397474f8b861f2a3a4c61f0cfe1174258474785be0d82371c6e300491c8697a880c860f001c1834641817e1902380c44f26451b8e08c91948c8303140b8414782ca051a2cac0bf0c81114626186310c521d9212bc7bd04ad10be1e4949b023105ae3008417039a072c0b5819a842f1d6c10b414782b600920a1c025055e4dba09ac601272211441fc87f30286105c13481cd0396036c2178171018a) (ReplayFast.packedGroup 6 0x2a3c0928abc831f180c29e85230f161acc01383ef059a547c20782e907c6165c165882d00520dfc2fa9325031e22fca0c94172a7e173492583d316c64a0c1a687d9058e2a249a48a8086ff2bac54c8125817a0492197c1db01ba2b7c3798521062e176c19787f307ce2a4a197c0dd15be148430183170f161eec56b853d0d8e372c8c24325862e0c943c586b311110c9606e88a1065e076c06e8324865f03743f984c0826b0b7c1f68279072a0a2495140dd862e1e2c06e813511110c969c28872862f076c18b832510d62d9c06e82cb03b621ac06e82cf1632214c5c78b3d21521bd4893432583b60cbc42a8b050d6614d41928ab5160a233c166837e864b076c19287f3270a2a82192c1db06490cbe06e90db0fe604d407f832f10ee02c406b85970e4d0cbe06e813521b63a6a18bc1db065e169c2da841110ca4e4430081cf14ca072c18b886c8b6b037416580dd026a16d444592168b6b037409a859f0df9169e19786b3115d14b603a80792495100e9ed839506ba100c965432f865e475445b80dc865f076c3979395065e2b7c29680ff0b4e04d4300816b018221cc55381710dea099442b81c88a5b0cbc2ba85b4865f4d8c397860301ba436c08e87f3026a165429680ff0dc21c0c29e832f01ce1adc42fc6fb10bd1ade763808905ad0cbe2cb832e82431adc090464787de191a43bc2cb01b9217e3798c5e8c770d9c31d46b3a7d61aca27cc73509f121560ed8ae087870f0c8ca48518af639bc7b682311ed120c69c88026904f1d647df47ed916a1d2442847c588da0a6403a81c68f4307840e44749821a04445af47418b8206fa39cc161034d0df63ac837c865f31641978cf68e4f34b41978c7482c70e440b145a790ee169a17fc3e105fd143e1f5850e8a0b105428246b387de1f122f8c3ef0e4d094e1298c42820f041c41845438d161d22282c3910a090cc6379833089bf0abc85a802489af13ac00041bb8376228c0608142899b0e040f7869d1f220cac802438ba0a640a42668f12824b1b341c584d6820304040a2411582be557a06ec1250b3e037408a93db27d6034c01384450fda0fc413c876703ae1d0208ac1250b3e0b9439f81d703ba190c42a40dd8b3e04940e784df08224fac013844507e2209c16681152496072c06e80db0b9205ec3599509034e003ca2341158be20fc43d08739295209e42088157033e150c173800d022a217c0e644df824a167c0e7860305ca4e2426f80d50a8a18040b0858d0ce201d406f94ff097e029485295a089bf151430081610b1a105c8c7867100ea036c44740d58a8a18040b0858d24b21a2c3c29161097a027ca7f93230ce2137c06a83bf0ef9223e0bd9508822b0ad408a83d2904f209c215485f82ae05742e486b28b531be40e641218c5a04840d44543882e055c0f0819b1096150a18bc14906d60b7418b4125824a217c2d4859f01fe4fac0ee8c59270a305242fc1250dc3190c45741378212105c3c293630bf607041fe941904de04da2adc15f0ab64e2a084c1bb0212055c37081e08213105c31681cb023a0a142e481088ab70e542ad485596424e14599412583ae0492429c535171d0496092888f27d6167c5be4125824a4fac42a41258b2e0b94321885316422d9459982650de6165c068812516c1214e129840510a64db44664853a4fa214a41ec2dd06ce478a0e7c85f107a073c43b82e503b647549fa81dd11ad073e8ea93f505d2094c0e782e503ba076c46bc59715b116d62da859f15b5223e0eb81dd16bd04be0978091035921c601e8e24907b217c1748253082e4e1c41e45178722145a42fc85f111e4fd41f587c51cf5217e447885f03ae219242fc2e9111e094c0b5885f10ed0f9e1f3909e90b702540d5416385be058c433811e8d1b036c06e88708ab30c645734543839a09bc8f744ff8ae651ac346859083d3187c31081e88997132c2ac854309fd025e42d952080db01b404b48d385be0fac8a586788d4b1a94353809c901f203c2c6485f8d5a075c42f46ad8a8a424a0e7c4170d5a4e040cd950f039d22262cf802690e3047c0d6425383ba094c438888911a6075c59848d383ba094c438888918764fac62093db0b2e30fa444c88f111222de09a883c9113075c4448b3289a7568c269487184a6235c45b825303b621c41f587c511a603fa46bc1db1545234e9fa8597155922de12981dd1143076c553482f8c565582313cc07194e135c65c425384a620bc31388b703ba2284167840b0eb21eb446481d7113a2d2c5848535210922de09a81d7168d189e45b882e8163189c05881e12495228645081d7167d22863f986b9191d20be469882f11ad20c639282e6905f094c45084110c060fbc41787b50f0a4d8c2fd93950e5e0b4c46c8831067d236620888a107de0a1406080c703c24bba46bc25303ae4e1458e48d5817602e460048d384a6077445cd38517fd228612988a110da22de09a88af8b3e03fa450c25303b62282455c731168922869c28a8e913f16e499e457f8afe224ea42924a90db076c43644d3815600921fac75909a5094e12981dd03ae0fd4447c411269a4fac445c59f088921be3a19539052e51521fac3f510de04d42cf8b6087eb0fd48448889026a34da444d2d307ea42249a3883b271234da437d3851641094e0eb81dd04a5130643b883c84a713040ed8a6704a6)) (q (ReplayFast.packedGroup 6 0x111405882150b2a526c2e0924d0a7a0ff42bf84290d770b2c38188cf1ff115fe208884d032a0b2c38188cf0afe3b1a1fec5250a3611ca095c0b102564f2407f438f894e010c22d42918ee60ff4148872e86b70fdc16f87950f7a0e34aa142218f0a0fdc3ff84150bfe17b416f86310c521aec35e876321ba54e42ea91070a9e0d6c3a38017071e08821e4c3c9158a1b443ed8b4b0476076464b47db8792074456243c98da21f6c5a583c903aa325a1e4c3c9195e4fac2cc8cb28fb708ec19f43c98da20f2492340dd81ba1f6a46bc0dd2b21233e06e958e842b037410a403981ba00e2465c0dd266922fe06e942a91730374a8a48b781ba529a457c0dd1919228e06e8a9c914303745fc489581ba2ac2447c0dd18fd222e06e8d4c911303745c6487781ba3142439c0dd16ad21b606e8c8890d7037466b486581ba333242bc0dd1a31215606e8d2890a7037457b483d81ba340a3fac0dd18e51f6606e8d428f7f037468f47bb81ba351a0efc0dd03bd1ec606e8adc8f57037468847a381ba33ea3c7c0dd19e11cfe06e8d0e8e4f0374602471f81ba329237fc0dd15851bf606e8cac8dc3037464a46d181ba32d235bc0dd196d1ace06e88f88d13037457d465b81ba2b3a327c0dd1601191e06e8a708c770374581462d81ba2b92313c0dd181d189606e8c368c07037461445fb81ba30622fcc0dd186917d606e8c2c8bb7037454345bb81ba2f9a2dac0dd1761169e06e8ba28b3f03745cc459781ba2eea2bcc0dd17dd15b606e8b2a8acf03745b6454381ba2dda29ac0dd169114b606e8b7e8a5703745f0452381ba2c52290c0dd17b1147606e8bec8a230374635450d81ba2ce2260c0dd18ed11ee06e8c7c88e7037469a444381ba2e2a219c0dd1a81100e06e8ce687cf037469243df81ba327a1eec0dd183d0f261e493eb0e7e325c0ea8b4a8793037465a92bf191617a48e9844501622d2c0ea8c97209a231484d80dd196a1ecc23d8ca70c4e1ae41658c4487870b2ca1943b982661d0c2b643b3831a36a21bfcdbb0af2383a1a6c06928350d2e06d81e2867f17bc86b81c0866b118428e9040865f17f430d43258f0e1e2404e432186422c1c05e8b0e864302e405d8b94862f02b42b242b181ba0b3c368426b879209ac32742a581ba0a92136c0dd04d9077606e81dd18a10ab62f793b6853703748548bf884f3095c80a90050ef241b212bc7290ee240543bf900683cf4e441d141c1816203fc024864305a9031e2fc80c7004a0f0c0df41b789660ee4258418189ce159a024c04901624fac07f415b82b62f943998bae82b71cc439a8bb2826f0374344411781ba0a6a084cc55016f1ae46754049816e01242f780b126ba03fa024c0b101fe02dc0c083f90bde1e8c3f9908921da48d42fe8049036e1e1400a80b101fe14ec261811708ce022c2a184b1066a079a05bc211016203fc12b9363023a1cbc2ca83f92112056c9c893892af201d42c840b1816e02c4084840f269a4d949b387b48213042405b9367042104269b280b7816e08ec05b85ef02121edc9f4412d8bfe10ca084c0b10e2a02de05b80b101ba0ac40848137180a3294a118cb6816f09e40e080b1025a103c08480dd016e076ea4487b503b64d8a13cc0b1059604b20e0c12d03821e2c1f787b504f1070609680b1072a0b2c16693db038203745f78c371a9a1fd437484cc843f0f8c20d93070b760f7a096c12d0f1608463df8124825b037405882b1026e4b6468840b1843e08ec058821f26ce084461d82ad188e04b400c8c3e855b084410f9367016230ec2029319187e4afc61c837107fe0b541d987f3119630f2108c21f04760842109d0ad0fa222740334211843e4d9c05892bf04220ab418b812d825a084a18bc3dd003222a41b88c84855b02c410f93670559084616a80b1043e4d9c3f982110d7232a2108c21f030217fc87680bf29360f2c00b90db0fe615d42f79367036e0842156c8b921b616646484285a92e1e3a10fc0dd0162087c12993f50b3231ca10fc0dd01620a142ba840b03ae087c9b28688843f037406c821e850b03749c590c901ae170486b87590816087e37d87b1119242b43e89219043e570c60242138bde17fc8ae865b0379077606e81dc81634b6405892bf04761d642ba876705d20a142218212850b1edc92386e90f56420a109c23b05aa4d8c08e872f263217bc3c285750bfe0ba40db80bf0423130c2ea854f0e3e4b2a0eec6b919ad03ce06e86d0816303741748575016e4dfca4486890f7a0ff49b182852b1e1c0c05880f30ece075c0ed881502ba14b47bd8579209d076e39783fd0bf60cfa079c72f02be0e5444981aa8163037405b937f0d121c0cac783fd050a4e5439793630f7a1fcc05f8595016214f40f0857f00e6100c3b381d71dba03cc83041d781ba527a033c6f701b2149437f852b0e220ab487d87130dda1444378863f0da6019c44a8210839f1d84a38418f81ba35042868c2c824b02dc06ec1dd03ae0c5c06e8125031e073c436418f83b61e2c2cf847310622992092c0dd062e0c9419781db024a1fcc0e7818f151e1894562418f824a228c05983ef10f21e2c3598027059a165c0c7834d0c8e4784316814904262a2441e834a8427084c19088b3292a29ea1a6caf906422a0a0c7c3ef10f21fcc54c8a770c8e4784548863b0c5904960c782cb039e) (q (ReplayFast.packedGroup 6 0x644999922906561fac3f18f27024a109c4168073027206942fc8443079202e40dc811308663e9ca9b88b8834b4ccc79381390fc61fac19581ed034a1b2445f856d0e4e3e9c2fa82ff0e6e1e3408982391eb906969998f2702720cac0d286250e4e1e942f992d10be906969998f2702721f8c3f5832b24521b2c0d286b7117222247d380b90fb2044c0dcceeb1dd208e472641a58efa1e9438f85f310aa1cd426641398a3a167c36586c90a421df42bc4073859606443f1832b24524ccc0dc851d024a0b2c0c892292666109c3f587e300e6069419581b91e4e073c2bc877d027214820dcc1b90f81069699987e30fd60cac003859f11461f040d2820105660d420e7c78b105a1f8c195933303da073c3e0823b0a45073e99987e3245206e615d843e8323064409b41b1856a51ec0cd419183220fac165805d081e0c6c0dc851d0bf2110c0e880b90362193c29e80d307fa145c77f8375080506e618d81b9098a14bc06981390b3e15b434e81d1042a190c28b81d7224904e629784c50d9602f409c41b9863601740d883fd0a42150c34e81d12a62085428b886a8363001c0f485f70efa1f2427e83090b9616a20c8c3eb279a0a7c0dc82cb268a002c32f86c1000e07b40d894d90322035c0e782530b3e18942b6852502171a7408542538476484c444423b81720a0c4608817113622ec87394290af1073e2fc888b088602e413f93b48363103c1f5842b03721b04165835b036217e42218403017210243ad828310261eb20d8c2cb036254442cb41b18d3a1494a6d953125e20edc1d686270502226a0c8c40f036a052c0c882c7080e4aaa0b7c0b30022040c23d85a70d3a4fac8ef84c0821743ac9da41038a1a074444a40b3820604dc08182cd024a10a423d82cf114202cc008850d0216145446787030a7e074444a93eb012a13043ac912502de44f48f9938b0ece3d340738edc82df1e04782410b859a040c16781250842004445080b30a1a11ec46787030a4a3c5c89e943d03a247cc300889509824e2c3ac88d0816702cc05c872f0a19040e31c82cd0bfe1044a1e82cd059e042c0d881cf02de17ac00881030bfe474c30d860f0a2a319421487030de61a6c8998f0482df004459e841118de1b9436581d102de2ad209fc5b9027d073e0d882cf059a18e45fe41b1859a0b3c0d8810b00222c6c0e7879f0ac62fda0e7c2cd059e06c4085801116361e2c3cf8bf7039e1a6c29c41cf8a4a4494a98875910622fca0dbceed0327064c78141b182161424909416f8bfe4fac86481fb004e073c000414b8c3e53f2085c2cf059a042c31c8c8082172fec3c585ff00221044a1e949b167602e40e88ab321924fac62980270ec240e442c93f918da186c631846d03f611fa081cb3d01722ff207acb250d922dea06ecb2d10d22de2065c3452a3903161e78007063901ce21481b6805b22e437280dc802310440088601293612bc36f85f127d608ec1f7802d018a526403981eb059e032a062c01127d617c410a86df0476031406888b90dca06dc21880dd8a7a0ff427b40cb81b6144444794231141031e3988624818b00b400884af01ae17c49c8823b059621dc288887b08f501ce01f803d27f900b61518011095e035c2f8939104761bec0ee85d90e321ae41058603059e01ca00dc0d90db1004e06c85a6802308ec07f80b10022004c03b802d003621dc9c2862680ef22549c288a28037006c07f801304760da42cd807727ea4e143934077a70a17d200dc0ff002208ec1b4825327ea166c3fa4013805a03fc058841107de004c2b880c50e82072a009c0ff01621fcc008802d00ee2d8c11d83ef003603f400980cb0e81006e00d93fc80ef1154008c2cb005a03fc058823b07de06c4166951f01ea01dc00884e30c9e14743b0837301061d9c7514077805a03fc058841107de15c443c924b0ff6072a008c3ef01ea149407f80b1059a547c016823b0206532492585c116c621fc926941901fa031c03b8011056e0374379802d0476075c3b382a681bb03742ed857f0de610e434994110e550046081924b2992170492680fd01fe02c40168b6307de506406380770b9a10441e982c7225a0b9c9fa80108207036c08140f584760346214812480e7148435c85a6805b08ec35e87f30da200b423d8047a70a17e2016c23b01fe02c40b7924b01ae10440e586bd0fe61b4446787470b8221fc05280df00e619e4059814b02160ca4023872711420a6c292840b01a2176446288c925ae0cc41d883bb10461f8431f866f01ea065401682f6808f05bc92584110396170443f80a50da2037c0398679112608ec46786bd0fe6035c07f87192422149444780470eb24494349869d0b4e0e4c1304747912a1c6445146d182de492c20881cb0b8221fc052814b008a040e0cd82b502051af60b7924b0822072c2e0887f014a052c02283ef282e11540cd82690205115611d841103960fbc92585c1282e21fcad180ca82df03fc058816902de20542d28214854f3b740ca9010836f1f540ca818b1cd500460f581e327b2004c11d81d70b8221fc0088767054e03f40f094e10476145409b853f036e1a4c22a857fa24a193a009c4112992004c0e5401b817e104400d924c820710441f7857f2992072c081801307a6171c926457f88220fbc2e085cd10064932065c0cb024a02fc20880c5109a) (ReplayFast.packedGroup 6 0x1e2c011840b05620b2c10e88c90736084c361813886370fac44042ff8e063f0a0dec5ef22ba06f4a328069240d0be62fd82f783aa01ca136d38500e504ae3d181d50a8502f645482e4815f02bc1e94047846e02f4301402385fe03cc092842902561eec0588023007209b2011c12b0f7602c413682a302561eec01184030ec21d9c02382cf0a261472095d3eb04220be49b2826c80470bfc01182f905ee4e449c5815f0f7604dc06b87590f160fc401c85d90d0a0a8c35c93850412098c2dc81210bf20d7445780b5059e488c456851d0542224c712402385fe0bdc095802285ff193c0e881d90886004439f402385be0bdc13693df004608243a9947900710be60e0826c85ef034407942c3879a0b0a163c2a3007105a620a87ff039605a4217425f84be1ac215cc73517050ade7bc81408567188ca1242a7905e4a2214fc29f054e2e745ee42a78d921b1c5ca429f82422e6c3668bf0817b02f405c8542853b19d4933429b8eb62d3a141c7ed0e922cfa140cd150d96308a088c343009a4b92086c3c9021a044213fc9bf0c1d094e2948533024108ee11287cc821f043c37e4237817602f4039423190e6074432d41e583ca07442ed4221966a0cdc5b7421984323f3c1148f9e843308dc1188f80840300a435f95bf1d1507be0f78493092211f475c41ef8f521254241903c83d3170c14e41db870e0dda0e7c3bf289d06ee2f686da837306340cb8e631cd208ac7304191a55201e49c6417d917a115c85b877c82df17148ee41598e9e48d20a1c61f1ffd04860a18cfd00222de409081d10429050e090812983b20852090c15908e6050c1e4936716f204a4090415988e6050c1e4936702b1050e239816f08320cfc0a1416f99fa4fac2398cfd02de4afc66c416f9a620b741b584730c224fba0acccfd028707545bc412199b211cc1cd83eb0bfe52a49f587b31a621d9c69c859907d2179c6958121050904a695f847282230f240888b8082431ca43a590cb067609e208ec61324061832065c58508a21752039c0b30ada17fc0658b210bae2cbc1f1807314be1ccc2d28b2927222c7c204875b02f9032e0398a5f016610141eb837b08364244065407380e64fac5908643163615b495f8b1f08120cdc5964073965202cc2b692bf163e0b7403991e302924fbc96c8b20816702cc08e87b701662c84202856d0bfe2cb437990ab11922274090846301ae520c59194b70c362c92090cb1b01662c842028b1d0ada17fc3c283f7165a0cdc58f841527221ffc11093ff039904760598b210ada17fc0ec8a5f257e491c58f8b270eb64c3c462909b27562cbc2f6860e8197551459640b38ada02cc59480cb163e4afc2d28a5e819715b458e80b316521d6420c85ff06521d9c2cc8b270b4a297c0ef839b0e9604cc3fb90cb22b60cec0018f5701831e047af40b38ada4fb406b85ff27222c7c20480b301822c9c2f48545006a2cb42ea84b70c6903060598b2327d616bc52f40b38ada17fc30d8b2527222c7c9f680d710f62cb2039c56d07060dac52f92bf163d00e609b816f024a02cc06882cb081e073c06585db00e6165c090936326ca076c9ed80b102521cbc08e85b5018214ac2dd836b02861cd401c91108243165c204851d024216d432185bb29b61b04a9c81398b3214aa090c59f0a4602e42cb836b05ba0db42958643024218442dd4073824a0b2c2cf8785084e0344039840f032205642da851d0a4a1bcc2ad8753224a442c01c88c511921fc444e87110d96148409c8523016206ec2dd413981720be4295815f0241032e0f48139019601cc0688125084e1e141c08191024a0f2434e864323be1112065c13903d204943c2842701a201cc16583810dfe143c16f81b91106452c26a80cb0cf504e60f481250f0a109c0688073059608ec10088a30d3a07bc00881388373143c0dc41398596228c21380d100e653dc09c86ff0a1e0b7c8a58e2483df1cbc32380b91dde3c040f7850f0dfd08060928785084e0344039840f04a6056410c938b0576066c712809100721494100421981a21ac410c809102be06aa10cc1250d62103c06884270f0a056410c84df04de1e1420783d3251e066c1a44219857622949d882b304321954a58802482b318cc412815884a701cc06880110596094c2c081250d620b2c06985f70f0a109c068840f04fe0a04066826f097e0a0c19d84a709ea22949e2428383560d4494782c68503011401e81ac84ff034416580a5241a0abc02281ac84a74e2c15d8871241908ee3c2864f0322232c00885f9088602e49c5815f1dde4834022951883d304940688073059607a42fc84030c9e0dd43ad84090022190c22184450ece1eb405c8f93118e3c24465882b01a644f411d822b06723f140a482bb057108ee80386b12582166421941e98d3a07a4a9e865a83d31a7406881e90c861d9c0eb9007251e1bcc80842018a7e3fda0f4c8b70d3a190c0eb8962839f02cc0e781e903a2004422141ed8d3a0cc20f4c1e903a21a74008953d10e507a60e881e4839f0744059816f039e034403982cb024a07941c4801103ca14d42b68443027307bc9a9928f0271073e09281d1039e07960088522839f034416582df1106143c3c2842700e606e42d8852c8373219c95182df03ca234c8a5806b1c49069608383d28323058c95141398de63e3a039c0d10596))))) (q (q (q (ReplayFast.packedGroup 6 0x40e138871d022102de25981ef000502ce2658002814f004c05380f3004600441188409016e040c10b81e5059e02cc0e8807681670b3c00882e9270a02ca05bc2cd03da0792053c2df00260fdc3c280a70546219c05b93130ce600e48c340b7871a03ca053c41505be004c3c280a7071a461c9b183150521029e3c283f70ffe098c00980a7272a0422053c78507ee1ffc1318415002602dc0e681c70b82078c05381bf0213040c01180d9299502de66e84d280270fdc3c28013072210543ff938b02be02ac66e82c301bd004e009803901e5004e07982a3016e008c092844500260b4c0eb87672152232444e86f500260a8ca418003012a3d8c0848599031d042607387031db902de9f580f2803702b40a940198b6e000e00c80030f1e006c2f485ff02ca474a02bc17305da155433695bc8037000c00c801b19de1664676401b800600643c785ff016e015c32181f90211000e00d80b7022e000a00dc0b7000607442ff801b043d045e00d811682170554acd401ba7d6084c95f801b02160b741b582130c724fbc30880268037084c00d84110c72491c9a680270b32327200dc01b0f66084a00dd3eb004e006c1f385ff0b3234749b9874a80374fac013801b021602dc00183e90bce08842ff840925ee559c14285990472231484d93b50252095c65092cf0b1e1d2c25d8c9a8253308460e82370251095e1cd841103f60b3c3588256847302dc00192f70b3209cc462909b21ce344c68d823789761d2a110c0b700064fac00d810b004608843f787be844303bc1ee401ba7224afc00d87be842703bc1ee81c1a70a00e200dd2bf01de00e43ac801a816f004400c878f0d6a006400881c1016e31520e0c011038200641258213182102de0088019016d084e00c8ceb03821c54a118cf483830064008878e82530a0436386c9183502f63ac82e4803307042ff8129257e042c10985ed0032059491a4019838204a495f810b0032000c1b883db083202f2094d0d3003307040948715003104a620c81c1067e04a40ec8aa9270a2a52094c7f3025107060ea81c10005087620c80f28383106411081c10439088610e93650033084c0859391080a106400c93f505ca070497b90d9043a233415f87d307aa106a00cc21302164e4400c85ff257e088200cc3e70f7e006442b4213880a0dc411b83e7043a0754001821327ea435c3838856846f08dc0ea8002846f17fc10993670443076410fc1f90429084e20c81c10426076455d421d83b218b2109c40106e2076410a8ae90fe61ccc10f8a94841319343bd877120e1077e365930c838b08dc5a141499d2215ec7384139846e2dcc05c8c248227060c10a410f821e191c37f811310a5043e46b810f0a69006e00d83dc8007159c0018b710c722d6c09c92bf02160dc420085ff0442190c20b8b6b03960ffc0a483af23c504e62b3800316e218e402b40c183620ad43ff85708007082409c8b5b0ace084c5a084110bfe07145b58a69073607ec3ac81df0fee456c2cc800316d21d2c09990cb1eae0cec060421382722d6c2b393ef029207145b5820914d24afc1b2810a841307142d28b6a83bb00dc8cd41c582722d6c2b393eb14d217f42d88b69246e05960fc853a82731e2c20c90e30272015c9c893890c864e1c085840501ae19c459a83c7270a49f42a28b23118a23345b485d921361f4c2ef82ab0416516c20d8b41161a1ca41b192ea82732dac20c80570ace17fc864810b0f16438c1b8841900ae159c2ff90c907fe042e43285ff03f2333c09c8cbb10ca00445a8863919a2332429786c702ca0b3c0858bb682cb04e465d886500222d4431c8cd1199e3324363852f01761b94069853b1e2904e620c81d903aa2b245a8833f10c9045e0e8862c81df0b2c16780ef002616d408b812527d6111421485a700461bd42cb87610e06165c3b3836b2021045e0778011059e169c205812527d6111400985b50a460ca4011927d119242b43e8889d2ace019a077c011059e004c09283ed27d6045c09c8395059643249c5803901ae008c46780ef041216ca077d38b0b72568c26f801502be06ac2e4835d02ca479c07781c482cb0acc1024139822e1044167812507da087404580910596134421488cf0e061da409c83d3051209ac14691e68273045c10e80910596004c00882cf01161c0c46781250852134409c83ed0472492c0ab816504264d0c0ee4239820e233c38187690122022cad180df05ce212c0568623040a479c0e285d50f3204da0e2c0910b8207140d481450ad211248b1925507fa1f3a10ec2cb024a087443b86fb01b2102c2ec842900461c0c198822f0a31087616784d102720d9c01c8125041610a446782fe8273004c436812527d611143b088330071045e08b801307be04949f5844508220b2c38188cf0f8a008c29f8334822f0b3c08b839505964e2c38188cf0b72511c011853f0a4a1ac435d8ec70472415208bc12527d60b3c08b88650d42147c3b381d70d6214fc82c411786ce00e4151820b09a21d9c0eb883680270e6c16582b10272087418e85970b4e045c00993eb02ba1bec3b385d90e063dec1969010863b008c1cd82cb056204e410e86f30e064fac268815d0ece075c92580690871087615882cb0a0904e601c813924f9084e06c803882730ac4165850527d60e6c09284450ece075c01c87b510de) (ReplayFast.packedGroup 6 0xf74459887501b21bdc0238f63018e17d21eec1c101de00b41368039014e008c0f5815f0c4e04949f594950889029e0e0821d014e1eac133863b01de00e49c286248383087437082670dfe03bc0e0872684cf03cc00881d104cd0f6e0cc8d5a87b30674aa843d787ae04ac41e92bf197e34140c7953087af341441e85ff0c3633dc25c851b257e32fc379840924e21ae406b846318b10f562a684e8879b097c001903687930a3413982171d4d0ebe7f682371fc500a63588029227105f6021817c871f4afc0af429180521ac2035c06b05210d863d9833e80934d9c024415f882a03cc008826703a24e44082815f01de0e54011812504ca111416688cf0e06149442d853f0f8a0e3a0f7c0af03dd0bc6aa286f322450a960e881d916b90a462f48099101a15c2122c6b100521aa2105d0310992414a02fc291054a0482014c245225619641d783610052096c32b86550d4e187c31e8225079a11bc19390f304160bc41e483d500be3ce47a1861d1e610f560018e8a80bf017c0018ec687933f2c816805f1e790bc6403915303ea0f24403915303ea0bc40018e9885e30bc476480e71e890f361d786570d4e09741dc43c9a05e3f921dec00307920ef21b0c6a704b6195c32a861f044a0d8419383cd06760ef21e6c33b0c3e0c9c29d86590cae0f3400182810efe3f8a1e6c61f064e131431e83c90efe3a521e4c2630aa639f42238e9686c31a9c12d86570caa0d841e4833b079a000c3bf8f34879b1dfc72b43c99e7e09740018e5a86c31a9c01a853f0a7617ac12d86570ca61954310833b01c6039c1e48ea1077a394c3bc92e106c2161c77043c9806a14fc29d85eb0c420a0c3bf87710426393c74a8ea306c2098c2c38e96878f1bcc08140a5815a029427e43bd877a3ac41318ebe877b0a04001902287730ee4754828120350ee600182631d6d0ede2c392ba8763182435743af8d4e04aa17bc2f718250e3e0aa904086e33db473b82291ee10cc614c80b2858f40841408eae8483090416342fb8f2a39d215cc2b916990b1e2fe85730f2213a2057c0af0ba90a161428ebb04c63ab2142c0030502407a105c029248200ec75441c7902216142c481c681eb319c669820b17a9037606e80730d9603d2136c0f304cf099c01c82a305a603bc0928429004642a446490ad00461bd420585230c8e020c151870301b20cc4347822f1e76211474f426780720b3c136410f821e074429685b1021f043c01186470cb6214c37f83e105ba1cd41b582fb21822082132d28b00710416082807780ee1a220f5c0b904c904160828639004d041603b82830a16085203bc2c700ee040c44a80d90a4a1acc10a84c504ee04143c580b50e5242a496b94cb08161b9c1988759118e0eec13385bd0d2e1a5408dc71b02361b4a082c7b5024a0a0c2be8214820708540818adf233e101453987f3153e0f640828afd272216ac5684105842a1fcc54f802325b210dc1e483710eda2b42081c215004617fc0818ad127222bf42cc8af9245e0a0a081c023002218e45828a73042a0ca4082832f006a040c92f8af882070cbc9f686390bfe48dc8b084bf09b207ac83c86ad105e0c9c081410588120ca4011801114e618e458285e707d210442ff949b27de085457e81770b320a14ab38af90e5204141e4438789b21592132c2650c090e162f4884325c9045e0a0811687033b5c1558eb486f70a0c172437781a200f4918437598ba09e2058c0b101fd0d860548360805b4b4c016437384fe098c81a436d919241321b4c39d01a10d9e78387811e3d006e2f4854525d2006c2ea43659d82098c759436189ba130a1adc0a502d6037a1a8c5fd22c10d1e04a80d0868b037c03893ee85ef180c20c81d9042a0cfc17b43398bde02c47d980fe866f18c49ff43358b22127c0ac42118c263de425285c924dd068624f849b068d034610880d103424fba18ed3f105b10c567d985c30e9e3dbc27442ff8bfa184c307849f28950be62fe80a3093607a42c642ed9f3e098c7cd40f78bfa07a407b815885cf2c5c0ea8bc68423068406885ff0396105c16b40d181a20e5407940d181a2004c06883a28027004c10842c388ea1a8a159c47524c1000e246800285631a7c00142ab8916000a042c08500050a962948002853b16b400142918a66000a146c49300050a262d180028507168400142818906000a13fc481000509ce23e800284d711e4001426388ee000a12fc4950005095e248800282a7054c45a42538be60ee202fc05f053908e62c286ee818b0f1406242378cae0e3a0b2c16521b908868d892e10311087e0f49508827b195c3ae4017802e04f210bc4870005084e22282e5269e009a0fcc4a904bd07be42e85d483c717f413f412b8a3e000a023c3bd000500b601680a70162009c9a393890c8620ea016c02d05f2029c01682a5284604aa016c0390546011c06980a705a602540164047814e000c02380d30dca22e42a082531e29076e30a9234838b23540e240e5aa8e0394a618ee4839b06b431b8214838f000c2c591390995044e0d38112837f173c2c3858306c1063e34d800283131ee425a800282cb17b405340fb800e03ec01b84d922c10556230800282a705e414141299eaa062475041178dd20a3c0ad8f548213209c0ea83f481d303a41c4838506ea2b1a074c1db1cf1039607480e51c9d)) (q (ReplayFast.packedGroup 6 0x199415381da81c706bc02182ef035e0d0411b80e31f3e0dfc3eb877b1f41038e0d78341087a03440b383af01c60dfc3eb81818ef63fca071c43d068203441d78043288e095c79b8feb0302038c77e4167835e010c0b382ef8806511c3d041678f0208dc0d7834101a2022c252837f05f207a43eb819d02ce1e4419190471eb23f3c177822726e10d06021806f278503361a083e48153033406980a907bd0ff60d7880e842f085c12b83fc842f0ffc139821720390ffe1ff90288807003400a809a880309fc7f143ff84c640f21fec27f0556406a1fcc65703b50fd602d9100805306bc122802910910f0e2a283e683470914014878282b3099c030805b078605643e5824507ea099c030805b02b20ff43e1415984ce08741e183f902be033c0c4819d02b248f42778081833a068c0d7803f02d6072404095a302890ff63e59287012a09121e1c3c328ae07a41a38484878706b40af842907850fd6133821d068e067c0ac874507f20fd40c443f9809a3e0a1fad287073e0f0a1f8d04505023b421ead0b704f10dd6345837480270f5400941bb8376004a1b0c36100250126024801287630ec4009406b80d6004a120c24100250bfe17f801285f30be400941a18342004a108c21100250ce619c8012862b0c540094335866a004a1f7c4e900250f9e937801286a30d44009401b8036004a1f0c56300250d161a28012870b0e14009421f843e004a197c32f002503de07b801287bf49ac00943dd9186004a0f1c1e3002504460888012819f033c00942b7856e004a0dec1bd00250f6e31c801282b3056400941db83b6004a0f4c1e9002505be0b78012823b047400943d19f66004a156c2ad002504b60968012867f0cfc00943cf8e2a004a03dc07b00250afe15f80128797175c00943c38a62004a1d9c50700250dfe30d801286db185c009436b8d32004a1abd3e9002509c6138801280b3016400942498492004a1a1c46300250c4e33580128043008400942dd8686004a0fdc1fb00250b1697280128567419c00942a9a7de004a015c02b00250a9ea00801285434fb4009427ba48e004a136d3670025099e91a801284cb4d04009424b858a004a11ed32f002508ce96a80128463486c009422da3ae004a10ed237002507ae917801283cb489400941d7a3a6004a0e0c74b002506be2fe8012832f17a400941878bfe004a0c2c7b30025059629b801282bf184c00941378c1e004a092c60d0025042e305801281c31824009407d8c0e004a036c5ef002501862f6801280b717ac00940538c3e116a022c3f30626059200ec01d002200be00987850b9a171c9ad401d802617342e985d10b8e183c1d8807b000e1e241e887870f0a00740bc87b700c212a435284a30dae12740c381ab035a03f4017850f02ce556c0368445047a135c0a2818500fa011402982a1053d00be2e685d1254a162c222818500fa014c1be87551c2e38242cc805b005d014e119822d0ed6014c3b7407d9bda15dc6fc406180261e142e685c70c1e174c2e883b10f6e01ec085806100fa10a43f380e080c3004c08587850b9a171c30785d30ba20ec43db807b0852049425280611be21e1c2e683cb0f0a0f3c2e8877f0ef238b471790fd026d01861e58785079e5074a038061026f04dc1ab8167033a031415341378f0a53b440894c50266482a092c7e7283a358a085c0130b9a174c2e885c70c1e0ec424f8187035645fca0391291be101b6aad87a6803b004c2e685d30ba2171c30783b100f60074085849f09520494062803f00da46442c6844506fe001c1e7831f07a20f2c3c2940718ba18ba036c013042a01b42e685c70c1e1e142e888970f6e0b3c06e855c80db004c062803f0b9a171c30783cb0ba20954036858d293a11143b3940706fd049600985cd0b8e061c307410b8026174c2e885cd0b8e183c03d82150f0a042c9e783da8217004c2e985d10b9a171c307807b032e085200ec0130ba617442e685c70c1e01ec10a800707a21e1400e818d026e042c0a08897054207440cb8124803b004c2e985d10b9a171c307807b042a0ec43c387850952129400e83b3298a057c0d787af283a004c2e685c71582183a0d7c0130b9a174c2e885c70c1e01ec00383d10f0a0a84881946882bf1e14372815f01bb074406e415f831a36aa00ec0130796558c01f801d00b104de0cb8d52824b1e1406e86e51ac9031e2ca80c6821f004c1fc92fe81e7146c2928120816712c405940ef903a0aca063d0ed0025029e3af85931ac501de391801280cf004c2fe801a808f092c00940398f964a1a016d05105023b8a011c16125d1004e0798267005a01dc008801305d2057c08782150c021044092802311461ed43c283c322c1008e133802d02be196c01190bd1192227400982dd081203cc008864707c206bc46287c72136208c379821521ce4fdc31d86c104f60fc43be8729265500b60af813701e603bc13282cd00720494214801300461e2c20587030de64fac3b381d7202249f446490ad0fa222741b580668027087413381c1005a004c3d8402d807200b413380471146029c01181eb002209b2023c267005a085403b87f302be12bc11882cf01ae07941548038805b07040538125004603bc016826d007207ac0af93eb0c4e11141b687d1038203bc016826d0072029c01181eb04ca04949f584450f16) (q (ReplayFast.packedGroup 6 0x98418e410f85ba1cf42a28197024e04cc38086ad035e05944068029016601bc25e84bf013a11a401240f7832e049c33b407faaca45cc1cd807e81eb1bcc8b240eb85b20d6416b40cf85760d0a066c129031639b2016c02d048902f602d84d9076d014e0298326807b00f48e8810f248902a60548ec104fe3b52054c28104be4122052c257051a3b5204cc681048902061e6838080bf017c13182c680df0ec409b406380c6091429d87cb00c2075a031c0a50132018c29d818900de0202052c0630a76085a04cc0630a76085c0ac822080c7018c214853b1d9a065c11881e905f5018e71b86d5039900ee031803a811f1d641b990488103028404c808f0032085203dc1af032e2032032c3c9077100b6016867f005601943ac82e50f6e078a032c02b005a0184032826701790196015833f005600b40c390c90d620cec12d87c3021100ae01586b080bf0b1c0018ebc8057096c12e81ab02c201ec12e825b059e0944112867d00ca00ac1ed80808057017c015814b0149017e02f853b0771029616382850c9213141de408180fe44da032c2cd0506019203fd0cb18b901ee358825b04ba06b48a7802b0cfe01347ef8271004e1d64016d2c3005900ce0ea8b80805b02a4040867f005a0cec1b2402d8152020433f802d014a13640198ec100f609740508043046e07e42af923080670204054833b22f219fc72a86831d2219f476e80a509ca000426280331d06094435840338c9600cc13e87f90ffa1c144488f610dea01fa052d255027a0292016c0810cfe0cec01640a9810219fc0018281204a45e40768f10814b070c0e64081810219fc139828d0e2e3b02040c67f20860a0438b8eca8047001422f81af00b60dfc01185451016155413880350101008e9f5802280c7018c1318fe680c7117c13584008047022401184030c864e2440c80de8047018c002845f067e02940ce80f7004614ea052d457011309640684081835e051c2c283f480c7010c22d90b7046e4e44002845f1022074c13c4013843a08f42a2853b09b201ea002c005002602549f58161270e121418a83bf0a8a05f43db403b80763fb2009c01300c6001404080a9012a022412c81af019e033402d81371ede11bc13c8c5d271e1e5408f80a5271102060318005012a14ec00280e3004706bc02d8137049e0964044808f28ae05ac0118161271202042c880df247a0292071c011067d033e04a808f035e06a40a38583019a00d41fa40cd812a14ea054c095035e15141f3819d0c31026e02d853a80c7001404a809a80270974002c0e300c6004c00280a90556033434981af024a01840b380d11ffa07cc9c894ec819b06bc092806103d2059c06880910d2606bc07890c924664e24a76835b0ef60d9a054c00500c6004c07180cd01a202a404880d101d603c43c08efb06b63cd2054c7811fc90016031801301c607a407a8181203a12140ac903103ea3e6c32580d11fce06bc09280610b8e057c06781670aea05e4048820b0b1206a47ba877f20661ba40ed82e902c63f34113832d000a1fe40f8803304ee02a47864005851600120b1c0d1035213fc0b192a0841703441058fe683eb03447f381f50b12082e3bc903483eb03447f381a90fbe1dfc819418180c6004c0f481af03ea11040c0858a83eb11040d780630026049403081e901c6059c068858b0b1a3f8c7cb856f086a06747e490230646089c0ad40f580c6004c07181e9019a03d425086ce8303196495640f5812205bc0ac83df02ce03442558465030207d4990939128ae4e243ef835b01ea0e2c263820a81eb09bc0788fd101ea415a137cef71e3e03d62a980f4841b198c13c41f5812204b20c0c181033a0cd49c881af024a0184067816729da02020c0c0d128ad03360318013013707a4242406381a220649c4403b85563f8a009c0d1002600fca2b401382c2026c254849f01a206a400987df007606047f6403b8f020bba009c09b0952127c06891cf01c6026c01d80130c3e0bfc24f859102ce034403187811f7608ac3bd8ff3247a3fbc4028fbb0cde3dcc31e8329247644ac3828ff1110e0332009c49f00260abc1f785d105fe164406881a9035e0dfc254816709fe4a8413792b303b6199c3cd86e505961eda0edc3192539033638482c280c7026c24f80d1095215d40bc8fed1eee03340ed8fcf00c60cb40fa8c61041a19d415191fb208907d640492390009076e24f80d109523fb417f8013055e0fbc2e885910352038c0b384ff25420d4c13792b30efe411c2ac929c819b127c06884a91fda004c15783ef0ba2173c17f8591044e3f3c27f92a106a60d3c15d8825084e033201dc49f00260abc1f7854b0ba2164407184a902ce03440ed82e7203a3fb47bb8651007607d47e784ff25420d4c13788a705df1dfc82341f5844e018c19681f518c2083433a82a30e0641120fac80722a607d444282e90e9a411a173c2ff093e1644071816701a20bbc17c87811f7608ac3bd8ff3247a33cc8fb8fef06c209947f8870905cd0be624f83ef0a96038c0b380d106521e043228fe31ee63eec01d822b24761dec4038ff322a6422c3a642ef893e004c15783ef0a9617442c880e302ce034427f92a106a609bc45387810301076e24f84a901a2473a0b3c1af032e08742a2880110160f9c1ec809a81c706bc071821d1002028a071c04301c6) (ReplayFast.packedGroup 6 0x4aec14c80a50425019632e824c80c7074408c404f895a0192024c19d005500f61b8857b1daa3f541148fae8057061c1b7800905aa00f40c3822d00d20dbc06f80c3030e0dbc00482d7007a072c015804f0dba1eda01ec22d030e072c1df803d00da0124a0b403d830e0dbc11681cb005601f403185dd007a013e004804e80fb061c1b780950079013e16a824f039d00ae015818706dd00ae004802b05ad00f600482d680570d5c0af80950135007e01284bf0a7500269f5801f0012057c22284210162061c15482a102c6075c0fd81c1033a016c01e80f30eb241847ad8f19036603d4165804e80130f6c00f8009012a024401583ed037500ae015801f01a252a2015c2a101c201f42138421003e0024048801d01560f4c9f5838f0552055c0f080ad0baa041c39280310a9d002600f93eb004e0074004853b00b646c40158623030e0e3c15482a108220f8409280ab084e0f4c08a803105c21364a19814d059a023a015d3eb003e002429d8027003a04941c7802b0086116c26c803100b3016c0c382a108220f842ea80ab084e0692015c01f27d646c40b54009803e4fac0048291005646fa027c5990271007e027807f00b210a404093eb00b201fc214815f0a76083c1ca839f0736013c27280f904ca04bc8a7882f034e11c43f480a9003e0df2097c05908524fac107804f0411016603f93eb0162013c0d681ab01fa0a6405b80b30a761364273914f009a016c0978059028a0fac0ee931500fa0b8202cc04f27d601fc0d58299016e007405981ad030e104402c412f80b6199401b803120f61c8203fd3eb0162013c03f80b7016600740b2812f08521084213807d01c21f9c0d681ab009a03f4099814500b30134150831700b104ce9f58031047e117418f862105c205d4150412f809e01fc05b8165016604bc018839b269a08fc3f390d4825f013c9f5838f07b609ec3748767041101fe03f812f02660aa209ac6312b3d04ce20e8423072a0e6c0af801d27d601e4847862b2aba0f4c15080ab81560ad41a2412f80fe4fac02781ab00f2423c1ed827b06e901fe089807e811705940eb407fa7d610a40d58079211e18a4315917f035a03f42138421030a4854027807f0312007403e80e101160a840ba85d50a9e00c40bd833d1e35022e0278275105e09e203fc429035603cc8bf804f092e3ff2027c07f059a013c2e185c9026e109c21083cb0ba24fac38182a1281a13c4055802d07a60dfc392808a80ff0e3c02785c30b9204dc21481ad27d606ac07e807f0a9e00c409884270842174419e83d3025a10bc169407f8c46546a027c38f00fe00b40278113830e0dfa027c07f024a04bc016811302be128c9f580b10266061c1ed82a9054210440ae817d0072091c9a68135059604b41958051033e1d64000804f053d04d616985b907da55a48f3413381a6122416591f30541044e2148113049206b2089c429035a06ac097818500724fac2138421024a04cc089801d01c201f40d682a101b617540f7868d098618c419e413385a6061c150815d281a02ac8f3830706bd04be9f580b1024a0b3c16680d3025e1084089801d01c201f4a5f82a0825f0b341cf81ab035a03f49f580b10542104413d813e824b0e3c9f5876680ff004434093eb00fe1ddc0d54113888a1d64078407f813212749f5839f0322026424c849d073e049403f836b02de1a0494383df07364fac0898527211d03461cf80d082330ae439988aa81ef016c077c42907a1028e2c880b310220de2045c2cf0d4a1b94103403184da0ba42a8813303163d8c0c081a907d60e6c86580c5025e084404581a103a6028c33484a900fa03dc1e1817d037609dc1658135023205443b382a1082247441e983090eb21c0c0de80ef1f4a070c7ab8f091fd200c40b341c38de608bc5d240ef9ebe3c8481a8faf006300c407741bda0d21e0480841bb825a0b4a0d4c18b1ec60b640c58f63026606040cb8113037a06ec3b382e304f6075c3db95390e86178417e844d092e128c0968703266e1a42089c113068e06a20dec19707a213cc3db41bb831604cc11183910f6e0844865418b838609ec01a818b037604cc0de8369028e074c03e84d922ee093ca2a41d3832e075a0e1c1bb031654e412984e503d106f609981ad07361edc13d41bb82660f9c0f481bb067604cc0cb83e70b9204dc17e87430f6e06ec09983c323620f9c2e4817d082207ec0b5408f891e0df4158808e837704cc1e181ad034e0e743588330831714ec0cb823300c654e4099823103d20e6c7be83e70086432a0c0c165043d05f617283cb004d00fe0de803f08764cf4116401d878a00720b5c759029900a62a28029002d01d62b98075069102d60dd88390169059e7c985771f11058e38182c106850566187814081df194407781f681e303c48e18e54829b0dcc81282ab2091015e02b825f06e1047e10c811e814b0a3405282570af639da0a3c1ad008648c209ec05b03ad049e05b84ad009a0fe2078c0f101da3b2a092c18502bd047e39d8e7c809703f40258024821f07240e584170b71027e0a091b907d65172037ce6904fe399a02bce73055639da00bc18902ca02cc1e1810f05ba15140cb81af00de12f425f84db09ba015c00b8469013e092c3db823c80af0f0c16e80b3228a45240a6868b105e56f41328751009608f43cb8057074a)))) (q (q (ReplayFast.packedGroup 6 0x9601581aa803f127404c4015832e06bc2a2821d003a0194034806f0baa007c1978025002a032c3ce402581fa009405682a0803f15140cb81af0baa03f403a879d003d01d60d78811038e0e1c22c406f843a06bc11e854507860b1400e83eb032e175426c81cd083e0c140f7406982760f0c226801280cb087400e8545035e0fac0cb838d081a0b7c057816d0d5a04ec0e6405d8a8e157c3b1867f0165015e1f582a101561ffa02ac33f00aa0cfc5ae8cff07d20e3c65e840900ae231484d87b7249209ec1eb4057a156048202ac2a5042a0e3c65e8121138e1e2c03081d70a2a10243ad805505ee0fec02b8c570dea52b446388c9215a227438886f10e261b0431f83b30e52036437393610dda16f41dd811a80af0e3c65e8409024207b41648bc280ab0a9410a838f197a1d6c0908b5d04ee02e406982d5082e07ec37981631e55014e2518f32809f065c2a28846803716e4ad1801b00a501360d780db033605c48c0404b81260234012404781ae0d0a020c187021d00f600481048017002c1bd403b8a920f9a005c0b30012041493b819900750016002804d0015001611286b1008e01340258041000a089405b80b309ca139c26c90ff007a013c158810305120b940d7835101f60f149f8404f810a0014020804b009a011c05b80b309ca139c87f803d09b2358c1a8837a807b02cc05b82a7044a4fc41f983fb02820214037803d0562013c1998ed2809f02cc05b82a71d020bd42ab818d157d011e026822505ae011c16c404d80b6022c0264045808a18da026d2c30096001405980b702ca010402d8225009e06bc02682cb00ba023c11d814f0541013e0258005016602dc27281650082016c0828289042501360258005016e0594020804d02060f1c158870307e101360258005016e059400c4037806e453c04f401787d60aa4150807128c1002e112804100160ea41d5816500b6089416b82d904d2104c16f88b10cc217343db810a8017012c002807702ca089402b82d705b2013c005844b002e0b5c20982d90d5619fc8b580b50461005e1128e25002e223407c400b80ae089416b82d9009e010402680690096059400585250fc9013e0b2804b000a0af410d8293013a112c027404d82ca0894020804b000a015c0268829044a0bac16b82d900ca015444640659ac22232026c04b000a059474b804d1d2e3a6411282d7058201d202bc041044a03a416b82d900ca015a03ac5031cad0196112804b057a01949478e2480cb012c0b282c1052a039202bc22505b2010407481650096001402b8e971fd63fc403280698106040a032c70d0e163fb47f78297114a3e241148fba80af089402080e900960134041810300ae089402080e902ca14947fc405780820f1a026c1651d32140474f404b8082089409e804982ca0282020c005009601040b280490956013c005817e809301040b2804b044a01249e5836c8093012c112933a8083012c112804101f200c401b4041800a012c11286b10166010404480492461012e09e804d0095000e0018364809b08940b286b080970014025804d016e139c059404d8096016c112804901160dda025c113000a012c0248089044a051c01d804d00ae08d41178f8104d63dfa02bc2ed044e3f3c1318fcc8097012c112804d8012033c16b404b816e059405984e50012089408f82d927e20fcc1fd8155044a002471281e7004d0116214815e807b04340814017814e07fc3ab82291bbd00160c3837f0009002e14b829503c90016002803d008a002c00b82db0541002e11293bf052e4ccc00582d307d64524207814b030a10aa00bc03d04ca026411280051d0e0114004804d00b6005c025805709fa08343e44057850e01e41ba9148809745fc1544045800a00f4022807900120894743804b08d6041430f91470305012e07b803c808b016c077846c807b013404c8005007a01140d782251d0e016c02b82d9052e0a5427e9441097e02041b7858900f2012c8a4856b0c3e1edc13c883f0dc501168a28225000e11b495d90cd08d60a64005861f06ba015c101820500ea438201ec225000a3a1c04c804d007a11b4235800b0c3e08141018297052a01143db8080807b08940028e87007a4e441d183110e7100f6002822507560c041d4800700ae104c4584005809a026401e81af228a117c02d8225000a38940478064800b00140504065809a026401e81af228a016c1128e25031200d402b80650b060fd42ea84dd108205cc1d44065835e0dba02bc22505ad00f68a291b125760a6402b803d05c9015e0048019020900f602b803d0af60aac12f8eb2809b0894954804d0d0e433473f8065001601a403e912b08b501f60d7844f099e151419284e080d343340d780fb09ce0b4473f8079219a06bc1128341228a016c71280bd0136023c9f883f3103e0e8a026c2250682451402d806909ca01f402692bb0532084c01e825f029208ac4288e82809b451411283411c4a139c27284d900b606bc04d81cf011e03ac9f883c10eea187c1e283510baa116c0df8e25044a013403f87390741026e16c808f885204da03fc22501920fcc13493f10b720a8203ec06909b2001c153835105b60a8416d8225228a0b5c20b80ea80d3089403e80690cca1f241b6406980fa08941a091450402016c034805b04cd01f61128341228a4f2c095820080d3) (ReplayFast.packedGroup 6 0x4e441548013006a104404e85b90106227c05e80c100be08e47ef83d4800b0004004811304290006061804707b60004159800d00d200141f583ed01a602c2002c00d008e0f6c00280010c6e001c0058429002a018492e881b0f960b3c01c8765041100560238411014a0a8400280010c6e001c0bc8015059e0b2c1d386eb23cd005600280010c6e001c00585c30306011c20880a502f2005400e82a101560f4c941824107b60acc006806901a602c41cc830d05a601d4028805303720c840c68064802b011c00280010089003602382a107b6001400081830c6e065c0e98357003a1094006801507ba01cc04a4015832e011c208800702f2173c2a2809e801b00740cb804708220294003800502f200542b8809f16c649b41214007800e065c005c001000a011c0478636800f001c023840d014a4e4415482a107b605e400583ed059e00342149283004202ac1e9400d802e0d8c1c4800c8017011c1ed80070dd20004002800b002e00640ca80cc8033011c00082b300c5005e374804700020acc002806302510036374804700020acc002828f0116056c0ca8e6c8017011c20680a527220aa4150817908520e4c211928300421be41694007808e4e4415482a107b600040bc83eb071a0c6c16f80c5080e01dc003833717890006023800b030a00140bc801105420aa40388019002e05043a881d3011a003400e806f01be044404284450596007c3ac8000803f45fc02e4017808e0aa407e82a100e200440bc801702ee007c02b85b92321007e02382a902f203f41508071002e05dc16f838d07d6002c0c282cd06960b2c03b80cf0276050c3c3876304e9005e02383eb00320aa4150807104921044008800b030a00140bc9391002a0cbc8c8872d001a037c16582cd002e4a9400f8127003a10a40558559004d000637280470022037400040278dca011c00880dd09ad007e02381850dca001400f868101e245cc21480dd09d5005e19784b1031216242c180e1003a02dc181830b04f1002e0058179016a0044023400b808e004413d804707d652a40bc80470542104401080ab02b1001600281790142011c01482a0800b011c00b800500160cbc15481790085005e02382a90022005c1748179000a024c3a883db004d00160bc80470552095400b82e907b60044002802780d201e4043400582f2011c150884529a2005c1c182e907b6004402d803b00920d5c16581b5000a02040454017808e0aa415083db02f2005c01d804b014253441978049004e1f74422809b059606d40028599175d012e02382a102f200a402382a9002e002c0bc832f00872d8c15082cd0689002e9c88113008e0a840bc933d0086025c036800a8077011c1508179011a00a40504017808e0aa4150817900fe065c01d83eb009e0e64127945f00ae005c0358545043a012c00e80ad0129015e02b801d03a5013e0238411014a0aa40bc804f04aa0e5c18d87dc807701fc02383db02f200ec02780878b4a009a01dc07f008e0a8400885dd05520f6c0bc80bf03a6024c252875105fa0f0c01d884f28de0b3c1c98086817f011c1ed807f054200442ee82a902f210ec03582cf07261b94043c087038a064c032407f80fe02fc02382a102f200a205fc07f008e0a8400885dd05520f6c0bc80932322031c16783990dca02fc0db85b10271031e03f8047054200442ee82cf0163011c1ed86e900221b94063407f808e0a8400885dd07b605e4a68807f0dca02c437480c7810e07140318f248163011c0bc82a904aa10440528397016102fe02383db00220372058c1d1008e0c6c15080d7002216c404ccb8116e621ec5a9407f801a011c15082cb068901e61e183850b7e09c2039c13502e9011e00c8073008e0c4c3db842d0b4a0b92039c1d900e60322003c3f3000e07f405840738132011c061859d00f20fdc15f872f272a01cc1568123018e02fc2d2801901fe17943208467069a20d41fe4073808e0f3c16a4047818607440ec8b5d16ca01cc023407981960f3c03c807f2b4608b2065c1d9019307442d88b5e8187044c00c406180b6018437240038006409414083648183160c05e8170809f061c027401b830e006a047c187011d02f60c383f480d7061c03540b9830e03ea05bc18703dd02d60c382b68163061c0b440af830e0472053c187020102960c3949a813f061c387409d830e503204ac1870ba9024604a8091025a0b5a04bc187012d026e0c382a107d602ac3ff837f006901b63588009005100ce0cb806d0066341204cc7b70625025e16d8299039100960b0802480530b3444f4013830e01ac0098028811b061c0f5408b82f2045a044c68106e902160cb8354806f002401b40498092025a041c009078d01e603c887c81030224560407f80f256b203ec00907ad00ae01581a680430074010407986c20ce203bc417018101d620b81b0808f1bcc35c84fb008e2cca039c8630fa2426c46486f3215601cc1d6933f16cd01ce3c288611132077c03987d11192218c41184c5221642ac35c918d0ea60a6c1d683b516660b941c786c5042a2d7c4468b3f02a613e2037c187032e04d42b08ed880d316c403481d1170501a60e885b117022dcc363852f05d204641f18793117622749788b1116e60ba408c8b810d8e178c1c186e900d22d4c0c692f280d30e4c16786e52015019637280dd1dd9)) (q (ReplayFast.packedGroup 4 0x46001800701ea3b7407380ed0021004e00580070006000400282e50ece0424141800d03aa015405d859900fa00040028003000e024405787b702c6003c42f82d51e563b741fd848909da0a5407391e71e99003e000800b001200c420b812d0686003c098844d056a0bf43cb8d2680233d3479585b923a10036002800b0ece0b943ac800506ae1664019816326ed002e1c78000800f038c000c00300020852001c00d000e059401a800b00220e3c00180132712058406a86430e72068c00d80a28027001c008800b02ca025c002838f0ece038c084802d0151000e0028011071e038c005800702ca004c0848767012e000a009c0050022038c005800d000e059401a805b090a058406a80250c861ce42e7804105ae0e740534011800a001c0b2837b0002001c0b28103031e14549c880050002040c1789531158d002e002800702ca0a0c14e82e5004601ec01f800a801b001402d800c80170014000800a801b1edc1ab400b85e62b62004c005005d001e0578005854200040048215007a00141ed82a927220f840098429000e0b3405086b1001602cc044832680170004002803d0012085402d81d7000e0134055803508220f8421383d308524e44154801307b6004426c80b9006e114c7c28058800f00040048215000a058c1f08429007a) (q (ReplayFast.packedGroup 2 0xc000839d001d000e00b8013002a001c0a28013001600240068003002a019a00bc00d0056000200ac00d0081004e00595a30023000c3218000801f000c0128000801b000c0b080008017000c9c4800080070014000800b0006001c084800d0f6e1d9c17282830122004c0b180110686003c06b85990131) (ReplayFast.packedGroup 0 0x2001400882d68003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34224 : (runProg 6 (evenMask 217) (s34224,get4 s34224 0) p34224).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H2_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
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
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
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
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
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
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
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
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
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
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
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
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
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
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 63] [12] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [12] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6697 := (m.poolC false [54, 63] [12] 0 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6709 := (m.poolC false [58, 63] [12] 0 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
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
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h16 h39 h44 h60 h63 h64 h72 h79 h80 h88 h103 h108 h120 h124 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u63 (R u45 (R u39 Z2396 39) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have good : Claims4 f s34224 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3495,Z7718,(R u1 Z3 1)⟩,⟨Z931,(R Z4573 u120 120),Z931,Z931⟩,⟨(R u29 Z1554 29),Z5434,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 (R u79 Z2421 79) 109),Z6548,(R u109 (R u79 Z2421 79) 109),(R u109 (R u79 Z2421 79) 109)⟩⟩,⟨⟨(R u8 Z153 8),Z3767,(R Z7851 u64 64),(R u8 Z153 8)⟩,⟨(R Z1117 u24 24),Z4943,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u44 Z1826 44),(R Z5582 u120 120),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u113 Z2604 113),Z6800,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4106 u120 120),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1335,(R Z5047 u120 120),Z1335,Z1335⟩,⟨(R u39 Z1983 39),Z5732,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R (R Z2836 u103 103) u120 120),Z6986,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R u16 Z571 16),(R Z4407 u120 120),(R u16 Z571 16),(R u16 Z571 16)⟩,⟨(R u60 Z1428 60),(R Z5174 u120 120),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨Z2229,Z6088,Z2229,Z2229⟩,⟨(R u60 (R u44 Z3072 44) 60),Z7492,(R u60 (R u44 Z3072 44) 60),(R u60 (R u44 Z3072 44) 60)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3563,Z7737,(R u65 Z30 65)⟩,⟨Z985,(R Z4608 u120 120),Z985,Z985⟩,⟨(R u88 Z1641 88),(R Z5469 u120 120),(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨(R u113 Z2507 113),Z6620,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R Z193 u72 72),Z3831,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1146,Z4964,Z1146,Z1146⟩,⟨Z1854,(R Z5613 u120 120),Z1854,Z1854⟩,⟨(R u60 Z2648 60),Z6836,(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z489,Z4151,Z489,Z489⟩,⟨Z1356,Z5091,Z1356,Z1356⟩,⟨(R u39 Z2038 39),Z5777,(R u39 Z2038 39),(R u39 Z2038 39)⟩,⟨(R u113 Z2928 113),Z7025,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z599,Z4462,Z599,Z599⟩,⟨Z1460,Z5334,Z1460,Z1460⟩,⟨(R u60 (R u44 Z2250 44) 60),Z6192,(R u60 (R u44 Z2250 44) 60),(R u60 (R u44 Z2250 44) 60)⟩,⟨Z3207,Z7536,Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3620,Z7772,(R u65 Z64 65)⟩,⟨(R u88 Z1020 88),(R Z4679 u120 120),(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨Z1734,Z5515,Z1734,Z1734⟩,⟨(R u49 Z2524 49),(R Z6697 u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z282,Z3880,Z282,Z282⟩,⟨(R u88 Z1184 88),Z4985,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨(R u109 Z1917 109),Z5657,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2734,Z6854,Z2734,Z2734⟩⟩,⟨⟨Z508,Z4182,Z508,Z508⟩,⟨Z1390,Z5117,Z1390,Z1390⟩,⟨(R (R Z2082 u72 72) u120 120),(R Z5843 u120 120),(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,⟨Z2990,Z7141,Z2990,Z2990⟩⟩,⟨⟨(R Z722 u77 77),Z4514,(R Z722 u77 77),(R Z722 u77 77)⟩,⟨(R u93 Z1485 93),Z5363,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2313 109),(R Z6292 u64 64),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3317,Z7583,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3680,Z7813,(R u1 Z101 1)⟩,⟨Z1039,Z4907,Z1039,Z1039⟩,⟨(R u39 Z1770 39),Z5545,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u113 Z2556 113),Z6750,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u8 Z354 8),Z4074,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R u93 Z1286 93),Z5010,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1957,Z5693,Z1957,Z1957⟩,⟨(R Z2782 u120 120),Z6881,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R u79 Z545 79),Z4347,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1412,Z5142,Z1412,Z1412⟩,⟨Z2172,Z6000,Z2172,Z2172⟩,⟨(R u63 Z3018 63),Z7285,(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4538 u120 120),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1506 29),Z5398,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2336 45),Z6432,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3395,(R Z7632 u64 64),Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3503,(R Z7722 u64 64),(R u1 Z18 1)⟩,⟨Z936,Z4582,Z936,Z936⟩,⟨(R u63 (R u29 Z1566 29) 63),Z5441,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨Z2475,Z6564,Z2475,Z2475⟩⟩,⟨⟨Z175,Z3794,Z175,Z175⟩,⟨(R u88 Z1122 88),(R Z4948 u120 120),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1830,Z5593,Z1830,Z1830⟩,⟨(R u113 Z2614 113),Z6809,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z455 u77 77),Z4115,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1342,Z5075,Z1342,Z1342⟩,⟨(R (R u39 Z1998 39) u47 47),Z5738,(R (R u39 Z1998 39) u47 47),(R (R u39 Z1998 39) u47 47)⟩,⟨Z2841,Z6990,Z2841,Z2841⟩⟩,⟨⟨(R u16 Z576 16),Z4422,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u60 Z1433 60),Z5181,(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨Z2235,Z6116,Z2235,Z2235⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7513,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3572,Z7742,(R u1 Z36 1)⟩,⟨Z992,Z4651,Z992,Z992⟩,⟨(R u88 Z1650 88),Z5476,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u113 Z2511 113),Z6656,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3858,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1169 u24 24),Z4969,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1863,Z5623,Z1863,Z1863⟩,⟨(R (R Z2675 u120 120) u124 124),Z6840,(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z496,Z4156,Z496,Z496⟩,⟨Z1360,Z5096,Z1360,Z1360⟩,⟨(R u8 Z2043 8),Z5797,(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨Z2946,(R Z7030 u64 64),Z2946,Z2946⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z4476,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R Z1464 u124 124),Z5341,(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u60 (R u44 Z2254 44) 60),Z6212,(R u60 (R u44 Z2254 44) 60),(R u60 (R u44 Z2254 44) 60)⟩,⟨(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),Z7543,(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3637,Z7785,(R u65 Z68 65)⟩,⟨Z1024,Z4688,Z1024,Z1024⟩,⟨Z1749,Z5521,Z1749,Z1749⟩,⟨(R u49 Z2528 49),(R Z6709 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z292,Z3884,Z292,Z292⟩,⟨(R u88 Z1228 88),Z4992,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z1937,Z5663,Z1937,Z1937⟩,⟨Z2749,Z6860,Z2749,Z2749⟩⟩,⟨⟨Z512,Z4266,Z512,Z512⟩,⟨Z1395,Z5122,Z1395,Z1395⟩,⟨(R u109 Z2116 109),Z5855,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R Z2994 u124 124),Z7165,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R (R u79 (R Z772 u77 77) 79) u80 80),Z4518,(R (R u79 (R Z772 u77 77) 79) u80 80),(R (R u79 (R Z772 u77 77) 79) u80 80)⟩,⟨(R u93 Z1490 93),Z5373,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2318 109),Z6368,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3326,Z7588,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3688,Z7838,(R u65 Z115 65)⟩,⟨(R u93 Z1070 93),Z4911,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1811,Z5553,Z1811,Z1811⟩,⟨Z2575,Z6758,Z2575,Z2575⟩⟩,⟨⟨(R u8 Z360 8),Z4080,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1307,Z5019,Z1307,Z1307⟩,⟨Z1964,Z5700,Z1964,Z1964⟩,⟨(R Z2786 u120 120),Z6906,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4355 u120 120),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1416,Z5150,Z1416,Z1416⟩,⟨(R Z2183 u108 108),Z6020,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R Z3049 u124 124),Z7307,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4547,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1510 29),(R Z5404 u120 120),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2356 109),(R Z6448 u64 64),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3418,Z7695,Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3527,Z7728,(R u65 Z22 65)⟩,⟨Z960,Z4595,Z960,Z960⟩,⟨(R u93 (R u79 Z1582 79) 93),Z5454,(R u93 (R u79 Z1582 79) 93),(R u93 (R u79 Z1582 79) 93)⟩,⟨(R Z2485 u80 80),Z6584,(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨Z182,Z3813,Z182,Z182⟩,⟨Z1131,Z4954,Z1131,Z1131⟩,⟨(R u44 Z1835 44),Z5601,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨Z2626,Z6816,Z2626,Z2626⟩⟩,⟨⟨Z475,Z4135,Z475,Z475⟩,⟨Z1347,Z5081,Z1347,Z1347⟩,⟨(R (R u39 Z2002 39) u47 47),Z5745,(R (R u39 Z2002 39) u47 47),(R (R u39 Z2002 39) u47 47)⟩,⟨(R (R Z2864 u24 24) u64 64),Z7007,(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R u44 Z580 44),Z4442,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨Z1442,Z5314,Z1442,Z1442⟩,⟨(R Z2239 u108 108),Z6136,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R (R Z3182 u61 61) u64 64),Z7519,(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3589,Z7754,(R u1 Z40 1)⟩,⟨Z999,(R Z4658 u120 120),Z999,Z999⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5495 u120 120),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2515 113),(R Z6672 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R Z244 u77 77),Z3868,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨(R Z1173 u24 24),Z4974,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R Z1868 u108 108),Z5638,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R (R Z2679 u120 120) u124 124),Z6845,(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩,⟨⟨Z500,Z4167,Z500,Z500⟩,⟨Z1380,Z5102,Z1380,Z1380⟩,⟨(R u8 Z2048 8),(R Z5803 u120 120),(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨(R u60 Z2958 60),Z7060,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z671,Z4494,Z671,Z671⟩,⟨(R u29 Z1470 29),Z5347,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u60 (R u44 Z2258 44) 60),Z6228,(R u60 (R u44 Z2258 44) 60),(R u60 (R u44 Z2258 44) 60)⟩,⟨(R u63 (R (R Z3237 u47 47) u61 61) 63),(R Z7556 u64 64),(R u63 (R (R Z3237 u47 47) u61 61) 63),(R u63 (R (R Z3237 u47 47) u61 61) 63)⟩⟩⟩,⟨⟨⟨Z87,Z3644,(R Z7796 u64 64),Z87⟩,⟨(R u88 Z1028 88),Z4702,(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨Z1756,Z5527,Z1756,Z1756⟩,⟨(R u49 Z2532 49),Z6726,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z296 u72 72),Z4051,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u88 (R Z1248 u72 72) 88),(R Z4998 u120 120),(R u88 (R Z1248 u72 72) 88),(R u88 (R Z1248 u72 72) 88)⟩,⟨Z1946,Z5670,Z1946,Z1946⟩,⟨Z2757,Z6870,Z2757,Z2757⟩⟩,⟨⟨(R Z535 u15 15),Z4296,(R Z535 u15 15),(R Z535 u15 15)⟩,⟨Z1403,Z5128,Z1403,Z1403⟩,⟨Z2136,Z5960,Z2136,Z2136⟩,⟨(R Z2998 u124 124),Z7207,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u16 (R u8 Z788 8) 16),Z4527,(R u16 (R u8 Z788 8) 16),(R u16 (R u8 Z788 8) 16)⟩,⟨(R u93 Z1497 93),(R Z5378 u120 120),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2323 109),Z6392,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3335,Z7606,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3733,(R Z7842 u64 64),(R u65 Z125 65)⟩,⟨(R u93 Z1083 93),Z4916,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1815,Z5566,Z1815,Z1815⟩,⟨(R u49 Z2586 49),Z6766,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u16 (R u8 Z368 8) 16),Z4088,(R u16 (R u8 Z368 8) 16),(R u16 (R u8 Z368 8) 16)⟩,⟨Z1322,(R Z5025 u120 120),Z1322,Z1322⟩,⟨Z1968,Z5712,Z1968,Z1968⟩,⟨Z2794,Z6951,Z2794,Z2794⟩⟩,⟨⟨(R u79 Z556 79),Z4374,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u60 Z1420 60),Z5155,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2187,Z6036,Z2187,Z2187⟩,⟨(R u60 (R u44 Z3055 44) 60),Z7326,(R u60 (R u44 Z3055 44) 60),(R u60 (R u44 Z3055 44) 60)⟩⟩,⟨⟨Z905,Z4556,Z905,Z905⟩,⟨(R u93 Z1530 93),(R Z5413 u120 120),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2360 109),Z6512,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3452,Z7701,Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3536,(R Z7732 u64 64),(R u65 Z26 65)⟩,⟨Z979,Z4603,Z979,Z979⟩,⟨Z1606,Z5459,Z1606,Z1606⟩,⟨(R u49 Z2494 49),(R Z6600 u64 64),(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R Z189 u72 72),Z3826,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u88 Z1135 88),Z4959,(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z1847,Z5606,Z1847,Z1847⟩,⟨(R u60 Z2642 60),Z6831,(R u60 Z2642 60),(R u60 Z2642 60)⟩⟩,⟨⟨Z483,Z4143,Z483,Z483⟩,⟨Z1352,Z5086,Z1352,Z1352⟩,⟨(R u39 Z2033 39),Z5769,(R u39 Z2033 39),(R u39 Z2033 39)⟩,⟨(R u49 Z2895 49),Z7014,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u44 (R u16 Z584 16) 44),Z4451,(R u44 (R u16 Z584 16) 44),(R u44 (R u16 Z584 16) 44)⟩,⟨Z1450,Z5322,Z1450,Z1450⟩,⟨(R u60 (R u44 Z2245 44) 60),Z6156,(R u60 (R u44 Z2245 44) 60),(R u60 (R u44 Z2245 44) 60)⟩,⟨Z3198,Z7523,Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3613,Z7761,(R u1 Z44 1)⟩,⟨Z1009,Z4675,Z1009,Z1009⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5509,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2519 113),Z6684,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u8 Z261 8),Z3876,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨(R u88 Z1179 88),Z4980,(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨(R u45 (R u39 Z1873 39) 45),(R Z5648 u120 120),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u113 Z2713 113),Z6850,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z504,Z4172,Z504,Z504⟩,⟨Z1384,Z5110,Z1384,Z1384⟩,⟨(R (R Z2077 u103 103) u120 120),(R Z5812 u120 120),(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨Z2978,Z7120,Z2978,Z2978⟩⟩,⟨⟨(R (R Z718 u77 77) u80 80),(R Z4499 u120 120),(R (R Z718 u77 77) u80 80),(R (R Z718 u77 77) u80 80)⟩,⟨(R u29 Z1475 29),Z5357,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2299 45),Z6252,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R (R Z3313 u124 124) u127 127),(R Z7566 u64 64),(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3671,Z7806,(R u1 Z91 1)⟩,⟨(R u88 Z1032 88),(R Z4715 u120 120),(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨Z1761,Z5535,Z1761,Z1761⟩,⟨(R u113 Z2552 113),Z6743,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u39 (R u8 Z310 8) 39),Z4062,(R u39 (R u8 Z310 8) 39),(R u39 (R u8 Z310 8) 39)⟩,⟨(R (R u88 (R Z1253 u72 72) 88) u120 120),Z5005,(R (R u88 (R Z1253 u72 72) 88) u120 120),(R (R u88 (R Z1253 u72 72) 88) u120 120)⟩,⟨Z1951,(R Z5676 u120 120),Z1951,Z1951⟩,⟨Z2777,Z6876,Z2777,Z2777⟩⟩,⟨⟨Z541,Z4308,Z541,Z541⟩,⟨Z1408,(R Z5134 u120 120),Z1408,Z1408⟩,⟨Z2156,Z5980,Z2156,Z2156⟩,⟨(R u63 (R u60 Z3005 60) 63),Z7259,(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨(R u16 (R u8 Z794 8) 16),Z4532,(R u16 (R u8 Z794 8) 16),(R u16 (R u8 Z794 8) 16)⟩,⟨(R u29 Z1502 29),Z5385,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2331 45),Z6412,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3352,Z7625,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3739,(R Z7847 u64 64),(R u65 Z129 65)⟩,⟨Z1101,Z4939,Z1101,Z1101⟩,⟨Z1821,(R Z5573 u120 120),Z1821,Z1821⟩,⟨(R u49 Z2590 49),Z6793,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u1 Z408 1),Z4101,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1329,(R Z5038 u120 120),Z1329,Z1329⟩,⟨Z1973,Z5719,Z1973,Z1973⟩,⟨(R u39 Z2803 39),Z6966,(R u39 Z2803 39),(R u39 Z2803 39)⟩⟩,⟨⟨Z565,Z4395,Z565,Z565⟩,⟨Z1424,(R Z5161 u120 120),Z1424,Z1424⟩,⟨(R u44 Z2198 44),Z6068,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u60 (R u44 Z3062 44) 60),Z7390,(R u60 (R u44 Z3062 44) 60),(R u60 (R u44 Z3062 44) 60)⟩⟩,⟨⟨Z920,Z4567,Z920,Z920⟩,⟨(R u93 Z1534 93),Z5426,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2364 109),Z6528,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3488,Z7708,Z3488,Z3488⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3496,Z7719,(R u1 Z5 1)⟩,⟨Z932,(R Z4574 u120 120),Z932,Z932⟩,⟨(R u29 Z1555 29),Z5437,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2435,Z6552,Z2435,Z2435⟩⟩,⟨⟨(R u8 Z158 8),Z3769,(R Z7852 u64 64),(R u8 Z158 8)⟩,⟨(R Z1118 u24 24),Z4945,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R u44 Z1827 44),Z5588,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u113 Z2605 113),Z6804,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4107 u120 120),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1336,Z5049,Z1336,Z1336⟩,⟨(R u39 Z1984 39),Z5733,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R (R (R Z2837 u103 103) u120 120) u127 127),Z6987,(R (R (R Z2837 u103 103) u120 120) u127 127),(R (R (R Z2837 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R u44 (R u16 Z572 16) 44),(R Z4408 u120 120),(R u44 (R u16 Z572 16) 44),(R u44 (R u16 Z572 16) 44)⟩,⟨(R u60 Z1429 60),Z5176,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨Z2230,Z6092,Z2230,Z2230⟩,⟨(R (R u60 Z3074 60) u64 64),Z7493,(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3564,Z7738,(R u65 Z32 65)⟩,⟨Z986,Z4614,Z986,Z986⟩,⟨(R u88 Z1643 88),Z5471,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u113 Z2508 113),Z6624,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3835,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1148,Z4966,Z1148,Z1148⟩,⟨Z1856,Z5619,Z1856,Z1856⟩,⟨Z2651,Z6837,Z2651,Z2651⟩⟩,⟨⟨Z491,Z4152,Z491,Z491⟩,⟨Z1357,Z5092,Z1357,Z1357⟩,⟨(R u39 (R u8 Z2039 8) 39),(R Z5779 u120 120),(R u39 (R u8 Z2039 8) 39),(R u39 (R u8 Z2039 8) 39)⟩,⟨(R u113 Z2933 113),Z7027,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z605,Z4470,Z605,Z605⟩,⟨(R Z1461 u124 124),Z5335,(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u44 Z2251 44),Z6196,(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨Z3208,Z7540,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3632,Z7774,(R u65 Z65 65)⟩,⟨(R u88 Z1021 88),(R Z4680 u120 120),(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨Z1735,Z5516,Z1735,Z1735⟩,⟨(R u49 Z2525 49),(R Z6700 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z283,Z3881,Z283,Z283⟩,⟨Z1186,Z4986,Z1186,Z1186⟩,⟨(R Z1920 u103 103),Z5658,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2736,Z6857,Z2736,Z2736⟩⟩,⟨⟨Z509,Z4183,Z509,Z509⟩,⟨Z1391,Z5118,Z1391,Z1391⟩,⟨(R u45 Z2084 45),Z5845,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2991,Z7148,Z2991,Z2991⟩⟩,⟨⟨(R u79 Z767 79),Z4515,(R u79 Z767 79),(R u79 Z767 79)⟩,⟨(R u93 Z1486 93),Z5364,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2314 109),Z6352,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3318,Z7584,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3682,(R Z7814 u64 64),(R u1 Z102 1)⟩,⟨Z1042,Z4908,Z1042,Z1042⟩,⟨Z1789,(R Z5547 u120 120),Z1789,Z1789⟩,⟨(R u113 Z2557 113),Z6751,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u16 (R u8 Z355 8) 16),Z4075,(R u16 (R u8 Z355 8) 16),(R u16 (R u8 Z355 8) 16)⟩,⟨(R u93 Z1287 93),Z5015,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1960,(R Z5694 u120 120),Z1960,Z1960⟩,⟨(R Z2783 u120 120),(R Z6883 u64 64),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z546,Z4350,Z546,Z546⟩,⟨Z1413,Z5143,Z1413,Z1413⟩,⟨Z2179,Z6008,Z2179,Z2179⟩,⟨(R (R Z3046 u124 124) u127 127),(R Z7289 u64 64),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4539 u120 120),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1507 29),(R Z5399 u120 120),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2337 45),Z6436,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3412,Z7688,Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3505,Z7724,(R u65 Z19 65)⟩,⟨Z941,Z4583,Z941,Z941⟩,⟨(R u63 (R u29 Z1568 29) 63),Z5444,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R Z2482 u108 108),(R Z6568 u64 64),(R Z2482 u108 108),(R Z2482 u108 108)⟩⟩,⟨⟨Z176,Z3799,Z176,Z176⟩,⟨(R u88 Z1124 88),Z4950,(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨(R u44 Z1832 44),(R Z5594 u120 120),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u113 Z2615 113),Z6810,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z459,Z4126,Z459,Z459⟩,⟨Z1343,Z5077,Z1343,Z1343⟩,⟨(R (R u39 Z1999 39) u47 47),(R Z5739 u120 120),(R (R u39 Z1999 39) u47 47),(R (R u39 Z1999 39) u47 47)⟩,⟨Z2843,(R Z6991 u64 64),Z2843,Z2843⟩⟩,⟨⟨(R u16 Z577 16),Z4426,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1434,(R Z5183 u120 120),Z1434,Z1434⟩,⟨(R Z2236 u108 108),Z6120,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3158,Z7514,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3575,Z7743,(R u1 Z37 1)⟩,⟨Z993,Z4652,Z993,Z993⟩,⟨(R Z1655 u80 80),Z5488,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2512 113),Z6660,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3860,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1170 u24 24),Z4970,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R Z1865 u108 108),Z5632,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R (R Z2676 u120 120) u124 124),Z6842,(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨Z497,Z4162,Z497,Z497⟩,⟨Z1365,Z5097,Z1365,Z1365⟩,⟨Z2044,(R Z5798 u120 120),Z2044,Z2044⟩,⟨(R u60 Z2947 60),Z7032,(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z4480,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R Z1465 u124 124),Z5342,(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u44 Z2255 44),Z6216,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z7544,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3639,(R Z7786 u64 64),(R u65 Z69 65)⟩,⟨Z1025,(R Z4694 u120 120),Z1025,Z1025⟩,⟨Z1750,Z5522,Z1750,Z1750⟩,⟨(R u49 Z2529 49),(R Z6712 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z293,Z3885,Z293,Z293⟩,⟨(R u88 Z1229 88),Z4993,(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨Z1940,Z5666,Z1940,Z1940⟩,⟨Z2750,Z6861,Z2750,Z2750⟩⟩,⟨⟨Z522,Z4274,Z522,Z522⟩,⟨Z1396,(R Z5123 u120 120),Z1396,Z1396⟩,⟨(R u109 Z2121 109),(R Z5858 u120 120),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z2995 u124 124),(R Z7166 u64 64),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R (R u79 (R Z773 u77 77) 79) u80 80),Z4519,(R (R u79 (R Z773 u77 77) 79) u80 80),(R (R u79 (R Z773 u77 77) 79) u80 80)⟩,⟨(R u93 Z1492 93),Z5375,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2319 109),Z6372,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3328,Z7589,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3710,(R Z7839 u64 64),(R u65 Z116 65)⟩,⟨(R u93 Z1076 93),Z4912,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1812 u103 103),Z5554,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2576 49),Z6759,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u16 (R u8 Z362 8) 16),Z4083,(R u16 (R u8 Z362 8) 16),(R u16 (R u8 Z362 8) 16)⟩,⟨Z1309,Z5022,Z1309,Z1309⟩,⟨Z1965,Z5708,Z1965,Z1965⟩,⟨Z2787,Z6911,Z2787,Z2787⟩⟩,⟨⟨(R u79 Z551 79),(R Z4356 u120 120),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u60 Z1417 60),Z5151,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R Z2184 u108 108),Z6024,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R (R Z3050 u124 124) u127 127),Z7312,(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4548,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1527 93),Z5406,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2357 109),Z6496,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3422,Z7697,Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3528,(R Z7729 u64 64),(R u65 Z23 65)⟩,⟨Z962,Z4599,Z962,Z962⟩,⟨(R u93 Z1590 93),Z5455,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R (R Z2486 u80 80) u108 108),Z6588,(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩⟩,⟨⟨Z183,Z3816,Z183,Z183⟩,⟨(R u88 Z1132 88),Z4955,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨(R u44 Z1836 44),Z5602,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨Z2628,(R Z6817 u64 64),Z2628,Z2628⟩⟩,⟨⟨Z478,Z4136,Z478,Z478⟩,⟨Z1348,Z5082,Z1348,Z1348⟩,⟨(R (R u39 Z2003 39) u47 47),(R Z5757 u120 120),(R (R u39 Z2003 39) u47 47),(R (R u39 Z2003 39) u47 47)⟩,⟨(R (R Z2865 u24 24) u64 64),Z7010,(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨(R u44 Z581 44),Z4444,(R u44 Z581 44),(R u44 Z581 44)⟩,⟨Z1444,Z5317,Z1444,Z1444⟩,⟨(R Z2240 u108 108),Z6140,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R Z3183 u61 61),Z7520,(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3591,Z7756,(R u1 Z41 1)⟩,⟨Z1003,(R Z4659 u120 120),Z1003,Z1003⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5497,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2516 113),Z6676,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z247,Z3873,Z247,Z247⟩,⟨(R u88 Z1175 88),(R Z4975 u120 120),(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨(R Z1869 u108 108),(R Z5639 u120 120),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R (R Z2680 u120 120) u124 124),Z6846,(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩,⟨⟨Z501,Z4168,Z501,Z501⟩,⟨Z1381,Z5104,Z1381,Z1381⟩,⟨(R u8 Z2049 8),Z5805,(R u8 Z2049 8),(R u8 Z2049 8)⟩,⟨(R u60 Z2959 60),Z7087,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R u16 Z682 16),Z4495,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u29 Z1471 29),Z5350,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u60 (R u44 Z2259 44) 60),(R Z6232 u64 64),(R u60 (R u44 Z2259 44) 60),(R u60 (R u44 Z2259 44) 60)⟩,⟨Z3306,Z7559,Z3306,Z3306⟩⟩⟩,⟨⟨⟨Z88,Z3647,Z7803,Z88⟩,⟨Z1029,Z4703,Z1029,Z1029⟩,⟨Z1757,(R Z5528 u120 120),Z1757,Z1757⟩,⟨(R u113 Z2549 113),Z6728,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z297 u72 72),Z4052,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R (R u88 (R Z1250 u72 72) 88) u120 120),Z5000,(R (R u88 (R Z1250 u72 72) 88) u120 120),(R (R u88 (R Z1250 u72 72) 88) u120 120)⟩,⟨Z1947,Z5673,Z1947,Z1947⟩,⟨Z2759,Z6871,Z2759,Z2759⟩⟩,⟨⟨Z536,(R Z4298 u120 120),Z536,Z536⟩,⟨Z1404,Z5131,Z1404,Z1404⟩,⟨(R u44 Z2150 44),Z5964,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z2999,Z7243,Z2999,Z2999⟩⟩,⟨⟨(R u16 Z789 16),Z4528,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u93 (R Z1499 u77 77) 93),Z5380,(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u109 Z2325 109),Z6396,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3339,Z7618,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3735,Z7844,(R u65 Z126 65)⟩,⟨(R u93 Z1088 93),(R Z4917 u120 120),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R Z1817 u103 103),Z5567,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2587 49),Z6769,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u16 (R u8 Z371 8) 16),Z4095,(R u16 (R u8 Z371 8) 16),(R u16 (R u8 Z371 8) 16)⟩,⟨Z1323,Z5027,Z1323,Z1323⟩,⟨Z1969,(R Z5713 u120 120),Z1969,Z1969⟩,⟨(R u63 (R u39 Z2795 39) 63),Z6955,(R u63 (R u39 Z2795 39) 63),(R u63 (R u39 Z2795 39) 63)⟩⟩,⟨⟨(R u79 Z557 79),Z4378,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1421,Z5158,Z1421,Z1421⟩,⟨(R Z2188 u108 108),Z6052,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u60 Z3056 60),Z7344,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z906,Z4563,Z906,Z906⟩,⟨(R u93 Z1531 93),Z5419,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2361 109),Z6516,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3454,Z7702,Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3538,Z7733,(R u65 Z27 65)⟩,⟨Z980,Z4604,Z980,Z980⟩,⟨(R (R Z1628 u24 24) u64 64),Z5464,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u49 Z2497 49),Z6608,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R Z190 u72 72),Z3827,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u88 Z1137 88),Z4960,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z1848,Z5608,Z1848,Z1848⟩,⟨(R u60 Z2645 60),Z6833,(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨Z485,Z4146,Z485,Z485⟩,⟨Z1353,Z5088,Z1353,Z1353⟩,⟨(R u39 (R u8 Z2034 8) 39),(R Z5770 u120 120),(R u39 (R u8 Z2034 8) 39),(R u39 (R u8 Z2034 8) 39)⟩,⟨(R Z2916 u61 61),(R Z7015 u64 64),(R Z2916 u61 61),(R Z2916 u61 61)⟩⟩,⟨⟨(R u44 Z585 44),Z4452,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1451,(R Z5323 u120 120),Z1451,Z1451⟩,⟨(R u44 Z2246 44),Z6160,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z3199,Z7525,Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3614,(R Z7762 u64 64),(R u1 Z45 1)⟩,⟨Z1013,Z4676,Z1013,Z1013⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5510,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2521 113),(R Z6688 u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u8 Z262 8),Z3877,(R u8 Z262 8),(R u8 Z262 8)⟩,⟨(R u88 Z1180 88),Z4981,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨(R u45 (R u39 Z1885 39) 45),Z5653,(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,⟨(R u113 Z2714 113),Z6851,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z505,(R Z4174 u120 120),Z505,Z505⟩,⟨Z1385,(R Z5111 u120 120),Z1385,Z1385⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),Z5838,(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,⟨Z2979,Z7124,Z2979,Z2979⟩⟩,⟨⟨(R (R Z719 u77 77) u80 80),(R Z4500 u120 120),(R (R Z719 u77 77) u80 80),(R (R Z719 u77 77) u80 80)⟩,⟨(R u29 Z1477 29),Z5358,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2301 45),Z6272,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R (R Z3314 u120 120) u127 127),Z7579,(R (R Z3314 u120 120) u127 127),(R (R Z3314 u120 120) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3672,Z7809,(R u1 Z92 1)⟩,⟨(R u88 Z1033 88),(R Z4716 u120 120),(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨Z1762,Z5536,Z1762,Z1762⟩,⟨(R u113 Z2553 113),Z6745,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u79 Z340 79),Z4064,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1254,Z5006,Z1254,Z1254⟩,⟨Z1953,Z5687,Z1953,Z1953⟩,⟨Z2778,(R Z6877 u64 64),Z2778,Z2778⟩⟩,⟨⟨Z542,Z4326,Z542,Z542⟩,⟨Z1409,Z5138,Z1409,Z1409⟩,⟨Z2161,Z5988,Z2161,Z2161⟩,⟨(R u63 (R u60 Z3006 60) 63),Z7270,(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨(R u16 (R u8 Z795 8) 16),Z4534,(R u16 (R u8 Z795 8) 16),(R u16 (R u8 Z795 8) 16)⟩,⟨(R u29 Z1503 29),(R Z5386 u120 120),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2332 45),Z6416,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3355,(R Z7626 u64 64),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3756,(R Z7848 u64 64),(R u65 Z130 65)⟩,⟨Z1102,Z4940,Z1102,Z1102⟩,⟨Z1822,Z5575,Z1822,Z1822⟩,⟨(R u49 Z2591 49),Z6795,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u1 Z420 1),Z4102,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1330,Z5042,Z1330,Z1330⟩,⟨Z1974,Z5720,Z1974,Z1974⟩,⟨(R u63 (R u39 Z2807 39) 63),Z6982,(R u63 (R u39 Z2807 39) 63),(R u63 (R u39 Z2807 39) 63)⟩⟩,⟨⟨Z567,Z4402,Z567,Z567⟩,⟨Z1425,Z5163,Z1425,Z1425⟩,⟨(R u44 Z2199 44),Z6072,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨(R u60 (R u44 Z3066 44) 60),Z7393,(R u60 (R u44 Z3066 44) 60),(R u60 (R u44 Z3066 44) 60)⟩⟩,⟨⟨Z924,Z4568,Z924,Z924⟩,⟨(R u93 Z1535 93),(R Z5427 u120 120),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2365 109),(R Z6532 u64 64),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3489,Z7709,Z3489,Z3489⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3498,Z7720,(R u1 Z9 1)⟩,⟨Z933,(R Z4575 u120 120),Z933,Z933⟩,⟨(R u63 (R u29 Z1557 29) 63),Z5438,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u44 (R u16 Z2453 16) 44),Z6556,(R u44 (R u16 Z2453 16) 44),(R u44 (R u16 Z2453 16) 44)⟩⟩,⟨⟨(R u8 Z160 8),Z3773,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨(R Z1119 u24 24),Z4946,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1828,Z5591,Z1828,Z1828⟩,⟨(R u113 Z2612 113),(R Z6805 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4108 u120 120),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1337,(R Z5052 u120 120),Z1337,Z1337⟩,⟨(R u39 Z1987 39),(R Z5734 u120 120),(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R (R (R Z2838 u103 103) u120 120) u127 127),Z6988,(R (R (R Z2838 u103 103) u120 120) u127 127),(R (R (R Z2838 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z573,Z4414,Z573,Z573⟩,⟨(R u60 Z1431 60),Z5178,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨Z2231,Z6096,Z2231,Z2231⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7495,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3566,Z7739,(R u65 Z34 65)⟩,⟨Z989,Z4615,Z989,Z989⟩,⟨Z1645,Z5474,Z1645,Z1645⟩,⟨(R u113 Z2509 113),(R Z6625 u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3837,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1161,Z4967,Z1161,Z1161⟩,⟨Z1857,Z5620,Z1857,Z1857⟩,⟨Z2664,(R Z6838 u64 64),Z2664,Z2664⟩⟩,⟨⟨Z492,Z4154,Z492,Z492⟩,⟨Z1358,Z5093,Z1358,Z1358⟩,⟨(R u39 (R u8 Z2040 8) 39),Z5781,(R u39 (R u8 Z2040 8) 39),(R u39 (R u8 Z2040 8) 39)⟩,⟨(R u113 Z2939 113),Z7028,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R Z612 u80 80),Z4471,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R Z1462 u124 124),(R Z5336 u120 120),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u60 (R u44 Z2252 44) 60),Z6200,(R u60 (R u44 Z2252 44) 60),(R u60 (R u44 Z2252 44) 60)⟩,⟨Z3209,Z7541,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3633,Z7783,(R u65 Z66 65)⟩,⟨(R u88 Z1022 88),Z4686,(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨Z1736,(R Z5517 u120 120),Z1736,Z1736⟩,⟨(R u49 Z2526 49),Z6704,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z290,Z3882,Z290,Z290⟩,⟨Z1193,(R Z4987 u120 120),Z1193,Z1193⟩,⟨Z1924,(R Z5659 u120 120),Z1924,Z1924⟩,⟨Z2743,Z6858,Z2743,Z2743⟩⟩,⟨⟨Z510,Z4184,Z510,Z510⟩,⟨Z1393,Z5120,Z1393,Z1393⟩,⟨(R u109 Z2110 109),(R Z5848 u120 120),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2992,Z7149,Z2992,Z2992⟩⟩,⟨⟨(R u79 Z768 79),Z4516,(R u79 Z768 79),(R u79 Z768 79)⟩,⟨(R u93 Z1488 93),Z5368,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2315 109),Z6360,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3319,Z7586,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3684,Z7834,(R u1 Z103 1)⟩,⟨(R u29 Z1044 29),Z4909,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1799,Z5549,Z1799,Z1799⟩,⟨(R u113 Z2558 113),Z6753,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u8 Z357 8),Z4078,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨(R u93 Z1292 93),Z5016,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1962,Z5696,Z1962,Z1962⟩,⟨(R Z2784 u120 120),Z6890,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z547,Z4351,Z547,Z547⟩,⟨Z1414,(R Z5144 u120 120),Z1414,Z1414⟩,⟨Z2180,Z6012,Z2180,Z2180⟩,⟨(R (R Z3047 u124 124) u127 127),Z7290,(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4540 u120 120),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1508 29),Z5401,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2338 45),Z6440,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3413,Z7689,Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3506,Z7725,(R u65 Z20 65)⟩,⟨Z957,Z4584,Z957,Z957⟩,⟨(R u93 Z1580 93),Z5448,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R (R Z2483 u80 80) u108 108),Z6572,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩⟩,⟨⟨Z177,Z3800,Z177,Z177⟩,⟨(R u88 Z1125 88),Z4952,(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨(R u44 Z1833 44),Z5598,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u113 Z2616 113),Z6812,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z471,Z4128,Z471,Z471⟩,⟨Z1344,Z5078,Z1344,Z1344⟩,⟨(R u39 Z2000 39),Z5741,(R u39 Z2000 39),(R u39 Z2000 39)⟩,⟨Z2846,Z6995,Z2846,Z2846⟩⟩,⟨⟨(R u44 (R u16 Z578 16) 44),Z4432,(R u44 (R u16 Z578 16) 44),(R u44 (R u16 Z578 16) 44)⟩,⟨Z1440,Z5185,Z1440,Z1440⟩,⟨(R Z2237 u108 108),Z6128,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R (R Z3180 u61 61) u64 64),Z7516,(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3577,Z7744,(R u1 Z38 1)⟩,⟨Z997,Z4655,Z997,Z997⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5489,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2513 113),Z6664,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3861,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1171 u24 24),Z4972,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R Z1866 u108 108),Z5633,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R Z2677 u120 120),Z6843,(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z498,Z4163,Z498,Z498⟩,⟨Z1368,(R Z5098 u120 120),Z1368,Z1368⟩,⟨(R u8 Z2045 8),Z5800,(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨(R u60 Z2949 60),(R Z7033 u64 64),(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z4491,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u29 Z1468 29),Z5343,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u60 (R u44 Z2256 44) 60),Z6220,(R u60 (R u44 Z2256 44) 60),(R u60 (R u44 Z2256 44) 60)⟩,⟨(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),(R Z7545 u64 64),(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3641,Z7789,(R u65 Z70 65)⟩,⟨(R u88 Z1026 88),(R Z4695 u120 120),(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨Z1753,Z5523,Z1753,Z1753⟩,⟨(R u49 Z2530 49),Z6714,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z294 u72 72),Z3886,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u88 Z1232 88),Z4996,(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨Z1943,Z5667,Z1943,Z1943⟩,⟨Z2754,(R Z6862 u64 64),Z2754,Z2754⟩⟩,⟨⟨(R Z533 u15 15),Z4277,(R Z533 u15 15),(R Z533 u15 15)⟩,⟨Z1400,Z5125,Z1400,Z1400⟩,⟨(R u109 Z2122 109),(R Z5864 u120 120),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z2996 u124 124),Z7168,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R (R u79 (R Z774 u77 77) 79) u80 80),Z4520,(R (R u79 (R Z774 u77 77) 79) u80 80),(R (R u79 (R Z774 u77 77) 79) u80 80)⟩,⟨(R u93 Z1493 93),Z5376,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2320 109),Z6380,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3331,Z7591,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3719,Z7840,(R u65 Z117 65)⟩,⟨(R u93 Z1077 93),Z4914,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1813 u103 103),(R Z5555 u120 120),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2578 49),Z6761,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u16 (R u8 Z364 8) 16),Z4084,(R u16 (R u8 Z364 8) 16),(R u16 (R u8 Z364 8) 16)⟩,⟨Z1310,Z5023,Z1310,Z1310⟩,⟨Z1966,Z5710,Z1966,Z1966⟩,⟨Z2791,Z6912,Z2791,Z2791⟩⟩,⟨⟨Z554,Z4362,Z554,Z554⟩,⟨Z1418,Z5152,Z1418,Z1418⟩,⟨(R Z2185 u108 108),(R Z6025 u64 64),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R Z3051 u127 127),Z7314,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨Z883,Z4553,Z883,Z883⟩,⟨(R u93 Z1528 93),(R Z5408 u120 120),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2358 109),Z6500,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3427,Z7699,Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3530,Z7730,(R u65 Z24 65)⟩,⟨Z967,Z4600,Z967,Z967⟩,⟨(R u93 (R u79 Z1591 79) 93),Z5457,(R u93 (R u79 Z1591 79) 93),(R u93 (R u79 Z1591 79) 93)⟩,⟨(R (R Z2487 u80 80) u108 108),Z6592,(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩⟩,⟨⟨Z187,Z3817,Z187,Z187⟩,⟨(R u88 Z1133 88),Z4956,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨(R u44 Z1838 44),Z5603,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u60 Z2633 60),Z6829,(R u60 Z2633 60),(R u60 Z2633 60)⟩⟩,⟨⟨Z481,Z4138,Z481,Z481⟩,⟨Z1349,Z5083,Z1349,Z1349⟩,⟨Z2030,Z5759,Z2030,Z2030⟩,⟨(R (R Z2866 u24 24) u64 64),Z7011,(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R u16 Z582 16),Z4447,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1445,Z5318,Z1445,Z1445⟩,⟨Z2241,Z6148,Z2241,Z2241⟩,⟨Z3195,(R Z7521 u64 64),Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3594,Z7757,(R u1 Z42 1)⟩,⟨Z1004,(R Z4660 u120 120),Z1004,Z1004⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5499 u120 120),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2517 113),Z6680,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z256,Z3874,Z256,Z256⟩,⟨(R u88 Z1177 88),Z4977,(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨(R Z1870 u108 108),(R Z5643 u120 120),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u49 Z2682 49),(R Z6847 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z502,Z4170,Z502,Z502⟩,⟨Z1382,Z5105,Z1382,Z1382⟩,⟨(R u8 Z2050 8),(R Z5807 u120 120),(R u8 Z2050 8),(R u8 Z2050 8)⟩,⟨(R u60 Z2962 60),Z7118,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z696,Z4496,Z696,Z696⟩,⟨(R u29 Z1473 29),Z5352,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u60 (R u44 Z2261 44) 60),Z6240,(R u60 (R u44 Z2261 44) 60),(R u60 (R u44 Z2261 44) 60)⟩,⟨(R (R (R Z3311 u120 120) u124 124) u127 127),(R Z7560 u64 64),(R (R (R Z3311 u120 120) u124 124) u127 127),(R (R (R Z3311 u120 120) u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3649,Z7804,(R u1 Z89 1)⟩,⟨Z1030,Z4704,Z1030,Z1030⟩,⟨Z1759,Z5532,Z1759,Z1759⟩,⟨(R u113 Z2550 113),Z6729,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z299 u72 72),Z4058,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨(R (R u88 (R Z1251 u72 72) 88) u120 120),Z5002,(R (R u88 (R Z1251 u72 72) 88) u120 120),(R (R u88 (R Z1251 u72 72) 88) u120 120)⟩,⟨Z1948,Z5674,Z1948,Z1948⟩,⟨Z2769,Z6872,Z2769,Z2769⟩⟩,⟨⟨(R Z537 u15 15),(R Z4300 u120 120),(R Z537 u15 15),(R Z537 u15 15)⟩,⟨Z1406,Z5132,Z1406,Z1406⟩,⟨(R u44 Z2151 44),Z5968,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u63 (R u60 Z3000 60) 63),Z7245,(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩,⟨⟨(R u16 (R u8 Z791 8) 16),Z4530,(R u16 (R u8 Z791 8) 16),(R u16 (R u8 Z791 8) 16)⟩,⟨Z1500,Z5383,Z1500,Z1500⟩,⟨(R u109 (R Z2328 u77 77) 109),(R Z6400 u64 64),(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨Z3341,Z7621,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3737,(R Z7845 u64 64),(R u65 Z127 65)⟩,⟨Z1091,Z4919,Z1091,Z1091⟩,⟨Z1818,Z5570,Z1818,Z1818⟩,⟨(R u49 Z2588 49),Z6770,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R (R u8 Z376 8) u24 24),Z4099,(R (R u8 Z376 8) u24 24),(R (R u8 Z376 8) u24 24)⟩,⟨Z1327,Z5036,Z1327,Z1327⟩,⟨Z1971,Z5715,Z1971,Z1971⟩,⟨(R u63 Z2796 63),Z6957,(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨Z558,Z4383,Z558,Z558⟩,⟨(R u60 Z1422 60),Z5159,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨Z2189,Z6060,Z2189,Z2189⟩,⟨(R u60 (R u44 Z3060 44) 60),Z7356,(R u60 (R u44 Z3060 44) 60),(R u60 (R u44 Z3060 44) 60)⟩⟩,⟨⟨Z907,Z4564,Z907,Z907⟩,⟨(R u93 Z1532 93),Z5421,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2362 109),Z6520,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3455,(R Z7704 u64 64),Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3540,Z7735,(R u65 Z28 65)⟩,⟨Z983,(R Z4606 u120 120),Z983,Z983⟩,⟨(R u88 Z1637 88),Z5466,(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨(R u49 Z2505 49),Z6612,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z191,Z3829,Z191,Z191⟩,⟨Z1138,Z4961,Z1138,Z1138⟩,⟨Z1850,Z5610,Z1850,Z1850⟩,⟨(R u60 Z2646 60),Z6834,(R u60 Z2646 60),(R u60 Z2646 60)⟩⟩,⟨⟨Z486,Z4147,Z486,Z486⟩,⟨Z1354,Z5089,Z1354,Z1354⟩,⟨(R u39 Z2036 39),Z5772,(R u39 Z2036 39),(R u39 Z2036 39)⟩,⟨(R u113 Z2921 113),Z7022,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z593,(R Z4454 u120 120),Z593,Z593⟩,⟨Z1453,Z5325,Z1453,Z1453⟩,⟨(R u44 Z2247 44),(R Z6168 u64 64),(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z3205,Z7531,Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3615,Z7770,(R u65 Z62 65)⟩,⟨(R u88 Z1016 88),(R Z4677 u120 120),(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨Z1712,Z5512,Z1712,Z1712⟩,⟨Z2522,Z6692,Z2522,Z2522⟩⟩,⟨⟨(R u8 Z263 8),Z3878,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨(R u88 Z1181 88),Z4982,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨(R u109 Z1905 109),Z5654,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2726 113),Z6852,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z506,(R Z4175 u120 120),Z506,Z506⟩,⟨Z1388,Z5113,Z1388,Z1388⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),(R Z5839 u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,⟨Z2982,Z7129,Z2982,Z2982⟩⟩,⟨⟨(R (R Z720 u77 77) u80 80),Z4506,(R (R Z720 u77 77) u80 80),(R (R Z720 u77 77) u80 80)⟩,⟨(R (R u29 Z1483 29) u61 61),(R Z5359 u120 120),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u45 Z2306 45),Z6284,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R (R (R Z3315 u120 120) u124 124) u127 127),Z7580,(R (R (R Z3315 u120 120) u124 124) u127 127),(R (R (R Z3315 u120 120) u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3675,Z7810,(R u1 Z99 1)⟩,⟨(R u88 Z1034 88),Z4905,(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨Z1763,Z5537,Z1763,Z1763⟩,⟨(R u113 Z2554 113),Z6746,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u79 Z343 79),Z4066,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u29 Z1255 29),Z5007,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1954,Z5688,Z1954,Z1954⟩,⟨Z2780,Z6879,Z2780,Z2780⟩⟩,⟨⟨(R u79 Z543 79),Z4332,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1410,Z5139,Z1410,Z1410⟩,⟨Z2170,Z5992,Z2170,Z2170⟩,⟨(R u60 Z3009 60),Z7280,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R u16 (R u8 Z797 8) 16),Z4535,(R u16 (R u8 Z797 8) 16),(R u16 (R u8 Z797 8) 16)⟩,⟨(R u29 Z1504 29),Z5388,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2334 45),Z6420,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3357,Z7628,Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z141,Z3763,Z7849,Z141⟩,⟨Z1114,Z4941,Z1114,Z1114⟩,⟨(R u44 Z1823 44),(R Z5577 u120 120),(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u113 Z2602 113),Z6797,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z434 65),Z4103,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1331,(R Z5043 u120 120),Z1331,Z1331⟩,⟨Z1975,(R Z5721 u120 120),Z1975,Z1975⟩,⟨(R (R (R Z2834 u103 103) u120 120) u127 127),Z6983,(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R (R Z2834 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R u44 Z569 44),Z4403,(R u44 Z569 44),(R u44 Z569 44)⟩,⟨(R u60 Z1426 60),Z5172,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2209,Z6080,Z2209,Z2209⟩,⟨(R u60 Z3067 60),Z7490,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z926,Z4571,Z926,Z926⟩,⟨(R u93 Z1536 93),Z5429,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2409 109),Z6536,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3491,Z7710,Z3491,Z3491⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3500,Z7721,(R u1 Z11 1)⟩,⟨Z934,(R Z4576 u120 120),Z934,Z934⟩,⟨(R u29 Z1564 29),(R Z5439 u120 120),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2469,Z6560,Z2469,Z2469⟩⟩,⟨⟨Z165,Z3793,Z165,Z165⟩,⟨(R Z1121 u24 24),Z4947,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u44 Z1829 44),Z5592,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u113 Z2613 113),Z6807,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u65 Z452 65),Z4114,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1341,Z5073,Z1341,Z1341⟩,⟨(R u39 Z1996 39),Z5736,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R (R Z2839 u103 103) u127 127),Z6989,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R u44 Z574 44),Z4416,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u60 Z1432 60),(R Z5179 u120 120),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨Z2232,(R Z6100 u64 64),Z2232,Z2232⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7500 u64 64),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨Z35,Z3568,(R Z7740 u64 64),Z35⟩,⟨Z991,Z4616,Z991,Z991⟩,⟨(R u88 Z1647 88),Z5475,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u113 Z2510 113),(R Z6628 u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3854,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1167,Z4968,Z1167,Z1167⟩,⟨Z1860,(R Z5621 u120 120),Z1860,Z1860⟩,⟨Z2670,Z6839,Z2670,Z2670⟩⟩,⟨⟨Z495,Z4155,Z495,Z495⟩,⟨Z1359,Z5095,Z1359,Z1359⟩,⟨Z2042,(R Z5784 u120 120),Z2042,Z2042⟩,⟨Z2942,Z7029,Z2942,Z2942⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z4474,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R Z1463 u124 124),Z5340,(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R u44 Z2253 44),Z6204,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨(R u63 Z3229 63),Z7542,(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3635,Z7784,(R u65 Z67 65)⟩,⟨Z1023,Z4687,Z1023,Z1023⟩,⟨Z1737,Z5519,Z1737,Z1737⟩,⟨(R u49 Z2527 49),(R Z6708 u64 64),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z291,Z3883,Z291,Z291⟩,⟨Z1200,Z4991,Z1200,Z1200⟩,⟨Z1936,Z5661,Z1936,Z1936⟩,⟨Z2748,Z6859,Z2748,Z2748⟩⟩,⟨⟨Z511,Z4254,Z511,Z511⟩,⟨Z1394,Z5121,Z1394,Z1394⟩,⟨(R u109 Z2115 109),(R Z5853 u120 120),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R Z2993 u124 124),Z7150,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R (R u79 (R Z771 u77 77) 79) u80 80),Z4517,(R (R u79 (R Z771 u77 77) 79) u80 80),(R (R u79 (R Z771 u77 77) 79) u80 80)⟩,⟨(R u93 Z1489 93),(R Z5369 u120 120),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2316 109),Z6364,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3323,(R Z7587 u64 64),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3686,Z7835,(R u1 Z104 1)⟩,⟨(R u29 Z1057 29),Z4910,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1800,Z5552,Z1800,Z1800⟩,⟨Z2574,Z6755,Z2574,Z2574⟩⟩,⟨⟨(R u16 (R u8 Z358 8) 16),Z4079,(R u16 (R u8 Z358 8) 16),(R u16 (R u8 Z358 8) 16)⟩,⟨Z1304,(R Z5017 u120 120),Z1304,Z1304⟩,⟨Z1963,(R Z5698 u120 120),Z1963,Z1963⟩,⟨Z2785,Z6896,Z2785,Z2785⟩⟩,⟨⟨Z548,Z4352,Z548,Z548⟩,⟨Z1415,Z5146,Z1415,Z1415⟩,⟨Z2182,Z6016,Z2182,Z2182⟩,⟨(R (R Z3048 u124 124) u127 127),(R Z7291 u64 64),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4546,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1509 29),Z5403,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2339 45),Z6444,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3417,Z7691,Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3512,(R Z7726 u64 64),(R u65 Z21 65)⟩,⟨Z959,Z4593,Z959,Z959⟩,⟨(R u93 Z1581 93),Z5449,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R (R Z2484 u80 80) u108 108),Z6580,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩⟩,⟨⟨Z181,Z3810,Z181,Z181⟩,⟨Z1127,Z4953,Z1127,Z1127⟩,⟨Z1834,Z5599,Z1834,Z1834⟩,⟨(R u113 Z2617 113),Z6813,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z472,Z4130,Z472,Z472⟩,⟨Z1345,Z5079,Z1345,Z1345⟩,⟨(R (R u39 Z2001 39) u47 47),(R Z5743 u120 120),(R (R u39 Z2001 39) u47 47),(R (R u39 Z2001 39) u47 47)⟩,⟨Z2852,Z7004,Z2852,Z2852⟩⟩,⟨⟨Z579,Z4436,Z579,Z579⟩,⟨Z1441,(R Z5188 u120 120),Z1441,Z1441⟩,⟨(R Z2238 u108 108),Z6132,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R (R Z3181 u61 61) u64 64),Z7518,(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3585,Z7745,(R u1 Z39 1)⟩,⟨Z998,Z4656,Z998,Z998⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5494,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2514 113),Z6668,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3866,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1172 u24 24),Z4973,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1867,(R Z5634 u120 120),Z1867,Z1867⟩,⟨(R Z2678 u124 124),Z6844,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z499,Z4166,Z499,Z499⟩,⟨Z1369,Z5100,Z1369,Z1369⟩,⟨(R u8 Z2046 8),Z5802,(R u8 Z2046 8),(R u8 Z2046 8)⟩,⟨(R u60 Z2957 60),(R Z7036 u64 64),(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4492,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1469 29),Z5345,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u44 Z2257 44),Z6224,(R u44 Z2257 44),(R u44 Z2257 44)⟩,⟨(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64),Z7555,(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3642,Z7792,(R u65 Z71 65)⟩,⟨(R u88 Z1027 88),(R Z4696 u120 120),(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨Z1755,Z5526,Z1755,Z1755⟩,⟨(R u49 Z2531 49),Z6720,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z295 u72 72),Z4050,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R u88 Z1238 88),Z4997,(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨Z1945,(R Z5668 u120 120),Z1945,Z1945⟩,⟨Z2755,Z6869,Z2755,Z2755⟩⟩,⟨⟨(R Z534 u15 15),Z4280,(R Z534 u15 15),(R Z534 u15 15)⟩,⟨Z1401,Z5127,Z1401,Z1401⟩,⟨Z2133,Z5956,Z2133,Z2133⟩,⟨Z2997,(R Z7169 u64 64),Z2997,Z2997⟩⟩,⟨⟨(R u79 (R Z776 u77 77) 79),Z4526,(R u79 (R Z776 u77 77) 79),(R u79 (R Z776 u77 77) 79)⟩,⟨(R u93 Z1495 93),Z5377,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2322 109),Z6388,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3333,Z7599,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3721,(R Z7841 u64 64),(R u65 Z118 65)⟩,⟨(R u93 Z1082 93),Z4915,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1814 u103 103),Z5557,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2579 49),Z6765,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u8 Z366 8),Z4087,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1321,Z5024,Z1321,Z1321⟩,⟨Z1967,Z5711,Z1967,Z1967⟩,⟨(R u63 Z2792 63),Z6948,(R u63 Z2792 63),(R u63 Z2792 63)⟩⟩,⟨⟨(R u79 Z555 79),Z4364,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1419,(R Z5153 u120 120),Z1419,Z1419⟩,⟨(R Z2186 u108 108),(R Z6028 u64 64),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u60 Z3054 60),Z7323,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z894,Z4555,Z894,Z894⟩,⟨(R u93 Z1529 93),Z5410,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2359 109),Z6504,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3451,Z7700,Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3531,(R Z7731 u64 64),(R u65 Z25 65)⟩,⟨Z970,Z4602,Z970,Z970⟩,⟨(R u93 (R u79 Z1593 79) 93),Z5458,(R u93 (R u79 Z1593 79) 93),(R u93 (R u79 Z1593 79) 93)⟩,⟨(R u49 Z2490 49),Z6596,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R Z188 u72 72),Z3823,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u88 Z1134 88),Z4957,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1845,(R Z5604 u120 120),Z1845,Z1845⟩,⟨(R u60 Z2639 60),Z6830,(R u60 Z2639 60),(R u60 Z2639 60)⟩⟩,⟨⟨Z482,Z4142,Z482,Z482⟩,⟨Z1350,(R Z5084 u120 120),Z1350,Z1350⟩,⟨(R u39 Z2032 39),Z5768,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨Z2893,Z7012,Z2893,Z2893⟩⟩,⟨⟨(R u44 (R u16 Z583 16) 44),Z4450,(R u44 (R u16 Z583 16) 44),(R u44 (R u16 Z583 16) 44)⟩,⟨Z1447,Z5321,Z1447,Z1447⟩,⟨(R u44 Z2243 44),Z6152,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3197,Z7522,Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3596,(R Z7758 u64 64),(R u1 Z43 1)⟩,⟨Z1005,Z4666,Z1005,Z1005⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5501,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2518 113),Z6681,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z257,Z3875,Z257,Z257⟩,⟨(R u88 Z1178 88),Z4979,(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨Z1871,Z5645,Z1871,Z1871⟩,⟨(R u113 Z2708 113),Z6848,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z503,Z4171,Z503,Z503⟩,⟨Z1383,Z5109,Z1383,Z1383⟩,⟨Z2067,Z5809,Z2067,Z2067⟩,⟨Z2965,Z7119,Z2965,Z2965⟩⟩,⟨⟨Z714,(R Z4498 u120 120),Z714,Z714⟩,⟨(R u29 Z1474 29),Z5353,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u60 (R u44 Z2262 44) 60),Z6244,(R u60 (R u44 Z2262 44) 60),(R u60 (R u44 Z2262 44) 60)⟩,⟨(R (R (R Z3312 u120 120) u124 124) u127 127),(R Z7563 u64 64),(R (R (R Z3312 u120 120) u124 124) u127 127),(R (R (R Z3312 u120 120) u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3651,Z7805,(R u1 Z90 1)⟩,⟨Z1031,(R Z4714 u120 120),Z1031,Z1031⟩,⟨Z1760,Z5533,Z1760,Z1760⟩,⟨(R u113 Z2551 113),Z6737,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z300,Z4060,Z300,Z300⟩,⟨(R (R u88 (R Z1252 u72 72) 88) u120 120),Z5003,(R (R u88 (R Z1252 u72 72) 88) u120 120),(R (R u88 (R Z1252 u72 72) 88) u120 120)⟩,⟨Z1950,Z5675,Z1950,Z1950⟩,⟨Z2770,(R Z6873 u64 64),Z2770,Z2770⟩⟩,⟨⟨(R u79 Z539 79),Z4306,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1407,Z5133,Z1407,Z1407⟩,⟨(R u44 Z2152 44),Z5976,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u60 Z3002 60),Z7246,(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩,⟨⟨(R u16 (R u8 Z792 8) 16),Z4531,(R u16 (R u8 Z792 8) 16),(R u16 (R u8 Z792 8) 16)⟩,⟨(R u29 Z1501 29),Z5384,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2329,Z6408,Z2329,Z2329⟩,⟨Z3351,(R Z7622 u64 64),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3738,Z7846,(R u65 Z128 65)⟩,⟨Z1095,Z4937,Z1095,Z1095⟩,⟨(R u44 Z1820 44),Z5572,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u49 Z2589 49),Z6773,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z406,Z4100,Z406,Z406⟩,⟨Z1328,Z5037,Z1328,Z1328⟩,⟨Z1972,Z5718,Z1972,Z1972⟩,⟨(R u39 Z2797 39),Z6965,(R u39 Z2797 39),(R u39 Z2797 39)⟩⟩,⟨⟨Z562,Z4384,Z562,Z562⟩,⟨(R u60 Z1423 60),Z5160,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u44 Z2197 44),Z6064,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R u60 Z3061 60),Z7364,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z908,Z4566,Z908,Z908⟩,⟨(R u93 Z1533 93),Z5422,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2363 109),Z6524,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3470,Z7706,Z3470,Z3470⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3543,Z7736,(R u65 Z29 65)⟩,⟨Z984,(R Z4607 u120 120),Z984,Z984⟩,⟨Z1639,Z5468,Z1639,Z1639⟩,⟨(R u113 Z2506 113),Z6616,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R Z192 u72 72),Z3830,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1140,(R Z4962 u120 120),Z1140,Z1140⟩,⟨Z1851,Z5612,Z1851,Z1851⟩,⟨Z2647,Z6835,Z2647,Z2647⟩⟩,⟨⟨Z488,Z4148,Z488,Z488⟩,⟨Z1355,Z5090,Z1355,Z1355⟩,⟨(R u39 (R u8 Z2037 8) 39),Z5774,(R u39 (R u8 Z2037 8) 39),(R u39 (R u8 Z2037 8) 39)⟩,⟨(R u113 Z2927 113),Z7024,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z594,(R Z4456 u120 120),Z594,Z594⟩,⟨Z1456,Z5330,Z1456,Z1456⟩,⟨(R u60 (R u44 Z2248 44) 60),Z6184,(R u60 (R u44 Z2248 44) 60),(R u60 (R u44 Z2248 44) 60)⟩,⟨Z3206,Z7533,Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3619,Z7771,(R u65 Z63 65)⟩,⟨Z1017,(R Z4678 u120 120),Z1017,Z1017⟩,⟨Z1733,Z5514,Z1733,Z1733⟩,⟨(R u49 Z2523 49),Z6696,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z281,Z3879,Z281,Z281⟩,⟨(R u88 Z1182 88),Z4984,(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨(R u109 Z1906 109),Z5656,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2731,Z6853,Z2731,Z2731⟩⟩,⟨⟨Z507,(R Z4176 u120 120),Z507,Z507⟩,⟨Z1389,Z5116,Z1389,Z1389⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),Z5841,(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,⟨Z2989,Z7134,Z2989,Z2989⟩⟩,⟨⟨(R (R Z721 u77 77) u80 80),Z4513,(R (R Z721 u77 77) u80 80),(R (R Z721 u77 77) u80 80)⟩,⟨(R u93 Z1484 93),Z5361,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R (R (R u45 Z2312 45) u47 47) u61 61),Z6288,(R (R (R u45 Z2312 45) u47 47) u61 61),(R (R (R u45 Z2312 45) u47 47) u61 61)⟩,⟨(R (R Z3316 u120 120) u124 124),Z7582,(R (R Z3316 u120 120) u124 124),(R (R Z3316 u120 120) u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3677,(R Z7811 u64 64),(R u1 Z100 1)⟩,⟨Z1035,Z4906,Z1035,Z1035⟩,⟨Z1765,(R Z5538 u120 120),Z1765,Z1765⟩,⟨(R u113 Z2555 113),Z6748,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4068,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u93 Z1281 93),(R Z5008 u120 120),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1956,(R Z5689 u120 120),Z1956,Z1956⟩,⟨(R Z2781 u120 120),(R Z6880 u64 64),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R u79 Z544 79),Z4336,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1411,Z5141,Z1411,Z1411⟩,⟨Z2171,Z5996,Z2171,Z2171⟩,⟨(R u63 Z3012 63),Z7281,(R u63 Z3012 63),(R u63 Z3012 63)⟩⟩,⟨⟨(R u16 (R Z800 u15 15) 16),Z4536,(R u16 (R Z800 u15 15) 16),(R u16 (R Z800 u15 15) 16)⟩,⟨(R u29 Z1505 29),Z5397,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2335 45),Z6428,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3359,(R Z7629 u64 64),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u8 Z147 8),Z3765,(R Z7850 u64 64),(R u8 Z147 8)⟩,⟨(R Z1116 u24 24),Z4942,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1825,Z5579,Z1825,Z1825⟩,⟨(R u113 Z2603 113),Z6798,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u65 Z440 65),Z4104,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1333,Z5045,Z1333,Z1333⟩,⟨Z1976,Z5723,Z1976,Z1976⟩,⟨(R (R Z2835 u120 120) u127 127),Z6984,(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩,⟨⟨(R u16 Z570 16),Z4404,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨Z1427,Z5173,Z1427,Z1427⟩,⟨(R Z2215 u47 47),Z6084,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u60 (R u44 Z3068 44) 60),Z7491,(R u60 (R u44 Z3068 44) 60),(R u60 (R u44 Z3068 44) 60)⟩⟩,⟨⟨Z930,Z4572,Z930,Z930⟩,⟨Z1553,Z5432,Z1553,Z1553⟩,⟨(R u109 (R u79 Z2412 79) 109),Z6540,(R u109 (R u79 Z2412 79) 109),(R u109 (R u79 Z2412 79) 109)⟩,⟨Z3493,(R Z7711 u64 64),Z3493,Z3493⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34224 ok34224)
