import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s30712 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3441021) (lf 57349) (lf 57349)) (node (lf 11068532857727317475340) (lf 139652339056726) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 57729259987013) (lf 1130537662458789992) (lf 57729259987013) (lf 57729259987013)) (node (lf 7047274537) (lf 8560181064089500958776) (lf 7047274537) (lf 7047274537))) (node (node (lf 83572078723204) (lf 918823944382414872) (lf 83572078723204) (lf 83572078723204)) (node (lf 64324987297813) (lf 7084369465202851627036) (lf 64324987297813) (lf 64324987297813)) (node (lf 12322848423588385046542) (lf 1153049057083326472) (lf 12322848423588385046542) (lf 12322848423588385046542)) (lf 2007157)) (node (node (lf 117110136283269) (lf 1144021519816441908) (lf 117110136283269) (lf 117110136283269)) (node (lf 101717107974297) (lf 8265042163909842763828) (lf 101717107974297) (lf 101717107974297)) (node (lf 1108007568553853078) (lf 96768163627040) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 9445881521099197104318)) (node (node (lf 14899724430) (lf 123155772080156) (lf 14899724430) (lf 14899724430)) (node (lf 1581121) (lf 1130494776941264932) (lf 1581121) (lf 1581121)) (node (lf 1153045214564942032) (lf 17181212708) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3440961))) (node (node (node (lf 1597587) (lf 10469269532) (lf 1597587) (lf 1597587)) (node (lf 8707709974640019669132) (lf 6641602569237720039448) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 128107132035269) (lf 96766150311944) (lf 128107132035269) (lf 128107132035269)) (node (lf 893035) (lf 1153055657374416952) (lf 893035) (lf 893035))) (node (node (lf 24740957888517) (lf 878300893853155356) (lf 24740957888517) (lf 24740957888517)) (node (lf 103915996881045) (lf 954862082686615592) (lf 103915996881045) (lf 103915996881045)) (node (lf 123159329734856) (lf 96766552965134) (lf 123159329734856) (lf 123159329734856)) (lf 69826975031351)) (node (node (lf 100615582834823) (lf 1008911876090257472) (lf 100615582834823) (lf 100615582834823)) (node (lf 417835) (lf 1130484879457419272) (lf 417835) (lf 417835)) (node (lf 1827019) (lf 1044936275599491104) (lf 1827019) (lf 1827019)) (lf 3383707)) (node (node (lf 88255274414891845003001860) (lf 105564659515436) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1153027620231151800) (lf 140754334040102) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1990851) (lf 8707691956389057855526) (lf 1990851) (lf 1990851)) (lf 3408207))) (node (node (node (lf 13221568645) (lf 12215148598) (lf 13221568645) (lf 13221568645)) (node (lf 96218744414351) (lf 7527082313574408159256) (lf 96218744414351) (lf 96218744414351)) (node (lf 1053954476615417994) (lf 7674593206973476683784) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 909419) (lf 129755660517446) (lf 909419) (lf 909419))) (node (node (lf 3154239495) (lf 98960543219752) (lf 3154239495) (lf 3154239495)) (node (lf 93696104730989123407855638) (lf 7379508371979579588652) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12544308438262509879364) (lf 91269397528596) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 16577896681)) (node (node (lf 18143619751945) (lf 1008922877850550356) (lf 18143619751945) (lf 18143619751945)) (node (lf 4362575901) (lf 1130517865075179532) (lf 4362575901) (lf 4362575901)) (node (lf 761885) (lf 16509747232) (lf 761885) (lf 761885)) (lf 3260709)) (node (node (lf 100617059360903) (lf 100067638165556) (lf 100617059360903) (lf 100617059360903)) (node (lf 46734412128261) (lf 1130537659237564472) (lf 46734412128261) (lf 46734412128261)) (node (lf 16443580645) (lf 936849889374634040) (lf 16443580645) (lf 16443580645)) (lf 3318163))) (node (node (node (lf 9597689991) (lf 14362632278) (lf 9597689991) (lf 9597689991)) (node (lf 3691421747) (lf 9371909843336049639448) (lf 3691421747) (lf 3691421747)) (node (lf 130306155323533) (lf 1153022668803866632) (lf 130306155323533) (lf 130306155323533)) (node (lf 7449976913) (lf 1153055658985029712) (lf 7449976913) (lf 7449976913))) (node (node (lf 46732801187861) (lf 1144008874291871788) (lf 46732801187861) (lf 46732801187861)) (node (lf 9076653869361651826838) (lf 7822239238048180518958) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 65426780905495) (lf 1153052356423565332) (lf 65426780905495) (lf 65426780905495)) (lf 2056427)) (node (node (lf 1286173) (lf 109961363914776) (lf 1286173) (lf 1286173)) (node (lf 4362592311) (lf 1130538756333289492) (lf 4362592311) (lf 4362592311)) (node (lf 1843423) (lf 1062946280089419812) (lf 1843423) (lf 1843423)) (lf 3391797)) (node (node (lf 57728185999369) (lf 112163071557696) (lf 57728185999369) (lf 57728185999369)) (node (lf 5839069255) (lf 1130538759688732742) (lf 5839069255) (lf 5839069255)) (node (lf 7986798663) (lf 16376004724) (lf 7986798663) (lf 7986798663)) (lf 3309929)))) (node (node (node (node (lf 1138821) (lf 3359103) (lf 1138821) (lf 1138821)) (node (lf 97318390292621) (lf 6420169582758764707864) (lf 97318390292621) (lf 97318390292621)) (node (lf 57729259986953) (lf 1130538762373087342) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638241481) (lf 8560226100085774745656) (lf 15638241481) (lf 15638241481))) (node (node (lf 109961364447366) (lf 963853888912908312) (lf 109961364447366) (lf 109961364447366)) (node (lf 93091568025196665124454420) (lf 7527136358968959959068) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 12322920488879004368910) (lf 936825693675978764) (lf 12322920488879004368910) (lf 12322920488879004368910)) (lf 7852433461)) (node (node (lf 7822230218758660702340) (lf 918841538581725238) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12416639129) (lf 7527136373262611120182) (lf 12416639129) (lf 12416639129)) (node (lf 761883) (lf 1044926379994693664) (lf 761883) (lf 761883)) (lf 141304358772929)) (node (node (lf 53330676293661) (lf 12080021544) (lf 53330676293661) (lf 53330676293661)) (node (lf 1441187619047702560) (lf 16845668388) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 1892581) (lf 1153051257985663012) (lf 1892581) (lf 1892581)) (lf 3547567))) (node (node (node (lf 1409359877) (lf 1335336) (lf 1409359877) (lf 1409359877)) (node (lf 61026049777679) (lf 7527046284777389129752) (lf 61026049777679) (lf 61026049777679)) (node (lf 1044949476249747652) (lf 1044909887320227848) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 7315497005) (lf 114362363281476) (lf 7315497005) (lf 7315497005))) (node (node (lf 112710479093899) (lf 878307490923020316) (lf 112710479093899) (lf 112710479093899)) (node (lf 9002857885867424759956) (lf 900825483422728232) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 123159329734856) (lf 135249460641806) (lf 123159329734856) (lf 123159329734856)) (lf 16577880247)) (node (node (lf 14429642899) (lf 918844288233209928) (lf 14429642899) (lf 14429642899)) (node (lf 1548459) (lf 1130512367248523272) (lf 1548459) (lf 1548459)) (node (lf 2056395) (lf 1062957271447273504) (lf 2056395) (lf 2056395)) (lf 3244303)) (node (node (lf 810742502000967812) (lf 117659287601196) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1597507) (lf 138002669371472) (lf 1597507) (lf 1597507)) (node (lf 1876069) (lf 108862791794726) (lf 1876069) (lf 1876069)) (lf 3391829))) (node (node (node (lf 11074183301) (lf 12885450816) (lf 11074183301) (lf 11074183301)) (node (lf 8781505959783715651750) (lf 7379517368183718068248) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 59928820162573) (lf 1153012773199069192) (lf 59928820162573) (lf 59928820162573)) (node (lf 8523735087) (lf 17181491270) (lf 8523735087) (lf 8523735087))) (node (node (lf 95667109314694) (lf 112163272884264) (lf 95667109314694) (lf 95667109314694)) (node (lf 101717107957911) (lf 7822239236948668891180) (lf 101717107957911) (lf 101717107957911)) (node (lf 117112149942421) (lf 1062946279015677972) (lf 117112149942421) (lf 117112149942421)) (lf 16577798329)) (node (node (lf 10330428900450345598996) (lf 1008923977362178134) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 499765) (lf 1130512367651176462) (lf 499765) (lf 499765)) (node (lf 14832804045) (lf 140753461166112) (lf 14832804045) (lf 14832804045)) (lf 3211559)) (node (node (lf 1035923583015338118) (lf 116560312827956) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 117111747322053) (lf 13153894427) (lf 117111747322053) (lf 117111747322053)) (node (lf 15906676933) (lf 1071957878195994680) (lf 15906676933) (lf 15906676933)) (lf 3473761))) (node (node (node (lf 10134610055) (lf 15033172035) (lf 10134610055) (lf 10134610055)) (node (lf 12148170899) (lf 963856087935942684) (lf 12148170899) (lf 12148170899)) (node (lf 8117504253868195217548) (lf 114358336749576) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 202317522370664) (lf 135255768875116) (lf 202317522370664) (lf 202317522370664))) (node (node (lf 99516339626131) (lf 864790095440904244) (lf 99516339626131) (lf 99516339626131)) (node (lf 31339772813353) (lf 9371846805035894243374) (lf 31339772813353) (lf 31339772813353)) (node (lf 12618104419007622332438) (lf 11812388886) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 208914457788476)) (node (node (lf 85837127663780156267462668) (lf 123155503644696) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 8523341879) (lf 137999715434528) (lf 8523341879) (lf 8523341879)) (node (lf 1843297) (lf 7305739405685070168100) (lf 1843297) (lf 1843297)) (lf 3408183)) (node (node (lf 11745468587) (lf 139650862661696) (lf 11745468587) (lf 11745468587)) (node (lf 98531217821732469624815622) (lf 1130531063778312272) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040927463) (lf 1071984266475061352) (lf 16040927463) (lf 16040927463)) (lf 3457393)))) (node (node (node (node (lf 1138823) (lf 3473791) (lf 1138823) (lf 1138823)) (node (lf 130304007577765) (lf 774702701744554008) (lf 130304007577765) (lf 130304007577765)) (node (lf 57729796874249) (lf 792714907404632072) (lf 57729796874249) (lf 57729796874249)) (node (lf 7315742795) (lf 130854232637496) (lf 7315742795) (lf 7315742795))) (node (node (lf 11476770955) (lf 1143997876692082712) (lf 11476770955) (lf 11476770955)) (node (lf 134702322573477) (lf 7896125283639350624284) (lf 134702322573477) (lf 134702322573477)) (node (lf 6510223433) (lf 11812306956) (lf 6510223433) (lf 6510223433)) (lf 16443547861)) (node (node (lf 47832447000599) (lf 1144014371850010678) (lf 47832447000599) (lf 47832447000599)) (node (lf 12953526425) (lf 8265042165009354391606) (lf 12953526425) (lf 12953526425)) (node (lf 680011) (lf 1441824) (lf 680011) (lf 680011)) (lf 3293443)) (node (node (lf 319523) (lf 13690830888) (lf 319523) (lf 319523)) (node (lf 141300197744825) (lf 140754334023716) (lf 141300197744825) (lf 141300197744825)) (node (lf 1876131) (lf 11812519974) (lf 1876131) (lf 1876131)) (lf 3162439))) (node (node (node (lf 2483134469) (lf 13087637548) (lf 2483134469) (lf 2483134469)) (node (lf 11142328850567594852366) (lf 6641611576436974796824) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1044949476249747592) (lf 6789140484234552836104) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 130307497500845) (lf 130855037943876) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 112711552835717) (lf 954852741669879836) (lf 112711552835717) (lf 112711552835717)) (node (lf 1499191) (lf 1008916274136809512) (lf 1499191) (lf 1499191)) (node (lf 14295916691) (lf 9932374036) (lf 14295916691) (lf 14295916691)) (lf 16577781975)) (node (node (lf 7896026202252887867526) (lf 1144024269602144328) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 2056383) (lf 1130531058946473992) (lf 2056383) (lf 2056383)) (node (lf 6510321741) (lf 1062963868517138464) (lf 6510321741) (lf 6510321741)) (lf 3375389)) (node (node (lf 8412526040113556504708) (lf 100067235512366) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 680003) (lf 138004682637422) (lf 680003) (lf 680003)) (node (lf 7047258149) (lf 127554489745446) (lf 7047258149) (lf 7047258149)) (lf 3424599))) (node (node (node (lf 1006706695) (lf 13690830883) (lf 1006706695) (lf 1006706695)) (node (lf 8781505959233624260750) (lf 7527136356769936703512) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 100344827939109294114947084) (lf 1044931879700856840) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 140203773485231) (lf 130855843250256) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 12013723795) (lf 123158389325864) (lf 12013723795) (lf 12013723795)) (node (lf 100617327796375) (lf 7896125292435443646508) (lf 100617327796375) (lf 100617327796375)) (node (lf 1098999269653364932) (lf 8707691946493453205524) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 17248886969)) (node (node (lf 101715094462601) (lf 1144037463741677664) (lf 101715094462601) (lf 101715094462601)) (node (lf 12953559221) (lf 1130534357884059662) (lf 12953559221) (lf 12953559221)) (node (lf 6510338135) (lf 7305658340891777351716) (lf 6510338135) (lf 6510338135)) (lf 3457321)) (node (node (lf 22542605918217) (lf 105565330604086) (lf 22542605918217) (lf 22542605918217)) (node (lf 125908377247941) (lf 1130534361507938372) (lf 125908377247941) (lf 125908377247941)) (node (lf 15369543845) (lf 13288996934) (lf 15369543845) (lf 15369543845)) (lf 3162467))) (node (node (node (lf 13355901063) (lf 17047249022) (lf 13355901063) (lf 13355901063)) (node (lf 16308920467) (lf 7527046286976412385308) (lf 16308920467) (lf 16308920467)) (node (lf 8707854109071898083468) (lf 1153035862943596552) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7986913395) (lf 17181868148) (lf 7986913395) (lf 7986913395))) (node (node (lf 99516339658901) (lf 954862087988478004) (lf 99516339658901) (lf 99516339658901)) (node (lf 31339772715033) (lf 9371909855430677545006) (lf 31339772715033) (lf 31339772715033)) (node (lf 118211661586583) (lf 8781587010278994346006) (lf 118211661586583) (lf 118211661586583)) (lf 1720444884563640382)) (node (node (lf 120958896808084) (lf 95667980976156) (lf 120958896808084) (lf 120958896808084)) (node (lf 1581247) (lf 114354578259995) (lf 1581247) (lf 1581247)) (node (lf 12986944728738600452128) (lf 8781478931584518651940) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3211577)) (node (node (lf 15772016811) (lf 116561923440716) (lf 15772016811) (lf 15772016811)) (node (lf 127008023044231) (lf 16846225512) (lf 127008023044231) (lf 127008023044231)) (node (lf 16577847527) (lf 140753327489132) (lf 16577847527) (lf 16577847527)) (lf 3211639)))) (node (node (node (node (lf 1204363) (lf 139651063988259) (lf 1204363) (lf 1204363)) (node (lf 6936768500368374268044) (lf 954846689523728408) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 110514274869385) (lf 82472499068936) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040943819) (lf 8707908139066776682552) (lf 16040943819) (lf 16040943819))) (node (node (lf 909820592747806859) (lf 774708756574732316) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 134702859493557) (lf 900815587817930792) (lf 134702859493557) (lf 134702859493557)) (node (lf 6510223437) (lf 8560226075896518934540) (lf 6510223437) (lf 6510223437)) (lf 1103514964915290292)) (node (node (lf 118207768879251) (lf 900825483422752832) (lf 118207768879251) (lf 118207768879251)) (node (lf 499739) (lf 9371909869724328706120) (lf 499739) (lf 499739)) (node (lf 1810643) (lf 17181311008) (lf 1810643) (lf 1810643)) (lf 3449251)) (node (node (lf 1466531) (lf 17046683688) (lf 1466531) (lf 1466531)) (node (lf 141300197728433) (lf 16845684774) (lf 141300197728433) (lf 141300197728433)) (node (lf 1892515) (lf 140749300875302) (lf 1892515) (lf 1892515)) (lf 3391821))) (node (node (node (lf 4630814725) (lf 12080021539) (lf 4630814725) (lf 4630814725)) (node (lf 97318524477583) (lf 7895990173451506008088) (lf 97318524477583) (lf 97318524477583)) (node (lf 876619) (lf 8781388844198808289288) (lf 876619) (lf 876619)) (node (lf 130307833036972) (lf 1153049061109858372) (lf 130307833036972) (lf 130307833036972))) (node (node (lf 918828891447050372) (lf 1008892084880957468) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 65424633258023) (lf 6641611587432091074604) (lf 65424633258023) (lf 65424633258023)) (node (lf 1744981) (lf 792723704303091732) (lf 1744981) (lf 1744981)) (lf 140204310323383)) (node (node (lf 31337759301653) (lf 1008918473160097859) (lf 31337759301653) (lf 31337759301653)) (node (lf 1126004373065187498) (lf 140754333794312) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 761941) (lf 15570108448) (lf 761941) (lf 761941)) (lf 3522845)) (node (node (lf 56628540153895) (lf 116559910174766) (lf 56628540153895) (lf 56628540153895)) (node (lf 1728707) (lf 1130512370469748792) (lf 1728707) (lf 1728707)) (node (lf 7852564549) (lf 8707908129171172032550) (lf 7852564549) (lf 7852564549)) (lf 3391835))) (node (node (node (lf 4764852231) (lf 14228414548) (lf 4764852231) (lf 4764852231)) (node (lf 105564995961004) (lf 7822338305145354944536) (lf 105564995961004) (lf 105564995961004)) (node (lf 112713566560397) (lf 101164197019656) (lf 112713566560397) (lf 112713566560397)) (node (lf 131407344877742) (lf 1153049061915164752) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 1220629) (lf 918841537910636588) (lf 1220629) (lf 1220629)) (node (lf 7010591510958326464662) (lf 7084360467899201519662) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9003002017000365523092) (lf 127553281785876) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 140753999036600)) (node (node (lf 101165338640532) (lf 95667712540696) (lf 101165338640532) (lf 101165338640532)) (node (lf 12685058205) (lf 1130504671472320532) (lf 12685058205) (lf 12685058205)) (node (lf 8523604055) (lf 1153012775078117412) (lf 8523604055) (lf 8523604055)) (lf 3408175)) (node (node (lf 57727112241161) (lf 117659958689846) (lf 57727112241161) (lf 57727112241161)) (node (lf 8412634141899923931268) (lf 1130531063107223622) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7047274567) (lf 1071971072335528016) (lf 7047274567) (lf 7047274567)) (lf 3342691))) (node (node (node (lf 9740205152082650513412) (lf 783715955561054232) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 64324987412501) (lf 7822203199355556839452) (lf 64324987412501) (lf 64324987412501)) (node (lf 7449747471) (lf 134149546344456) (lf 7449747471) (lf 7449747471)) (lf 16577880275)) (node (node (lf 117110136316053) (lf 1008905279020490804) (lf 117110136316053) (lf 117110136316053)) (node (lf 35737953443865) (lf 7822239241346715402292) (lf 35737953443865) (lf 35737953443865)) (node (lf 1108007568553951430) (lf 96768029392928) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 141304358953199)) (node (node (lf 14966513807) (lf 109961632350236) (lf 14966513807) (lf 14966513807)) (node (lf 17114325175) (lf 138004279394336) (lf 17114325175) (lf 17114325175)) (node (lf 141302345474257) (lf 8707755005684329529380) (lf 141302345474257) (lf 141302345474257)) (lf 3522875)) (node (node (lf 59926403964941) (lf 117661971955796) (lf 59926403964941) (lf 59926403964941)) (node (lf 8486466154191170060422) (lf 16846340214) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16577781927) (lf 107764488110136) (lf 16577781927) (lf 16577781927)) (lf 3219847))))) (node (node (node (node (node (lf 155653) (lf 3473789) (lf 155653) (lf 155653)) (node (lf 11068532865973856059404) (lf 139653010145376) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 40136939708425) (lf 1130538761970434152) (lf 40136939708425) (lf 40136939708425)) (node (lf 7047028777) (lf 8707755016679445807160) (lf 7047028777) (lf 7047028777))) (node (node (lf 900803497552822404) (lf 918817891968114712) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 93089501971846011145191444) (lf 7379517370382741323804) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 12322920481182422974478) (lf 9003074032256896827400) (lf 12322920481182422974478) (lf 12322920481182422974478)) (lf 7852679253)) (node (node (lf 6641530511650192507012) (lf 864791194952532022) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12416639157) (lf 9371846808334429126708) (lf 12416639157) (lf 12416639157)) (node (lf 778333) (lf 828753594659684384) (lf 778333) (lf 778333)) (lf 9408965512754617893054)) (node (node (lf 122058542596238) (lf 139648446742556) (lf 122058542596238) (lf 122058542596238)) (node (lf 11806208975238779568160) (lf 138000521789476) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 140752589668560) (lf 8707908128071660404772) (lf 140752589668560) (lf 140752589668560)) (lf 3473729))) (node (node (node (lf 7158066364012550996100) (lf 10940022812) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8707709976289488437388) (lf 6715389545532692463640) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 114912455598217) (lf 828737101985218568) (lf 114912455598217) (lf 114912455598217)) (node (lf 7315742765) (lf 108864805060676) (lf 7315742765) (lf 7315742765))) (node (node (lf 42334217805837) (lf 819740898585133084) (lf 42334217805837) (lf 42334217805837)) (node (lf 134702322458773) (lf 1144013269854748712) (lf 134702322458773) (lf 134702322458773)) (node (lf 14027423944) (lf 1153022669206519822) (lf 14027423944) (lf 14027423944)) (lf 13798732086116386390102)) (node (node (lf 118207768879239) (lf 1008913531800387648) (lf 118207768879239) (lf 118207768879239)) (node (lf 11584834534455200006170) (lf 138000521560072) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 2056415) (lf 1062950674377408544) (lf 2056415) (lf 2056415)) (lf 3178761)) (node (node (lf 88255274414894044026257412) (lf 109962706092076) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1153027620231151792) (lf 138001058758712) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1990819) (lf 8781478932684030279718) (lf 1990819) (lf 1990819)) (lf 3457359))) (node (node (node (lf 10000375941) (lf 12214362166) (lf 10000375941) (lf 10000375941)) (node (lf 131403384971407) (lf 7822230218754297856024) (lf 131403384971407) (lf 131403384971407)) (node (lf 1679437) (lf 91268592222216) (lf 1679437) (lf 1679437)) (node (lf 8523735143) (lf 130855172161606) (lf 8523735143) (lf 8523735143))) (node (node (lf 1215997189164187654) (lf 107214463729704) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 93696104703966975552176150) (lf 7527082324569524437036) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 12544200348022960848916) (lf 9002758786880050085908) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 16577896633)) (node (node (lf 31338296188949) (lf 1144030864524427348) (lf 31338296188949) (lf 31338296188949)) (node (lf 532541) (lf 16845471756) (lf 532541) (lf 532541)) (node (lf 15101305045) (lf 2097184) (lf 15101305045) (lf 15101305045)) (lf 3309861)) (node (node (lf 127005875364007) (lf 105565196386356) (lf 127005875364007) (lf 127005875364007)) (node (lf 97926681079912863791333380) (lf 140754334187576) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15638241477) (lf 12349472824) (lf 15638241477) (lf 15638241477)) (lf 3375457))) (node (node (node (lf 10134560903) (lf 14362001475) (lf 10134560903) (lf 10134560903)) (node (lf 3691405331) (lf 774704900767809564) (lf 3691405331) (lf 3691405331)) (node (lf 130306960629957) (lf 107761266884616) (lf 130306960629957) (lf 130306960629957)) (node (lf 7449944145) (lf 130857453863016) (lf 7449944145) (lf 7449944145))) (node (node (lf 86321931657363) (lf 1144021519413788718) (lf 86321931657363) (lf 86321931657363)) (node (lf 9076653868811560468630) (lf 8264961095818015064110) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12618104422856248672326) (lf 10066591766) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 208914994790492)) (node (node (lf 18143888187405) (lf 112160387203096) (lf 18143888187405) (lf 18143888187405)) (node (lf 4362592303) (lf 1130512368188047382) (lf 4362592303) (lf 4362592303)) (node (lf 17114587351) (lf 1098975077108449316) (lf 17114587351) (lf 17114587351)) (lf 3424565)) (node (node (lf 10920940896786378424328) (lf 116561118134336) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 6912811079) (lf 140754334302278) (lf 6912811079) (lf 6912811079)) (node (lf 7986798631) (lf 16510222454) (lf 7986798631) (lf 7986798631)) (lf 3285391)))) (node (node (node (node (lf 1204357) (lf 3383707) (lf 1204357) (lf 1204357)) (node (lf 130304007577771) (lf 6641530511643681980440) (lf 130304007577771) (lf 130304007577771)) (node (lf 57729796874309) (lf 140754334695542) (lf 57729796874309) (lf 57729796874309)) (node (lf 128108541542600) (lf 1153035866164822072) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 109961364447364) (lf 1008895936929988632) (lf 109961364447364) (lf 109961364447364)) (node (lf 101716973740197) (lf 7822284264148849655836) (lf 101716973740197) (lf 101716973740197)) (node (lf 1712209) (lf 792723703766220812) (lf 1712209) (lf 1712209)) (lf 13724904574675183108148)) (node (node (lf 7822230220957683957892) (lf 954870335600754742) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 106115288703129) (lf 7822284278442500816950) (lf 106115288703129) (lf 106115288703129)) (node (lf 778323) (lf 140748628738080) (lf 778323) (lf 778323)) (lf 17248821441)) (node (node (lf 53330676293657) (lf 12214255656) (lf 53330676293657) (lf 53330676293657)) (node (lf 1441187619047669792) (lf 1130533259848810532) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 1925349) (lf 1153052357497307172) (lf 1925349) (lf 1925349)) (lf 3178821))) (node (node (node (lf 2483101701) (lf 1597480) (lf 2483101701) (lf 2483101701)) (node (lf 11142112669538808283150) (lf 7822194189957278826520) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 936859236700815496) (lf 1062924286098145288) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 7315693613) (lf 1153035866970128452) (lf 7315693613) (lf 7315693613))) (node (node (lf 112711552835723) (lf 900827138327379996) (lf 112711552835723) (lf 112711552835723)) (node (lf 9002839869819446395028) (lf 918844280247222312) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 5839167571) (lf 82473304375316) (lf 5839167571) (lf 5839167571)) (lf 17114783975)) (node (node (lf 12282159239) (lf 963880277192015907) (lf 12282159239) (lf 12282159239)) (node (lf 2056381) (lf 1130517864806744072) (lf 2056381) (lf 2056381)) (node (lf 1126021967398977738) (lf 13288128544) (lf 1126021967398977738) (lf 1126021967398977738)) (lf 3277079)) (node (node (lf 1026919682631049378) (lf 123156845821996) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 565315) (lf 2056368) (lf 565315) (lf 565315)) (node (lf 7315726437) (lf 8781541983078813581350) (lf 7315726437) (lf 7315726437)) (lf 3424597))) (node (node (node (lf 13221666949) (lf 13087801408) (lf 13221666949) (lf 13221666949)) (node (lf 8781442908838841073806) (lf 7527091320773662916632) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 59928551661581) (lf 828759097586679816) (lf 59928551661581) (lf 59928551661581)) (node (lf 909359) (lf 9003056051943247773766) (lf 909359) (lf 909359))) (node (node (lf 10134659219) (lf 116561319460904) (lf 10134659219) (lf 10134659219)) (node (lf 101717107859607) (lf 7527136367765052981292) (lf 101717107859607) (lf 101717107859607)) (node (lf 134705007206597) (lf 7305739396888977145876) (lf 134705007206597) (lf 134705007206597)) (lf 17248985321)) (node (node (lf 10330428900450345582600) (lf 1144031961552699459) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 4094009373) (lf 16845488142) (lf 4094009373) (lf 4094009373)) (node (lf 14832803997) (lf 792724804888477732) (lf 14832803997) (lf 14832803997)) (lf 3260711)) (node (node (lf 1035927981061849222) (lf 117659824472116) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 125907840344261) (lf 16845930564) (lf 125907840344261) (lf 125907840344261)) (node (lf 15906676901) (lf 140749837828152) (lf 15906676901) (lf 15906676901)) (lf 3490145))) (node (node (node (lf 11208351879) (lf 15033983072) (lf 11208351879) (lf 11208351879)) (node (lf 16308936883) (lf 6420241642551826022428) (lf 16308936883) (lf 16308936883)) (node (lf 8707800064226900869260) (lf 8560226073697495678984) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 202317522370640) (lf 17181802604) (lf 202317522370640) (lf 202317522370640))) (node (node (lf 117108525670547) (lf 864790088998453300) (lf 117108525670547) (lf 117108525670547)) (node (lf 31339772813337) (lf 8265060175009817395246) (lf 31339772813337) (lf 31339772813337)) (node (lf 12618104422856248573974) (lf 8781478923887937257494) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 1711431637323710524)) (node (node (lf 103914386137229) (lf 139648178307096) (lf 103914386137229) (lf 103914386137229)) (node (lf 8523341871) (lf 138001057775648) (lf 8523341871) (lf 8523341871)) (node (lf 1585320401457348688) (lf 101166076067876) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3424567)) (node (node (lf 11611234443) (lf 117661166649416) (lf 11611234443) (lf 11611234443)) (node (lf 127008023060679) (lf 1130533262801600592) (lf 127008023060679) (lf 127008023060679)) (node (lf 16577798375) (lf 1099005864239333480) (lf 16577798375) (lf 16577798375)) (lf 3482023)))) (node (node (node (node (lf 1204359) (lf 3506559) (lf 1204359) (lf 1204359)) (node (lf 103915728511117) (lf 819738698689347608) (lf 103915728511117) (lf 103915728511117)) (node (lf 12101424440460528091144) (lf 81372987424776) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 16040960235) (lf 134152767569976) (lf 16040960235) (lf 16040960235))) (node (node (lf 13624254603) (lf 1144021517937393688) (lf 13624254603) (lf 13624254603)) (node (lf 134702322573461) (lf 810742494416699432) (lf 134702322573461) (lf 134702322573461)) (node (lf 663625) (lf 1044931879969292300) (lf 663625) (lf 663625)) (lf 16443547829)) (node (node (lf 10256632912558071889926) (lf 1144014369366499382) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 864792845495992472) (lf 9371846809433940754486) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 679963) (lf 127555160834080) (lf 679963) (lf 679963)) (lf 3318163)) (node (node (lf 1351843) (lf 14227767336) (lf 1351843) (lf 1351843)) (node (lf 141300197744817) (lf 138000521805862) (lf 141300197744817) (lf 141300197744817)) (node (lf 1925351) (lf 1044931881714122790) (lf 1925351) (lf 1925351)) (lf 3227975))) (node (node (node (lf 4630618117) (lf 11678277678) (lf 4630618117) (lf 4630618117)) (node (lf 11142328850567594819598) (lf 6715398552731947221016) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1044949476249731208) (lf 90169080578056) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 130307833233612) (lf 134153572876356) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 112711552966797) (lf 963856087936163868) (lf 112711552966797) (lf 112711552966797)) (node (lf 31339772796967) (lf 1144024264971190312) (lf 31339772796967) (lf 31339772796967)) (node (lf 16309215443) (lf 1062930883167911956) (lf 16309215443) (lf 16309215443)) (lf 16577781943)) (node (node (lf 1253401) (lf 954875282128011340) (lf 1253401) (lf 1253401)) (node (lf 1466539) (lf 1130533257969762312) (lf 1466539) (lf 1466539)) (node (lf 794717) (lf 1071971067906097184) (lf 794717) (lf 794717)) (lf 3391773)) (node (node (lf 1368103) (lf 105564793733166) (lf 1368103) (lf 1368103)) (node (lf 1614019) (lf 138005085290612) (lf 1614019) (lf 1614019)) (node (lf 7852630117) (lf 130853024677926) (lf 7852630117) (lf 7852630117)) (lf 3473751))) (node (node (node (lf 1543577607) (lf 13691543628) (lf 1543577607) (lf 1543577607)) (node (lf 106114751783085) (lf 9371810764144247308312) (lf 106114751783085) (lf 106114751783085)) (node (lf 114912724082885) (lf 1062946278210371592) (lf 114912724082885) (lf 114912724082885)) (node (lf 140203773452463) (lf 134154378182736) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 14161207443) (lf 139651063988264) (lf 14161207443) (lf 14161207443)) (node (lf 135801968418967) (lf 8265060173910305767468) (lf 135801968418967) (lf 135801968418967)) (node (lf 990909030104334484) (lf 108861583835156) (lf 990909030104334484) (lf 990909030104334484)) (lf 1153056760913526968)) (node (node (lf 101715094446217) (lf 85772107743256) (lf 101715094446217) (lf 101715094446217)) (node (lf 12953559213) (lf 1130485979774369812) (lf 12953559213) (lf 12953559213)) (node (lf 794719) (lf 91270471270436) (lf 794719) (lf 794719)) (lf 3391789)) (node (node (lf 57727112241189) (lf 109963377180726) (lf 57727112241189) (lf 57727112241189)) (node (lf 117111747289221) (lf 1130537660042870852) (lf 117111747289221) (lf 117111747289221)) (node (lf 1892455) (lf 13960085584) (lf 1892455) (lf 1892455)) (lf 3195235))) (node (node (node (lf 13356032135) (lf 734172511369134104) (lf 13356032135) (lf 13356032135)) (node (lf 8929043885775664726162) (lf 7895981168451274506268) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 5436432455) (lf 127552476479496) (lf 5436432455) (lf 5436432455)) (node (lf 16577896691) (lf 1153052362329145452) (lf 16577896691) (lf 16577896691))) (node (node (lf 117108525703317) (lf 963869282075697204) (lf 117108525703317) (lf 117108525703317)) (node (lf 35737953542185) (lf 9371954891426951331886) (lf 35737953542185) (lf 35737953542185)) (node (lf 135804116164759) (lf 127553416003606) (lf 135804116164759) (lf 135804116164759)) (lf 1720444884563509310)) (node (node (lf 120958896808076) (lf 98966515908636) (lf 120958896808076) (lf 120958896808076)) (node (lf 17114341567) (lf 138002668584992) (lf 17114341567) (lf 17114341567)) (node (lf 1585320401457250336) (lf 1153022670682914852) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3277113)) (node (node (lf 15771984011) (lf 117661435084876) (lf 15771984011) (lf 15771984011)) (node (lf 1035945575462789314) (lf 16846258284) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 16040911047) (lf 140753461706862) (lf 16040911047) (lf 16040911047)) (lf 3252619)))) (node (node (node (node (lf 1335435) (lf 10939990040) (lf 1335435) (lf 1335435)) (node (lf 8707709976289488486564) (lf 963853888912687128) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 128107132035271) (lf 8781325793804024987656) (lf 128107132035271) (lf 128107132035271)) (node (lf 16040943787) (lf 1153049060304551992) (lf 16040943787) (lf 16040943787))) (node (node (lf 1155085) (lf 878296495806578716) (lf 1155085) (lf 1155085)) (node (lf 101716973625493) (lf 819754091852234792) (lf 101716973625493) (lf 101716973625493)) (node (lf 6510223433) (lf 9002947933666353479692) (lf 6510223433) (lf 6510223433)) (lf 2023543)) (node (node (lf 10268893319) (lf 954870336271843392) (lf 10268893319) (lf 10268893319)) (node (lf 516147) (lf 9371900864724097204300) (lf 516147) (lf 516147)) (node (lf 1810635) (lf 891813885987192864) (lf 1810635) (lf 1810635)) (lf 3482023)) (node (node (lf 1351717) (lf 95669054717996) (lf 1351717) (lf 1351717)) (node (lf 141300197695665) (lf 1130531060959739942) (lf 141300197695665) (lf 141300197695665)) (node (lf 1990891) (lf 7674674288259443916838) (lf 1990891) (lf 1990891)) (lf 3457357))) (node (node (node (lf 9463472261) (lf 12080930868) (lf 9463472261) (lf 9463472261)) (node (lf 131403519221927) (lf 9371729699350954491928) (lf 131403519221927) (lf 131403519221927)) (node (lf 15772262603) (lf 1153011673687425032) (lf 15772262603) (lf 15772262603)) (node (lf 1067481769849749676) (lf 114362497499206) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 918828892453707914) (lf 1008913529384468508) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 65424633159703) (lf 8264925065921484406828) (lf 65424633159703) (lf 65424633159703)) (node (lf 64327135158341) (lf 90169885884436) (lf 64327135158341) (lf 64327135158341)) (lf 140204310192311)) (node (node (lf 18143619768329) (lf 1144026463994478659) (lf 18143619768329) (lf 18143619768329)) (node (lf 1548349) (lf 1130484879725854732) (lf 1548349) (lf 1548349)) (node (lf 6241820701) (lf 15838576672) (lf 6241820701) (lf 6241820701)) (lf 3326241)) (node (node (lf 88859811120685952419553314) (lf 117659421818926) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1613893) (lf 16845832248) (lf 1613893) (lf 1613893)) (node (lf 7852564517) (lf 1153049059096592422) (lf 7852564517) (lf 7852564517)) (lf 3440987))) (node (node (node (lf 2617434119) (lf 14227767363) (lf 2617434119) (lf 2617434119)) (node (lf 12886352046) (lf 7896125281440327368728) (lf 12886352046) (lf 12886352046)) (node (lf 121510062301381) (lf 8560117987306438590472) (lf 121510062301381) (lf 121510062301381)) (node (lf 139654017663150) (lf 8781713142954398154832) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 29139004497941) (lf 954857689941966892) (lf 29139004497941) (lf 29139004497941)) (node (lf 9076653869361651925158) (lf 8264952088618760306734) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1098999269653250196) (lf 129752305074196) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 140753864818872)) (node (node (lf 101165338640520) (lf 98966247473176) (lf 101165338640520) (lf 101165338640520)) (node (lf 12684992669) (lf 1130512368053829652) (lf 12684992669) (lf 12684992669)) (node (lf 1040479) (lf 828759099465728036) (lf 1040479) (lf 1040479)) (lf 3457327)) (node (node (lf 31338833158153) (lf 123157516910646) (lf 31338833158153) (lf 31338833158153)) (node (lf 8412670170696942895236) (lf 1130533262130511942) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7047274535) (lf 15570698344) (lf 7047274535) (lf 7047274535)) (lf 3424615))) (node (node (node (lf 79791760605869319544422404) (lf 810737553325326360) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 31339638464533) (lf 9371729701549977747484) (lf 31339638464533) (lf 31339638464533)) (node (lf 7449698375) (lf 135249057988616) (lf 7449698375) (lf 7449698375)) (lf 16577880243)) (node (node (lf 99516339626117) (lf 1008913530995081268) (lf 99516339626117) (lf 99516339626117)) (node (lf 11511025036863824265240) (lf 7379562419573154644020) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 999917328870719638) (lf 828752495148040224) (lf 999917328870719638) (lf 999917328870719638)) (lf 9445881521099734106334)) (node (node (lf 12751913102) (lf 112160655638556) (lf 12751913102) (lf 12751913102)) (node (lf 1564847) (lf 138004547862560) (lf 1564847) (lf 1564847)) (node (lf 1153045214564942032) (lf 114360215797796) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3350935)) (node (node (lf 59926403915789) (lf 123159530176596) (lf 59926403915789) (lf 59926403915789)) (node (lf 1035945575395639430) (lf 2097403) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15503777959) (lf 1153029269094957112) (lf 15503777959) (lf 15503777959)) (lf 3375485))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3506557) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11068532865973856010252) (lf 702645107438092312) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 57729796874311) (lf 1130534364192292972) (lf 57729796874311) (lf 57729796874311)) (node (lf 13282128667113555558440) (lf 1153030368606601272) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 109960357789828) (lf 954852741401444376) (lf 109960357789828) (lf 109960357789828)) (node (lf 93091568025198314593337380) (lf 7527091322972686172188) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12322920488879407054862) (lf 8707529812508821061644) (lf 12322920488879407054862) (lf 12322920488879407054862)) (lf 7852679221)) (node (node (lf 7822122132367603810436) (lf 864791188510081078) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 106115288719513) (lf 7896125296833490157620) (lf 106115288719513) (lf 106115288719513)) (node (lf 761939) (lf 936839987327189024) (lf 761939) (lf 761939)) (lf 17249067233)) (node (node (lf 35736342732825) (lf 11543085096) (lf 35736342732825) (lf 35736342732825)) (node (lf 1441187619047702584) (lf 1130504672546062372) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 140752589652176) (lf 1153049058962374692) (lf 140752589652176) (lf 140752589652176)) (lf 3506497))) (node (node (node (lf 1089541) (lf 10469531676) (lf 1089541) (lf 1089541)) (node (lf 1433647) (lf 7084324427007554584600) (lf 1433647) (lf 1433647)) (node (lf 128106595131529) (lf 936823494652723208) (lf 128106595131529) (lf 128106595131529)) (node (lf 893005) (lf 8560181070686570725444) (lf 893005) (lf 893005))) (node (node (lf 9887797121270128132100) (lf 878301993364799516) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 6936804533563976614036) (lf 900819985864507432) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 15034097868) (lf 107761669537806) (lf 15034097868) (lf 15034097868)) (lf 17114783987)) (node (node (lf 118209782161559) (lf 1144019866924638272) (lf 118209782161559) (lf 118209782161559)) (node (lf 1564861) (lf 1130504670667014152) (lf 1564861) (lf 1564861)) (node (lf 1728715) (lf 1071957873766367264) (lf 1728715) (lf 1728715)) (lf 3293449)) (node (node (lf 99517413499013) (lf 112161729380396) (lf 99517413499013) (lf 99517413499013)) (node (lf 1153027620231119024) (lf 138001864065092) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1597603) (lf 1153022670817132582) (lf 1597603) (lf 1597603)) (lf 3539279))) (node (node (node (lf 11074117765) (lf 13087719478) (lf 11074117765) (lf 11074117765)) (node (lf 131403384938639) (lf 9371756720948718764056) (lf 131403384938639) (lf 131403384938639)) (node (lf 59928820162629) (lf 8560036922513145774088) (lf 59928820162629) (lf 59928820162629)) (node (lf 909415) (lf 134153707094086) (lf 909415) (lf 909415))) (node (node (lf 11745222795) (lf 107214597963816) (lf 11745222795) (lf 11745222795)) (node (lf 93696104730989123407757334) (lf 7822230229749414133804) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 12544308438262509879316) (lf 828759098391986196) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 17249001705)) (node (node (lf 31337759285257) (lf 1144030866671910996) (lf 31337759285257) (lf 31337759285257)) (node (lf 4094074925) (lf 1130531059214909452) (lf 4094074925) (lf 4094074925)) (node (lf 15101305037) (lf 140753058463776) (lf 15101305037) (lf 15101305037)) (lf 3326245)) (node (node (lf 819750800901554310) (lf 109963242962996) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 97926681115941660810297348) (lf 1130512371275055172) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15638241445) (lf 1044936280431722552) (lf 15638241445) (lf 15638241445)) (lf 3408225))) (node (node (node (lf 11208302727) (lf 14362894422) (lf 11208302727) (lf 11208302727)) (node (lf 7717969971) (lf 819740897712603164) (lf 7717969971) (lf 7717969971)) (node (lf 130305886822541) (lf 1153029265873731592) (lf 130305886822541) (lf 130305886822541)) (node (lf 7315726417) (lf 135255500439656) (lf 7315726417) (lf 7315726417))) (node (node (lf 99516071190675) (lf 819754099167117364) (lf 99516071190675) (lf 99516071190675)) (node (lf 1515577) (lf 7822284274044454305838) (lf 1515577) (lf 1515577)) (node (lf 12617996332616565440534) (lf 792723704437309462) (lf 12617996332616565440534) (lf 12617996332616565440534)) (lf 208914994790460)) (node (node (lf 85837127663781805736280084) (lf 116558433779736) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 8523358271) (lf 10066550806) (lf 8523358271) (lf 8523358271)) (node (lf 1827031) (lf 1107982276363206692) (lf 1827031) (lf 1827031)) (lf 3473717)) (node (node (lf 1400875) (lf 117660629778496) (lf 1400875) (lf 1400875)) (node (lf 6912925767) (lf 13959299099) (lf 6912925767) (lf 6912925767)) (node (lf 6912794663) (lf 2097328) (lf 6912794663) (lf 6912794663)) (lf 3375473)))) (node (node (node (node (lf 1335429) (lf 3408255) (lf 1335429) (lf 1335429)) (node (lf 103915728511141) (lf 7379400274593406222360) (lf 103915728511141) (lf 103915728511141)) (node (lf 44535120437257) (lf 78074452492296) (lf 44535120437257) (lf 44535120437257)) (node (lf 1925227) (lf 127555697705016) (lf 1925227) (lf 1925227))) (node (node (lf 5033271307) (lf 1008889885857701912) (lf 5033271307) (lf 5033271307)) (node (lf 101716973740181) (lf 7896071240443822080028) (lf 101716973740181) (lf 101716973740181)) (node (lf 6510223437) (lf 792724803277864972) (lf 6510223437) (lf 6510223437)) (lf 16443662549)) (node (node (lf 7822230220957885309060) (lf 963877534855512118) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12953526453) (lf 7527172402059630149686) (lf 12953526453) (lf 12953526453)) (node (lf 778315) (lf 101166881374240) (lf 778315) (lf 778315)) (lf 141304291655872)) (node (node (lf 1297071879269613592) (lf 12885426216) (lf 1297071879269613592) (lf 1297071879269613592)) (node (lf 1441187618913452064) (lf 1130534359360454692) (lf 1441187618913452064) (lf 1441187618913452064)) (node (lf 1990885) (lf 828759099599945766) (lf 1990885) (lf 1990885)) (lf 3195205))) (node (node (node (lf 4630585349) (lf 11544059948) (lf 4630585349) (lf 4630585349)) (node (lf 11142328850567594852390) (lf 7895981166252251250712) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 8560226109437932765320) (lf 6125057697579801018376) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7315497005) (lf 127556503011396) (lf 7315497005) (lf 7315497005))) (node (node (lf 95118293049477) (lf 918820090991370268) (lf 95118293049477) (lf 95118293049477)) (node (lf 9002857884217955877012) (lf 954873077803057192) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14430150867) (lf 747678904554356756) (lf 14430150867) (lf 14430150867)) (lf 17114783959)) (node (node (lf 14429642887) (lf 963880277192015939) (lf 14429642887) (lf 14429642887)) (node (lf 1564851) (lf 9127026696) (lf 1564851) (lf 1564851)) (node (lf 1810525) (lf 13959299104) (lf 1810525) (lf 1810525)) (lf 3408153)) (node (node (lf 1026915284114751620) (lf 139649520484396) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 581699) (lf 138004279984232) (lf 581699) (lf 581699)) (node (lf 7852597349) (lf 114360350015526) (lf 7852597349) (lf 7852597349)) (lf 3359063))) (node (node (node (lf 13221798021) (lf 13422362691) (lf 13221798021) (lf 13221798021)) (node (lf 8781505959783715651726) (lf 7822239225953552613400) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 100344827939109294114947140) (lf 936845488643768328) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 8523735143) (lf 127557308317776) (lf 8523735143) (lf 8523735143))) (node (node (lf 12013707411) (lf 117660831105064) (lf 12013707411) (lf 12013707411)) (node (lf 135802102669479) (lf 7822284272944942678060) (lf 135802102669479) (lf 135802102669479)) (node (lf 121510330671253) (lf 7674674278363839266836) (lf 121510330671253) (lf 121510330671253)) (lf 17248985273)) (node (node (lf 84122774184073) (lf 1144031966183538774) (lf 84122774184073) (lf 84122774184073)) (node (lf 499757) (lf 1130531059349127182) (lf 499757) (lf 499757)) (node (lf 14832738461) (lf 6789149506826970382372) (lf 14832738461) (lf 14832738461)) (lf 3326247)) (node (node (lf 8486322024707295297670) (lf 123157382692916) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 125908377215173) (lf 1130531062973005892) (lf 125908377215173) (lf 125908377215173)) (node (lf 16443547845) (lf 13154779204) (lf 16443547845) (lf 16443547845)) (lf 3514795))) (node (node (node (lf 13355835527) (lf 17046986878) (lf 13355835527) (lf 13355835527)) (node (lf 12282388627) (lf 6715389547731715719196) (lf 12282388627) (lf 12282388627)) (node (lf 8707854109071898132620) (lf 8707800026287440527368) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 202317522337872) (lf 135255903092846) (lf 202317522337872) (lf 202317522337872))) (node (node (lf 117110136283283) (lf 918833290969448500) (lf 117110136283283) (lf 117110136283283)) (node (lf 35737953558569) (lf 9371864819434403758126) (lf 35737953558569) (lf 35737953558569)) (node (lf 103367511432038389123694614) (lf 107762206408726) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 2089087)) (node (node (lf 103364630315148) (lf 10469310492) (lf 103364630315148) (lf 103364630315148)) (node (lf 12953575607) (lf 108856349032475) (lf 12953575607) (lf 12953575607)) (node (lf 12986944728738600452128) (lf 8560118002699601379364) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3473719)) (node (node (lf 15772000427) (lf 123158724870216) (lf 15772000427) (lf 15772000427)) (node (lf 118210990497927) (lf 1130537660848177232) (lf 118210990497927) (lf 118210990497927)) (node (lf 15638257863) (lf 140753059053672) (lf 15638257863) (lf 15638257863)) (lf 3277173)))) (node (node (node (node (lf 1335431) (lf 3539327) (lf 1335431) (lf 1335431)) (node (lf 130304007577741) (lf 900803493189976088) (lf 130304007577741) (lf 130304007577741)) (node (lf 114912455614661) (lf 8707529810309797806088) (lf 114912455614661) (lf 114912455614661)) (node (lf 15906726091) (lf 135252279214136) (lf 15906726091) (lf 15906726091))) (node (node (lf 11476787339) (lf 89620666974236) (lf 11476787339) (lf 11476787339)) (node (lf 103916265447589) (lf 918828887084204072) (lf 103916265447589) (lf 103916265447589)) (node (lf 794705) (lf 1062946278478807052) (lf 794705) (lf 794705)) (lf 16443416757)) (node (node (lf 10268893331) (lf 1144021519950659638) (lf 10268893331) (lf 10268893331)) (node (lf 516157) (lf 9371846814931498893376) (lf 516157) (lf 516157)) (node (lf 12765570287955020955674) (lf 129754184122400) (lf 12765570287955020955674) (lf 12765570287955020955674)) (lf 3350935)) (node (node (lf 1368227) (lf 14362001448) (lf 1368227) (lf 1368227)) (node (lf 106115557171377) (lf 1130504672680280102) (lf 106115557171377) (lf 106115557171377)) (node (lf 1990887) (lf 1062946280223637542) (lf 1990887) (lf 1990887)) (lf 3342663))) (node (node (node (lf 2483200005) (lf 11677491246) (lf 2483200005) (lf 2483200005)) (node (lf 97318524510375) (lf 7084333434206809341976) (lf 97318524510375) (lf 97318524510375)) (node (lf 1663051) (lf 8560027915313891016712) (lf 1663051) (lf 1663051)) (node (lf 130307833233580) (lf 135253084520516) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 774704907278172292) (lf 963877533110681628) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 31339772698647) (lf 954875276826345512) (lf 31339772698647) (lf 31339772698647)) (node (lf 14430134419) (lf 1098959680723746836) (lf 14430134419) (lf 14430134419)) (lf 16577650871)) (node (node (lf 18143619768341) (lf 954875284275494988) (lf 18143619768341) (lf 18143619768341)) (node (lf 2056371) (lf 1130534357481406472) (lf 2056371) (lf 2056371)) (node (lf 6510321693) (lf 1098992666072973344) (lf 6510321693) (lf 6510321693)) (lf 3440925)) (node (node (lf 30239724216359) (lf 109962840309806) (lf 30239724216359) (lf 30239724216359)) (node (lf 1630403) (lf 17181311003) (lf 1630403) (lf 1630403)) (node (lf 7315693637) (lf 135251071254566) (lf 7315693637) (lf 7315693637)) (lf 3490135))) (node (node (node (lf 2617319431) (lf 13690830915) (lf 2617319431) (lf 2617319431)) (node (lf 105564995961004) (lf 7896107267041817853976) (lf 105564995961004) (lf 105564995961004)) (node (lf 130306155323595) (lf 140749300629512) (lf 130306155323595) (lf 130306155323595)) (node (lf 139654017663206) (lf 135253889826896) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 14161436819) (lf 878300894926897196) (lf 14161436819) (lf 14161436819)) (node (lf 105015642742935) (lf 9371864818334892130348) (lf 105015642742935) (lf 105015642742935)) (node (lf 1098999269653364884) (lf 8560226080294565445652) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 140753999134904)) (node (node (lf 828746454143238280) (lf 10200875032) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12953559197) (lf 1130493676355878932) (lf 12953559197) (lf 12953559197)) (node (lf 8523620447) (lf 8560036937906308562980) (lf 8523620447) (lf 8523620447)) (lf 3457325)) (node (node (lf 31338833174537) (lf 112162400469046) (lf 31338833174537) (lf 31338833174537)) (node (lf 8412670172896167502018) (lf 13288128539) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7449944167) (lf 1044949474571255888) (lf 7449944167) (lf 7449944167)) (lf 3260771))) (node (node (node (lf 1122313) (lf 89620398538776) (lf 1122313) (lf 1122313)) (node (lf 1482805) (lf 9371720694350722990108) (lf 1482805) (lf 1482805)) (node (lf 7449747527) (lf 129751499767816) (lf 7449747527) (lf 7449747527)) (node (lf 16443662547) (lf 1153055660864077932) (lf 16443662547) (lf 16443662547))) (node (node (lf 99516071190661) (lf 963877534721294388) (lf 99516071190661) (lf 99516071190661)) (node (lf 35737953542169) (lf 7379517383576880857140) (lf 35737953542169) (lf 35737953542169)) (node (lf 135804653068487) (lf 17181098006) (lf 135804653068487) (lf 135804653068487)) (lf 1720444884026638398)) (node (node (lf 990895282651824268) (lf 100066027552796) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 12819292335) (lf 262171) (lf 12819292335) (lf 12819292335)) (node (lf 1585320401323032608) (lf 108862657576996) (lf 1585320401323032608) (lf 1585320401323032608)) (lf 3359035)) (node (node (lf 8633859947400709554314) (lf 123158993305676) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 963880284776317062) (lf 16846274670) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16040911015) (lf 1108019660563857524) (lf 16040911015) (lf 16040911015)) (lf 3449251)))) (node (node (node (node (lf 1597579) (lf 10201096216) (lf 1597579) (lf 1597579)) (node (lf 8707655931444491223180) (lf 1143997876691861528) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 114912455614601) (lf 738665108095631368) (lf 114912455614601) (lf 114912455614601)) (node (lf 9224444023324234301610) (lf 1153051259327840312) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 24740957888523) (lf 810737553593761820) (lf 24740957888523) (lf 24740957888523)) (node (lf 134702591025317) (lf 900818886352863272) (lf 134702591025317) (lf 134702591025317)) (node (lf 123709085556937) (lf 135249326424076) (lf 123709085556937) (lf 123709085556937)) (lf 69826975260727)) (node (node (lf 12282175639) (lf 963875879145463872) (lf 12282175639) (lf 12282175639)) (node (lf 516139) (lf 2056219) (lf 516139) (lf 516139)) (node (lf 2056413) (lf 936849882931986464) (lf 2056413) (lf 2056413)) (lf 3514795)) (node (node (lf 29140078370853) (lf 98967589650476) (lf 29140078370853) (lf 29140078370853)) (node (lf 869299194305118384) (lf 1130533259983028262) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1925315) (lf 101166210285606) (lf 1925315) (lf 1925315)) (lf 3490125))) (node (node (node (lf 10000343173) (lf 12080144436) (lf 10000343173) (lf 10000343173)) (node (lf 105015240155279) (lf 7084360455804573614104) (lf 105015240155279) (lf 105015240155279)) (node (lf 13758980235) (lf 792724803009429512) (lf 13758980235) (lf 13758980235)) (node (lf 130307430383788) (lf 8781587036667273412678) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 918828892453707908) (lf 1144000075715338268) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 93694038668630720082395158) (lf 6715425585324827770924) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 64327135158293) (lf 9002749779680795328532) (lf 64327135158293) (lf 64327135158293)) (lf 9372058511608756486326)) (node (node (lf 31338296188951) (lf 1144026468625399884) (lf 31338296188951) (lf 31338296188951)) (node (lf 4362575925) (lf 138000521592844) (lf 4362575925) (lf 4362575925)) (node (lf 761933) (lf 15972810784) (lf 761933) (lf 761933)) (lf 3178789)) (node (node (lf 88859811084653856798556166) (lf 123156980039726) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 46734412161093) (lf 1130533261190987832) (lf 46734412161093) (lf 46734412161093)) (node (lf 6778560549) (lf 9003074048749571244070) (lf 6778560549) (lf 6778560549)) (lf 3473755))) (node (node (node (lf 4764917767) (lf 14228676692) (lf 4764917767) (lf 4764917767)) (node (lf 12886352044) (lf 9371864807339775852568) (lf 12886352044) (lf 12886352044)) (node (lf 130306155323589) (lf 8707691939896383438856) (lf 130306155323589) (lf 130306155323589)) (node (lf 139654017630382) (lf 1153051260938453072) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 46731190542357) (lf 963864889196724268) (lf 46731190542357) (lf 46731190542357)) (node (lf 9076653869361651925142) (lf 9371756733043346669614) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1761367) (lf 135249863294996) (lf 1761367) (lf 1761367)) (lf 2089211)) (node (node (lf 101165338624136) (lf 100065759117336) (lf 101165338624136) (lf 101165338624136)) (node (lf 864795044384964764) (lf 16845537300) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 15101321431) (lf 11812503588) (lf 15101321431) (lf 15101321431)) (lf 3522863)) (node (node (lf 57728185999397) (lf 139650191573046) (lf 57728185999397) (lf 57728185999397)) (node (lf 8412670172895966150788) (lf 1130534361642156102) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7986864231) (lf 15839133804) (lf 7986864231) (lf 7986864231)) (lf 3178857))) (node (node (node (lf 110511187370119) (lf 819744752580083736) (lf 110511187370119) (lf 110511187370119)) (node (lf 64325255864357) (lf 7084360458003596869660) (lf 64325255864357) (lf 64325255864357)) (node (lf 7449665551) (lf 17180983304) (lf 7449665551) (lf 7449665551)) (lf 16309182643)) (node (node (lf 117108525670533) (lf 1144013272338382900) (lf 117108525670533) (lf 117108525670533)) (node (lf 11511056563710483300376) (lf 7527136372163099492404) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 1108007568553951382) (lf 11006148640) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 9445881521099734106302)) (node (node (lf 14899396750) (lf 116558702215196) (lf 14899396750) (lf 14899396750)) (node (lf 17114325167) (lf 138004682096672) (lf 17114325167) (lf 17114325167)) (node (lf 123709958095056) (lf 127554355527716) (lf 123709958095056) (lf 123709958095056)) (lf 3375425)) (node (node (lf 11068316684945203691532) (lf 139652204838996) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 1646665) (lf 1130533264412213352) (lf 1646665) (lf 1646665)) (node (lf 9076870068535266164902) (lf 7674737348549831868472) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3391869))))) (node (node (node (node (node (lf 1106053) (lf 3539325) (lf 1106053) (lf 1106053)) (node (lf 97318390292645) (lf 6346382606463792283672) (lf 97318390292645) (lf 97318390292645)) (node (lf 44535120453641) (lf 1130537662727225452) (lf 44535120453641) (lf 44535120453641)) (node (lf 15638257865) (lf 114361557975096) (lf 15638257865) (lf 15638257865))) (node (node (lf 900803497552822404) (lf 963859940656201752) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 93091568025198314593337364) (lf 9371765730346996776988) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12322920488879407022094) (lf 882782497342226444) (lf 12322920488879407022094) (lf 12322920488879407022094)) (lf 7852564533)) (node (node (lf 7822230220957885309074) (lf 918834384642531382) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 12953526455) (lf 7379562420672666271798) (lf 12953526455) (lf 12953526455)) (node (lf 761931) (lf 11140382752) (lf 761931) (lf 761931)) (lf 17249067201)) (node (node (lf 53328528777241) (lf 11677319208) (lf 53328528777241) (lf 53328528777241)) (node (lf 11806208975238779568160) (lf 1130512369127571492) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 106994141370981130044981282) (lf 9003074047650059616292) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3522881))) (node (node (node (lf 872488965) (lf 13087506460) (lf 872488965) (lf 872488965)) (node (lf 25841409253391) (lf 7379472332187444281368) (lf 25841409253391) (lf 25841409253391)) (node (lf 128107132035209) (lf 9127067656) (lf 128107132035209) (lf 128107132035209)) (node (lf 892973) (lf 9002902928456405270596) (lf 892973) (lf 892973))) (node (node (lf 95118293049483) (lf 864776894858919964) (lf 95118293049483) (lf 95118293049483)) (node (lf 9002857885867424759972) (lf 918834384642424872) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 15034097864) (lf 127552879132686) (lf 15034097864) (lf 15034097864)) (lf 16577880279)) (node (node (lf 12282159251) (lf 1144021520621748288) (lf 12282159251) (lf 12282159251)) (node (lf 1548467) (lf 1130511267736879112) (lf 1548467) (lf 1548467)) (node (lf 2056403) (lf 13153894432) (lf 2056403) (lf 2056403)) (lf 3178765)) (node (node (lf 125906229502117) (lf 116559775957036) (lf 125906229502117) (lf 125906229502117)) (node (lf 1153027620096901296) (lf 138001998282822) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 8929278100447367282850) (lf 107763280150566) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3375445))) (node (node (node (lf 13221601413) (lf 12886237248) (lf 13221601413) (lf 13221601413)) (node (lf 7010555477762724118670) (lf 7084369463003828371480) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 44535388872717) (lf 8707610875103090622472) (lf 44535388872717) (lf 44535388872717)) (node (lf 1040495) (lf 135253218738246) (lf 1040495) (lf 1040495))) (node (node (lf 11745222791) (lf 112155286634531) (lf 11745222791) (lf 11745222791)) (node (lf 93696104730988573316399126) (lf 9371756731943835041836) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 134704470319301) (lf 1044931880506163220) (lf 134704470319301) (lf 134704470319301)) (lf 17249001657)) (node (node (lf 31338296188937) (lf 1008923970718318659) (lf 31338296188937) (lf 31338296188937)) (node (lf 4094074909) (lf 1130533258238197772) (lf 4094074909) (lf 4094074909)) (node (lf 15101304989) (lf 140753326932000) (lf 15101304989) (lf 15101304989)) (lf 3162407)) (node (node (lf 1035927981531652258) (lf 112162266251316) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 97926681115943859833552900) (lf 1130517868833275972) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16443613413) (lf 1062950678941237304) (lf 16443613413) (lf 16443613413)) (lf 3440993))) (node (node (node (lf 13355786375) (lf 15033720928) (lf 13355786375) (lf 13355786375)) (node (lf 12282405043) (lf 900805692213231644) (lf 12282405043) (lf 12282405043)) (node (lf 8707854109071898132676) (lf 108860778528776) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1657385143260479568) (lf 17181769832) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 117108257235091) (lf 878301994975412276) (lf 117108257235091) (lf 117108257235091)) (node (lf 35737953558581) (lf 8265006131814288850990) (lf 35737953558581) (lf 35737953558581)) (node (lf 12618104422856248672278) (lf 792724803948953622) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 208914994659388)) (node (node (lf 85837127663781805736280076) (lf 117657945423896) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 4228309039) (lf 16845553686) (lf 4228309039) (lf 4228309039)) (node (lf 2089183) (lf 140749300858916) (lf 2089183) (lf 2089183)) (lf 3359031)) (node (node (lf 3154485291) (lf 123158187999296) (lf 3154485291) (lf 3154485291)) (node (lf 5839052807) (lf 16846028880) (lf 5839052807) (lf 5839052807)) (node (lf 108203214782563847118569510) (lf 1062977067220303976) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (lf 3408241)))) (node (node (node (node (lf 1597573) (lf 3441023) (lf 1597573) (lf 1597573)) (node (lf 97318390243469) (lf 7895909108658213191704) (lf 97318390243469) (lf 97318390243469)) (node (lf 57729259970569) (lf 666607513789169672) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449976939) (lf 129754720993336) (lf 7449976939) (lf 7449976939))) (node (node (lf 9597722763) (lf 1144003925751349272) (lf 9597722763) (lf 9597722763)) (node (lf 99517816152213) (lf 9371810766343270563868) (lf 99517816152213) (lf 99517816152213)) (node (lf 663629) (lf 936845488912203788) (lf 663629) (lf 663629)) (lf 16443662517)) (node (node (lf 1237015) (lf 1008913531129298998) (lf 1237015) (lf 1237015)) (node (lf 12416622745) (lf 7896107283534492270646) (lf 12416622745) (lf 12416622745)) (node (lf 778267) (lf 114361021104160) (lf 778267) (lf 778267)) (lf 3187075)) (node (node (lf 303139) (lf 13422362664) (lf 303139) (lf 303139)) (node (lf 106115691389105) (lf 1130537657895387172) (lf 106115691389105) (lf 106115691389105)) (node (lf 1876163) (lf 936845490657034278) (lf 1876163) (lf 1876163)) (lf 3293509))) (node (node (node (lf 1409392645) (lf 11543273516) (lf 1409392645) (lf 1409392645)) (node (lf 11142328842320922066958) (lf 9371720692151699734552) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 1044945627757707400) (lf 792723703497785352) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 130307900154029) (lf 129755526299716) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 112710479093893) (lf 918841536836894748) (lf 112710479093893) (lf 112710479093893)) (node (lf 9002857885867424645268) (lf 963880277192015912) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 16309199059) (lf 828743699054985236) (lf 16309199059) (lf 16309199059)) (lf 17114783927)) (node (node (lf 14429905047) (lf 1144024264971190339) (lf 14429905047) (lf 14429905047)) (node (lf 1564843) (lf 16845438984) (lf 1564843) (lf 1564843)) (node (lf 6510321749) (lf 1044949469739221024) (lf 6510321749) (lf 6510321749)) (lf 3424537)) (node (node (lf 1026919682161262724) (lf 98967723868206) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 614467) (lf 138004548419692) (lf 614467) (lf 614467)) (node (lf 7047258181) (lf 8560226090190170095654) (lf 7047258181) (lf 7047258181)) (lf 3408215))) (node (node (node (lf 7231862348606289805445) (lf 13423370312) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 8781505959783715618958) (lf 9371765728147973521432) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 100344237589254090412032012) (lf 11812274184) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 8523735087) (lf 129756331606096) (lf 8523735087) (lf 8523735087))) (node (node (lf 14161191059) (lf 123156241842216) (lf 14161191059) (lf 14161191059)) (node (lf 135802102669463) (lf 8265042159511796252716) (lf 135802102669463) (lf 135802102669463)) (node (lf 134704470204565) (lf 101165002326036) (lf 134704470204565) (lf 134704470204565)) (lf 16443580601)) (node (node (lf 101715094462613) (lf 1144037459110920259) (lf 101715094462613) (lf 101715094462613)) (node (lf 499741) (lf 1130533258372415502) (lf 499741) (lf 499741)) (node (lf 1826911) (lf 7231871364596804927524) (lf 1826911) (lf 1826911)) (lf 3408169)) (node (node (lf 31338833174565) (lf 139650057355316) (lf 31338833174565) (lf 31338833174565)) (node (lf 117111478853765) (lf 1130533261996294212) (lf 117111478853765) (lf 117111478853765)) (node (lf 16443547813) (lf 936857585956028486) (lf 16443547813) (lf 16443547813)) (lf 3539297))) (node (node (node (lf 11208417415) (lf 17046683715) (lf 11208417415) (lf 11208417415)) (node (lf 16308953267) (lf 7379472334386467536924) (lf 16308953267) (lf 16308953267)) (node (lf 8707854107422429315212) (lf 8781587002582412951560) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 202317388120144) (lf 17181818990) (lf 202317388120144) (lf 202317388120144))) (node (node (lf 86321931657349) (lf 918841538447507508) (lf 86321931657349) (lf 86321931657349)) (node (lf 35737953558553) (lf 9371900848231422787630) (lf 35737953558553) (lf 35737953558553)) (node (lf 135804116164807) (lf 108861718052886) (lf 135804116164807) (lf 135804116164807)) (lf 1720444884563640414)) (node (node (lf 120956816359564) (lf 94568469331996) (lf 120956816359564) (lf 120956816359564)) (node (lf 12953575599) (lf 138001997414432) (lf 12953575599) (lf 12953575599)) (node (lf 1585320401457348640) (lf 8707691955289546227748) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 3178809)) (node (node (lf 11745452171) (lf 139651399532616) (lf 11745452171) (lf 11745452171)) (node (lf 127007083520135) (lf 15570108443) (lf 127007083520135) (lf 127007083520135)) (node (lf 15638257831) (lf 1071986465498316908) (lf 15638257831) (lf 15638257831)) (lf 3309941)))) (node (node (node (node (lf 1597575) (lf 117660831105059) (lf 1597575) (lf 1597575)) (node (lf 130303739076749) (lf 918817891967893528) (lf 130303739076749) (lf 130303739076749)) (node (lf 128106595147973) (lf 9002677715489687502856) (lf 128106595147973) (lf 128106595147973)) (node (lf 15906726059) (lf 17181376568) (lf 15906726059) (lf 15906726059))) (node (node (lf 13624270987) (lf 107212853018652) (lf 13624270987) (lf 13624270987)) (node (lf 103916265447573) (lf 954857684640038952) (lf 103916265447573) (lf 103916265447573)) (node (lf 5436448841) (lf 108861046964236) (lf 5436448841) (lf 5436448841)) (lf 134705544077493)) (node (node (lf 100615582834835) (lf 900825483422728227) (lf 100615582834835) (lf 100615582834835)) (node (lf 499755) (lf 9371900858127027437632) (lf 499755) (lf 499755)) (node (lf 1827037) (lf 130853695766560) (lf 1827037) (lf 1827037)) (lf 3416479)) (node (node (lf 1400995) (lf 15033172008) (lf 1400995) (lf 1400995)) (node (lf 141300197728441) (lf 1130512369261789222) (lf 141300197728441) (lf 141300197728441)) (node (lf 1892547) (lf 1098975077242667046) (lf 1892547) (lf 1892547)) (lf 3457353))) (node (node (node (lf 4630683653) (lf 13087653934) (lf 4630683653) (lf 4630683653)) (node (lf 97318524510351) (lf 7379481339386699038744) (lf 97318524510351) (lf 97318524510351)) (node (lf 630859) (lf 8707601867903835865096) (lf 630859) (lf 630859)) (node (lf 1067481769849749676) (lf 17181474884) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 918820095354028164) (lf 1008895937198424092) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 65424767508519) (lf 1144026463994478632) (lf 65424767508519) (lf 65424767508519)) (node (lf 8929188018558074372242) (lf 140747420729364) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 140204310421687)) (node (node (lf 13745439023113) (lf 963882483530252364) (lf 13745439023113) (lf 13745439023113)) (node (lf 2056363) (lf 1130537656016338952) (lf 2056363) (lf 2056363)) (node (lf 6241820749) (lf 140751447654432) (lf 6241820749) (lf 6241820749)) (lf 3490077)) (node (node (lf 56628003282983) (lf 112161863598126) (lf 56628003282983) (lf 56628003282983)) (node (lf 1663171) (lf 891813885987192859) (lf 1663171) (lf 1663171)) (node (lf 7315693605) (lf 17181229094) (lf 7315693605) (lf 7315693605)) (lf 3359067))) (node (node (node (lf 4764803079) (lf 13691805772) (lf 4764803079) (lf 4764803079)) (node (lf 11879694508) (lf 9371846792941266337816) (lf 11879694508) (lf 11879694508)) (node (lf 114912724082829) (lf 7674674271766769500168) (lf 114912724082829) (lf 114912724082829)) (node (lf 1144045712696983726) (lf 17181573200) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 945853788350218387) (lf 819749701120606252) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 135801968320663) (lf 9371900847131911159852) (lf 135801968320663) (lf 135801968320663)) (node (lf 1098995421161226388) (lf 9002947938064399990804) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 135256306679992)) (node (node (lf 84122707067016) (lf 94568200896536) (lf 84122707067016) (lf 84122707067016)) (node (lf 12685058221) (lf 96766955577364) (lf 12685058221) (lf 12685058221)) (node (lf 778327) (lf 8707610890496253411364) (lf 778327) (lf 778327)) (lf 3359023)) (node (node (lf 57728185999399) (lf 116560447045686) (lf 57728185999399) (lf 57728185999399)) (node (lf 7822338331541218279556) (lf 16845946950) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7986815079) (lf 1062963873080770640) (lf 7986815079) (lf 7986815079)) (lf 3309923))) (node (node (node (lf 40134926082057) (lf 774708756306296856) (lf 40134926082057) (lf 40134926082057)) (node (lf 64324987412517) (lf 7527055294175667142684) (lf 64324987412517) (lf 64324987412517)) (node (lf 5436399631) (lf 130851011411976) (lf 5436399631) (lf 5436399631)) (node (lf 16443662515) (lf 1153055660998295662) (lf 16443662515) (lf 16443662515))) (node (node (lf 117108257235077) (lf 1008905283517022260) (lf 117108257235077) (lf 117108257235077)) (node (lf 31339638497305) (lf 7527091336166825705524) (lf 31339638497305) (lf 31339638497305)) (node (lf 135804116066455) (lf 747687700647411744) (lf 135804116066455) (lf 135804116066455)) (lf 14093884494345342271550)) (node (node (lf 12819030159) (lf 105563585773596) (lf 12819030159) (lf 12819030159)) (node (lf 1564855) (lf 2056224) (lf 1564855) (lf 1564855)) (node (lf 141302345490641) (lf 8560181053094384680996) (lf 141302345490641) (lf 141302345490641)) (lf 3391803)) (node (node (lf 1417261) (lf 139651667968076) (lf 1417261) (lf 1417261)) (node (lf 1035937878814244998) (lf 16846323828) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16577781959) (lf 7305793459875714990136) (lf 16577781959) (lf 16577781959)) (lf 3187075)))) (node (node (node (node (lf 1335443) (lf 13087473688) (lf 1335443) (lf 1335443)) (node (lf 8707709976289488486540) (lf 6420241640352802766872) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 128106595147913) (lf 747672307484590088) (lf 128106595147913) (lf 128106595147913)) (node (lf 1941613) (lf 1153052358839484472) (lf 1941613) (lf 1941613))) (node (node (lf 42333143932939) (lf 810733699330375708) (lf 42333143932939) (lf 42333143932939)) (node (lf 134702591025301) (lf 918833285130780712) (lf 134702591025301) (lf 134702591025301)) (node (lf 123159329734856) (lf 1153051256375050252) (lf 123159329734856) (lf 123159329734856)) (lf 69826975162455)) (node (node (lf 14429659287) (lf 963877535526600768) (lf 14429659287) (lf 14429659287)) (node (lf 516123) (lf 1130480481410842632) (lf 516123) (lf 516123)) (node (lf 1827027) (lf 12348489760) (lf 1827027) (lf 1827027)) (lf 3547567)) (node (node (lf 88255274378863047984037892) (lf 100067101294636) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 9445602264933595545776) (lf 1130534359494672422) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1925283) (lf 8560118003799113007142) (lf 1925283) (lf 1925283)) (lf 3359055))) (node (node (node (lf 11074084997) (lf 13087703092) (lf 11074084997) (lf 11074084997)) (node (lf 131403519221903) (lf 7379508360984463310872) (lf 131403519221903) (lf 131403519221903)) (node (lf 15772246155) (lf 6789149491433807593480) (lf 15772246155) (lf 15772246155)) (node (lf 1957999) (lf 127556637229126) (lf 1957999) (lf 1957999))) (node (node (lf 1171471) (lf 1144021518205829148) (lf 1171471) (lf 1171471)) (node (lf 93696104730989123407855654) (lf 7084360466799689891884) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 64327135043605) (lf 792724803814735892) (lf 64327135043605) (lf 64327135043605)) (lf 17249001717)) (node (node (lf 31337759301641) (lf 963886881576763476) (lf 31337759301641) (lf 31337759301641)) (node (lf 4362575917) (lf 1130512367516958732) (lf 4362575917) (lf 4362575917)) (node (lf 6241755165) (lf 16375513120) (lf 6241755165) (lf 6241755165)) (lf 3195173)) (node (node (lf 88859811120682653817520134) (lf 139649654702126) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 55531042086981) (lf 1130534360702631992) (lf 55531042086981) (lf 55531042086981)) (node (lf 15906709733) (lf 1153051258119880742) (lf 15906709733) (lf 15906709733)) (lf 3490139))) (node (node (node (lf 4765048839) (lf 14362001443) (lf 4765048839) (lf 4765048839)) (node (lf 1466419) (lf 9371900836136794882072) (lf 1466419) (lf 1466419)) (node (lf 114912724033677) (lf 8781478916191355863048) (lf 114912724033677) (lf 114912724033677)) (node (lf 7449976937) (lf 1153052360450097232) (lf 7449976937) (lf 7449976937))) (node (node (lf 46732801155093) (lf 1008900885470511148) (lf 46732801155093) (lf 46732801155093)) (node (lf 9076626847213796245654) (lf 7084369475098456277038) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 65426781003847) (lf 1153051256911921172) (lf 65426781003847) (lf 65426781003847)) (lf 2056435)) (node (node (lf 237595) (lf 105563317338136) (lf 237595) (lf 237595)) (node (lf 1564735) (lf 1130537656821645332) (lf 1564735) (lf 1564735)) (node (lf 17114603743) (lf 1044931881579905060) (lf 17114603743) (lf 17114603743)) (lf 3375413)) (node (node (lf 57727112224777) (lf 109964048269376) (lf 57727112224777) (lf 57727112224777)) (node (lf 1630279) (lf 1130537660177088582) (lf 1630279) (lf 1630279)) (node (lf 7449927751) (lf 15973351534) (lf 7449927751) (lf 7449927751)) (lf 3211625))) (node (node (node (lf 110511187370117) (lf 864780748853870616) (lf 110511187370117) (lf 110511187370117)) (node (lf 64325255864341) (lf 7527082315773431414812) (lf 64325255864341) (lf 64325255864341)) (node (lf 12322920488879407054918) (lf 8707908112678497615880) (lf 12322920488879407054918) (lf 12322920488879407054918)) (lf 9224480056519836713138)) (node (node (lf 117110136348821) (lf 1144013269854871604) (lf 117110136348821) (lf 117110136348821)) (node (lf 106115288719541) (lf 7896071253637961613364) (lf 106115288719541) (lf 106115288719541)) (node (lf 1108003719927611542) (lf 1044925280483049504) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 9445881521099733975230)) (node (node (lf 14899724438) (lf 117658213859356) (lf 14899724438) (lf 14899724438)) (node (lf 2089151) (lf 17181925408) (lf 2089151) (lf 2089151)) (node (lf 140752589668572) (lf 135250937036836) (lf 140752589668572) (lf 140752589668572)) (lf 3408193)) (node (node (lf 11068532865973856059428) (lf 123159664394326) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 44535120453701) (lf 1130534363923857512) (lf 44535120453701) (lf 44535120453701)) (node (lf 1908841) (lf 108863999754296) (lf 1908841) (lf 1908841)) (lf 3416479))))))
set_option maxRecDepth 524288 in
private def p30712 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xabc19382aaa007150c800c55d0af93c360398f0c8ff3047c2b284fc8fe303cc2a584d48fa712747f846a38b0e1a8c3e987f90fe13ffe1a1834d157d3ff668f8ffb828a32c27acc6af1eb13fe67fc8ffb19fe076c6904ffb83be078467d4ff99852308c0ee8c1c9fef064c02281a89feb32c468f813919c53fce06581029fe3150c2be463d803202a475546398c7a162c31c4fef84063fb640187558fd61d527f5c5d90c093fa60f382309fcf17440d84fe5899214aa7f1c08f01693f863238f769fbf0c947eec56103013f6e2a38fb49fb3189c74a4fc986ea0b62750cea104611d4e7e487529faf172477d419f831e00c40fd819e9fab032c0844fd381fe0aa27e8c08f01913f3e04780b89f9b191c6f94fcb8a460ce26eccdd71bb2197c6ea4fc98ffe2032763cec70a553ede0758fb69f8f1c2c2c14f7b86de3dea7e2c64b1eed3f0e3248f769f8303240f5808f044116161d985849f7f0dc41ce45858a8615141ee45838b0a145c2c14779902a0c8c3c487789f7b159427c4fbb85823ee6407876b8fea1daa7dbc54b02e13ed62b0857c9f67023c05b4fb1832e07ac0114faf856e06fa7d6c36f07393eae1d6805f07d11fb63f187ec9f53099c19c4fa7832a17d42d34fa58cba1f725e0c1e9048d2d7e5e0827b16bd13062608fa390021eae3fa87aa9f4301041ed4f9f8b4e1b7c33c852a9f3b063c77f81a28ffb0d8c1c247178ffa1c5c7cdc7c50add3e661a186e48dc714cc37143c387560f0a3fbc7f70f213e5e67c8d1303a634027cac2b715493e4e0c7819e9f23018c0414f8f86921b9233ac6df0cea14aa7c6c27b0b6200d40d0476f85f61d1c3fb876e9f17032c0824f8982fe0dfc1bd865a817b159c1bf8700817702ec00480bc9d470ddc7514f7f9efe15ba7c3c549079211a27c2c3730dba1a9438386fe9e9b0d8c7a64f83869a18b43744f818ae23dfe1c48f7d8f961f343c24f758abe3dd27bdc1e904a609327bcc52f0ad53dde29e86251d293dd636e87091ee70dcc38043a7892a04363238e5e820f041c005810c874b064c01f85cf053a06ba045c3a7064a0e92044c08b000e02227b8c06301113dbe30c84409edb024c22b80b887f701c41fd4f6b8ae23da637a8f679d1e1f0a770c2531dc11cbe3fa872e87f70ed427b85f707f53d961be87029ec7170c1ea4f618b8a182a7afc5b1033d3d760ca81c89eb706542fd81c89eb30de437e4f578bde072a7aac1950bde07227a9c6950dad3d4613382da9e9f012c0844f4d86860e223b8c73f0ee13d2e3fb87dc9e9307dc12c4f47819604c27a2c33f1d051c0e36e87028ee71f8c3b941c5832a07127a1c2110c6d3d061d98193009a008a79fc4ad0a55118e2e4846307b91fbe22e84a28e271c4c3f74f3d8ba201341ec4f3b8f821e3a39fc7f90e7d3ce62f68f368e8b033419c47158e2a1d121fac3b507e93cde1da83f69e6b17cc2fd82489e5b0ed47964f338522173c33b86989d3f155432384870dea1e8e74f87a29e63184c32a4f2f9e221fea0e6c6dd039a17d42fc87029e5b17ec1fb4f2b8bf2072a794c19503993c9e24e857c9e4b151c39b4f2386b60e323cfc79f10161f0a790c0fd01d6008a78fc0e701ee008a1c6c54b07193c762a484d29e370ed41fd4f199e0a15c278bc3b50bf60fea78ac1950bf60732789c4ad09b13c46405879e9e1f1514234478d8ff21e32786c5fb03953c2e3e187ad90161eb2784c7330f891c6e38d87a29e0f1ffc3a94f059d221f123dac7cd0f691c6638c87b09e071534780c35502e53bfe3c787c10e853b5e1a98ed69cff153473f46fd8dba1bf277ecef31df7184c31a47e58fca19aa77cc7630fea200277bc1e904913bd62ca859b0ca93bce2c4858b0ca93bc638e88049ddf026c30f8ed68cdf1ff431387170fce19ba776c6471dc6202633687e59012202c3f24eeb8c8e3b9a774c10107a6136a773cebb0c4e200c33587e98e361fa275dc34b1d753b9674787fa9dc7156c32386ee9dc30d4c1ce4e8786163a1a76fc33304a13b7605781729db7065c0cc83389db3156c1b286471da73b4c1c34ed783d2087a76ac0bf03013b4e74086f49d07191c7414ed1887a14aa754c3611d513b3e74483869d9b1dfc399c7ff0e653b2e74483849d93031c0c04ec781a605fa3b0c7ff0ec13b161db83b90a553b0e25584e69d8302c40d282209d273a4c3374ebf81b21a0426a4ebd8c4e080a75dc5410c4e1ba275cc2671d6f07a41ab83389d6b057c2a081649d133a443bf4721869a189c33587e50fce1c8438b879f0ffa1ba42818e889d670d64758c0f102e13abe12d821e9d5b25840c289789d5705cc0b7835902113aa613082c09d4f15043734ea581f20572751c11d02fd1f462e683da8cbb1fdc3a3465b8cb6164c32e4787902a0e1438fc71f0f0d1d7638f875c8e1f1c3c3e885869d433a6c37a4e9f8fd6204274ec12102b53a6e408875b8fd61d6a3abc80b0ead3a6606580229d2f12b426a4e958cd61ba4749c7e71d231ffc3fe4e8f90162022746c09b043d3a2e40488110e421c6c3fd87a30dd23a2628384849d0f0d441ce4e8586ae086a741c3650ab61bd41c48e819012202c3be4e7f81661cde1ad81728e3b1c7439b4e7d892a39ee2a98570871b03cc0b8438b871a0c541c5457582be14d41a0818902c915ce2ba85030ae539e617783610715) (ReplayFast.packedGroup 6 0x1faa83dc04b20f51fae02387eaa1c7170c87150ef8b8a43b614d81aea1d309f48744f3980e23ce2875c5bd0785106e2f6841aa1d316ec0d050e7887618723b8c26705b90bee3b882faa1af0ff486b441b88360aba872c5ed0c15438e20b83d8a1c3081c19c50d98072100486c81a0a187430c3ef50df8a2e13f286ec5891e6d436e2e281aca1b31cfc3ef8feaa1af16f47c98eff078943560e58f5d035e3ae40d650d38ba206ba868c32f043d433e3bc86f0a19b01042118084a19717440d650c9841e06b2863c06302a20202862c03f0351430e39f81a0a057019c81550c186ee0ce285fc041084a021285ec0f106b242ee2a68170a17308fc06444718bb607640de446b88d6146c23850178bca017c32e9017037942de12285f51e513b761228edca16b0ddc16e50b3860a0e72858c56f0e221f12857c267054942b62fc8f5ca15707c42d344cf899e0f72854c5930c65429e30d809103e942961b883a2a14717a480750a186f20ce2164c2c90261407602d901ca13f0dbc1d0509d8be63c6a84dc54309a542661bf90978ace060284ac54508cd424e07680d6a12316b4302508f8b720f12846c35502e1422e13480d6a1130194042508784da035a7afcf5f1ab542162a6816ea1071524840c4d30a4a11a283fc5210af93ba60328ee8a0fb15840be507b899e1f4283cc06707e93af60338ebca0ef159c0c15075887a02625c3cb870a5541ce2df860a8127024c22c8f6e8ce71b6c33986d8a0e317241ec506f86ea0b6a836c5e90c161c14779506b80c60212834c80d20c73a4475d50398e16022a817c7050b0535e63328d789ff7151c0b74faf8a8a16027afcd5f03ae352a774c23b1dbb17d47ae4ec98bf60fe275ec5ed07f13aa629a856e8ceb3b1433a472588121c9274fc5db1f5d202e02a90388fff125474f41cd832a07323fac34d1d791fae1d990628fb700ec04047d980c202023ebc05f205d1f560c78f5e8f9b051c7fd47cb8a923ba20b2c15f02c91f062a68edc8347063c0d141a1831e06820b3c15f02cd05a60af8168878f0eac1e347bf85ce3aa21f4c3ad07d106f60c881bc837706440dd478986f63b2239cc7890e711dde3e687768f3b1f343e5477b8f9a1e7239dc77b0e7500163e080048f371fac3cd47978fd61e5a3a8c7eb0ea1179e3fa85e68ec71fd43b147118ffe1c42191c7ff06451e663ff87988f6f202c3db476790161d9a2f3c7db0bcd161e3ec85868f7b1f5c2c347b98faa161a28ac7bd0a291ede3db85148eef1efc28a47118f721452191c777064500163888004a0cf166c31a50098be60fca7f3c05f20110abe1da82ae8b6f064c7f3419f8b6e067a7b7c3b71edd1fce0ee87f29dc30dbc7704f738dba3dca231c3b308c53d8e1d98f62a0cb17bc7b0467f8dbe19fa0fac19703e91bee36e86fa8dff1b7437f47018dba1c020e3c195038d11061db84408363064c0d841af832606ba0d5c193035506b60c981ac87af0ecc1eb43dd87660f7230ec6e10c390fe61da83f884e7066413944b7877212da0d4c19303513a9e1a78ea687b30ecc1ec43d587660f5216bc06f05ad410e2fb90428417065c105501980d6406205ec6dd01793c560398f149e7b0ecc79e506388be0f62830c333065e0b6a0e4c0230b2e072282fc4ad09f1417608a8022a0b715a43864f7182a23dc2111c063007a053404041bf8bb606447d281be843b087419482229e9717cc79b47478bb21d1c7a58feaa0b3096c75b825c9d730dd475c50578bea19523a6c77b0e9940760eb901c8f23146427c474783220eb43a38791037e0fa415884dd026141562b18f64a0a717c430985a69ed715547b547b18a2a1ec42734faf83ae3ebc7d2cfa50c0941460408f2b8012032216bc19505ae3caa166c195059a17e40e3463d8a9a18f23d4c7ff0f51413e76683828ceb19d429580d3096d3c5e0398f169fcb033c29544cd899a3f921e2c3ab078941360c881bea03b06442ed901c8417185c10547bb8a2a1ec63d887f50f75412e049852aa09301b478d504789861ea43ff87c50ad5185630a852a89eb184c31944ef89ea13ba822c74d0b0e1dec3ec5043876a01c427b83f8a083152426a503f8bda0fde1da806707ed40f62f4860aa07716e425f868aa07307543b7c2b70ede3eba81bc55f0b011dd64058775064540d61bd817aa067166c32c503186e205ea817c2b5201140b601e8082a0570ed42f6841f07ed3c360ca8f0ca0531ad416f5027829a021a7abc1951ead136e01e808089af135c28c84da8f271ad427f43db87660f6a394c7290f2540962a5816ea047162c32c502186aa05b280fc36d05b20c9c1ce501d856a06fa80dc297051a0ce27d7c1911f5d406611c8f54a02f089406444ef89de14aa105c237041602540fa5015824a056a809c6a50b4d1e3e20b860a839706540e547138e261e3a7d7c5e31f5d40461d5802d0789403e30986589e8f053c7a3500d8df2196a805c1f1067140260c885e5037d401e1bf856702fd084e3f086048413084c10483389f4314842334501876a10647d044ff89fe147c2804f2d80e63cb2802c4ad09f91f461d987d08fc70aec3f147259fd6015c3f0807b05c31f0439242df85be0cb41704f8d80763f3a3f9c18f1f191f8e0c887e28e531fcc39447e38bb6016c0df43f3876a0fca395c7e30e550abe03683f68557)) (q (ReplayFast.packedGroup 6 0x147c34a919ea5573df42b852a9823a0ddc16c52a78a82059a952c04b099a46da8f0c54d02e5404e3559012a0ef0dfc83b42c5807e4782161c2c506360b0a922c5570956491427252a3805616c4392447180aa11c2267c04b099d4a8603180cb029a04c294fc5f30ca94a7614081a0a537001c79b529988ba18e294bc45d0c654a4e2de803925254a5601c85bd1f254a4e1e18eff1f254a46948895b01ba25ca948c0e101be254a947c5af07854a3620a928a9e333c64374528b88ba3cf210bc045042d4a2602491e0a07701348f047138e2640ea10bc5cb042e06b2943c5bf21c94a162f88658a3c308448f050fb8b9e43ea3c7c5ed0f1d4a0e4ce80a3138d4a0616581c4a4ff43ec0d7829b09a949f62a0834f0dd13d6e0398f5aa4f71ab427c52678b9201042119266a4f317bc83944c581be131293bc03d02b149d64b6899101462612939cf7d1cf949c618182a8a4df17a432a526d80963fca935c05707d149a61d983b5085d499e22e83d895370adc54d52659f3a0f0a931c29d035549860518166a4bf17242e384d0a4bb14cc76786e8a4b7159435a812f09f949662a58097011e14ac1958172a4af14d48ac52558312062c4a95253825204b4011525187660edc233524f8a624742926c3770aca04bc0bf524b886610ac2f68f1aa4930ddc08e817aa48f159408f817ca48b120438d87b2a487159408f817ea4830dac3278ea09f470ddc095817a9c7302bc0ba42058a4a148427e4201840a0c5c1004e2b881a102c6404c659c5631942088e38898b14e434486eb1f4612ac262523f81e20aaa91ec33f23c548ee2e781b0849f1ab42b186fe8497093c197824aa47303cc812520586b248127c1c53122e23e0a91bc4ab0f6d46d68da86e8a46b03cc26952338246056a918c629245f123c8e7522d8abe1c14915c37d0e0148a62a38eb2a44f203c37952259d021bca911c3730e1248323afc7670ebd48862fc81c6a43f026c0b642878d120a1a90ec4b501ad486e1b78256a43347742c192178a8a128a90ac03d0109484e1b7835524230c4438583a0a3cf0c448f3520f8e1615fa906c35106160e82905c06b0389472e8e58800a413157c2bf52078c7e3dda745c6471d154816078816c8fcb189424c87e4a3c3172c0d6475d84621d74242518181b246028a0c34b22821a2439c880723c1480e29e86e8a40319ec88f51ff86a20e828fecfb90ded40de3849036a3df026c8f751fb861a0e828fcc06f038947de2e581aaa3eb1abc37f51f38a86450a8f8c19d03fe0c8414251ef81b205b28f6cebb23d71fec74791e986d2463a8f3c3550741479618e918ea3c7079c10151e18c5a14f437551df8c4e473a8eec55f0e0a15fa8edc53d1f05476636384fea3af20148eac79d23a712542b551d1886e11428e7c3650c8e156c3f251cd8dd23f267e487faa3971eac26251c9870a1df47e4ce8f231d07060e08fc8a38f0d9437951c585e61ff28c7c55b231d42ce1b690b2a0730c4481c51c390261e74246856aa3830d2434486e6a37f1ed427351bd85e60e128ddc6b509f946e613382a8a36f17241ed51b58eee20128d9cecb0dcd46c613091a0a35f0e148d6ce890dd146ae32387e4a3531ba48d3c77b089946961608fb90de5468e21b844ca3431a2477c519f81f213528cec5471e4a05c402180a701c6008a77cc3491df21b9a8cdc5cd07b146663fd8f110909465e74786f4a32b157c2be51938962035a8c8c1d11b25463e32386f4a31b3a44373518b86220e728c4c2190b9606ba8c3c34f0a82187c374518581e20aa28a5c35304a6452a8c1c4ad09f5460634082a8857f06d415f517f886e12128bed07f08d945ee06c82aaa2f303e415451778c921f92899c58d226545d6188808aa2e71c2c25185829d173a2c37a476d8eb61db28b8c8050f3a15aa8b7c6891df21ba28b6c70707451f963f286f4a2d70db4183839ca2d3158475151679fda07fa8b2c75b0459458e1b68307074145862fb83f28f471e8c23f515f8e160e8a8aec55b086e455a8adc64f0de9456606d81649df33be414351578dea1e8c2425155895a13428a9c09b02d145461b987090745453e07f8170a29b1ddc409514b86de0e8a8a4c55b07c21a8425584e2a28f1a8437951458e1644fa8a1c55d0afd45061a28537014603840b4513f8a8615fa89ecee50de540f6779903c8f4b17bc0e3475d8eba1e923dac7b510251dee3bd8804a277200c3cd8450a2730eec226472d8e661cb289bc21903da18ca89ac04b20e144ce2cd8632a26301240d4512f8b8a06aa896c1ab035216240038f5ca257151c0b9512980e20fd2893c36d060a0e82892c5c5224700fc0d64ebd883e3af217dd0e904fa0bea74cc0691d3144862f281bca23f033413950b780d642da88ec0cf0205446e1a282610eb30d9c0f383230eb208c288cc55f0dfd445e0368f4aa11f12fc8475115890a1c6c28a4edd80d63b72889c5db0c0940ce2ca9032a22301140d6510f8b9e06aa3c7c5c30f1d43e62e890f8a1df0124877510d8aca060233bc67704e50a8e02485cf054606ba885c7af09c5442602383d6a20f174402683dca20b07d419c51038c3607d2880c02d00f543fe2ea8604a1fb08e412b4051804e014403c50fb853a06ba87cc04d07b543de3f082e100f1084e1708212a1eb08a423850f3882a1faa878c5c30842) (ReplayFast.packedGroup 6 0x4ffe2ab8f110f5a121428884e6a41b0dcc383920ca7fb3a241c453fb84b21c3468c53f99d123a9a9fbc37103014fc62a4846699ef15940978182988b07746c94c3f99ee0b72616cc3f185a077462251918a4e14742694c299852308c68181d91a411cb62b38ec4856717a4159414b8e5a052a6afc53b27e130be6178d5f23223142617cc2f03b2077c6a551578ab6455a9fac26706ea0ce29f9c53b06824fc606e8164a7df074c6814d0f894a343a090c12103814fb662a8d9903a2359a617cc2f03a630f29f5c3dd220e011c10c53e98b2e167432a53bb86ae06949dd53e786e20e829f2c5f50cad4f8e2b2812d03054f8629080a701314f7e1a78eb48cff12cc353868f0cfd4f7605e86c726094f6e3238d48a7b3099c16c530f80c64c3a9d2c34f27494f0e04d93c2a7af05fc0348180a7ab0d5c07d80ad02d94f4e04087db007a05b29e8c7fb279f3a3c8a34d178a3e05fa650cd01194208a468b53cd96462e8c0f08baca7972e8c5c981d516450ace2f58702844f0acc11353c98076020a9d4d3a918914ba62a592e899ef17e40358f5c983f01847e84c1d983a076c0ea8cf6983b307c0e78c1c98534f240eb81d518514f2668481e1183d433e1478338844f0d9c15b8227219d41460309050a78f369462481db1ab14f160ee8cf6a7871c7495353c19c2e33d409f8c7ca77f099c35782daa77b018c09853bb807608629dcc00b02614d6e2b3935aa76f093412385f5276b01940e553b387fa18129d8c03d05554cd61be9334a75f0dec75b53ad8d6a04bc16e53aba4423c540e2806f09fd4ea661d81d319014e6e13393771d721b7c9cd53a786823a0a9d2ceb51d4e4bf606c92fca74708ac19082bc839b159c1bf81cca74309a406582a4a73f0d0c37346bb8d761c0a9cec55925ad4e6e1338eb906ea1b840e15399823e05629cbc69501f20aaa9cac5f10d794cee19f933aa66b194c3289334a7270df43298249272317e4982538f813608829c6c32f04414e2e31f869b26094e2628c84faa2b7156c8ad5387808e134a9c2c37f0ace4d929c1c06100d2055a9c0d2f910290fb609183ed09fd4dfe28c852508dd4df60cc93389d630d5c1bd92051d62029c05685170a3a1e249b68022a6f73bc4953537986863a0a9a4c6e126914dde1ab81a70d260a9a15cc2b90459417608d905ca6eb0184042533381664cca9b9c61f1d5d4bce1bf92f2a6e304548c9506b82ba41ac0ac536f895a1fc29b6c2691d6d4d9e2a0834f26ce05929a1c0c726854dae0d280f5055538e607d8e38a6d306d468153679de23a9a9b2d36124094d8e0d28fb2a6c306040479318a6bf069c110535d8ace3a8a9adc33903024d6604a9318a6af03a407d8022a6ab1dfc1c54fd386b23f4a9a9c1cb04a14d46929817ea69f026c91e5097887a4c620e6c1cd00d6425a811c58920454d362fa934b80de3d729a4c1ed06714d1e199832921554d161998329054d4d0e0628022a6830394011533f82fe3b1c098467f84d619fa389c713211d4cf615382a9009206b299dc36107112b4e3138ad2a0ab1ab482a533984d2008a99bc6930dad1b4e34986d2a66b0d5c75b8edb04d6169a975c54907924bac26853338a9a05d297ec68105591ae635c92fca29f15341ac914f0f8205c43c4863d266303a4011532f84924c9c126532d887610f40fa532b83de0942992c171264a05ca855cedb21560ce2994c04521b54c7e1b1931ea64f01ac0e55325808602e2991c17302e2010c7e753219d9a0e2a98fc36115c54c761358338a5bf4b7c156531b86723b6c0f685a6a6130d5c984531982fe060403480c8a62f155c24250e186ae0a2c8705315808e0f72989c01902614c4623084a4a61f018483b530d80ca0712985d2ad250a02f2984c21b260f0a2c19c53058ace0dfc38153039d224c061a19202a5ff194c2d352fd8d6e169a964c54b2591439e0f690e6a5f70d8476752f98e3e0e1a97bcea701b21a0426b52f58c9619aa979c0bf212d4bc635792aca5df1d5491e50c9808a4322976c359229d4bae2928466a5d30d5c07f80b302e9480e3129202a5cf03e426b52e581fe4b8e1e484d6a5c30be41c541c38b4e1aa40e182daa5bf0ccc11052dd843a08840f4825a8d531aa435985a6a16b099c85a52db86b205c296cc36b22ed49761a1925ca1b316f486c463d801218f2938c69524e14b5e1b5915aa5ab1544761529d8b764a72262c34909894b4e2569234a49f12349275257830e495a8c2c359230945661a39158a1eb015487a42c981a20b22930c34b24c1451e1b49146a54f0d3c95350eb807243aa890c05f2241498e2e79262a38314e48e0508f806e423a8a7c54b229d432e1b88fdc9f1f3b2c7c7505386aa0e32267c5cd099d3b2602690ca80e701cc76445b7809a16da7b9c3731ee6414c37f52d186e2490a967c531259b12642b852618a7e4982965c5610afd46ae2aa849523554b260b88173011e3c82963c0fd02e949c613380ff24e146061a785410e663a440b291811d4d4b1629c80dd069e05928a3c559228d4b0e2af83790dfd4b0634a84d4a33b0d6c8ce52bf86ee099c08e8301257b1abc16e52bb8aa23aa295cc4952565143e5a1852a85733a3c37a86f10a1e0ae43ba52b786fe060295ac2ed07154ace0c58572a56315bc7b386f2a55f0d948bb52ad8ace0dfc37f519f8a2e))) (q (q (ReplayFast.packedGroup 6 0x4d064ef818912f14c6e4c6818912d94c561ab931aa60f010c9a050a19c7639342048c689b3f17241ea4d6d8b924c5235bc3790d6e09ba6aac0671a9b00fc0424c5b807e4dd214ac295260d30d636e8267214130c60a6817e985b30d462d8c3103a6077c6164c5b986a07840eb8c2c986330c40ec8d4c986b30d462d81cf03b630b262dcd9f03a2316a61acd6d1aaa075461a5521aa42548c0e981df1885548e61981d91aa554866be8c7303a236c292ad25512ee061c4af52df86ae011c02592de9b270ccc19482ac98a331446c68d9303c230f2628d52118a2075c625552183b207546e2551f8b2a12daa8ec11f09f54f66034806b27b1546e0e78cf8a9a7534c26953399db64ce419c55199d120e2a9fec34327fa4e7a92ec2ef24b9545e17c82ef131551c62a884e2a627004498951e38d1a51c23a9d1e30ea64b5aa8ad4fd0305544e0ce8cb8aa233c7c0ae550f8c52028c100420984124292a86d2d72a173b9490155099dca1ba2a68c26129a1541e7fb913102d954162df8efaa5a7152c96955038a9605caa80c5cb03613ca60378f28a9ff16dc0d885cb08cd53f61698338a9f7152c26954f9815a03bc0b6543586fe4bc4127813085a70b4ca1a4209a55a0d549f3837f0ace05fc16793d7213202f436e94350672440c104816d049e3d1a3b6c1b5045e1db41614c178d12038460b54238012508aa7bc15102fd53d6a3993bca9e700fc04054f1885e129a942d343250953bea4d8258a86b034433dc67b04e53ee6a4d9174857f0da435094351f720afaa76c33f239153ae1a191c8a08b153407790448f0f1e1c8a354e986860b9c8e094e79d121ff2a72c35327cd3a6e74d822ea2f31a548bc54e3824601840ad53518aca4d42a70c03b02a94cce1ad9332a93b527413952c78a960d6c05692c6a9bf0c449f34c6b83a631aaa6ec36928694da61749368a437486c1d047658eca07943aa81fea9b74aa411c9248a08b02bc0b741bb823a05620c8c191208a06eaa6cc77d29af3a3ca3454d586861ba2a69c0471f9d3e7e2fb8f9ea12f148484b54d183ce0d1419150a586aa4292375c3490dd5533e748920284ef3c1c191827703fd397e25286251cbe533672e8ef309e92b4e3128ad2a6430bd49909158a997410429294c0a993025ca60548399f63ad6a418eb4a983152423794c108d908ae2e5863283670c8412f81b30455531e00c8013019153163569004a9871abc38154c18792129a160c2eb058111662a4852b08b21362a5fc043020547f633e84b504e509be13782da9da70d9476942c786d247f416354bd89a6135434883d8a977129c69b543d86f616642cf8655287952e61388338a96f006400580b6a96b1a2429c80df1df152ce1758282a86b1564a1a54919d6a3a9c06c9490a9630d2490154afa8fe3bc48e054ad8aca4012a55c2f5209e456297cd48725f152a67aa86d8a3170dc48c554a78c8e192c57954a5807602daa51c1111f75528613682dca93f1fec39883471d6a09e475341f983f21dd2a4ecef504a1526e05e823f21311aee1bc86baa93317b42d35497864e0b725abcb57064533de1bb8cf6a92b0de435794938e0e1bfaa48c6811d2d507ea0f8734a90f0d3ca43548f847e0962881c2432205407e08e901e9f770da43508fbb228d30fe924811d187e4aa2119c2190b9608caa46c5c5035d522e11a9060846700fc0d7422f84660c7411754898d6a04948148f5b09fd521e3998e911d6a09fc753428781c20a1aa42c6910d1a4bfaa41c2811d4d520634886daa8ff0d1c29d80e102c946862a080e123413bbe1a785410e663a44777547d9ab647dc6e3547b807a040a777d2a71dde1ba2a3cc11504e5434e02690d2a8ef1cd43b18282a8eb0184064439f86de094c1cf54738016004c04054718d22169a9f7c01b001a02da690d3ef1a4151be354946d87720ecc268546b808a010c152546986ca463aa33c33f03fd4bfe32892fea773517c9dc80b884070cfc1015465800e0412a31cf8b287551861548049054d517e00880070171517600e800f0169516e01d9088a8af42641bd9457074551561bd9454a8b31524237852509b1515e11f80bca8ab4f4c063945380c605eaa28c5170302513e7c6815ca89b50ec01f82a4a22303c48889204a39b14e48e6544b8b2e17c499580229893075c624544983de02a483a438386c20e0a8bdc68122f5511e2e285c105555116256944387923c72a20c12b038150fe2e38634a87b065c0ca82488dcb3fb4372543b854a50640d654398c6a11baa1bc5cb0c6950d635086f68387099c349868f0385402e370900aa86712b4a18c54907921342a17c5930c6950b60958127004550aea13806f048d50a62a48e96a63b1b7c98e5427849a091c2fa81ca9e7f152479f542586fe4d82a11c0070191440e04a91029c7315341ac8e38a8430cfc1c441b383660b62a0fc72f02914cc697683590a9a42f43e0863d26624b6a9d6c377275950762ac941b8d42451c2558111237d03fe34a854b01fd4446a0c9111054947d61bc91f4a8330a942e782a8a82f18e468a541586ee0b6aa09c35901f60aac022816ca82301c4098540f869a080ca06cfed0dd5430613390c081ff03fc74b540b854e172c99e532da65a0ce2a04c03d02090ae61b587570571501e1b28388a80b079c0fe54038e0e4bc2a00c3670ee9) (ReplayFast.packedGroup 6 0x4ed46db45df844a44822d4c6c50d821b242e285c3034638dc2d48d810072372c8748de08b531b142e285c305fa068c71b825d03ee4a546c043c78b861b1471b86c518fa1b1436486090372385c0d185c50d8200b42018d812b0a39c417d82b119e9068e2e286c90d8a3bfc36286c10b7e170c71b83ab125a17142d485eb1b0239c4735818f039e00e413e86250c42189c6f28db703463ba49da873d0e8639bc35a8f3b1d7a0f1c72486830bbe1c3a496c6c90d8a385a495c3e118cd24661408ccc922f33ec68181d118451bc6304903e8c870dfc0bf41b985fa170c2df85c50c1216a436486c10bd61b142ff8a0d122e24640dc8a9d15060bb457a41b992321b142f586c10d9218242e285bf0b860bf42ff8a0d122e0d0c2d4869b12560bcc0dc8dfb1c4238746b9836507561a143128621031e46f4875877d0f163a3c38786430de124ae55282e71bf638746b986250c4e4a4a0dcc9190d8a17ac36086c90c1217142df85c305fa17fc50689170b520bcc6e58dfb1c4238746b983ab0d0a1894310818f21d61e2c387892d1b4a06e449584dd161d24b69938f0d2442328c702823b08fa387a495c1d10bca318475e8e0492331b142f586c10d9218242e285bf0b860bf42ff8a0d122e16a434d86af123224ac55982f31c2d24ae2ff869b0d8a1b0436485a90c1217142df85c30bd60bf450689170d6a1abc48c834306ca28fc557892b125a0bcc8de8dfb1c4238746b9877d0d0a18943108e8f21d61bc43c58a498c861c3a51fc6c50bd61b0436486090b8a16fc2e182fd0bfe283448b83650d3616a43578919068615648e3880d10262054748879d0e3e470490191bd155a2aac93b957f0a924fc455884d109164acc28f8ea3142924665818a9d15060be451f916916021254776491795f62924357858b0b52245c58a8ef30c8e362c13e8e76922f2c5448c89171bf6388470e8d730d0a189431090eb0f161c3c32186551c3d29265548afb160e0ba470b4a0d93be09d42d4869b14de2a0c5678a6705f2292435a86af04ce295452b9377054e0d942ac8a2706b21bcc3138a0d101a3a4493e4a678d36285455286b50d5e099c5578ab3054e48941ac818514cd2b3e17682ef14292a0e6fd8e1d1ae61894313803924c929be15580d92aaa162c2c8858f0b1a039491f80f514de0ac492186bd21324a1405e4a6f961a2b3c73586271f4229bc541826726ed3e86299857503122c663998b118f8a39f2587cb0f0d6a1abc58c4b0f961e1ab45894acf9622099c73593770c4e2b3a586c69b256e1ad43568b131cd618945868fa109163bb295bc58b0b22163cac1855f0e024a1495b55838b1a560a912c3650ab24894a03558b8a8a477267ace4920863c3467a82b51b6d56262a2857eab0f073c620558181b2135aa32c3552a0549de292851b09a142269f3808b06a6095a61bd089186e31740e78c46a11342240ed81d51aad42266b781d11b413e760ed8d609cc315242684e0b9f3a0f1a6dfcd7b1cc209f470547739c3a36240e78dbe85fb0bf42e286090d921b143b980891dff385c77f8d808ee70bf436285c50d92385c6c081cf1b6e1dcc77fc1db18f91dce30486c905ae49dc84447418026519217ec6c50d821b2430485c50b7e170cac085a9088638dc7388eff1c6e1a2470b8d8108860e0401c81a10e821d0c3b98f3b21d60bf40999585011231f2ac2c403027e39248218cf49dff36047388e17007243a477f83c6ab0745a435e55819322189473551558a864552abfc5432afd3e862a28fa10af555fe268851f0afd4d461b893509f1f0cf43138f8eaafb150c74b557b8012001c03f95108c2b497c31986e10c29528e13094a2aaf30dec2b3909902fe04549a155778686189c8d69420aaeb19ac3f487c8aae70d948e4557185ce0e12ab7c5ed07e555b692689748ef3079c3bc92d6a397470434491caaad70d1c0b25569835206ac00385890395559e38f838aa03f0c1480f53bf86064efa91ac54b24694a8e0ef92a2a5cb1a54972537181ce4dc28adc36b22b549c61ac9270aacb150c965529d806a4a7292bc34724ad1d1e02f8746a36b0d0c8da51f1868a47c278cc5331e312b7e1b48adeaab70d04aad525d86c249727b4c5551ed215baab1cc63081631caab0c34b02cd557e0928792aabb1af436b5397861e4e5a0e4c1950391556e8278166989b31340e88d8eaab317341ee4e8d9de2476a6b6d181254e0ccc74645fb8bf6169a232c4651ad9555e16b84f88c3b077c0e88dae83e707cc30e52dfa5be0f5aa9cd53718c654e463943f98b120fe2aaac32d064a0a9aaa9c55506ca3e02aa8cf7d0715553e0678104aa7b064ca9e554d903e062c425536386ae086c9b1821eaa9730bc14a8bad164607645c9554986ca3daa7d6c3511f59335604a8338993333540b18c98aa8f002c13480ed2875424e2589092aa8b061c4134c219842344c0ec8d00aa87103c7145541a6ae05c2a9fc34102cd54dea9b8e2d080638faa9ec197043554eea9b8c632a73100463355378812103c71154078686501aa9ac5310a5e27c2a99c5c10b8a0a9aa98c5c307b554be02582aaa7fb0d949fe52df809a4b7a958c555256154b63da84e4aa571b34156552986b24df415482a703264d5aa93c54d08cd54961b08f7ea81f18b40f3940ea12709a484955239d921362690cd2119f5)) (q (ReplayFast.packedGroup 6 0x2fca019c193006608ac2fd85cb175d08ae5c981d9251a00de20e8d5480672e9401985af165643fc5d8403396561f7c3c68baf042e2cf4019928f08860f02016c3bf0dc21b742da926f0b6a00b45d686dd16761a72016c5b50f624cd401692b3078200dc1ef8665173a0764599822b0fed1ec601692b3078219945d7478b8dc20cdc19886dd0caa196c2fa82468d3b11dc5a645b588ea2fd21e1c6e10b963d0a115c03f00c210a40424037805a00dc95986e1078608ac5e743c3805a00dc5e383c30cca2f321e1c5c5005a00dc5e386e10dbe064c3308bd10bd23ba42d34037805a4acc59586e10dbe064c58e80370b8a0efc2228aaf15550efe0168be6806f2c741df80d9005a4acc28e8527006e173c26c83c30cca2fb425f8aac87872fa46008445097e2ad201bcb1d0b6a0efc01b802d25660eb459586e10dbe1b740c987b117d2111446488c7156e0f0c31085a70f1619842e9865d17fe1c3c7d385f11736300c34e8fe68f632c743328b1d0b6a00b45958b1f21922d0458a87b0963f00b45d44b1d805a4acc1e08bf2962b1e343ef8b14877f14742938b5d054613441df4ab380c2060a1dfc02d077e2f9a557c8c91a992ab63128ab48f6300cc75443c18dc208aa1dfcb5d005a4acc3d88445088e0f041df45e588ea30121e0c5c50782085c8648bae878317143708633168d0efe2238445165617945578aad077e0f045588ab3168a2c7c02b90f716292ace10b8bbd17fa2ccc95b8b7a9563148c1988a6f02fd2abe01683df08511fde23b8b4e8bcb0a8c01683df165643b414d85cb0bca301a3d8c02d256623245958aab07be1b8436f8193085217146a645e588521c4a17ec647180906fe35f8ba0805b2cac2f2905721de3e545e58bbb17f200b40f081d705fa2cba016cbbb17f22c742d685d921221f7c3ee87e10f1a19743fb82e11f5600b45ae8b2f037e0bf65cc80650bf242b437086dd0caa2fd423e8b4b04722eaa0dfc05f203a06fc17e8b6705621374950453795662ac429985550ad61f0c3e28e8f1d221bcc37783150cbe1ba2029c1e115662abc5548a15028e4892016c5d9005a4044029926b078612ac2ab84370a6e1ec2877c5e517f22fdc35f8bfaa0af17945fc86c717f51c4e5568689153911ee23d87b68bcb2f2c7ca87132202148c198818118b6148c198818102fe2fd45978edd173207642f28b149f2b43bc5f84e9f85b607547ca4713a20243bc1ef8b2b0dba2fc45e58bf5085e00fc74f83a517ee19c477990ed035e2d7413a87129d3f16bc59586e10dba2eec74f905717313a7e02f8e9ea66b1b8436e823b27c94a369468b32a1db0124876532997fa382c5d652b783c200b40a38724a20343bc5f8865f17e6382c5d550ef97561eec70590ef0b8a1b8436f81930c0e169c95b864722024b063128856a2031b8436e9100a56f1b7449e862517e52a66559864915314a367058b22a1df128c3dd8baa9a9b181c2d34b2ba51a2cac67a85eb0bde434c13a83fd21f2353494b90ef17f22cbc405cb7717762e640a3880a965735345958de08f7714a428e8e0b0f7611ba959c5290a3a11a410b8466a52f147429392c0a51b4a346a68b2b1bf62f62946cb2b1a9a2cbc2048bd6a50b49544b489e7030a2602932d03f1e792d4623a8b509a9b0cc46a680610a46388603181829a9b0ff46a64ccd97ae2fc42028ccc96570ff47108d55165548867028baca07f14a428e903b141a11b2710cfa1244210447108cf50be62fd42e8865f207e40ec5f94e219cee2f4432f8bcf1c162e92595d221164e33d42f98b3507fa38145988663165633d42f98b351d9217447028b31066e0cac94687eb1c42087a910cfa1081e064c91083fd1aaa1b7c37083b50b4e17cc59a8e21164548867d0840f07fa43740338b2e9f432fc4702c1930b8a3e82029c053027e3812880c655180917ee37086df076a17ea847c6e10dba415a81fc6e1175e4a5c5d450278cc62ec27d5c401211d3e8637086df076a5262028c0270812444c39287e102660b843a3805100d22d2a79dc14716ed3bfe0a28b5c8b5716ac3924b3b847e196a014c02700522cea776ce21166939be1dd8e6f0cbe2fca2f2c0690806179402a87dd0fc219743fb901705c23f9c1f480191c0a0ac426e813302612ba63238ae89dd31b749f44eb78cbe2efa754c44b0785382e3708e0a9cef1b84738c6dd253d39be5eb8bcb17ea17cc67a4e218dc2197c5998e0b842250da702c40f220137ee5f88409165d37865978bd708062f2a6dbc6b109f136065eb84011795340e20e82ae99f7148c198817e99eb1b8436f8193076617442d34ccd97e6499c5f34ca3a1f212748834c3ba6264c62611c4990c4a3c6258ac5af08023faa587c28f223d2c3606e941f1abd2c1e1a686271e311bc636e9334837306e43784b038f0a2c063ce8ea895f703740c393df1e124aea57ac37329252b3e2b0837102fd16f62de8e0a95070d5c75b93490cb129be031803d204d295652a8e4894cf0ff40d186f094af4f1c0ea81cf1875295663e84031c6d28fe0308082941b083c76447bb841e4ca23a1c7bb09d91bc62f5860a8b530dbc8ff42fd8bca3eaa0d1c3c70de2068c3628e4883471b143648e170d8a1b0473886c50b8a0bf40d183c70bd618242e18e370b521cf432e8de51b0200e4044825b0266089417d91210562) (ReplayFast.packedGroup 6 0x16742c780510a6e15142a38633115e18942478d30878b1b2ca364051878a01441d288ab0a8e1084498859d0b2e127c2fd865527b5127e1e28051074a22ac2a38421126216742cb85e4878b0e942ce8597093a0f1445785470842127c49e85e58caa191c5be43c5893a16742c786330c4a351c5bd85fa80a30f1402883b516de10042f28b7880a3350c2fd83b50bca01422fdc3b7077215dc2bc852a8bcb0ff42cb858f0c15177e06e8cb08997132c9ef45b59d1a49822d5cf4d124d11162a091a724f90e96222886b074a14dc69685791a8514de5bb849e898f0dec0bf444b876a0ee493d4445874a150473d844b088a0f141d987c50e663a4426393df254e3a9c93e80d901361a0430f945910b9112e1e285370f8a1ccc74892a7089649f229bc3a50a8239ea222c3a50a8211142b8854f0a6d11161e283b30f8a131c22289348a6f0ed41dc85710aa2155449b927b127913862a4946c88931cd43d584c2888f0d441d143c386ca0e1a1d2c48b092a0e941e1854510d50e960b0859d0b1e003c00e8633016e215c1d283b3088e112469444478766321a222c7331d224bdc9ef43a5888e11141d244cb9de249f2263c7331d224f7c25f8ea6893f158476244798d0203649b344218dba157c76243c58766349a1e1c3b707664944234861f0783026c1d2d37b24f90a766f184e119d104fe3098617049901e60a893bc80af0d3431385330dd1014e1aa92c880a334e469684051a5500de68981dd1a1900ce6ea81dd1b8100b622e85c707aa132c26386150aee127a014c0390789009e013803317cd009e01690d3004e1a5401690d3004e0a745dd82a321f2441c2118421082a117c22e8b2f17e22f5c5f980291dfe07842d54027805a434c76480270ba243b428e852709aa328c8839333061a1b74386830f250a2dfa013c02d006e43e42108bf1005a00dc87c8421084633d4013928d0dae17c41d24027805a00dc883845f08ba43e420a842119ea01440f08bf717ae2d0c2d680271e761c92028cbbd00ae1b5a01bcbbb005a00dc1e484150842108c19590d3066a0aa407680f91fa633d40298bab141a2fc459781e10bf21b7403c813f17ee2f5c5cc8b4316ce16b40284079942e287450286b30d620d3c5098a1b2a16451a029c02d006e10844634037805a434c1958335055203e467a928b006e2fc403c8f53005a02240198cf516560f0436e869b0d62014c36d43c1805a33d42f88ec925160cdc19585d10fd63bb410f43a58cbe2cd2029c1e100a61c2c29b407997e22ef47a980578be23ada01bc02d21a60cac19a82a901f23b2494583370ba21fac10f808919ea2cac5dd8335066217ac2f782db0dba2cbc3fb8037154a285454c82ef04a62aa201bc5ef03aa2e62019c057005a00cc67a85f10bee00dc03c903b204d01e62f28bda806700cc03c80570bfe231c016422b869e3b3c93e403380f200cc01685d10a3a149c1d285fa810f15f43864079891600b4883903f1755015e019802d00ae109401b8bfd20762eb202bc0330b6a122c01690d3009a43e49328057174e01e407c808700c21e2c464407986560cd434a82a880af00b487c8f3d0066174429383a50f7500ce02b803300f248845d3407980ae00cc5d3802d19ea17cc8134057806600dc016903b17b638147378bfc806700dc245802d19ea0f7c0199265207617942f4843080671b8401683b30dbe17440198fa719ea17bc813822a80672c8c02b8037005a33d48698b2b0dba2ebc5c98217167a009c0198bad204e0f0c03c87230cba177c32d40338bd200ca01bc3c10f6200dc0168ec90c3e0cdc195869d043e11e4555878a88f300b4764861f066e0cac34e821f08f22324555c02d21a601341d983350a4e064c55544798b6a11e45ee45b5805a10646aa44798d3a187c0168ec9066e0cac10f802d0b6a1064869804d07660cd4293819308f22d24555c061011e02047a0905d260e035a3d8c02d078233d48698e050bd21ec421290f9011203e494b48c988ee2d4234ec3c1091600b467a92650d3a109470285e90f632ca423a8b348d3b1ec401690d3091640fc883926519ea0cac2918331066a1a7421891791ea61acc35894f329ea2aca463cf5321a51ec6016848b207e441c86985d107661b8429485230a3a064c7cf87b0878300b467a8665078219845d685e917610f0603a848b005a33d493286610fee10c42f983c08fef17a45fa47bba1da41023d8cf530d3b00b42e8804d0a3a149c93f45fba1da13521e1c075066e0cc4aa593cc878319943308bfe845711d45ff403388ea2ec2016c02d078238145d383c1005a3814019848b25661b8436e83c317b6198411543c1806600b42fd8bd9078219945ed45fb8bf61a743d883c10dc239c460243c18066122c95983c08f63198c019469d8bf600cc24592b317fa0f0c5d645fb97e2199401940378cca2cc2019c02d17ce17ec019869d17b200dc598469d9c0a2ca421385b4806717ec5f3802d0d3a2f6401986d117c500ce01687b10c0e00cc0c986df0dc217142d3802d178a2e9c3dd90c9167e112c42b47b196563d845dc8331066a17ac2f78be11d3e2e5a34ecfa10bf717ec0168bd68bf717ec73b8bf48bf72f9c32f80328b6b00fc2918331077f4dd47108084806700b40198bdb1c162e9a115d26f17b900ce70293290dc21b7494f80331c16)))) (q (q (q (ReplayFast.packedGroup 6 0x148c28e87f0956f16742c7863b092a205c5f54ab586a24f9a559cc4d1af52abe1b29196955b14e425580df23952aae0138218955336340e98dc492a30dc42c7800f12a207a410d9309035d2a961828ee095330da47b54a5586a6462a42bce7f09491086210885694370d8c1c44a158312212a506c35322a115ceaba8572940b38ac6324951804e0cdc1958253043525262ce859712521952359c2530d6525162ce858f0766517431a846a926f0d541ce492980a2215e43583a98042005c42b856706fe0ea438389368753212c4a2849f092a0ea42b388570dba15a42ce858f124e18cc2528949125218947274949876a005c00783b3010210aa4a2c8570316207a4a0c3431efd215e22585671d461b744a08707109606244158845104e0d841768343124e0e1442b94cf0efd25062b3844b0dba16742c7893f109606244138927258218cc735493f8622022ca4d90888bf717ec05e493d86e61c1c8f34937a86a05fa0a5cd5f01ba052a321d4350c8524d625d87b68f3f1e7c2b549319efa0e1a495c37f049d249e2a68ec49247123c21b913a923f0ddc08e8770921f1a54973472d8dba1cb247ac0f3121d0ee61da83b911e9246e24791d0922f535c3984915830a4c82487c3b3077253ea473c35111cd24361bf92429217099c1bc92bc92130dfc98c4901868646ca47dc3491d96470247ac5652a3923be766816491cf099c17f82a891ab099c17f82d986da0b6245fc553116b12347c148a986e247ea452c30d23fd22867848572912f0dac7b447f197f63b12225c44b00a2225c49185330fe20ecc1dc83a5115248d448d91c1100a1e7473e8922912f127c2c7800f0fe209d40d783110b420ecc1dc92350d3234fc68f827d19f91fc64618553092a34b41d28051104e129485e8e7f160e235229bcc1d122d112e29b834300a20edc1d987f111f614cc1d2844b114223d42a8856f0f8a3a44374861f1846189c47788d50a9a02cc23747f1916a0d0c1d287f1112e0bcc1c18387114a0d9445f48e38f8a236674891c0916b0d0c29b87f1116a14cc22583b3077248d445d88cd11961544468c717238122ee179838a916b014447d88d105e60e0c1c3890f06ca4d744a847f18a6e01441d983b90efe3a4445a87f111f648d48e089408fe322d43c2879d0efe3a4429b844b077214cc9cf86810fe215bc2a8893f238223d245ac7850f3a112c1d28051117622d4464c5330b5715443dd4537918614cc73e83430f9e1c7c29b838305da20aa29bc30f0a6e501c1c083a50b5622fe9ae88be8b57099c2cb858f002e003c1ac80f128760a9401390d51d7222bc2d588e2915f0de49df453788960d0c1d280510b1e003c48788a5121a14cc07885510ade1f14748939f0d0248fc0d6933318462422225c343074a0ed4225955f0a6e24541b28389076a557c1dc83b3114a48d4485877f115e3a448e088e68a6f112c1a183a507660ee44618537117e48d4469894505da0e0c3bf8e9123822404427c30f109d230e028886a8a6f14dc46482e705da230a464c5550a660d0c463c3830f0a1e743ddc4950ae114de2aa853308960d0c1c083a500a20c3c29b939f0d021eec1c1877d1d1e471c34d870d0da91eee1d282ed061e213c44b4537876a557c22587fb100e1c7c3dd88af05da234c74783b90aaa14dc8e348af876a557c18788a5109f03c49cc47bb87060e1c1b289148f5715548e347359ece15aa2fdc6c5260911460e7873480a3014481780512b1601442ce858f0c664b0436e85fb1cd510862a3842085fb094c76b40518b3a163c028863308a2165c32a82fd0af221c432392c11ce50bf62b0859d0b1e0144319845107520edc1dc82fd0a550146228859700a2163c24e860a88a33ed42a28fc71096215c43892c1245d0bf63dd859d0b2e195443892c105f901461d4884f0f5616742c783b5076610bc214849d0c66122c4258857258214f421b834300a2480c3fd88031d1e1e6c228946910e21b742af84210bf6151c413818502c60dfc40f8cdf02fe490c8b492a09157123c31291ce8f571eac2c785a10e1615841b8857f0742150c1a888198d321b6a40bc6250c4e23623fbcb4f17b611f460247bb893a213a3d5c3b5002e003c1d987ab085e0c44040429d853a37423d8c55d09f51eae1d4884e8f170dc48864735856e2312392c30b1f591ace1b78bc08d3b1584320c5470afd184635f80bc8bcb0dec92145bd8a2e05c2270c70d1a850ea6007801707fa02141fe85970b1e0ed41d983a90c1654da1f1c0390b790ea61da83b3075254ec3c58c7287530ed449587250d660ed46338c790b7213843208949127e12ec34e855307c61bb435989490a5e205c2f2848b07660ed4a9d8c73165a0ea452a8a671ef21c1c63d87c30f8a247c33886a30f6e3a441a186110dd11a764a6859d0b2e1a72320c597076a31e463387250b3a0ee439a8c7b09f2158c32a8c770ce217842dc83a90c8e206432086a28e6b0ecc1da953b14ce31ca270c58f07660ed4a9d8c730b3a0ee427084d10a2e18cc63a873514ce13e23c5c6cb14a91cd631289368897158c22547258766318a391c62710611ace1d983b51bc217942fd8a548d3b19543238c768bcb0ed41d985e518c6319c1ff8c688bcb0ed41d985e5080e103471145e5876a0ecc71484031c7514de34d87f8893f0e944134051874a) (ReplayFast.packedGroup 6 0x143c13d81fb1525044e5978027066a0cac34082a7010e10245c48bd7005616fc87481130e7a410c32e901d16cd1ade02d8001131e021e01386b7010e2e1235bc02703ba075c5c0459d85ce0e0a0dec05b00022fec0de87f10b3a33ea302cfe3298116760138335065629bc152808717762e645ae87f304f61cf432e859d056e1afc5fc459d97320cc419a8fe717ae410c16d89c0837b009c5c4800100b633ec04385ff0a3a1b742938bbb173216fc2ed86d720862f5c02f90d9179601047c8814d09aa2d748db87f317e61cf432e81bd0cbe089432d8bf4810f07740e98b9480b700045fd8bf1010e1b2c2ce8ab100b516fe5dd827d17ed16765f88bfb010e1b1400086cb0b3a0cd4013832b054e1fc4089c33506620b6c5dd8b9902262fe22cec027066a0cac15383370a520cc428e85ef28b64ed493c860b04420b742e18a6f08de016c5f984718c4e18945614087810e2cba089c1cf1535021e5f88bab17f600040138b890d960f1c04385c30c1617bc5dd8bf717f209f44054087804e0cd419586cb054e1b8428e852709a2044c04385bf250e18cc31a8de1088607dc389929317a5044e291833103b607445ca90190301021e29386cb0a3a1344013833506560a9c5dd8bf70056063c36e827d0b7643a43898aa311822a8439e8de10d0639dc5f98bf50c422922035c02717462e0c13e8bb280b7009c02d8b85171e09fc5aa405b96be09f41408b58806b17bc9da400180021eea001c437088900065d58bfb010e1fc4413839b0d9a1b1c03585db03a611c40018001165d000e0e985db004e0cac02a84090056103c5fc8bd7179639dc5fa800321ea06f43f18b4b044a2d9c03482590fde3f02001c7490e7e3e4c32f81f725322fca000c5230a4e0224099815102a6096c12e84fd044a07dc02d87490e961cfc3958f930002000c01a8b6116a60aec089405ba24206f402d907916c511c600781d30bb6148c19886dd0c0a1f7c3ee873f0cba11c40c0817f00d23dc459b929d1642032c0a78747165239dc1578b350b32167435b8b2700964d0a238c1d3005611c43ea82251e9101ae5cc8523066206040bf806b04724a02413c6cd103d1eee3dd8bf0810f2fec0438baa903f009c2d885ad171d1fde597841117cd021e291851d0dba0e6c04347bb8da22fea396c02717262e0c0e88b228e47192c3238af08d6f192c574459d80721e3439f80290d1206822c7c0cf1d8e112e192817088430ccc19482a4878f17ac1e3860a8773067410043a9801e1adc97f4051867a46f2007c00f08960ea2007c05110d6003c2ce83a9084221741dc852f129a163c31bd1d51025163e007842110e251a42c7400f801e01444358a15104d1696471856a8b3b23d41d4447b8ab212ac297856b0f863a3c3d686f30dde138c18f847a87530ea44614597900a1e7473e43a98752003caa643a98752163e007884a875307d41d488930a6639f43e7871f07160be4469449f8a66250224dce8f22b511462aa83c389360eda1d9c55f0df507d629981c986ca191c7b440218aa614cc3dd401d86820f0a007c00f06e216742c7801d0c6600840e4851726310726007859d0b1e18cc010883725821fdc02889490e5a21c432484a51cb500860fa83530041003e3fb81f500a221ac4a48e7f0a6607241d983a9001e4b4443883a5129a20dc1dbc73525ad07260fa8e7f093d008612989511dc1005e2aa92d6801f07d44a48597001e0dbc12981e9154a4cba007c021002e003c00e81c8874b0dbc1298ef683eb07d41db86370916014443583b3074a226c1dac553160d0eceaa2881e862b0c548c741f5802e0edc1da800f03ea0ecc01083550a9a05c4084830d1f5a02042c781ad06de0e842ce863508a2249c028886b075218dc24585970aca16940e588c50e4630da2d2d0c129161afc9a241f5876a0edc1d98451124e15341aa859d0042005c007801d03ea03240b881090aca40c48608130878b371c7ce8c52876b01442528636876716942a583c5002e0edc00780810c6e01441da83b329e1169600b83b7001e020431b854b06aa01441da83b31666129c2d2842e90574ea40e881df1b751696367946c8b433d7c55481cf18890ede31b80510b3a165c2c78017076e0ecc2d08f5d0396492475182390a2e2c54a2e882a8b4316942ce858f108a0c149548ea3163a0c9c1338517224e1afca3785a110612116028886b0a6618dc245892925a225342b587c31d1e21c4422914710c923164a688d3119a231446591470a5e1cd258ec305023a0b7a41fc239163920aea1c84a48b43163c2d08699001e06b42ce882b10ba20fc0ce86890c6a1c8c6c34b33a436022a3bcc36b0ef125362aa855112992cc631392d891530d4445446fd86e61bf2595ce9100ad2c7e3238dee928b45c402b46378c6e16742c783b70766251431a9526963b525c85947178e2e1ba258ac3552165205e1aa8fbe8c6f16742c786370fee205c7274ab783f6375a3fbc051092a21aa228c05110d6114428e859d0b1e18d49288ab688a301442ce858f0c6a114419585230662147400b83b707661fdc237945d094e49a40bf8171029a4f4a3fbc051094911464a484510b3a163c1da86350e461fda3f8c02717111146291851d162a40643f8802707361b145c4833506620b6c5fc8b9908a22eea58ac32b06622c54368839c962b)) (q (ReplayFast.packedGroup 6 0x11848ba88df030e21da43ac00d003e064c2309175020621d4467888b116e067406d8cb890eb21d40c3889d112921d643a889d833a064c6b3487b872e0d541a8889d08c245d447b818710f522060ca81990326022c41d8829110216841748841110b1b1416d48818b3e164431a8dc690e7356c62581d11b191dce2cf85910c6a3452321c19703320d4c19c463b84c23eea230c77311fa16442d1863b0d32190c006801f0212118443d888510ea1a240ca8193110215148468873182e038465e81d1198522062cf8591032a064c31988810c4a36f46c381d11905190e0068015010111863b988fd08c218ec006801f02121c2c0068015003602042b083710c864c642bf943d0a3a3b6c1ca87cd8f9a31640a18c128f9b1f340a08cce916322c409d8141195522c66098135183118ee47e85818ac24512230c01f0ee6003447e858106aa040c230870b0b3e16442d18561166a45142bf85450c7622c443d8873110a038447648b196a623c445880db11d9160647e81970332160428e8b448b0323f438592ca88c323f4385858111fa1c2c1a991630b32065c2d181990326160c5aa85451682450c8ee857f0d7a148c19c8b632a7a118410c4b638b3216441c7860b0db12d562cf8591032e064c9f78633044123f647e884691db32cc65a868911da18b446d48fd91fa1dcc5b7881a91fb2e5c3b98591001a007c2d18103174a1a645aa8b63113a23c49f987330c861dfca0388fc96c72d8c06f80db11612d8e65a86890c862d8a5d2c7730a86477441d881b10462a744364b9b832a005400f8199282a04c25cbcb9717362dbc42342039006201c3aa871f04060c741c24b6f9076151c8ee82f516dd2e8e74087fc96df21b41b28b6e97372e6c5cb46438e0a190a5cdc847030a208a5cbc77310352e3e24591de96bf0cac0b845818ac2151c8a18773001a007c2d1913f0b02042475584b702e20cac1ad8f6d0a552d4e5a98cb096ab1dcc5aa88848df7167c2cc86fa8c87005400f85610c851bee37f8b5f0df52e261b294d923792e062a2917c96ff1ccc748948729052df60ca819920dd2de638292188ee720a45bc859f0b22065400680150326211c38583111f8e2df4042849d10a618cc312877296fb2de44238fc709160c4441d83490b3216440ca819302ba30b45be860b23ba12744368fe110a52df6006801f0a86151c0854b7b95461ff25bcd16910820d8441d82e70ac22dbc38288fb227e21625b7c343239221b25b4c54323b90b660ca819905b12d8e4588a9d128524ae382892a96c306540cc8377025e1ad41714b5f86fa19625acc5430af52d5643d94af10e52d4e06e80df11392d4624e857a969f0ba41798902824b04948144b4d9026463a5a5c4f909f61a6c08791a496931df43fe4b478ac653125a2c37106712d0e006801f0332064c15382a50d2a04125a0c49d0b052cfe24e8fda8173003400d80b5217602e2499cb3f1a1923b6476868912652cfe0ca81932a363402160c26105812cf6247917e96771fbc84c4b378c4e18944d241c184ce070259ad1450d312cce1bd8fdc9213159c4844b2986f62a4a593c705142900a601491da964700a48e04af186aa151c8958af102e12c860c093d70e952c762a888d2962b12d409484fc960f0064009889288eb10dc5b890b088e711cc23a8711101a1bba578cacf1282432a375c2770dd52ba61a191ad071123462aa852f11a12b0e2af870906e61bfa477c34111de0072558c7331d225242554c4d524da1342551c49b0ef92a8620b86d6953b0d9454dc185067a1504a554a938ac23f74007817e94931ccc74893df1d7e1b9a50ac547241125262f481930b3e252484c865492a3123c7bb494d80fe01f4011494980c208fc851825704b60d4c7e04941811e010c007492983020c940b949278d5e4b0a47ac06d07e9184e30985f30b4d234e297856e8bbf061c2ef48cd8956154427248cb8aba417a007c00f1d31014e0078052918b003cabc48c3801e4d42460c00f2af5226e00795409127003ca944871801e4c52435c00f26f92196007951090bb003c99c484b801e4d5a422c00f23c520de007942c9063003c82e41c3801e070a413c00f25fd202e00794848fef003c99847f3801e453a3f7c00f26851bc600786f08fd7003c85547e3801e4d1a3ddc00f1d611e36007939a8d73003c35c474b801e4b223a4c00f20251d1e007919c8d53003c354472b801e3dca38bc00f24a51c4e0078f1e8d6f003c79045d7801e3ec22d8c00f1f4d169e00785a68047003c01142138bb601542d881db0056175c826821300f60bac8619112842716c410945d78bb616c40ed8fa48b7f3cdc2c984408a1f14cc2aa871683f73ab44ef41bd8956044e29c91ca810f01041eb405b8bae1754604402d804e2da2014c49b0ff50006014808700b60004013832b066a2e245dd85b103ba044c5eb8feb0fbe1cfc3f98b5d20f60a9c2df8a9c8053021c016805b00022f2c796802717122eec0ee85b10dbe2f5c86c8feb04ea16fc3ef878d0e7e00a4875929509721a642e3862917e5044e796802c810f00b402d808700b600b479685ff17ae37ec666865f211e2fd2043cf2d1b0100b602d800117f6021c0de86b70fee2e645dd8113165e009c19b85290656148c28e83350a4e103c5c48bf71796173483d802d0fd60a945ae8bf30442) (ReplayFast.packedGroup 6 0x2204386401b803600b4423838f072a0e6c4148195001a3b6c2918ba111fa05fc0e890c7167100b600d82e5005a0d841b18365108220cc4369099200e159c11f82cf1ec900b61a18381070a1dfc3c28e910f3a00b44118895003e150473e8866805b0d0c90188531cfe20b4313805729aa219c29c885925da118200dc8290036211c1a1819304ba00b41ad83571046225441d82f316fe4d52016c01b04b6211c0cb81bf06f63b6c36e802d12221c3444a82f9072506fe2cc85910b4606640c988fd1ae61fac1768878832f006c12d825d108e16642c885a30332065c16c8bc3037d0b6600d825b108e09740cb82d903a2003400a837b1db61b745b58b250e1a225443b80808727206c23042d98b3216440ca85a303322e540dfc37b0fd5065e0ca819903260bcc17681cf107621041538b7d037e3ae200dc6fd07320e4c00d883b1052065c129883305b21c1c43642d98b3e16640ca86ed0cae192476d8931177e073c5cf41978b3e164431a882d0c4e06744a18eda80370e4c1cc859f0b2206540068197002a006c16c8635105a189c42e8943177a2e740e7882885b30e4c1cc859f0b3200340cb80150036094c419870710da195c32482d9177e217216cc833105206640c982a50b3e166437686490cae23c40da81cf03aa210461c822305b123c60ca800d032e005400d8b9f10b91bf655a8829107606540c988f11b4a35cc0e981d1033a386c630882d129224b41298e1f0dfa20cc324886c91e3065400680150326295c174808111e2210205cc35901e202e4902481ba452206a476c8ed18412e5e786955685ab0b5416883388b7b16f40bf4b9185020f8a0bbc06902ed2e362e890ec9717010420c8067010905de064817719a92e1603090be9707068ca404a678daa299c36d4b6f8016001c0984b63869a54643744b61a4ae3c245a949238a7a189449186e8806700cc6bd4b55963251fa55bcab7191d070e18181c296a7061c95d4b4f85d6528a092c30902492c562b28b14873f0d4c1cf4b0780162c1a5a1c18527e5242e181890a8ebb0cbc3ae49278e0a249a574c62f21cd250e0138b8a9263009c5c64911804e2e1247ec027172109de1a28276844f08a4113431ba7ae4cfa0d9c31b036523962fc944a8fe742f43f948e18ab63a2a46ec3471d69236e98993b883870dd40e148d79b3e4b7a44dc35911350a1e1a782868fc7009c870478d86061e3214ac02705291d7619b87e2849f0dcc383824e862f0c5c3ae4899926215ba44ac847110f208c00f818910cd21e61ba884090ef48a4230486186fa0ce231dc10f0c75190e32183968df714d41a095528d0f1ccc3e292ce855b2d3c47482ed11c90a661849488852f19248ad81b51d35041634386850b0d007e4118861003e22641c088fd16860c940828185052e0e0447e81930e0a237446b836116c2244214bc38111fa064c12788dd10d9041644c881a803f226440d82ad0d3622644308823030a0e0447e830305ca003400f8895020a0a5c34082990d9a4d9c5c186fb12850ab644c882310f221dc44c8861055a208a37dc55d0df50ab61c088fd06060b941a0800d003e225408282970d020a6436688b718160d7c76d4297870223f40cc8193055a0c94443838111fa0c0c14b4895870223f42a083410a861a5474b8ab101b21dfc477892b07062442447c681112921de44c886110460e0447e83030d5a1b0c5aa82978a820b940cb819310ee0a5c4888b5306c22384574955b06ae187c9c7429785ca0d945c1801d113a0d5c14b877f2afa3a4475d88da90ef150443e888f06c22e0c1ab887696ab226443c882296a7546475d48d78326237446b4899870223f418788610aba16640c99243023e491c192837b2aaa056c44c86bf09fe13f428c8d031f692266430855d0702167c2c8857f0a8a2d5459b863304b237c2443c705049d21deabb887690c321841bf85a3070223f436e85910b32066443887050b3e18d41c0882d0c4e53bc6f8486190da0d941c088fd10c20b945b78b4306ae0c94411819311ba06145b188990c4e221c5cd927d0ab21a6c89e48d78a8255dc5a988d696df21848b4884105da20a246ec8dd0d020aac06c93df0e661dfca0348dd8a824ff246bc19903260a9c23c82a490c321848b48823070223f4430830f10da0d9446b85410332064c1ab82a70d02240246bc36506820e143be877f1d1e3a4493e88d7228e3aec46e4b5386ae2382430c38111fa208c2cc85a310c21af4181887910da0e0447e882303260d941a0854116dd21e60c2881a90c30e0447e88230682005400f8b53026221840c28b63111e21f4443837b228e2e8c43c4b8386ca2e0a4a1c1990326036406e82ad0d2a250a430c38111fa2d4c411886110da0d941a083870efa3a3c8a3884097070d040cc81930a8222dc97e88ee96df22dc8bd88ee96c715840bf4b53832a0c0c5cd82de968b49cc1c548f786c20b9c47d48f1832a066418492a8913321dc0c2889891af189c46b48ed8da2346246fc2612969233e299939e916f4fe41c3489d8682413c9f9489581b255f2445c5550de9220636e837f1db50e5e1b88396874747ac02b4397872e0cac1d18881072e1b4443a882891030e5c195839c90f7107c27c4875832a064c5d68b8303a62e4a3b9c30d07390e5e41686271db60d441aa877311020e5c43d88751132))) (q (q (ReplayFast.packedGroup 6 0x1ea443742099152082209cc4450272253c45c9099017e401c034810f088a0eb41d792450a72130447c8461091e24e209cc1390f4621ba426c13509851e8e0c58707109104e609c8445129e154429c83b1075a13043d18b1d11fe1a6c3e187ad09ca043c088891306ee0c0c3b8413982721ea605e863f255a1a6c1d883ad075e155c27187b30e364bcc24447a387620eb4a388f0b163904e6383853907560ec409c84c30f521f1458e853a827314e4260844507620eb41d7813911d623e41a1855111a642c43e187cf063e1eb438f8b4c827314ec2a8813911a514ee222886882730ec41d683af0f861f3c3d687b70e3e139418f8319021e044409c838712162412161c1b50585111644d853b0f462df4222894b142a22ca29dc89b0f4611144a5884d110e14ec1d583b111d22212426c84d110e111406e80e11112488c47948859136111442687a312963dd431f88850f420eb41d78940913722144268887075a0ebc8658a93159d1e8e443889b115a057c29d884d159e043c3d148ad904a1eec426489b909a111444d8885110e0eb41d7815f0a76156c43387a111592df6385884c910b213438588849527043c05f924492770ec41d785590f6d24be29c84c2924b0ec41d68a92915b191c23f489b8f7622ca443c84d0ac2451442d484d909a21223d1c55912051dde3858640888b2df42ae84450a8e15f444384a2888b21343bb844512562492222cb7d0eee093c49d88bd110e111449747778aba2df444d877702be0c7c3d188ac8eef191c2ad83ad075e219c3bb87a106be3b542444b7d8aba21344248545241d240e1d883ad12052dae271938b08fd223e748873327be223c7534b51805a00541e984d2969b139409c838691cb0004295484d910e21342498b7910de156c1d683af11c92cee1f983f50b12001c1ec4b3980e23cda594c5f7055d2c961ad8f25014e05c4056880a9643001c86e44c187560ec48e0868909812bc62518fda956b1fe427d86b1055d2a4e433910a94af401c18d93131edd23f61d583af11f91e8e1d683af091e156c3d1918e940b1c1405e494d87620ebc2ac914d228d1dde1d883af0ab61dda222c62507560ebc24b84449293480ca6b87fa92870d0c2478fc4918b061444e4887918a1274245888707560ebc42a88fd868614f447e4941a5e6120a499c54706b63c940068170889314ec06e8449168524c613393ac91fb18948d448599f9247021e0c3c910b21a0497592770c3e0f047c348c59fb620940af902f10de158444388c30ab62312443c8fd07560ebc498848b093a221c42a49319f8e2122488c48f22ad240e43387af09c923f642487bb104923c63d788e98f52130a472d4690f47191c3d148c587620ebc46248cf8a8a2d42462c8550a7a18948da48c38a8a3c9a460c63f20a9228615a8da89137150429e88ac912b189493e48878c4a11123bbc777169922162458582910315948c1487f86a23ea243ec68110f33a4446748778722060a43ace1b190207546dd486d88a63f947a74867875e0ec43884865869e3c6242cc54926ce3a9c06c880527864202429d1c102262014285879d11a5212e1a192fb273d211e2b086b902fd211622e8d9e90770cfc1c2458f8b1e14aa41bc8a1258920ce4198c5903a235aa419c1cf03aa30ca081c01502060424053950290630124a46482d83d20942414c32d1dbd00360068940904f00344a64613801a184a405c00d16511fde0068a928fe7003459d47ef801a2c823ddc00d15e10ea600683a8801f00340074053801a014a3c6c00d11891d2e00688c28e9300344604747801a226a395c00d10c91c5e006884a8e27003442246b9801a20da35bc00d10611aa600688e4838700340e14643801a209a2d3c00d1015118600687f6872f00343f94391801a1fba1c7c00d0f750b6e006878c8577003435c42ad801a1d2a0ccc00d0e91065600686a88327003439540b9801a1c5a016c00d0e25008e00686b6803f00343a3401b801a169a00ac023001b064c00a800d032a006c414882d003e00b4040883a805b00b400f882900360654006801503320ab416d80b9071e190c04093ca855b007c05c837106ee0e3a05cc01b1b8500b600d81951052064c2d086c51059007e00d82bb005a370c00f832507220e0400d81951052064c15d85a1105a0664156402d803e0e4415d882900360d5c05c8932803f20b41c8801f070200b2156c88505590e4600d839114aa211a1c8c01b072e211a15dc30f057502e605c888685770aec416882900360e443688874857720b4368846111d220b436688531052006c0ca8193185e20cc0a8885905021b1c1848d4b19ca359415d890290b320a400d81950326358c6cb81d31bd50e46416801b0722190a429c82d1052006c0ca819302a620ea230c82d1052006c0ca819308c220ee3688c2e88c30544230883a9083145c0bf483b870220b4803870c906720a400d8195032632e465f81d3198d0e3e414838f12060bc443f482d80363792415c6ad2609208e1b58ea09037151c80047ebaaaa30c415546fd8c4e195e24a85331d29007e2309229003d169617683848b4731945028e59081e31c22cfca571b4a35cc0e88c608b3318b47f791da8b230d348ed862d22cd0e4e41593a91ab207646c2438f85da0be443e42d98a6616920dfc3571869065e24e8fc6805b) (ReplayFast.packedGroup 6 0x1c743fd8e8f0ac2191c8f489d91d46259c9628ee713f2124c3e989ea8de3034440e43158de20c544f28343106a308c37f89a8862b0c5450085670a661bc42b483f913f220d473e849513521f0c3e28e7f0f323a444f984a5086e18945b8844d126a1b8a18ac835135214cc3788e7f13e64b343e18e8f062a308a424c3631f01207603781308de31bc429988351352212436e88871cfa272c3e7871f132a1c1c4f28f4d256a20744dd4849906a26a4378856914021c341a988491376094c8c588670d0a272a378c8690a6625fc4378a01017a22144dd81e91cfa12543e288650e66187c953809b110e272c1ab935f0de1221e4bf85331cfa1f147488ea70d021ccc953809b27be036424a88650c3e0d3c61189f30ad252bca6589f8910b22144f2897f16063d32442c8690a6625fc1a988851376094c7778b10910b21a41a9886f1402159c166486f8a6621244dd886f03922792441c6472a9121be8a58869906a26a2433c97f0a66259c431d25710bf1ccc7cd484992fe456c421cb0110251bfe73f89f2859b0dcc37f8995044a0e841668d0b036a47d44ec48358c4e0d3424a8f18903b3ae44ec46a384a61a161868fac8bef1c148ee80bd0b06151431f848b13e614ee1a18f768a2b401c1a185671d4627641b0878d0a2a0dfc9eb853b05ca3d1c18789cb132a23ec8de890113f21dfc34084d71d220f4c90189f28a77159c75189d906c21e3428a853b1202159c75185e313b114ee2b38ea313b214ec2f1c2ed132914ee80383430ace3a8c4ec83610f1a145408786ed070a04d4340836110be1df43bf87671d221ba42d986210c4e26a49b589cb04c21efc34282bd0bc61a8a28ac5410a7a25fc82289f289831d9c3ab8361036a4e8a1d8c5f710cd0eb62a98c22826b04d429d853502be154c1d68834875f1a54a1943ad826a14ec0c381891092207496888630aa20ebc3839007255a043c1d643af826a057c1d783b10a7614d40c48849030e207496888630aa2145438d886f129a210c92480bf092a13021d6c69b0759219e78d83fb00da41da42dc6b10d4e006a3a1c11f168d0eb609a854102be0ec41d683af0e8514061b885650a021e2a2b6d0450152209435b856c90ab1564769484b82d603f4227800d055a01b444048418aca02e40c1483d8d362bd241ac8671f35209605480af00291ea68039099023648e482287f31fa11e9e3138b6289870e34192924289370b9c425444f8aca12b42a5817d030224a405c8331209511160f3882287573c0c006908c826b04d441284450a76218c1d5881d24860c941c6885b0986213c41e43ab90c61ea42aa856506e21e2c1fc817f10b604a4261883d089e036407d83ab07221e9c24d8834889f15941b893d707f2216c261883d08c22154299844e8f53210429985550f5121060c58848905f0d0c5bd479f895a496a1d5c3ab076224ba280c00d02fd122692c8416888b209409a844510de14042448947049e2482244c489123a0826383820889131ab42999305213218fc05f85530911140622288690a02126447e450190c614cc1bf879f200e490c0978883120e154c0c582ef0a011e7e73f890d249a20bc40e88430c4e062c92e44b5a9ce476a074c4b5025203a484544c1875a0ebc2a9848089130eb41d78489092a1e7a09ac825026a210444284c10a76154442a844f891a0eac1d7856b1f061f14417879906b6487c22744c181e603c4442885b098220f2442c4450a6614f449c484d8d6e1e8a420c13510821ece079838d208a1eca420c85b217a130c41e47b3a4720c9c05493710d6e0054192856da70605ea272c37b072205ea261c5390981106635b9006826b111409a888d0a66111444683ad0762106434d94710e321f1c2a8856b088a1254446441988322244803810f06fe1114446855107620eb41d784e50f661c6c2b39305030218fc05f8488883311144468551088a22341d683af0c8e12543cf847e826b137429d85510832043c088813511460ddc26188a70a66500c18388bd10821a6c3b8856d0692227a420c55107620eb4a3889250e320c7c913456d914e0c1c299810f05be474c29983b1075a0ebc3e187c50f6e3a4437386810ada01cc5db813d16d915b61d583ad17aa2a845e444c3883204d408888a306ee130c29d431986321eda280c3430a01130e08783ad200e05ec42088bc826b14ec2a88419026a130c2b6884890830d9405f87fe8adb062c1d883af0a6615b23d4c3b1075e15b65ba90b08a030ec41d78899063e42c2261c10f2062130c029885a898701b403083ad098604ec69544c3875a319a20cc53b075a0ec42a884e50e321f1c2a8853323a5105e011902487f30d541b887ee826b111409a886882731ae4950413582720eac09a8bc9027204d425c84dd075a105c5ea83f9165a1ea45ba4417827204d418f856d0ab20eb420c84c3082e14045f747a98a5e0eac1d883ad0276050447888cc8a0314bc1d583b10cc63da437a814111d22032261c3ad17a910665ea8419165904d6297855907560ec41d7893b12061e9c261813521610fe603383f90a0115b629781390ab20eac1d8856d0f5224ec48187a710991ea61d58bc917ca0eb43d4841517a91ea62b681390a5e156426e83ab07620eb45ea9047026a44a45b2456d827214bc2ac856d0f862dd449d47a386e2210484641398272)) (q (ReplayFast.packedGroup 6 0xd9c160486f8c9a1bbc2f0847e90d30e44a2448658f8a1f3ca43956690b34db475c8130903b2dbc42e46fd869a1bf2156c0c705591f9678187c11f6e02a435c84e48f53026ca60477ba6925454a6382728edb1c1c45445f78692308a2f1c7072295166677787c4862b099c8c042cf81660bf215ec65b1c2107f613394da80fb01f44f281fd13fe20740fe89ff00fa27941a18365057a259c8b489d9059e178c1c242cf80fa53644f242bd80fa27941b281fd13fe0d0c2cc82cd030a25fc1ad8e7f0a7627cc4ec920305de3b2a0fec07d13ca1664166818912fe39fc4f98625062901f603e870b0b3201f41a9837103fa48444b341fd86e20e841728561115244fc8b189cb13f2237c4ec407d93fe0b3c03e8707140101f60fe89ff059e0e6c2cc82531376265416680170c920dac406880f10221c8c748876b0eb627cc73f897f030e49f475389670c3e1a042fb89cb238227e403e89d9036a0ba4130822f057a02fc3a9c10f206101f6924811d1d4605640ad8521298203dc9ba807d1fa117de0fe82531376005c40887e90eb60dac3248555132a0dc42fb89d9036a1254117822d0cda02fc19085ff20621b5c087869b058d0b3e2cc81fd04a626ec4ca835306e20e8417287531402401c84c80bd255a043c05f863f0d360b3c3b689d88ea70dc42cc8353059a0e840fe8253137619241b5872313e639fc4bf81870622259a391c5550fc916660fe89a90b32279412c8627062a27fc39187530e0a28023a9c9a90b322794313831513fe15848ef922f092627cc46189ea8e47189c18a89ff0ac207f4a4d8a0123be48bc2458faf13e50c5618a8495239e28022fbc267187d16664d4859913fe15843dd870b228a25fc45489f913964504ac489f28b3326a41a681fd059a17dc4bf815f030e259c31380570ff61664500935d0e0e48344ec949b139609844dd81e7280117de4d4834d0c4e16641048a008b33191c32b41c5a416071403790308a2b06741748d7288b30dec599817f022a0e42142cebb1d1220ea0fec45903fa0a144f2916913b2178c0fe828513ca17dc5008343050a55cc4f24459850a27940fe82cd12ce06144bf85610a8e145436e837f200e42649eb8933135216644ec831b16de4c4c1b082ef0a4a1fdc3a38ffb13963e3c47d8fcf0d0211644fc459983fa249c28a453b8a8e44ac0b880430745145614289e5140207f41668967030a25fc2a385610a2a272c17a8599135239fc1ad8f2513e605c402180a70746202c4ec8261296a27e47f8848b0e4614ea2ccc28513ca0bd42b6c36529d9145614289e503fa0b344b3818512fe151c1a1835925b644ac07d83a313b20bbc28a8e7f014e27cc40589bb29ce480a28ac3592256026c2b089a90a2a0e5c4dd855b0c4e1d4a28ac3592256151c96d80fb07464c8c46d907c87470ddc423808f1fb90a160fe87bb03fa40e414283a312fe259c4e580db135207f456785610e1645140458107060e26545b781a92a250e8e1b881fd06a2457a142c1fd06e20d4c8af41fd93fe07f414289e5062b0b340c589670ace3a8c4ec85151376401c08a818912fe14cc1a183151352079c2cc89cb29d20b9c4fc87fd24721ea43bf809b13e63c1c316923c862b159c75189d90a2a401c84c837f06b63c8c4fc831513960e3e344826105ce3be406c936102d90c569ea9205011e1ada142c1fd06e60a144bf835522d90a1616681fd13fe061c4b3870722e907f64ff8a0103fa26ec18a89e5071e26a42aa82cd031225fc0c589670746272c1bd8365050a2764173856d13f21a247c7456d871a48e4079832701364dc42b689f30c5a476c3bd924e850b0dec08e8309050a27e407981ba850b0d0c8e086890ff620047478763238e1a6c16e899504be06741798284874742f445a89f2871f0b340c58967031225fc1b28f23071e27e442c89ca862b07f44dd8a0113fe21944d4831506aa45ac1d189d890cf0da48d5486594020c5473f89f30a620dbc49b8e7f13e60d54186916b1396276431283492a1247a218ac97f062a26a4166836f030e259c74389cb068e1c8629986270c8e125474a4315859a061c52a896683fb27fc5008555059a0dac18a89e50312062c4bf89670a660d0c39089a903ce16644e5886513b253a413082e713f21ff4480923901e61dfc04d8f0716ae0a040fe4865a4921de605f92408b33481485e809b0b3227ca390c2cd0316259c0c4897f1e4627e43908b2313951c8673f89f306d64f5475992050a2e029c35b817d0dff02fc2dac64f091a457218aca0106d627fc2aa831512fe005c4068e9100ae26a473f89f30c4a12648bb43158aaa0b340af818712ce0dc474389cb068e0c5452a89a8862b19240f387791046098405f924913b10b3618a82cd13ca17dc37f4315862a156c50042cd8dfe432c3dd80bf12fe21945008f750c7e0b344d485b513e615143909036859b1bfc4328a010e120c542a78353059921962ad83148dff0c542a989fe862b0c544ff86ff12fe1eec4f285f7062a27fc37f897f0f7627949bc8a008dff0c544ff86ff13ca4e9c40ec5f714011bfe18a89ff0ac21bfc1a9881d0e120b368a582cd1375207640e89bb0e16452a40eca010c8e089432d870b1a911bfe18a89ff219602fc4d485b513e6151437f8a011eea40dc31f872189161c8237fc31513fe16d44f98ebb100a) (q (ReplayFast.packedGroup 6 0x299c393864d0e1d2b7e29989730aa615c43e7871f0b3a55b242dd4ad0d62216a55ad4870f892a862538d2c9527047c2b28ab494cf14cc1b28f6894ab041c42b8cb6928325044fe4a01808241c24a6c02d09a9252e4bb947f138525064c194af139d0a4e356829290c32534055801490af4a444be896501b62722318c42b0b860f7220fc6dd03d22182146c28d12822622146c2f305da27020bac62529a904b62a98b3c820727641ad812d0a964b1c5a3810301e616d4053817482072d1c3568563095a13e4038854b01fe4b1c1ad828d01d6040a146c35b02e104b6096890d13b104b64ec86ad0ac64c141468293129604b47a586308527280427f428d93b20d6c803894b02da276435693050ac60dfc2b4900714ce17cc42b812d12962c5436e835b1cfe0a4c2678f4f0096438c36b828d15050a4e3568b15260a0dfc36e82930c12107c52a859b0cfe18cc41892dc852710cc01e85d70212406c19c82930dad299e4a586318c6213e252ac4330c1225fc309864303da3aba500d305222e41da171cedd05c527fe17a838a93f309cc2ca81ca93e7557c796812492630c0c49849eb891a258a4f2c9e32382270a4ecc28f09c315a427047378e6e4b4a4e5c51921bd1cde8cd936e8c63146439b42e384ce0b8a317c6310c5e006a4a6c94d002926eea4690d3085d22d645a887488d3129c23492a508d926a601390ce932b0d941b58ade9297029c4a5497f8c0e182400d487786f621da429c4b309f9037e06f88528b7f16fc295485b895a1c4c42d896787a239824a6c5d720e9252e05680b88133146c04c4937926e3cac084493b814e16d22cec33d0b3916d609185b4924b029c492486786924632376c52f0dd9212e19793d70bad1bfe2b2837b030205fc09483908ddb14c458d43ed892a0b6214bc01507da1b1c14b45b58232005225dc48d13ed0c6608c80e302b10c5e2eb8338852f00544139232851f1594926829706b639fc147837b03d206040bf80c5017202b49ea816d0e6e012428e8221067244cc88f428f852e0c64147878b017e39fc926824f13ee27744df8367093218942a984370c960c5c32b428f897615941b8817f27ae1e2c73f83f90a660d6c92685b526c23c04810851d02ee0a3c7e0861f0dda0dac8d546ed90ce26c22dac5b5137227c44e483492a16005a2dac5550dfe16d437689ae8dff275446f89c68ddb155438a45b589320b6225dc78b017e39fc968895912c60e3e1b585b48633252c14b8e7f06b649342b28319031625644b1895d0a621bb405f84bb12d61b741bf900727ae0e3c4ad817726c2154c246843702da0a3c7e0861f29aa1fec78884850c7e20aa1c7c37f0fde0e3c4b246eda49a25741ad8565030205f44a6832f025204b44b2894f002a02b49ea816d12b61a2406c826105ce3be225dc3631cfe1bfc4b1444d909605c218cce7f06b649342b2895f13a2278429889670dda27a436e837f200e4f5c3f789e311be270c9b0817702da0a3c2a9848d086e3f042b5861f0f861f143cc8e91089a1b8c37484bb06311bb64af8967017e26cc92689d106ce39fc376893a92cf49344e88565030205f44a6832f13c6253c05c93d511be270a4a7c0a70132146c39b48df85d6237a4a6d2c7089d252e14b84c31cfe1ffc34d9247249a213c05f924306be243449d894b13ba26fc4fe94e9139d252e2aa86f3102220543ad871f129626bc4e08989036a193c117494b867a0e14179894185ce262a49dc9b313d216d44f047ff91d6491c08f84ff162a1fe40368519002a023c39b4715a386005a14bc5650ad20a5c1bd924303024a1405f8ee105ca093c351924d0aca1c544ba8953130625cc2a983690ffe09841ef94b5169612b44be4715a49a15940c3895d12d6256c2a983690ffe09841ef91a1169612b44b245878e2a161a14bc94124aa493492380bf121a4c6c49d897112ea0a5c4c1493b9282495492380bf121a4c6c926818913a226cc49d89e8928f193c74d915a92834934968878b017e093c4a0818712d625744aa893b12b125064b8896d12ea260c49dc1b51273155496b86491d3524de00980070211033600c80cd220924d63239156925f1bc41234925815a0052490c6a50c85247606f81489227031401146798c963fa2069c67901a612da483c64b1679241677a827292070dec0f4835b11d616f427283910d6e4f840c045bd822a038c2de4167868e059a480c58d20cd23fe2a28577093a23920dcc6d514ce06e436d42b98c92079c15c87fa91fb0c949b048f981ee0562479c6470df923c6272851f01c6421a475c35b29f11fd67f687f491d32094781484d9dca47023dec0a710991c961298724800b00143de48db8a9a3c0c822908d0152038c35b84e4919b0d4c129918a917b14cc2b88f0523b522e63998d6c916b0784624420d8c3e5302103c207041a0ce2459c659260922b607780ad2041229e29c94d48fdb04c446d80cb1ff51ee62ad8ed28d171a2c3f687b891470df436e81e9266602cc1ad889f0442163498e8049035d227e1ad80b326660ce45878220826b151c5924105826a04120c8c13503211ef609a87bc8b0f04d42c347b9826a1ee2387c1350e1d001609a8004913707ac35c489186b614ea446c545093a4652444c3590a7514262a0915884ef3a44a6a8f990a1209da1d6c3430759221e17a9550910b) (ReplayFast.packedGroup 6 0x456457f4ba783de4fd25cfcb9f14aa2e9c03e4ac7867e0cf456345d78bae43025d3c18b0a6215445d3856e95570d5c0f48aab275d0aa619983290551226e44d90b4974f1f147488174974b0cf40ce946706420a0a5cfcba5173e27a25d2cb9f174a26b452a807d0aa212ec7c14ba594aa01f42a88531097615ac3e287c91d221fa431294b1139e1a8c97a89be97471a848df4ba1802e26c25cfc499173615542988710973b094c8b54b9b94aa01f2388c56b063f1f0c3e28e8f1e2210dc3238ee3231e11fc26f831f0e212e563be942096ff0be417a8a9e96fb12548ef4b6385ea2d8a58ccb1924ad2d8e1778af694ab2d8c52a853316f7125402b855322e12dd64bd9159138d2dc60ce81fe96db061c4bd491d85d624725b2d33b12b929f644a8a7c96c712340178569094a18e45abcb371c9d235643f824111a92d3632586fc96970d3ca864aa1830e25c239ac99f133a237c4d346ef8aaa1cd437749a986d65342343c5530d0d1a5e4c180a3135919360c3864c8d071a5c34144c185da130241bc187106d1f363e68aa085430a844d448358aa620d243fc36d10fd211e1bb8846968f00bc03e4ae980c21f6a239c55b08e52ac61a78ab084070cfc10148b7868222da17dc1dd05f5299e1b18365137d295601789a487070bbc1c148d786c650821c1c34107051a2e338868a912f02e40bf4883867e1ff225ac34309691e4e05c817c8e270d3ca8540fb86b203ec0b6462f8a66220a21fc48d13c102660c0832f013224a21f5c67f0d26006a0f9c43f03e50a3e1a48ffe843318e459b8dd6805f00bc1f5914b005e0fac7708565005e0fac14793f7018a086424d45fd9d22225a240cb47184111e601f803d08424eea1f5c02f25a212042fe802f051e093c3c9865b094211e41f58712890317f40178353049e458c32d93ab051e165c23c83eb1cfe295433f862f09011e4e7ad93ab0f261ad4183806f295122e60ef8d66912f461c45c45fd96960a3c017824f112e1284533865b07d61c4c46b878b0736414447643eb87d6181c2fe4a67930e2664358c5330d61225e017824f06a60a3c299889715d245ac9d58a6720a223b47df4ae995d22d2e92693aa95d300bc127865b051e14cc44b8b4b0736235c5748e7f169a41443c54b4d985225fc33f8857020e32bc65681d5181d235e017828f0ad2129424a878b249a414446b4b4b851e12862b484a0912f261c4cc86b18c92225a33dcc291ec214da18bc67b062d17f635885fc89a715241e884d2923309f448c4b47a9e63e5a596c5190a2e13ea592c1d71b1d1aee2b186ba810712b45918b0f01052c8e020803d09a52c3e031806723052c0e6e18ddb03ae3642240c4811a8d2c060ae84cf085d20ce4198c5703a2366a419c1db2b0d1ace41986b303b607546a948339066367256fc6b10346182a45acd21116a075c9e248b599fe073c684487590ea22d463081d91b491c4ea198ae90e251d2e70381cf1b590e9679c84f8843315941b782530d4607a41278353060e1b1c39384f902fe1d2c5cb80b1074a0bf410c8ef50c252a867fe8c2694cf1e2c01749d99a3e309c0ea8d0692cf145c290846e929f162485449058b1a165430548d7a756347461281d51a09234e87284fe90334dfc27c421da26e0872339c67310311ace4198c428b630dbc1a98f7b0d66234c77a8ef3201616c2469c36f03d2509c7bd801312091196362842e843f10bc4dd84650435086610f85cb04311c9e29391fd06711c3e0f5894e8d2f3d6c2f7934b0f251a0e78a86c50bde3ca427f465f9d722742326c8d31e124b122bac429008210c2240cd4915d225fc32f8d4485230d5c760402f8aea416c017867f0522415432181a7051e07a41ab8569213208fc10d8219262212022e6c5b120c1165e2b4849529750a4614889d88aeb0a3c6a14291805e1ab42b186dd06ae42641bf9007260a05dc9b0825b06660d5c10c821f05160a4485186d6897b0d841b189b089431254550449b8ad21294240c4951a5911e62b484a5092a34da21cc3d50b9a235a081c69712cd029625684f900e24012017c103051e00bc29980a5138625dc5aa89e31cfa1f14399956b01b251144f089c30aa60d1c61142938aa610dc2468480814b126c21c8293095a14cc147925b08f21f143e787330e3e495c2ce80a4893710e42a9802f052612b40818533051e496c4ba849b0b3a1a043c294330f3a4b344bd4439820625cc1a08553005e0a4c14784391846271a149c293051e040c25084bd0f8a1f3c399871f28fe167492689d6897b0a3c01044a1851e25f4299859723810a4e0818973051e154c29984790f861f1478887330aea215c24a81c90526273a23cc28f1cf910e6a19847928890a4e84c80bf023e1ab498284ff0c7e0f7c243402f82060a3c2b48533005e277c4e189770922154c2b887c50e6651fc4f1956b01b23a441a388dd0dce2ac4340854909ae128479e8d7a805f1254017408d89222712017c103051e2b7c0178adf0a66154c2b887c50f9e1ccc38f857524ae1674399947f011a12b492d80a592ba1d0ca43801d13b9023642b89f313ad00be1a0815f0a660a3c2a985710f8a1ccca9f85750a660a3c2a985710f8a3a449cf94d50b6600bc256925b2a4a2702017c02f0aa620e4299828f03ee272442b84bd0d06047c8588293086e10e404689cf014a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x14ccabb8057097a2014498879d0b5601f25e2c53324e63d323b8c3030d5e1dc25e1c69528512f062b4838127f522662a88361068614cc177889895472a8c4414bbf8a922ac25cac18b12b5078636e837f017a4ab484c81e1200d07e62a08b95045607e4aad4b518a922d425dcd40d03fd0de680785891df5045e1bc86af0612045ca5046eb86923a443754bb78a8255da372c6e503fd09de13b877e81af0c9c06b4bb398ba348c0a08cd083c3440ca7e41d983b207740e78db883b3360c0eb8d5683ab07640ea81d703c2311a0eacdb903aa31fa0ecce1918ba07646d04bb1aac631a25d7c04b07b1225644a87b529b92eb67c5817e97532dbc7f948958ab222525d1c26d01ce464a3c9c5650f2504f65d18147027a306a5d1cc5f027633aa5cec309202926a64d4880d23d12dfe2568aa896eb45944084679817e19e25b6c2ef0f0d2a4e5499246953f10dc54f4b6386ee30fa5a4c3432a191e1e1b2878696330bb4ab94b09817e2442483c9071e5e52c2260c4c105da2d2257fc437091e44e257ec379298528ce24791a2946303940ae477186f23d443b8934d0e05039607280f50029282e7ac86af0612169c36a49ff92d227fc4b190cb017e282c92687bb1462254c4ae848f0c4a0d3c5464a31849e25aa505c9630b021c2c03e8afd0ab21eec1b888a90a7a18945058aff2a1a0d4c8a58a0922c60e844b28a3114660b9407091b095fb18944b5856106e24f5c56787bb0e1650d4a5b8acb229618e457e4b058aae445257fc63901762bf64648c9e95ef03648a94a07869e0d345034a0b86920d3c5054ad1895a150c2b087891666031437f8023270e105a553c62d23b64bbc40149ff92c6257c4b4894315a22a9c1bd89fe95a3123c84c87051256477405f80bd00fa14b431f8175086e155c8cc4aa7954e25aa565c561200e0dfc493892b18752a9e1b2848f0c8e3f7405f915c922310dc3238910953f155c91b49238686248a4ffc62513fd1e164938784912f159444b4a8d86d2238248dc91b0f36200c93e4a838a861352524c34f149129fe19481ef2649295e52b83f294ef49345194a71a702471a52bc8f50be63cb412549ff946a48bc51d48c992a6028c4ab48c786b61fba3c2c705017a24ac2a3878491370d6c20f47858ace0dfc36e8a5687cf30ec80341a585d6226c8ac417782ee0f941f38a5500fa069429985ab0f9e1c7c3c283e71cf227823c2c3e716124b8455343e5834e1db424d41a794aa01f42a881a502ee0f941f3878515ee2bf42998343034d1e161f3807d13aa27842ce87850f3a23221f3c18b13c10f961f2820909350f960bb8b6d14aa01f429985ab0f8a1ccc5ba41a796c6231a0d2c49b0dba05dc0d281a7031642641f2835904ce430404a89e115fe0bfc1f343e5893606940d3818b0ace05dc52a807d138e278455683f913e1069e52a849b13fe01f40bb85330b561f143e78e910e3e069c2fa94d50c4e0f920d3c9ff0a662954546849b00fa16ac3e28e9102ee17d40d349ff951a05dc52a807d11921f3c38f89e116fe0e2a1f3d46b01f50ee631380571fda0ee20d2c49b02ee06940c5818728062a220d2c49b0dba05dc52a8533151a2a0c2d587c50f9e3a4438f81a515120f9c02b8f4d14e23ae453b43e78a6616ac3e7871f13fe29fa0d2c53314aa05dc24d8a8d150616ac54f87c51d2206940d387c51d221f3c38f8ebb07cb4b8454a41a780ae2b2a002c3e507ce00120d2c267034a0d5c0d34a9f8a6629540bb849b151a2a0c2d587c50e6645643e7871f15fa4b8454f4a91892a343a541c53315222c6458285f5106a2b422fac6af260a22bc2fa826706f21b745414a8da806126e0bb849b13ed2a162aa83690d422a3428292b0893705dc24d818b13c2126c0bb855514aa2e74542807d13aa451c5a781110d42203c4e3871925da3b0c4f84945892a2512542c1870aaa14cc5488a850c6e451a5cec17709362db41aa85550a662e8c24a856b0f8a3a4402b8b9d13492e8e2998555136e2e7e31b92d6973714cc31b4a8da28e04445d14a7d854224760f78014862b0c0c18a489b81b6507a44ac1110d423b0a442c35706ee0c0c13391b928c20a9c9a493770542065444d43ad8d7221da0bbc17703160eb2298c56706fe4d6484c42e386b6225215dc111110905de0bb82bb117e268215dcb9b173e1544803810f213202fc2b38531091a15ac3e1870715ea02f434d863f27fd05de5cf86dd0a6229540bb82bb00fa15441bf85672132401c9eb80bf10b20b8c4d942bb857605dc5cf8a5524aa0d6c03e89c306fe159c3f787c7955a278a171c48d0ad61f0c788890682ef2e7c52a8a8d06a60dcc36e85672132401c9eb813101a2107c0bb42bb85760b8c5cf86dd14aa0dfc2b3900727ae4c4c42c93188d0f02fc48342e385762e7c2988a5505c61a1c1ad807d0aa215bc3e3872f13a2270c088891d13c622561bf85670fdd1a1e29886870aa215bc3e28e9114f90b8e17185e3173d0b8e5cf820914aa2e7c15d807d0a6215442b787c51d221ccc3e187670ace0b8c92b8af512e225d44b6869b02220bac16142e3912a25ca15dcb9f0ace0de424c86250ae618fca6141a79d221ccc9d241a58dba0d5c86081eb06f2099c9a481a7034a0aec35c930505c641da546d403173d1a1e298868715192bfe35c900694fb52c453e4a8d951a) (ReplayFast.packedGroup 6 0x26c203cc533137e015c1a687fb100a3a3c38e879d011a2a844b881650b5601e406c8bc300f902361a88a47011a01f48a389b088271db40e642ff906a266a0e6c005005226ca046c2ff08c101e64dc8879137d00160e68029000a02344e1835304ca0734046807910261e74299802f00fa0c8e2a891d2862f0d4c132c70729bd098e475835b0b7a3a8c9eb942510960c5c0b68339260a40cc88f41eda98202c405581b18d6e069e084815a813b22b438786b7206102360e68b4d133900de33e8272800b07340148037000a0274476895b0a6625cc0bb8b470aa216ac32687c50f9227243998e910f2e4f7c9538ea724fa036404d86810c3e51641dd83c9138a02341f0841300ee2622066c3530ace52547c2870715ea159c1bf80a18dba4c2c0f6877a813b02741048a3c813b39fc0d34005806e159c0e68029019a23b44ad899d0a66270c4b9883903ce0d2c127949515ea057c03e89c10d3615445a9836702221f0c3e283230f5a1ccc748826504c613acab0927d013a0284311862b0009033610489c2806f073401b80cd168e23b429985ab0f863a3c03c40cd9cfe21d203cc017139d00de0e68029138603344768037060e095c4c481b100f2071461041b18da23792066c1cd10ea00a44e18355148e3c0c2a687c1019a02a48468139006e0c1c0e28257214a1b446178988827304e4084cc1f206103362db802706aa0dc4781854d0f824d8484681b12476147c2c580cd09a20422341c3e11c7500de01481cd1386095c40b88ed0d0626245cf912d006e33e25cfc5a1218a3142341c1cd0052270c12b881711da196c8978b9f13121a0c359905119411a0e36286831eb63d5403e806f05392e7e0e6912f04ae26246b38dcb039e076c6cc8c5500ca3d52476c95b030e25ca03cd05128e640c43c5807890eb126c4ad459f8b3e44bc43a42c38762427498241cd839a0b0c90688ed00520b0c0e6890d00fa0c3c43e85330aa20d5c2b3837f12ee12542b587c51d2249f430f93610a623aba476c2c3039a48340148bc8839b07343b682c28ee331442d0930f29e51d4e37e896e8e4714cc2d5811109c71f0c3e287ad1d224b544be8ebb134d0b1e05f8840839b0b0c014856706fe096c3b881cd2132401c9eb94c728464144098802f14aa118492a898d090223b486d8536845f08bc19080bf0ea60b1a239c53502be12ac23d847309c50b0e01482c30e462f2c5cf8ad7032a27744cc81b5038a196c3258db2973f4b4403e85510a6a2e7a5e5c2c3005227a43918535002e204c3ce855523a52f265a689a08e471c8c5e28983178a4b4403e8bc7032a14cc4ba864f0d42125437743bf86160dc407c8695233e3a9497187cb077d2f1e1b882571d0d2f161858eb3217a03c4902887d1697145ca2793f68e4725dc07892db0a2e0d64187887d26ca0cb488842c385862d2c4b5836b12a6192400b8723101a258c7488e7f1783015c4ab4b4b969615545cd915a969705dc4c18e7f15af2d344d64a478a02295217fc37105fe28b69ec8fa2897b12f44b7491f80ae25ba280c54d211a14040b949098a524cb2459ce910a6a0d3c32686e90c4e2b5a3b3d147148d0b0e01485530586126c4b18b4b12d50b0e2a98535173e154c29a815f0ad225ac4f48187069e193441a864b092a39f478c89fd135a1f0c3e2861f168e3c443b387331d224a9c9ef86e70136036434094c111ce10d44cc89dd216211fc178811109be0b0a43cc5550c99212641a8a1e9047498451647b5824e424a3bcc33f28091dbe0f590748b371a54289c4b101da410225ec64f0df905d635091470f6a4b52014c4bd031205d401489af12e20c3c85e887d096b26dc45f899a805312f40c48175005212d44b98e7f1286271a25ac18907020c3c1ab887d068612d44c1837f0ace14c49b0864b26e6195a25ac189068606544ba802f00fa0e0498d822785da1e1a014c4bd031205d41a18227133a25cc01489cf26ba08b44e3828d096908b68038115213224342b386dd0a9a1ecc48480c1812e14ac25b85950b361a94459402983ce030401489c6818315541b181330c9e456c411880f1022205405f80c10e321d6c38f9247249208b41c2807d138206d415a876f25aa1ecc4e44227897a05d418782270a26481475985330a2e4d84902809b217a0cb41bf9185135a27dc340940e8a270624273cb4d12dd089e0ba84bd044e139c7598517240a0c3c9b0832d230a456c34088791019139e0c4896f005225ea113c55506860d8c0c48133217a25bc0f3877900fa193c8ad8823101e204440a80bf01821c643ad871f249208b41c28975036a0ad43b782270a26139a3bcc779248d17f653a914714d912f60ba84bd0bfa2d1c2a889af0a660d0c42445fd82ea12f44ce89af00ae3a2446b44bd861e247c0ca887d097a2f044b88343071217f43bf4bc186862d1c2a88533109117f61ab838104b617f2424c4951091247e5e08bc50a664afc4cd84bd2aed06561ab830f06ee099c48f93772692065243ec0f1240a4b6c05680a70a2e1adc0be947502a919e64fe914713ad05d643e818b172a25640c5838124aa4bb44b2852f0cf2255c0178e7f00fa258c2a8849922e205d233cc36300ae1fec7478757002e25ac33c909891333a0c51d487d90fa2f144ac487d8a662f144d78bc713362d1c44c85ab13621f1443e8884978f)) (q (ReplayFast.packedGroup 6 0x257c2b887c50f9e0d0c3178e910e3e0e243748361049a30d4215424d82ee093205dc177017504b62b484a502ee27ac52a85530a6601f431c85710f863a3c216820916e634c443f8a3d025a451c215442d82ee14cc2b887c50f32258c4648625249d10860c881770aa627ac210442b8c4a292a210c275000a00cc11b81ef03d20ca40c8817704ba0c3429985710f8a10849fb8517264910861948333140d0936517812d82ee22f452e40818942190c05e4033832205dc2b489eb0102064452a8033060605dc4f58275000a0dec2b4812d094a093406387d929e600f42108d93027e15d43688e56884315a40c8817713d600cc25286cd1a6d0936a7a9034825b064452a803302ee27ac13a800506f615a409680c7094a093409f8d370da210c2126c56914aa05dc4f584a50482492c8838ab312a904b60198303061a064413a80050bf6295403e855102ee27ac0f4953512be255c9558b64806706440bb89eb0ad200cc040c4a91ba500ce0c8817713d6295413a80050ad200cc06280c7094a02043ec886b025a224c7d98aab12c62324647412daab2492a040c19102ee09d400280330aa615a425280c713d6020457494f308f2298c6bd86810a6618e42b88ab70f8a28a474886250dc502060c8856904ea001401984a5018e2954040812d249504fe79a9048825b441ca974081832205dc52a8275000a00cc2a98569094a031c4f586930d1e14cc2b887c31e22020409f812d0d96395a09fc4a506ae4fac925412d82ee18e46ec80bf0c7e09140968c51142d02060f481f1220618e44bf8dd8806709d4002837b006604fca298080827f064413a800506f611e401f803d0842154c9db86f1215d00ce0c8817713d6295413a800506f615a409f84a50856120412682471e2e18c431f8569094a05dc4f5842d220e0f7401985c91d0a22ca240c1e90bbe4d14883842d12aa3c5c628442b8d261a3caac8481048e3c5c215448183d207c40d6897f0066255209fc19102ee27ac13a800506f6001c09f8481049a509c31f82db12c6255c3148572827f06440bb8a550ad209d40028553094a27ac1bd853300fa15c43e18e8f027e0b6c13381c320161bc61ac899a827f1a3c003837b16de509c83b8333065207a40f88797147a51ac09f897f085a2adc8838d7a8cf7101c71f41918322350a306d00b038517ee1bd942b02f517866f688b918a909ae389933d066609ac9ca824c8bbf0ccc19482b289030ccc1949460856754cc99e419184ea00142b4819104ce0c0ca20846105661c342b39099115e091457e42b38606099c1bd83512016070c4739461054e3e2c01388d502f5064613a800503221b742b3876d2132401c1cb87890bbe0acc368883904ba12043e442b384ea00140c884a10ace0e5c13a80050dba401c2b387890bbe42643b6837b107209743e487710bf60acc32885e114c602022f0c5370cf6436c4bf867f16dd177e1bd802f10b11286349868f0d7e21020c8c275000a15a4535821304ba0c340c8421384a61c320c8ca6b04ea001412e835104261b2c0c8945528e64494a0482aa8323084c3628d410d9609d4002837b14d609741a885df032205ec063823908c212820c8c37b044a2dbc98990db0de24d14063806f00e2094452d85372a0a19543068d1f1a7634ac69f8d070bc216cc33882b70321177e13a800504ba03a43c58239094327643e4421384ea00141bd8a6b04ba0d44109945528e612840bd84e5047200fc01e88b51fea2552250c25d29ea018c111878b29e608e445a895510f2177c4c9421384ea00141bd8a6b14f601f4109817b018e08e42308c290e4625521e5cefd04a1084e535825d06a209d4002821314f62dbc98984a10de2031c03883ca8de3118449743cb8de20f2c21746f184ea00141bd8351267a0ccc13586f104a24e5436b421384ba0d443498a7b16de06b49d094110262347c6958d39184e33f403784090426341a53dc275000a0974074878b047230a43e4c7c912a929ae2b48a6b061a1c32535c275000a15a47d6870c94c753cc9d84a5b8c0e40f42f78250949f0d845274a3d9446451c51747678ece294a459c6fd14211c8e29985ab0f8a3a442a8891f0e4622cc3508afb13ad281e8c089528e4714cc2d587c51d221c8c41bc057133d1f2624a8879106e1f2205dc0bb12c62324644491d923a509a3cbcf170f2e092a4cdc177140e05dc29984950ae21f147489203106a28a240ec56706f606043c49007018a08dc860881c925f21aca3148ad9316451c4cc4879906a298a43ac333125d21063219304907309149c893268feb10f442047c9906a2a5a3cbc2471dea3bcc2f9875c827f04fca1f477b80e20b0a3bcc1ef20e903a61bd80e91c720e44a24884082eb05d44ae47138b1a162435e467daa460aaa30bc6170c6912f625e89828cdf19bc02b464d8a922ac4588462b83ce1fd402b462382ee296a209c09b0ef1073659b941680f354cc36b4029893226da002c079000a00a44d781cd13664b4403e920d178e065420989bf136226dc389914688272f144b841cd93664b4403e8551241a07345e38195077e26fc4dc89b1062b451c350880f0e3211ca0e6d0bd12e1059653d88f314d502362a991d680f300144d781cd000a104c03c849b12b101e64ac8351137e14cc03c899b005e39fc03e8aa112e216ac54287c5062a) (ReplayFast.packedGroup 6 0x53a44ee44738aa212ec16c84a8882703d4822854d01ca104c9689247023e490c2f294c7064a05cc41294e300c201b417284ff23b209540d4892d0bc22662209c41308e601f400284ab0a9a044c06c908d13d111ce46d89e8882701f42558553208a15340728ac708e63a8c1cb8521000a26fc1b189ad11f6079c8e0868905b2044c13d88030dca122c3aa861f082611b2239c4a911ee27721cbcea3023a23c216fc33d15de0b74570412d8e0e3ee207ac0f5072e04b416f909901ca4b441bf86ad10560d743fc910326ba1c9a166c8e3163904b616f837f0ace03d407282cd163a1f0c3e287ad0e6611cc4a5817f021e04b2239c0f5059a2c743e7871f0f8a3a4439982df01ca11eca3f899d26764d744e042df85be03d41cbc835134d0b7e07a852f090213645aa84a1000a0dec2b98513072e047492482df0d3601f42aa8b1d1e1611ca2b9c0e525a2270a1cbc0e5072e0b32289c0e51385128625084e3a5a227a2250c0e509421ccc3e28b1d00f91366240852f01ea136407284a109521ccc3bf88bb133113662aa84d910be51fa26cc0e51e8a2672254c0e5139d1286a3f89ce890314bc2a980f50ade1f1474880e508f747044b942df860a20fc16f4479951e451c540442d8aa20fb44f0442b8aaa0b621f6c48d086e15ac3e18f110f5a12149c592d485bb0b9c3c340e181c206f207ac53301ca03d40af818905ba4d741f689a71392278c4eb834b04c24d744eb9099017e1c1c8ba80bd293618fc3ac89b887db03d416e8189121a01f4803810f0ace03941f68551092a15ac41e84e287db01f425589c301c2044a1cbc551139e0c544e042dd81ea0b744d389fd0aaa12542b590630f890c8e24a86470ddd0b7607a80e503120b7424a92d100fa03942a8856b0f8a3a4416c8ebb13390b760e189c3055715541f640f592fa03d4486807d0aa203941f6897281eb03d44be424d8c8e0eba07ac24d25a201f412683710aa20aac9248305023a12542b587c31d1e260c23d869b05be0b7419390b322b608e407a42ab849a4b44191424d8386155424a856b0f8a3a4448f412d907a4b5207ac0050aa60fb453c40e58a6604b407a80e502ea05dc2a989eb12ae3e0c4b14175a4aa4bb413a8005072e02ec0748e390a9e159c00980c71f4601f4272810f02ea257c4f489d12836278a0bac18b12ca05d44b541218bfa29ca07ac30f04ea0014090808121321e3407a82ab007e09320fec0f500fe0572090c275000a0dec92181210645070e4c1818913d104b63b68275000a0d440fe8a470aa601f409681c323a610863e187c51d1e3a448a38836838725144d6412d861a0dbc1a882672016070c583812c83fb07f4072830b01ca108424a89571dd6254a210c1870c8e1d4a1e5c3690c8e222a185c96b030e260a0fec27506160dc400292431d0e07f43b6832380fa0f2c03e8057100a1e7419143cb8aa218dc1c443bf892a0ebe1a68fd88713267c8f489ac860327ac2b540e584ea039400242b386d22442154c62515a909ae187867f0d5a415432986510c860faca2386d6848f122c2d18433131d040652487c481cb04041bd8033048e0c3c9ae80812132031406380e505560aa413591250dae1b6c35586f9276a0974124426b80660c3c123824d213109a612e942681031a3c040424d818a031c518412184ce04741808121249203140728158848f350c080905a842706040f78fca83e315c43e181919d1e22b2080c37b00660c2c74381fd00664834019830b02023acc85e920501e22d2a080c569020212542528639166e34c2080c03325a214cc10981f1020200cc1df92d100fa06443e28b1d106a2b22109c0330a664b4403e8551092a15c43e28e91071206467488733006606441a8830b0ad249f48c093df254e3a9c30f826901b2026c34082ab1d9211ac253815d104e031483a41f180fa1a841b492b083230dec743830b06a20ccc0f7823702f6046c072944d02b9040e52a86231046283a080c83514d903b678693b50bf213fa05dc54d0c7a1d1a019c569006605dc4f584a51a5900ce13a800501760b6c019869506f603b408081030b360e42081c69506f615a484c81810426147ca188596820309d400280bb00660dec34a82db01da07a42fd8513072103b62a483d302023c4c26c8b6f1a2d02ee05d8a5502ee27ac03e8551085a4bb401940bb80664bb405d825d006609d40028351061a551c0c88391213209d400280330ad20c340c8824d0d2a0d44aa38391025a0dec9fb84e50a424c4c09880b500de5304a058333079502ee019869504ea00141bd8569017603b418185130f9613941c8824d262606042fd80b50a3e14840f881030c6a5302076c0330d2a09d4002837b0ad2064407682670f6a510427283910fe6005438681ef048e0b5c36a40ed806606442a4869504ea001413583290bf60e4425880ed0cf909ae13a8005006615a40c8824d0d2a0decaa384e507221fcc43a826b0e1a4cf415986d28713015c53a424d8d2a0dec2b283af0a2600041c887f51e7d064634a87ca825b0d441bd82672882239c153946114f902ee13a8685000900ce0c8817713d629542a9803304ea001405d835705b61a8c5a385330ae21f0c3e78e8f0e3e04b436e881c81031a4c040412d8ece0d0c3178a4f071102ee0c88569094a05dc4f584210aa604b405d83590a66))) (q (q (ReplayFast.packedGroup 6 0x3c720f8c835134107be0f7804503e203941ae900706fe1b74169935a83df01140f883b101ca0d74022837f0ace1b7407a8569200e152408d811505a606e480583390a4a07bc01686b707a6135c360943f2982119c01d94f083e3011407a80e50ad207c4982835d06fe1b741bc903303e607e483b94c726ba09ca0fcc11d28f107ce19c8909214e53020f8c045260a03d42d381c988561e320dcc5490a5610f45a84045808a072c0e480f5008a01f426180e5051e159408f90050d3606e40f8843f06ca1eac4068e8f091a26944e3897b02be0624a43949f03f107c60e480f5008a01f42b2811f200a1a6c25684fb07be06e42aa9247017e490c2f2835f0de6204438d84870c9e0a4c4db41cba5a201f20e4c0f5008a01f42a48565023e12b427d900510b61b8421d84ee837303d4022807d09864b440e180f682f30b9c7dd41658d2e27da022c0450c7212542b484a516ad011607a87b3008903de41a89ac808b011492481651d46148428f8305023a03d42a4856901ee056c073817882432b5c4df40458242011424a89dd0c8e3b9c4cf4191831227420b2c121008a05940dc853513ba07244e84165808a04840c489d1023a070c07a8569061203dc0738472824305940908045032206e608e80f50ad20c2407b80e727f506465438a6d1e8a2a02090c12102cb0c4407a80450a9215a407b8165023a3a8c924815b01ce147c29081799fc60184a60925f0c6a164c12b8f5d203d059654388f314d9048602280f5038615a44bb8975092a3a8c9248309239e148407b861f0c09011602282b101ea03942b481f1062203dc0b281210d0248ec12b81c521121b2c2d08ea703221fea090c165000a07c41b890970ad203d418880f705620394090903102fe056ca638fe30a3e148c0308b512982398404a89012a02499c1398495067236fc1cc84128243059400281f106e2425c2b480f5062203dc022854909ba0394087811b0d6e072c8c59175065604841e492e309a2053428f924b26c2122ca60950102f20fec232417984c21b5c2ff81790d423eec6b2827d1be905e633789ac82430d1c29a854901ca15a4253849529fe35ec0dc812102f2023c234891919ae34d40b18c9a8397059412b41218302147c8208e6101b20f440b4809b024106e615887310e723a3c4038ebb071105962b480f503e20c4407b83710562137407280e70236045435b839103de1de40c0809b0a3e148c0b2868d0d22084c21681b9123a0dc42b480f5062203dc07381150722060428f86b702360ac407283990db20904303944312fe072c0a681f30b3e18fc37e898483731aa435e416586220dc407a80450a6a0ac407290411cc203641e4816523160cec0b487310e723a3c4038057071105960dc839902c907c602285690e1a07c412c839283e303d41bd81f102fe05ec28f80c7018a00b45a881572886002c04241f181ca03d4134835d0ad21c3402285350562154410983d301ee054493186cf04ba1784123931b03e109a6022856904d209643868392882715a484b817f02f6147c7f18e612982117424a8dd28727196c68c8df30312070c32789b2848315a425384951cad059619c89f92939011602284e702c90486a60861720e9011607a82b109ba15a4022831101ee039c120837b0ad203d4022831101ee039c08a83910302147c35b877908260ac426e847b07260484299868110ce2032073c4e501ce0562120c37b0236045495083910302147c120447b8ad203d4022831101ee0dec20982b101ca056c08a86b7072207bc3bc81810a3e0e4c91d82130bf625b41cc8514885b50fc77d859326a50e4e087826101ca39842db845f092a35ec729827d1f76260a07bc009000e03dc1e987490e56129c01d9082808b03d415880e50ad209a4386835d008a084c272801301ce12c40ab8241a8860212109c37b022a1adc1c886770425011607280f506ba1a44346837b0a9215a4004800b000e03dc1e98b510cee464428f852520160ce40c086350482119c9bf84a7008a00ec4bf8393263621e2134c0f5056213742158269085a139407384b1208110b61bd811525420e44820851f030109a607a842b04d21394073815684d303d4215837b0562046c08a86b7072207bc134442b81ee0f4c26b441381ca25ca16ec2e7235d0afe1738b4485570ba415f4219895a2a4a0ddc33d05b903d615580f5037608b410c935d0a6608244f889d713c60d241b082e7134e18b48d742ab843203944e4421981ea06ec486807d0412401c9ae8219045a043c84c80bf0aa20014297842d096a0fb4a7489d4843303d40dd890d00fa1544297822d200e043c84c84950ad61f0c3d692d50d364c1411f84950ad2129410c422d81ae08b20ddc2ab0376269c5a689b8855706ec07a80d70bca01f44d389f123b61fec74783970cf106ee20982ab085606ec03e80f5248e490c19293230a3249349688995000a15543fc869b109a1bca215c2ab082617940dd807c872f3a8c08e8309072e145c07794e102dd06ee255847b0856470408987fb01b23a3c8a3848d13aa0c240dd442b885611ee072899d117e271a155c0f50826035c155800488e7196c12c870d1f99035e82280d7022a21a435b40d786f613940bf80e30b7a147c06b441388f6138c209847300f911ee240807d0bca493423d80048903104c239447b937e) (ReplayFast.packedGroup 6 0xb41478e7f01ed00de0018835168e26b2016c00312d60284002802d0a6600dc13a80031282260c2a4831104c63a8c28f81010041098e4cc89dd038a4da2050c005006e02841b18045168e000c4c1842d2575028601b8003000a0284547402d800a295403e855104ea00b2106c00313d107c60018940806f00dc1d680b3800625aa01bc005000600dc0d28a5f059a4704530880707261c7c52988d71cfe28ba01bc0050006295403e8551059a17dc58d402d800627dc2fb89ce8007000c36e802d006e03942b3837f000a401c84c878926da3ae41c8802f02620c3c040c08126d500de001803701ea07c40228b95016507c684c80bf200e043c001800506fe159c73f802f06b6240c0bb807d0aa61fbc1698a4107da290a07ac9730312270a016c02d01ea0394019830f0102126a07ac003011a000c29980b3168e154424a85710f9e1c7c07a81c9a5c2262207ac00312b602cc299849506862d1c2a8800326ba27041b08f808167000c01b89c2805b0014001c0b3006e000c099802d24aa119a016c0b3006e000c099925504c62d845a381f0800702cc01b81c924aa0724486803700fa4d742b3837f27ae426480380b30ad20d24001818912ea0d84173877b092a09044be80f50a6615a498c936112e2025c4a191af041a25ea001c037121a01f42b3837f27ae426413180e113c6125413680c50f1a084c016842b09ae27841dd8625000509b601b8263121a01f407089e30692154484c80bf0ace0dfc2b4931926c226cc04b864b120e2784a60861f0cad098e059803712ed03d6062878d042600b421584d7094a0f3c07a934083930724299846504c507260e480b312a5098e0e4803712bd07260e482630a6a01145a38551092a116a131d35d0a6602cc15f8974839300dc05082628333084c0e440a1869214cc0508045168e15442b4826d0a9212540cc426d808a2d1c2a882c0814301140508b4684c700dc0228b47059a02cc1a485330aa215a424a8a8b0bee3c642b88a890c3e1f140558e910dce1a042158418815702ac04794c8833339f478c87c50c3e1ccc52481670a4a1ea2059c33b0ace0dfc13180b3031614cc12189650fde0d6c4ab8057100e1c7c0c9895d087e18fc1df40b3867602cc1318467019902ce1da92c7168e1544131856706760cf42b4853308ce0e2c05984950ae21f143e78e910e3e1b9c3748a1b0d02187ca608491087610f41e883c908a606649828489113609b445144898cb228dc2f980f487172d1c23385330aa20de42b887cf0e3e17dc1c582f3142d0ed61318b470aa20b3473f81770bee29621d6cf230089037e022895701be269a19dc0370676158c0178a5506fe401c84c93d7249a04a441283ad095a12221d6c04512be278c46f89d0867700dc2b3837f04c60cec3f7835b075714cc5bd89a0867701f43e3895e84c70dfc2b382750dba01144818262858317dc4f041a59cfe0112050c2cd13c500de05085e3008a039401b820911da039401b808d892a0ed44ce40378142178c01b82c10676061c0d2891f0a660232160c0452132401c2b3827501421c1c12792f115ea526c0458b6f0d921f644aa81a90bc109b613683ac834b42642a683ab200d00de2b382750142069419d82c106a62d1c20f8e7f16c21c1c9788af51f0a037c05e80372402190c269897c85830694127820900fa2d8441a896e834b02842f184a8819b20d44ab40a1800a159c066813305260dcc383824f04124bc457a8f8500fa069434d8b6112ea0d9c08882c10ed23a4448f83530141033625a800504ea0332050c567014112d60228959008a12c65a68956895320d4022895689430114424449ba6d61e32248d277298112061a382750336434cac08480834b26c44ac81a512e1123673f89a082df3fdc898816e890351dcab541a5830e14d40d2447b87ea44a4036817a88e71adc0be41a582220692234c51108fd119e44392b888cb219473e445b90ca15c2126ca1f049a28ea21fc56715f910b61a387c525f21f3a209c11f02ad0f9619e91c485bb189416e42ab84c20aaa0bac17500650f364588cb0876314e48d840bba5da02ea1c9c355148d081e0138206871315844634383830a0e0a1bcc9eb13fd0d761aa8500867704cc1f242d38a6627fa161c00515b503560998032806f035401b40ab81561dba149c27500090a3e099849a82ef04cc0bb427d84a616c2138c45b10d909a62ad886e83270cf40c94247904e3a7400a4243892a09062a982d883df37e470984bf199d07861798ba483270d84ab840f589221a0a022c04501ea064c2b484a5092a18e43838b371cb903d624a819301ea15a425282591ba503d602280f503c203cc3c69239008e09020f0c0f5008a1d0c0c984950ad212940f780c701ea031401680e506ba01141bf82c303c2090c03f88270d6e09749b88ba304e20ccc9c9932f0426190c1e684d68487031c062802d06fe1b740ae924b27ba0f3c1e68243002a52e432141e1818e03d4062802d008a07843c680410483135c109c2130b4e4c120f0c0c701ea03140168193008a03940ae863906ba07843688b3721424d0469841efa13201120c9c04503de03d42b486dd0ace0dfc9eb9007022a06e4257852506221c1c57a812d1706064c9b094c083df03d4022856706fe09043a181ee848348e406b93608427169c30841f3a6fe)) (q (ReplayFast.packedGroup 6 0xd3c4fb84bb1f89015e00e8021008a00bc03e800501c215441a7853502c2000c2b481c31366278c00b950d08a220344f093410e663a441e4927d1d4e187c340849115ee4b8a010c02100ae0234050801d016623b435180e48167028400e80030616254c1a48533092a02cc03e802f249a1e2c4b78975017e189c54640b38aaa2d3c2b589750f8a0c1c7488ee1123d028600e895300060a4c18588ed12e20d242aa8003051e14cc25e92d7005e2034409807d1d221e7455686e70dd20f0c2b5897d0d02187c4bc848b25d5023602b802124aa007202bc021011a02cc0018057051e39fc07280a1139e23cc4ce40a180060a3c781809b1cfe0e4c03e8553155a02845a780c70a662512063c9a701ee267a050c003135a0ee44cc40578006031c73f80e500ae28844798a4480af031c781809b1cfe12541c9807d0482035405080e701ee015c1dc87fb279e284a073c3b9143102861aa87c11cfe28ac50880f71f6e288c05084e481ab000c51783b91439031e29980c701aa03944ad40d5892a0e4c001855300fa1a8c5228a41063e0c02063c569094a12541c9835528aa0dbc13a83490482031ca838d7b12ca152ca3283f914fe4c94991945f0a4640c419c931305920b444198251240e285a063c3550006094c8b5827d018e014c4b240b3800602cc1478e7f075502ce010800314a6191c24a8533016639fc1d78a248167008424a856900061c345298a51094a1894a6683a6811b00840468355003a000c1c9800500fa1544059828f1cfe3c0c2a687c10152423432d813901aa2d3c5cd8ba10d72191c183813c81ab000c09040b3872614cc00180b31cfe3c0c04d849501aa093424a807d0aa214cc1db40d5800628ec3158a2e81670a4c0598959072601f42a8809d92c654341a4895a811b26cc106836b0aaa00141a48533000615a4386808d1cfe09645da89a125ae189c0f386eb101902362aa802102ee2944a868a34805b2b345988ae48043011401088cd005900de182804516c60ccc75185170a3e4924a639423023a00141a4827506a614cc4068e910dce1ba4340861f02b2056c085810909a2434c110402d805a00141a48045005e01f40998533003a000c410898312e225b40c6873b006e203440788111d221fa437386e90c921884082869f036e18042f3893908ee19b201bc00322b6260a016c021008a00bc03e8f2311d639fc016809d000a02fc04680d9037a00da046c7bd204100de00189fd13720e3c4f8403386f605ec0bf80c5018e147c28b894c804325dc0228e7f1e4600bc03e85510a66000c4f489e313c2126416c856b13861f0c7598e8f0a3a4b5c8a3865f1365007600e803302021544046802106ca127a010c08d006e007407280330042065408085510e4a27444219146806f0074072803300421c9401b8976811b023400e80e5006606540808551000627741b0849e811b0074072803300421c94106401d81ce035400e82630119035624a80e701aa007437d89c281cf007401b897281ab007400189ce819b0c24073401d803a03340d281030aaa059c29a856f0f861f14747873324ae07c403e8bbf01a907c68a3895c82cf040c2aa85330ade1f147488167168e07d20b3c0cd03e2040e00e80cd034a059c29a810300fa193452a41a58202069495d85350f8a1cccab58e91290e2374753868104f2120467e41a5834a04040f8c551006e14cc2b787c31d1e451c4ba41a58202154402280370042000c54385330ade1f0c3e78e8f0e3e16744668478819b069406681f10a6a09b42aa856f0f8a098c748873324ae2f02136c01d019a07c4081826c84c700841318b4684db1e7c03e41f1834a059c2aa81f10a6615bc3e28e9103eb00dc48f41f1860e3b840104167806e07c2066c0cd0349039e08e88f901cd040e0018b6112d500760108533057e040c2aa856f0f861f143e78e8f0e661c7c136834703ea495c0b3947f228e026c52680450a1e521c30f801d05fa2c2a15fc0370a66040c2aa856f0f8a1ccc136956b10ae033429981030aaa15bc3e2826d290e0c2400185690e1a385a136c037020623444be426384a60d4c2cc92ba83eb040401b85350ade1f1439988572ad507c60018982820700dc0f840d582ee00dc0808b47020503360108aa5008900de01b80cd01aa000c1478e7f0119037e0629448806f033423381f5006e155400180cd051e008406f8533069215bc287861f059e0e4c07b842100f9037e0fa80370006033414780210692143c30f8627059e037a0fac349006e143c0668003051e189c24641a58006138201bc0370a660334001828f0b5639fc3e28b2b135903de1aa87e4819b03dc06681a5004215a41298e7f1521069607b895f000607d44b540f7804200b64818044804303dc2aa8021000a00b429a8862805b06940168970834b000c010828f1cfe00b417f4021805a00840808a39034a0e4c5048535000628ec3238495153229da0d2c005005a00840808a35067a000c44c4101968e0112010c02d12b2069408080f70006196c016800512e2191c0108311156a34920d2c02d000615a432d81a50c8e125469984a51cfe12820d2c1010aa200b400185691476125482981a515de1bb42528aed095611d2080c0f703ea00b44d940f7805a000c4df40a185d218ea016c6b1014200140168003006e2d844c140a18006) (q (ReplayFast.packedGroup 6 0x91c76e94490531031e001808d1356001403e80030a7a48c44a1848f075e280c46089bc8183001403e855d0a9a15fc923811f24861794a638325019a44aa033c0f326de12b41c69239288a031c19380a90182054490e8b510d86019c27f4045800a01f4923804524850336412806d23b2538a063d04502ae421405485b48183152c07984ad24722c8c39b831902b2048c41240b388be4422055cbb1015639342068e2c81571044aa1409d8aba1dda046c01f000a072a00fc903003d00be475835b02e205b449d89ca803f001403e808d0d6a23ac73f802f0a8e400400f8011002615742bf82970945023600287ff00f900de00189cd13b60ec44fd402f800627344de802f13cd00a6001803713990016014830f01e2001448190bd240a0deca288eb2805300a400292130052151c965800501ae00a404e86d10a8e00140468a7f04ba001426e856106f62ccc0bf80a115e253dc09f814f085e011c7fd409d80522bc40148005013a01fc050c56108b10276002802902ba03bc0718391166502360148135000900a600e802920a6023400288cd00510236001835513f6265c4d5819d068a1a2429c91c10c4e2ee4400880306421d8c3aa828923de0802014c02900f6000c4ed82e70692001404680d713e902361b0853d0c4a46ba03dc00313cd00a61cb800580521eec0149229000a01ec56c8b2715ba00847ed8b8f157101ee01487bb005248a4002807b0ab245a40108fdb0916023404e87b3167e156496b92af101e189c38c8ac5157a4524560409d86d611c48bb408d86d62afc313917680f700a45939229000a273a014c003000a00a4161830f217a3acc57585170a5a3a8c5e2887d270a2b8c5738abb15e61a8498f83430c5a1564a8486f28053000c0028029178a2732014c029061e42f4902887d013600b2019d3d10dcd00b600189e713ea2a9c4d54029800600144e6401d80062732002c00522d21eec00e807b164e00cc07982df15c90076002916909ba0074014802d011a3f6c245803301e627f40dd91df1591023601684dd000a00748b491c129d21fec747939d13b900b601484dd000a00743dd8fdb091601ec01980f3162e1564016407b800a12ac01980d90225015e83e817f008b0c9499140338a8e15847fd88fd02e100a600282750041001600189bd000600a40198a03273a001440689f51d221ecc01bd1c113f500ce116935d005f000c1b1834913ea276c29e82dc805300a400189e714064e74829880d11b227ea014c003127a279a010cfdb0a8e4b2c3dd856106b6007c7928f2311d6029c0108013023611cc413884b00da056c368825b043d008673f84a2803b401c08a837f21321b742a3856126c24c6491c80c0802f0ff403d4005800615649ce81bb1022276c38d86872491000e002801d0042062c1c09255002e01f452a924d0aca05d44ae895b05ce000c4ac86ff01be1e240579085082e03641d8896480070074010818b000a0e0400b807d14aa05d44ad924d12ba0b9c017895700062a8c4b54017804200740c58005002e255c0018b7d12d5005e002801d0042062c014895b002e0dec001896b070249541ad8e7f03d20de41208965258e0ab43f7817b0e1e148c08786b90672257412f81788053001400e80210316000c4b58555070249549768175092a54d43888962802f008400e8005031625642588005003a00840c5853312b2000c4b585550702495473f871512c5001600b801d004206240018983008a00bc03e800512e606544ba86a10a660c8a002c017003a00840c48003130614cc0028045005e01f4121897d019a25d48a3826105ce20347dd8e91021e4e7c3408032802f01144818005800a00740108189070200dc0148971002e205438f83e5263500a60108003070215a43868028806f007401080450312000c2b48983137e39fc24a865b094a192c7284029808a000c2b48e7f092a196c252810c804300a400e802102c2495402b807d0f1602fc0c3802f12ae000c185803712ba0da41a784950c4e238202bc0210052007400181610616061c01b895d0d4214d419140378042058400e8187005200dc92a83071dc2255c001830b069e1c8201bc02102c200a400e80030616061c0af800512b200dc03e802f249a255c4d4895c806f00740108029030e058400280e112ca2564149925506e2000c18585550a6a15a404e801708a2425c2a4880d12c23a441e48ebb24fa3a9c4ab861f0d02530497184d101624472014c0450052233400e802900420114017807d0aa205840018569038600dc02b819107960c5440689e31d2249f4753861f0d0202ac21586b70065015e00e802102c200a4022802f00fa033416d89e301c203d201bc01d0042000c0b081c30c8e12542b4870d1cbe2782014c021008a00bc03e834f0ad20014070805706e20c440468029212e00dc4dc86470142195a01bc05706e200a484b808d008a0c44010802f00fa001407085690c92005c4068e9124fa3a9c30f8681006e02cc21594c1015606c2059c9d70556264a01bc0570042058401b4029811a00841a780b3136e00a47f040b3811a015c0228021005e01f40028551069e058432480172a1a2644155803713a9023602b804506220dc4010802f00fa0014070834f0a6a000c2b489bf13fa023484b84950c963a54050c61f03d902360108003137e) (ReplayFast.packedGroup 6 0xbbc1c2421785de55ca106c2d71dba1c0a0f1c0770c06078a105c40518e508266bd861d18d63102101c4110cf50426457870c820722d40848143020635aa100c6710b0d07fe192938c826f22c41e68c27026e338a0fac625123507c6187810a83db146c83f41d9939640020eac36514e1072e1a887728387369c7188229194906de63b8c43045230320d8c5191f69069e313834d06c20bbc8d7415582aa2cf20c5c2f529d902ee914855f06fe1e149eb80ba82db1c2c4544155a6061e82093c6c510f501260b3804902aa062c1298125069a069c0db812102da06c4383801d024e044c0ce811703861fec4018e8f0eaa47940ff41c380523aec8298122836f04840ba82e905e2007408b876d272e044c09c83692399069e090815504a605b4024836f034e47fc0898125003a06746c4864702623cc46c541b186de0d44133860d054d069e0c5812102aa05b4024836f04a604940d381b123fe00720d8c19d05ee0ba408b817514163d6409c823b0d1207641d485c11b0d069e2d4801d04a60ba40ba81b11eb1062e1298125024205b402481a7003a06740c583991ae506c648086432a0a171c36d418b82aa05b40248253024a04840d3801d033a35bc098818b0e0e044c79886471ae1069e129804902da05541a881a7066a1b845de943f054d069e1a8816d0092069c3838113036205d4133887f054e1afca4541b184a6049400191ed0245069e1a8818b82da427a0aac25302a905b6129812502420c3400e8307062205d40018117068a0674091818b0ec6200475d404984a601241ca815506de0c34092834d004e066c0d481ab2a0e0074005858d02460c1c188827302ea045c19c876503150126129804902ab189c092404982da00740908253221e4314898912f23ee009c0ea9569046a012470e8cdf04fe39d2024c39900920b540aa811682db066c129836f024a189c1a6816d02464bb409c85390dd2200c3aa820103fe026c0f282a1204105b6129812502da3b24013819b0c4e0d3493e87fb10063a3c3aa820103fe543c04d81e5027a21fc235896702ea122c773863f23d2044c383922a82db0dbc1a883a12512085c0b682530b96187c013890102621d7443f812302ea49f43fd8e8f23d21c1c08941a59d2649f20bbc1a729810276002809d00f905162a292ca82631624a174127803a0bdc09040fb8c4e0aa2068c335004e0a92029c2eb04c245ba001c0030f1602fc1ae924d0f7604f4029824f0225014e15981748093014c1cd800f999234540a08c5280071eec03e8005022e003c001807d0f7601240ba81670d42193ca6e8895101e04e43b592ed05760072024c7bb06e2003c03e80050006012498993190ace044a024d0070091003e0688049000601f40029099200e01a4062823716de003c098404980061eec0ba807d000a045c024811325da191c07d40d1902e0c3406840fb912a04e2068c00300fa00143dd82090093045c0ba801d169e044a001c371009205fc80387bb01f6000c0688e7f0a9e40c405f8113024a11140b340fb809240c41b8817f0a2e3c0404787a300860d541c8800f046e45aa068c04920620dc40bf85171e02023c3d1804300fa00141aa817926461f64068839103d2003a068c7bb094a401c32d8003027a123c6998c6f027633c2024c07d000a0d5409593d3025601249fb85171e02049c49288e90c72049c09588e90f7601249fb85171e0224940bb835506e201f4002812b00924fdc29185171e02423402186b901220ce4164812711d21eec03e800502f203440d884a5034a34c2068c4a5034a31b2024c07d000a049c09588e902f21eec0249021124a3e3418381770c72014e5d980531856050c60a4053828a051c6594049860e0d541b8839d001a05cc28e812b00a601f400287bb01a2136c09080fb1faa01240db820b05aa1aca0dbc7bb024e04ac47481bd036d03ee0b9851d0256049c07d85d6837b189409e41b79a7601f4002812b09b6049c474817918ea06c60a38e0e81a31eec093812b11d2034431c81771c9e0696247813c81a304ac09388e90f761292007c37106aa06949fb817f01a2003c19c851d211906961b883550a2e148c3a2908c82931dfc3c08e910e5e052406c933303234c0409e418d9cfe4a120c5c26101b652ca0c4c343235d061e21384a282f7109402083da8007000ca534179800627fa0bbc00315a505d600189da82cf000c4de413d800627d209cc00313f5049600189aa8247000c4c041218006265a08bc00312d1044e0018a02821b000c4f6410999b233040e98cba820b0d3c1a48972820738340e98d9c8203031435c40f7811e5292079c5611fba49643fb40ef8dbe1b8400d40e38c12038c07780f3130d03be07980ee81eb545c17889d081e71c1430480e3255a1b24844825b017a428c985861b06fe1a74446855f0b0644fc84c8acb084e508ca63815d02160a849b18b37078903be382860901c64ab43649089111a26444a1898c81cf06d46ca40e38e0a038c072c37d2231038e490922c81c3000c4f389db05ce273206fc32521a1035e2a392da81ab1c242c140a3900a1c744018755067e028ca87816904f6080a066c06d2139031e5ce841d2abd019e001800500fa031c4fa806713f614e4822808d1356273431394d50ff6201c747871f28d2064c50189db0612049408b89f30d76))))) (q (q (q (ReplayFast.packedGroup 6 0x1d5c0f281eb058e08c20a4c0291056093c03d8343003a00dc074818a80cf05d400e826d005200dc0028117037e01ec0a4834305de04e411d83870efa1dfc7888e9100ce4c04a6a813d0a0e140c28292e5033a036a0a4c037000a045c29c8175003a09b403d834305de069c0928149037a46ba0a4c175006e001408b807b05de0d0c088801d04da06340a48386824313ac28584e880cf007401b8627037a4ba40924029806e000c089807b29b201ec1a181750052019c08b8e79031a252409e4067868605d41b4801d006e03c4999813d2406201c38f85a5024100a60ba81250052045c01b801d109e06d2014c07b05de0da4a76401d837e01ec00e803700ce045c17a833d0052044c1b283850052044c0df94d900f500a60e2802903961dfa014c1bf00f6007401b8067022e0bd419e80290ffa059a014c1bf038a04e401b802906b601ec00e8067022e0bd420f825f2969071601481bf00f6007401b8067022e0bd419e81c5022651a4323880d0f723a440c694b10279071601b82e30051062e31f8951027900a609281bf00f600a40898365003a00dc033818b022d00a60148120833b0f842498b6a805306fc12e8125003a067403d803700ce045c17a862700520c4ca3e4029803a049431381bf04ba06742b381c506fa01ec01b8067022e0bd419e843f0c7e254409e854d00521d3c3f381e30cd219ac06d85ff091649340b7817f1ac21dec7eb842880530074313819d037e01ec01b8067022e0bd478387611d22519c8f881e100520c7434080d910764b8c3c180db0ea2078a0e2c12502ce06fc03d801d006e019c08b82f50c4e08b20dfc003006d06d601b810d800a01f206dc0db021a277a0d9c4ab160906660978cf711022ca4a564195a96e52fa086c10d1f8e065490b92ca832b1c2c08641778262240435e40db821a036c5bc89ee82d3508c9ba412384b604d412e40db86863a0c0868123125649344e980db0bca491c05f89ef136a251c0da898e81b70434091892b13de0434091838103f63f6c245892b249a036c4e9816905de53aa0b4c1791cfe477c513412382d20e040fd810d024627bc1b2807d12c20d0c5b689d30a7622241ad89c50316268a0b4c10d024627bc03e916913a60d0c113898e82472de4086410182220bbc58640e18c36173200fd229003d036e1b08365162502068c480de806f06cc0808175006e02041a992d104ca462c03e8121022601243509147036a156c3248811048a1d6c1174081806e04040ba81b30246020403d83410226048458c807a810305d403d83610682036c0b3878d0a8205a4172808101c105a60f491af070a187c0de877f052206640e540db80f605d484c80bf200e043c1a084c1024100de08081750366048c08b803700f64a141a0836105de036c36e856706fe42640848169113a04e40df90970a9208da0b4c6dd00f607a406281bf153608ac00e861f275e0a4443540db80f63b640894037822e04040ba81b3006e0074351830d02ce1db40898649038a048417881b50cb6368a01bc1b306a60dc408080370ace093c383945707cd00de091810102ea045c06d82eb04c209d41b8811306d215045a780371df201f434085650f1612b40bf80bf155224442a4813c8203048c0b4807b068206cc0808177022601ec0ca801d171204820e5ce91005105de9ae810182d201ec0d98123022e4a140bb8113213217d4080801d02ce0d8c54d4177953a007444286810d2a4d9c06e813882d306cc091835322d6500c089834f0a82156c18383770092094ca8692d7027a20343998e910dce49f4340861f110a00740148169022e047484b817682d3036c0b490970f5106ce0e581250246084c0b381b32806044c2ad906925ad06ce0f38627024615041bb834b02be01ec13c94d506c602fc3fd9577235e1dd43ab928505ca04740d94213824a189c09185410396090400e821300f653543fd8e8f04f20404a34811284f301ec09185412132044c1b2957724924a12109c303044a084a120c1cb024a090413c90990c8e044a120c125039609e431381230a82090403d909929aa044c3fd855b155d0906313834b2806044c2ad8ebb0ff6200c747875504821bd213cc62702460d2c08081131d761fec4018e8f0eaa463c120c31d16e204820e5c123024a0d2c0af817503960074130824104f247b4089824f200e426405e80bf0c7e1d640b38049025a045c5b78ba901b606a4a89812084f31c1c8f681128483072c0ba8125024601ec07083610509072e0ba8123024a072c03d826d0696150431391af05da04820e5c34b06e21db40e58241022509b61af836106ce0da403d804902261c1c22342418a820904024424586d62dd437b421380923eb20dfc07b037a08aa0aac5471ff605c49e480611fbd0426803806921310406a01924d00fa159c05f807b0246155c2a0935d250a045c57e92f10c7e09140848155003a04f417a81010f4e0492080c1e9037e048c00e935d031a045ca57900701b604e408084cb042602c41e9861f0921082e136817884074284101820b18cd09de79a8f3684e744fc083426d820e1f32131cde70cc237a2128c6270c4a2a52126c005109e01f2123c7910afd090e2ea85d90bb636aa120c62705721ba211dd2ed250908de79f831a846b15040c29576845b0d8c0f38277110507d629e81f4843f) (ReplayFast.packedGroup 6 0xe44147813f838e00740f28063027e09dc01641e58006097209fc01d00c6071c001842f093a508c12e8179027e093492683128047007489583250ac2151c4948ffb00c6071c00180f30046149425680c504aa090421781e5019a3c5c31c80f1185e09446f7424188f6090214ccf4f099203ca147c6d1049a05e44b5849d01ca191c6ef424d9b86051c62742239fb60072031c24d00c6088c3ed8ffa849b158483e817f00c20c949e9421b8436051c0a18c108437312c0a08cc4838f071c00e408d849a02320e3c0b9026a071c2c481350006096c1ad853b1cfe007c0bc80f51e4a029c056854702e21fdc1978561051e253c10d90ed054606bc625889325da01dc1f783dd0c0e10ba05cce7f0006007c0bc835b0a76262c79280a7015a151c0b887f706fe26644c8835f053201f405c8b0920f90a665a7941d13124bb44c941c786b614ec0e38003003e39fc12d82990006007c792856106b6151c0b8828f0a760a5c6e1429981ea05e214bc5470ac2000c189829b185e0a4e368857e851f2ba4111817c81cb17a4305903d20da068c0724289984e349c0c88d2a811f025c047846e84ff31646fc81911bfd09f60c88e4884f338cc722819118f109be7148c69032238ea122c2451ba109b62bc88e481cb0ecc072902284a7162412980111e6d05261e3814884d706f48e7426786861692132c55d1e1a2e5c3d8426398ea38bc0c88e4084bf431489280672245052e0c282f90295094e2c583d10881089628b8519237504860488120837f32646974037803a2b3c03e803700931c2c00e4037806e05e45a081be806f05e404880490006051401b40498e1644a40de84a7048e1c1c3238e3d0cb608940248dce849f114c266424792d60074ac58178848b313c0c88dcc8483376c6e6818d1ba100ee01d93748477024403e4237839600ec8354047808e117c7d942338122059a118c0911a3508be0488c66845b1be494f42138aba3cfa105c0c900d22b3a101c00707b500ce344803283f7151c002914300f9052e03b814a83d714dc3d28ff883cf19743ee93b283cb12747c341e38ac200720f0c4ff083a07620e9c32f0466037a0e5c311004105460488d2a81f715742c1857f083a4e22073ce451ca6062c71940818a8652f2010c01d02a2158483e817f064a02049148547004203049914081803a15840a880fb02fe0dec12d8151003a15840bf837b01020c3c4d740818396054400e907d0ac24dd44618fb3003a15840a8907d26ea230c8b4817f06f64c34187808108e227044c4863901cd072e0a8801d0ac205fc1bd942320f903ee0a8801d0ac205fc1bd907d04b6508c00e815120fa15840bf8275200e4dd44618f891f66020407d8639166e2c7a0b2c639191a322c64a8c9303a6094207dc63901f6059464a4081865e0c9404041c587fa0fa206dc60301b5070620780da837b124c06d41b5881a036a0d2c40b01b5067620480da8337101c06d4197880a036a0c8c40301b5063620080da83170ffc06d417b8822036a010c1350041026604c8dc48203061408040f381fa03ca069c4f301a5034619580d082ef170c0bd40ef81de21c20bad0792ade02aa0b3c4870a1a120a03cc69300f1052680284ad07490466495801c801f30bc128800e814b12b40529005023206e209ec6a710a504e624e801c825707a41a9836f067104964c88999130a48c44c6411d98ce051c6ff409d813a088c08e8125085e00bc24e84ce824b1c2c1fd86d906220c340018581020d047638586db06220c1c186812a813b038c1118197024a04e404e870b1f8e122c36482d7044617fc08e88a921124b44418839f02ee2cdc61b81a512d904e636481970e16000c4548581041504960928311060e0c34367812b8006041c5d4854316fd04960cb822301c6182438586d5054604e41b7839f0ac222a4865858301162cd431c90fd083609bc095812500f904e63859088825715741234125966e30dc73489990d42262a08bc0a1211104266ec810904c5044e2c290008213376433186651bdd03fe941897281e3191c32589be81c305743e68178815702ac21980da816b125c06d40999b82198c6e44095804e3cf487c84531e7d02461f080da80f70dec79a827714ae0abc9f1400d830205fc18d807b001a2d7a03dd31316de02d203bc07701b5019e3899336805f10c410180da805b54e406d4029877a036a00ec029006e00741ac802d186a242c457806f005e1c5c2b3809501220262017c01d006e00a4181802d0d5e0d6461a82672372506434780e1260900b6089801d006e00a49388139037e01ec13383590a7200b4340939f0ff63a3c8ad816706ea1832016c113005e049400e80290606099c01b835928260a9c0cd806702ce079c01685910136478409e402d837e00a400e8037005a11841bb8a2c80cf00740148303006e0d6413382a7004e2e9c449812b038100be00e8037005239fc09e82db02ce156c0df8b4900f500a600e8029005e1db403d402f805e01f403387af1d2200a400e8037021211840c8402f803a00a401b824f0d5a01ec07f811701e209ac0b38149027a06f498088030eaa00bc902934f0249052600e80ff022e42f401b40ff806e007407f81390a7200a4127807b068619fc0ba826d0dba0bbc1bf882b0c7e069c092814902ce250c3fe91af027a1df430f8e39113e)) (q (ReplayFast.packedGroup 6 0x148c198801900de0334068803d175a009c19a8695054d033600e85230a52149c28e857f04da01bc2118019004e0cd4a39952b053e1344a04406f965e007429485270a4614742bf88ff02f200645bb80cd16ba09d413687f10276051c0158b6717760a7c5fb85bb0da22fc40ef81a10e7e1f7c06a8b9900de0b2c1328f4681ab176c9d940cd96ee05045974019803a14a429385230a3a15fc47f8179003203343e686cd16ba135442b40cd804e0cdc291851d0a4e0654083861504422cdc5f94019803a148c28e857f0a52149c1368331084603345ae947b007a00643fb40cd81b2464442b40b5816a000a016c42f0059032601c90d68187063c2dd820121d102ee9f686d10173357443981cf03b630f2054c4ab0891027e70081771bed01661a7920310061fa43cd87fb1e223a3c312853f02be10dc24786470ab607d4771826922b62cf48d187b70cce11fc04f818d09be016406187290389014e00e858100a6018c05489c1068e275c00e870b000602e40bc8625098a450403e899f0232452c4ee85831362122c7e140b980a6018c05489c113ae0074385800306224504a72899e815302a4056d169003902a60318161020e215c00e870b22c60d4c045cb370c72337a031c16d0039014e0298063003a000c8658581017e0acc4fe4053803a1c2c567805302f20c44045809d02ba01fc08b4053803a05b4031816101ba007486580bf000614fc082862500a60acc4e7408ba2e60072031c1610eda018c25c801d0e16022c94881070152283459b863919b502a6a4d8aca81171c2c49f40638eda00747ba863f06e6057c01989c9219602fc0318179242204b41a989b92236269a031c76d003a00cc385855f05623dd486590b706e64f5c567811902c204cc0838b6f262642e404590c7132604647ba80cd1586035407086c9094626eca90403396d20072001c01d0ac2018c4f0800302f200cc4e380a913aa493403e9145155a27c2054c033138e000c0bc806313c200742b0914511be27c2019c01d00c605b44f04003803a018c4f0800302da271a001c01d22d2275403189e1019227dc968807d000625ec2a0834f0ac2451401989f080c702e403e80a9138e018c4fb801d0ac202ec0bc80ad153a2ab44ea897b13e222444d28b8f1fe102ee03189f7017201f405489c7003a45a40dd89d4817302a44e3924d13aa0b9c056817900c6179405c40a9803a02a40bc922912f6018c4fb834122d2275405d807d044e264205dc0a902f20074031916913aa179405c82ed132102a603189f7003a02a44bd888925da0d6406b89d513e244ac02182ef283a01f437f80b88153061403189f701760be44c84063803a018c05440bb8a822a741b2834110a2007411588ef118a22dc2d980d913e21a04abe807d0ab221540ea860f0bba1a2a056c06313ee007454e88df12f62d3c4f8854700fa12b40568325089a44aa056c54707123f7407994d31ff5018e00e80ad02f21c1403140ad803a0d84056818505de0e0c462877f13e2223c071807c815b00744bd90070176426449989c7015a2692071c34f003a03044ea810116d227c2060c9270039018e06489e1003a03044d2837f248604344bd916913aa401c08791192aca1a6c4f8902f01de271c251837f061e446435285610e0217c4031833306ae3f74ab29007022a490c08681fd01c63ecc3f9900f0db63ccc11040ef85ce09843df875f050d032606083171349030600e837f248604344bd815f069e45a44ea8fdd017e03044f08f75244618fc4e38261025a1d644db40c183ee00741bf8fdd0702189c31c8a050e0a523c6f840ad815a0074047897b046a0a140bc82e722d22752056c01d06c202a649389d4811f2c9c00e406d818a4caa031d37701dd015e0488dd0804751a43238808803f1b742b3852a801f007400780c1001e39fc001854d003e05c43e0912b0152202c12a87f706fe02bc03185611fb63db424e845f0b1e20942bf802320fa01c4122402380da00b41478288803f003c73f85610a9a0c949eb817f003e00347da401f8ac20c940bf83591fbe0cac0078e7f0a9a421406582991fb61274056801f0c7a025c0478f3f026241cc120401f801e018c19283291fbe0d64842856102fe032c14c8fdb093a4f5c064801f0fee008c106824901ca04fa00fc56127ae09dc144400f8006003c00e801f0a8e0112007c01d001e02b4688400f801e02b4031824d02f1003e0568063001e035c44483590a8e071c02b9323166647e431c829704a2377205cc9f7105e26da056c0030245003e094800f000602e405681248173007403185470252003c0bc800307460c4c05c945f00ae3f3c3f68fdf089e3f540b840b9803a000c05c813501ea07ac1078d0c82530074792800f0006049612e81cc815f151c198832b0fee05c2007c01d164e003a034c639166e0f14092400f838e007402b80630a8e05bc0bc8003025201a4991802302d6079405783130596097431c800e83cb007403185470ac2071c001829304ba086a094c1c7003a018c0bc80031fbe2ccc29d82550626093202bc5470ac2015a057c1c703ca0932006c5470ac202bc41284570746032c094844b0019008e00e8ffb0196088c011869d0039008e00e8ffb22560c9414c83290ac2151c4948063038e05bc0f2829b051e008c49b429b803a071c0f2829900c6) (ReplayFast.packedGroup 6 0x319a005c0f3167605d2004c0d7094601540b780010da21b2c06b8069022609740fb825b0bd2128c02a80090bde16542e985ff1d460dec05085e502fe002c215936b00fa12dc09381f90a56081c22a8091014210ac0128443013e098c721860f0d6609e413f80c31ae9027e0a68177013e264a0bbce2319a612fc722409f93c6039c709809f1ad22e4466540e785e60bb457c40d7822617bc2ca80af0d961b4412d825d03c603741bd80a101ae01540bf936b024e02d40fc80e704de081c0a68d7b12321d2c4c44127aa6205dc025815c8227012404a80d4816741ec0ae4095828a128a004c5eb1c8e02cc63d8113047617ac72381911c6a43c464e85e91cda17bc6da80d102d6025442295311afe39a4004800703a2067c23e873d202e32a2059c5eb0bde36d409380b309fe01f2059c089039638540a68d41046e33748358c9d01ea058c01f8d7f039e02cc53441278bd602447234113837a17ac72a40fb84de066c0da8e2281db03440b980c68133026470640c7823e00441ef803923b2056401e9375248d02660c68df8807300e4057408581e6049425684a308a60682032cdb11cc608a46534039825200c602a84a2802300440328039010a17fc018408580ca00e40d88a92802303440328039015e06c400881270063072c9cc80af013205340f08031201a035412d8108806301fc050401180ca00e40e68031013208340d881ed039627cc0088085242a089ca52803f02b203b427b902b016a35ec7048daf037e031a076c0af0362034427c86c51c7d01960e594e3248d00e60e580650071031e0e78a65056e3992059c1cb00cb00f49cc4039823e00c40428427083a072c0ac80390546031c03280b31bfd01960328084818f031c71285b91c95031e2d785ad1c4d02ce6d48e3f0bb6075c67781e7203900e6042841d084e02cc71f80fb083a00c40e5813300ca37fc27f8e23018e00e417d86bf1c89031e4508cee816710746ba4065818e03b2018c0d1006203cc58790cc8063010401885d10276044a018c0d1008201945c58177006235dc21180991af235ea018cb8b0776072c018809f0166108c04c8dfd0cca380a059c0d100820196008937508e500c60bb8b8b008204cc71f820519a605341118cef0362108c86680b30fa2019464b8e45006236a2102cb8b02ee38fc02081cb01b241ac21180991c761994720419795be065c46941a581a2149428d82050c3213ec116806e8023002400880848103033404080090b7d068e02a8ed082a7123c0014131895a088204cc13101e606940d180af03da08d4055814d03b21afc04c8152806300c415a82fa82a705340a980d1007a1bfc0be87eb298e042a04cc13101e606940d18235015603440a6822502a601544a781e5058a172c9da84f502fa02fc12080990006123c5928dd48483000c4c582b3133108d605786c503621fe20d2c41303964e620d1c04b08c5065e2e081a30da9007600e8e291c46065c716401d803a38ec0c68e4c803b062c0d28e3e801b003400e40e581ca0072115c26d0039089e132801c81f703ec00e41fb83f600720f0c1e10039088e3d8801c8103020400e4221a1360072109c213003905160a2801c8417082c00e409d813a007210dcf0f0039083684a801c84032a0c00e41f5919e00720f6c81b003907ae139801c82ab055400e41e5a05e00720ecc1d90039077e5ac801c83b7160400e4113822600720eaca05003906c60d8801c839b07b400e40a1814200720e3cacb003906ee568801c834323fc00e41958c8200720c7c847003905ce461801c82e32e0400e416fa59600720b6ca15003905ae465801c82c32ccc00e414f967e00720a3d15500390506abe801c827f2b3c00e413b9946007209ad0cb003904c6800801c825b44ac00e4129a2860072092d1f30039048e89f801c822f477400e4105a0720072080d07d003903d67fd801c81e7400c00e40ef8fa60072071cfdf003903767da801c81af3fc400e40d59f8e0072068c55d003903362a1801c81971c1400e40af8b060072053c57f003901e62be801c80df15ec00e406b8af20072034c5770039016e2a3801c80ab151400e40439b9a0704627402b8c8e091a00bc01d0a4614742bf85290a4e23fc015801726460cc47ee402b803a147400b817102e6010c05380ae8033014c4b64017803201a400e85230a52149c28e857f04da072c18481330dc21b7c188897f0d9a1b1c1878cfb029e01ac4c4801717e22cbc01592a30fe100ae01385290a4614742938b8716b60a045ef40178dc21b7494f8f0d165e04cc5f8881f00b64ecc3ef87e10e7e0b843f8802b0faa005c0fb805504ba2e4a035cbf1165e077c3f84069803a006429185290a4e14742bf826d11fe0cc40378069084630c48c84069803a1d2436f86e112fe148c28e857f0e16149c30a802706621b740ad806b160201c4034406b803a056c3a486df0dc225fc291851d0afe1c2c01393970dae0b5c61689890142096c035406f803a006429185290a4e14742bf826d11fe009c37086df06621b7419a870b12fe01bc0ad80cb00e20fec36b80cd03fa01e4319806981423f7412d8fc100d1033636f83310d3216249218f1a819705740ad80cb005a2c0402582a7021501be00e85230a52149c28e857f04da006403f801d0a4614742bf870b003a028412d8baa8033))) (q (q (ReplayFast.packedGroup 6 0x394016801f807e072c01e906a803b02cc12d80570489005600a801d003e02b401a401f803a015c00e8015000e007c09c803b001241ca01dc13901ca0104059825b091609740f481f701da01f401e81cb00aa110c02680bf26ea00ec0b7829108de07cc01086cb086a043c02f8d6b03de333c6fc809f07c5017e0df80ad0166039c4f1404d82720394059825d007a033c11b81fe808302cc12e845f24ce2e140ff80ce803f017c059825d03f208540e6821a803b074c00a8139000e007400f80d70da202b408d8f570d65007e02a80fb02b5007602a80fb0272170c30585ef001202e200ac1ed000e009c01e81cb0082026400e848b003e005402681dd03ae35440c68d4e809b35f40e78db0804f548401781390186005605981b504b5004e09c80d4800f07b4003806111ea04d2003c067009a00540138f2d1aaa3144055818b04ba0844107896701620fd48948013000e21da013c0671aaa013400a80ab031601b401380710162062c0f4807a80e306ac59081a8804f062c013828b275e0974021406d804e3cb41fa88f520120fcc52b80071052162412e93af035d0046008808880cf0134796806120f25482030c04d002a01840708061009a00540214061818e0222026c0151e5a55bc81585ed0c16171402680bb01a2015403680a6809b005494381f8802b1e3c00a8067009a018402a846d1e9601c40d2900880c30004049900901a201540d8852a809b39dc2298f4b000e402410983db02323bca00acb8b1e5a54840268453002a009c09d821317160184059803700ee036c639406191ea3cb412d837b019d013600a804d00c21744864817080c32e2c7969520809b2e2c796903b037a082200acb8b002a11740304015802a042403f8b8b1e5a31448798087027601340d690fb171a037c10081410a3e23d48948182810f2e2c7968c2e80ff3cb45c585d1185d005600a858b201217cc08c8654802b3d2c0038013201203447968b8b0e5a0f6c00a8f3e80cf172430940619bb6313c0bd8dd280bb04e406e405780ba007e0568067021a018401080570396374c09c807f016a2c0c05086b7010e03e407b8ddf01e24c1484c80bd01a6025c035801e81ef196c81190990a6213d46ee936304a1021e05981d9010d02d602b807f01424c32043c1cb1b85019e0e5803d2731015e03380ed20f2015c03e40678946374a030c03d039601849cc807c80c3018426e8ebd00ad0186213805d1ba5017e212808680bb054c24581d2807b0534010c02103c605cc08084c702d1008608081e302fe0c94010805b011a4c8a010c0210396056401e93750201008605990070396056408080f703c6131c0bf80ad04b64c347c4802109ba061c03040218396008403e81e100221b141ef805d00be071432282431bd1017e3ca874d19d22c0c6c887d71b85017602f805d19cd018698680b304b6072c0308067016a0c9406f821d2266253c151955c816b097c1014061a61a02cc12d803d039602d40308165173e49d20c3c07d00423af4362820680c30a8c36b8713035d008601081e3098d00860b7810100c2078c0bf8325015a4c3480380b304b600840c3807d03f6015407b80af02b2485420e8427040e1c4c36d82a3043a168493a81e6840f02cc12d829c830f004409483df165902ce05980d4820b015403c40b3820a02cc0ae807f030e0d4c0508256830f0124a6f415d828a128a059c311009205740c392d101650576188815c830f0c440c3814580920512102c4151f79061e06a84a3030e05760ae809d02b5080e2d0927502c903e607c80cd061e467c4878ea5084601e207cc90f01f20c3c02041ed83c605ca03ac075005a44a467681c119e505560aa803d14de28fc08040178656005a0e8cf3908360402040c0ab010200ba0cbc22f00f904f602a80a6825f165459c813c81630154097812900db2b7c072820301a20124368825b04ba065c1bd81b500da225c058881904221aca0cbc41b1e7205f2097c20301c303840a3811900020154094802d00923cb412d81970bca013e12e8e7f04b607a406884c706f607440368897025e07b40588313052a013a0cbc6d720862ca408040e1832e00b40708f2d00921b3412d825d185a0a8c0988f3306f6081a0cbc6cf0d96065c79c80d6840703b404441f9839a08320e8c1d10cb507b680d810683cf095464840b38db21b6c8b080b3005901060ae804120d5076614689d1131a0ba44e1408783a6021c06680dc83a7015406e41d1847e05820dfc091248906d611c8160834305f40bf837b2845067e4c986891311066e3128002815325b40548992832305840c5c25b0085006e12c8042802b10ec21e801b07e200520a4c0d10291033e12e882d04b5012e02580cf1d56553a018c031014d05de1fa83f30b12080a0bac3f507e6004ca8f41279cae31f40cd8e4881f7078c36880a681c331f473381c11c6d035e71b827d18f9030e6ed8c4f033a374204cc0991bfd010e0218dda813f0a0413d8e128017128c005894f07ee002c0d88a01003a1b147de809e8017253c00580e1226a128c05580250d8a0fcc79c81d880171b44251802f0156002c6cf40b5864a074a04fc07d016a024471d408181062cec00084ad01a20334295825307b22ebc003808081073d8c1ea808707ae162494d802e80d303440668082804b09bc07d8c630316) (ReplayFast.packedGroup 6 0x8200fc1e301de001200ac1bd06ca005401b807d086a084a009c1e30042255c0b98627007500160128021003e001492680431cfe51a4024880d05de3a444eb8013133d01260f18025000a49340218e7f02e60084004801f0c8e15b439a80e90579010e010801f008606144ba8343042d010e0f1817300420024099801f1a3e0bbc0214025803e00140f1802102e6002401a896528d2203474891c112b619fc0124035823e009a00fc00500aa007c4b580dd023e04e40048026803f27f429c8021000a007c0108e7f249a26b40d389dc803f27f44c181851686250439989310efe0e0c4ee400580fa00840f6800514ce03c432d801f0ab21bd4408871b03c601f42ac800100aa06f4048847f086a14ac0ba8e42803f196c078807d137e0244721956f00e623d483c8177006900160f6837b08f6001400f81e300fa02440de89fd0042000402a84c702c234ac08780bf030a06fc4b58435022a14ac33a80d3096e002448286d6803f078c03e802100aa01e40b0848b017e005604894690c8e204438d8166800b078c0f6837b08f6000403e805500f2131c0878049130602440028155002a319c03a8d2b12d6007c08e404983c6131c08781ed004201f4007855912fa0244a3484ab2a59010e48b80428043078c0108019009201f4025817300120244026895f03c60ddc9eb847b023a37fc816814319a501360568020809707b4024802106ee01f423d815080934934010c019004227a4023c055022d010e4ba895d258a275a010c019004100de0de89348043078c4e881ed008647a440788110e321c6c02084c7004200dc01340418c8e156c087811f008201f2021c9d112be010c03e80470966001c4c6404783c627440f6895f008e47a400488110e36203474881bd0c8e156c021807d00020da402a852b034610d421d915708fe02fc1ef818101c61e4c19689e51b6e0faca30404783c627444af804300fa07b4000836901e6049479f808500d2122c21a81470c8e455c36580bf0321010e0f686a1228e044440787190241010635081bd012211a4276403f815a0304533895912d619240f1918f102205cc1bb924d0e3606f40c0807d017e08ca01dc26b048d00e61b08266803b18a400e402f82720f02015c02102ad007629f80a28033078c0248019001207d409a83070166007409f93130416035400b837127ae0b24095819502f20c340f58b6f016e076c017803b01fe01f4029819b098a25f200ec1e3016601240ca8019061a0074083800903ea00ac01c914b011500ee31c8b37190900e60f180b30092065400c830d003a215a017c1e3016600641868049032a215a015c1e3016601240ca8019061a007442b81e30166006408c865b00920654186801d020e03c4670401d83c60064004804903be007480288810d8610540a3401d83c612b402481df019a00641868009032a02cc04e8aa902621b0c102401983c6012409181e30092044c00e81950166006404e802e803300743e680190166414409a40198072012436d801d0f9a00ec2e781e3009200e408981f5003a00ac0ca803b0b124ed40818018807701241b78039114a19ca01cc113003a00e43e6842701a900e60f180490226027400e80b3032a00be3a084db278100760f1804901660072015c1e306da01240ca80b3028a076c03183a103d60d4c31c88570336337a013c02102b5004e31388a68023024408e4009805600440098009005d004e0158011001200ec187802d21a6004c01c81e30bca0dec050817f094601f41e9805508a6009c33a8091033e391201dc03902c2004401580090076128c0168013007b078c00a403b82ba00440158009005a011c01c84a308ba00ec01e80c3047a09743f192dc807b004c193832520b2030a01dc02b002200e400484a3005a0eec18990d3018608e4a908955018a063c926898d07a602a403e4039801200dc008802b038e03c432d8c771c8606747314037802200ac059825b018500d603281c3038206da008c011006323d48948100802300c4363803500720c3c245800100920f7c008811901a2128c01b80a500760344209811f03422c54085403b811a26344cc91df130900e6018803500021b34363804907be004408c802b006e3cb42518039028e013c0214039894601ac1ef801108be114c4aa803901a213f4a56804b026d00e606884f1045500de068812f000e128a01ac0d1020a00ac1ef8011010100c61ef801101a200ac09e84a3010100ae3688095015d00960bc800712a9007e368801f0da200e200fc0892ade078c01881df00de009402a8082803b04f40bc401588be04b407a8359049e09c2009cbf1165e06745eb400983960222003c1ed002600540048007001e00742ff80350056122c00f803701ca0f1c982864713d2260c1a0814b13fa05240cb40378012004c00e85ff002a00d40728c76803f007c4af403580ee257c12381bd004500ae07283c7260a31dc09386d10056316417c864713d100760038009002a004c017848b003a257c06d801f8046091a00ec0db002a01dc63940138026015400e804902510076004803700ee00540248c7c802b00240e981390111002602a805d002a001c00e8c5b003e00b42e2860b048a0024016401d802a007400fd0d301f243e200ec015000e007401a801f005a1714832860b0012092a01ac007002a)) (q (ReplayFast.packedGroup 5 0x18fc0ea400b8002000c98087fb1d1e14f40028179000e51a454f815f130500260f1800100064c043fd8e8f0c4a00140bc80ad014e002407c800d022e0c3c01a807d0cf2002c0fe80a1128651a44df400b8002000c0058439005238ba006c1e3014e032c0048001000a05e4187803500fa000400193010ff63a3c006800502f2201c38f80ad007222b2006c001000a05e4056800313ba48c44cf4009800200140bc80032602001c0568009022e00340088975003a2702008c00100064c04403871f0ff63a3c29e8625000a05e41b081930312273c1729147006a01f2006c00100064c04403871f133a064c4cf400983c6029c06581e303ee01e400084a30002000c98088070e3e200c3cd88010ec61fec747853d068618940028179000e02b44918a3328d2260c4e789dd06c20b9c2ce826100a2058c14380c90505001e02d808d00890016000800326021fec747800d000e00244be808f0009002600080032602201c38f800d030a4b844c940078002000c98088030f3614f43128009000e061426580d90002000c34a8aff09ad001e00492ed0002000c98087fb1d1e00cc00340098012000400193010ff63a3c008897328d2004a008c00100064c04403871f030a0722004c00100064c04402871d0012004400980331305004e0f180cd0002000c04789231286026c4df892901ea1e244894011830a1422006c001000600345a18739100e4c02006c0010006003c1a193010ff6201c747871f001a25d41b0821e801b03040034009800222ac0014007a8d2260a002d46913f900060238011000a001c000814f005e260a000c001000e03c432d8d3c8003078c00480210002001c008800506f605843c480c5098e003473f81e91306150400989cf122a25ac056821913ba01f489482e70461004e1ab86950f962172006c1e3098e00840038011000a26b40068983176e0d844ee819900fa44a40a8400d83c6131c0b080c50f12015403c87b3001a105a003c1e300220014010838102e6002400389831cfe1ecc4b581550f9a093407580fd04b20e440b0400783c605cc004805500f2005c0088005004206144b58027022a046c0dc84af000e2662008c005003e0094008801303c600840008015017e058401f817d28d22034748864700aa01e4245802301b6006c4ae8975022a046c7538ee70d02267c2158860803751a4408871b101e1c6402089548027078c010800106ca0614a348015102a02fc1a1871f03020ddc10f89748023078c004805500f2029c0108381000239fc3d9803d0026055400d802d0d8a05ac008807c8037078c3d981551cfe015403c81d1006206ec00d4025a6f2) (q (ReplayFast.packedGroup 2 0x75431f807d000a278c00080030a7e057c0a9843725e606ca002c001000a05e4056800326021fec7478f1100120334003807d001619e40ea81e5213218fc24580bf086e4c5a003c001000e1794923811f006a531ca1181f10055002e03e800100064c043fd81530016426405f8f110002000c21b8557090a) (ReplayFast.packedGroup 1 0x320014000800f12ed0006003800100b2000a003c005003227a4065816d0066001400c89770232)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30712 : (runProg 6 (evenMask 217) (s30712,get4 s30712 0) p30712).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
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
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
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
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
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
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3977 := (m.poolC true [7, 13] [16] 0 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5926 := (m.poolC false [43] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 23] [12] 0 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6265 := (m.poolC false [10, 43] [12] 0 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [12] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6497 := (m.poolC false [27, 34] [12] 0 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6601 := (m.poolC false [39, 43] [12] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6629 := (m.poolC false [43, 51] [12] 0 0 (by decide))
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
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h24 h39 h44 h56 h62 h64 h72 h79 h80 h84 h103 h108 h120 h124 h126
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have good : Claims4 f s30712 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3876,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1118 u24 24),(R (R Z4893 u8 8) u72 72),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1821,Z6664,Z1821,Z1821⟩,⟨(R u56 Z2635 56),Z7699,(R u56 Z2635 56),(R u56 Z2635 56)⟩⟩,⟨⟨(R (R Z188 u72 72) u84 84),Z4086,(R (R Z188 u72 72) u84 84),(R (R Z188 u72 72) u84 84)⟩,⟨Z1327,Z5127,Z1327,Z1327⟩,⟨(R u39 Z1999 39),(R Z6873 u64 64),(R u39 Z1999 39),(R u39 Z1999 39)⟩,Z2946⟩,⟨⟨Z505,Z4468,Z505,Z505⟩,⟨Z1442,Z5612,Z1442,Z1442⟩,⟨(R Z2240 u108 108),(R (R Z7411 u24 24) u80 80),(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3261⟩,⟨⟨(R (R u79 (R Z774 u77 77) 79) u80 80),(R (R Z4763 u8 8) u72 72),(R (R u79 (R Z774 u77 77) 79) u80 80),(R (R u79 (R Z774 u77 77) 79) u80 80)⟩,⟨Z1606,Z6352,Z1606,Z1606⟩,⟨(R Z2485 u80 80),(R (R (R Z7551 u44 44) u64 64) u108 108),(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z3977 u8 8) u72 72),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1146,Z4953,Z1146,Z1146⟩,⟨Z1856,(R (R Z6781 u24 24) u80 80),Z1856,Z1856⟩,⟨(R u62 (R u56 Z2736 56) 62),(R Z7731 u64 64),(R u62 (R u56 Z2736 56) 62),(R u62 (R u56 Z2736 56) 62)⟩⟩,⟨⟨Z264,Z4140,Z264,Z264⟩,⟨Z1350,(R Z5345 u84 84),Z1350,Z1350⟩,⟨(R (R Z2078 u72 72) u103 103),(R (R Z7070 u24 24) u80 80),(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,Z3018⟩,⟨⟨Z546,Z4535,Z546,Z546⟩,⟨(R u29 Z1477 29),Z5964,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2319 109),(R Z7438 u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3341⟩,⟨⟨Z907,(R (R Z4802 u8 8) u72 72),Z907,Z907⟩,⟨(R Z1655 u80 80),(R Z6448 u64 64),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2518 113),Z7583,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3682⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4002 u8 8) u72 72),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1186,Z4982,Z1186,Z1186⟩,⟨(R Z1920 u103 103),Z6810,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u56 (R u39 Z2790 39) 56),(R (R Z7777 u44 44) u108 108),(R u56 (R u39 Z2790 39) 56),(R u56 (R u39 Z2790 39) 56)⟩⟩,⟨⟨(R u39 Z319 39),(R Z4263 u84 84),(R u39 Z319 39),(R u39 Z319 39)⟩,⟨Z1383,Z5433,Z1383,Z1383⟩,⟨(R Z2157 u44 44),(R (R Z7220 u44 44) u108 108),(R Z2157 u44 44),(R Z2157 u44 44)⟩,(R u124 Z3080 124)⟩,⟨⟨Z576,Z4656,Z576,Z576⟩,⟨(R u29 Z1503 29),Z6072,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u62 (R u45 Z2339 45) 62),(R (R (R Z7472 u44 44) u80 80) u108 108),(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,Z3493⟩,⟨⟨Z979,(R (R Z4826 u8 8) u72 72),Z979,Z979⟩,⟨Z1730,Z6524,Z1730,Z1730⟩,⟨(R u113 Z2550 113),(R Z7635 u24 24),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4026 u8 8) u72 72),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u29 Z1255 29),Z5046,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1966,(R Z6838 u64 64),Z1966,Z1966⟩,⟨(R u56 Z2843 56),(R Z7816 u64 64),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z478,Z4366,Z478,Z478⟩,⟨Z1411,Z5525,Z1411,Z1411⟩,⟨Z2209,(R Z7289 u64 64),Z2209,Z2209⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z671,(R (R Z4741 u8 8) u72 72),Z671,Z671⟩,⟨(R u29 Z1554 29),Z6228,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 (R u79 Z2412 79) 109),(R Z7507 u24 24),(R u109 (R u79 Z2412 79) 109),(R u109 (R u79 Z2412 79) 109)⟩,Z3564⟩,⟨⟨Z1009,(R (R Z4850 u8 8) u72 72),Z1009,Z1009⟩,⟨(R u39 Z1770 39),Z6596,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u49 Z2589 49),(R (R (R Z7670 u24 24) u44 44) u108 108),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3880,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1124,Z4907,Z1124,Z1124⟩,⟨Z1828,Z6696,Z1828,Z1828⟩,⟨(R u124 Z2668 124),Z7706,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R (R Z192 u72 72) u84 84),Z4099,(R (R Z192 u72 72) u84 84),(R (R Z192 u72 72) u84 84)⟩,⟨Z1332,Z5139,Z1332,Z1332⟩,⟨(R u39 Z2003 39),(R Z6938 u80 80),(R u39 Z2003 39),(R u39 Z2003 39)⟩,(R u62 Z2965 62)⟩,⟨⟨Z509,Z4480,Z509,Z509⟩,⟨(R u124 Z1449 124),Z5654,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u45 Z2301 45),(R Z7417 u80 80),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3300⟩,⟨⟨Z793,(R (R (R Z4786 u8 8) u72 72) u84 84),Z793,Z793⟩,⟨(R (R Z1630 u24 24) u64 64),(R (R Z6376 u44 44) u108 108),(R (R Z1630 u24 24) u64 64),(R (R Z1630 u24 24) u64 64)⟩,⟨(R u113 Z2506 113),(R Z7560 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z3986 u8 8) u72 72) u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1167,Z4957,Z1167,Z1167⟩,⟨(R Z1865 u108 108),(R Z6787 u80 80),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u56 Z2750 56),(R (R Z7741 u44 44) u108 108),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z282,Z4148,Z282,Z282⟩,⟨Z1356,(R Z5363 u84 84),Z1356,Z1356⟩,⟨(R (R Z2082 u72 72) u120 120),(R (R Z7156 u44 44) u108 108),(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,(R u124 Z3029 124)⟩,⟨⟨(R u79 Z551 79),Z4556,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u93 Z1486 93),Z5996,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2325 109),(R Z7448 u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3385⟩,⟨⟨(R Z930 u84 84),(R (R Z4807 u8 8) u72 72),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1659,(R Z6464 u24 24),Z1659,Z1659⟩,⟨Z2522,(R (R Z7598 u44 44) u108 108),Z2522,Z2522⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4007 u8 8) u72 72),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1196,Z4992,Z1196,Z1196⟩,⟨Z1940,(R Z6817 u64 64),Z1940,Z1940⟩,⟨(R u56 Z2796 56),(R (R (R Z7781 u44 44) u64 64) u108 108),(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R Z4280 u84 84),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1389,Z5447,Z1389,Z1389⟩,⟨Z2171,(R Z7233 u24 24),Z2171,Z2171⟩,(R u124 Z3087 124)⟩,⟨⟨(R Z588 u44 44),Z4676,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u62 (R u29 Z1507 29) 62),Z6136,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u109 Z2360 109),(R (R Z7485 u64 64) u80 80),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3500⟩,⟨⟨(R Z985 u84 84),(R (R Z4831 u8 8) u72 72),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1749,(R (R Z6541 u44 44) u108 108),Z1749,Z1749⟩,⟨(R u113 Z2554 113),(R Z7639 u24 24),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4031 u8 8) u72 72),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u93 Z1286 93),(R Z5082 u84 84),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1972,(R (R Z6856 u44 44) u108 108),Z1972,Z1972⟩,⟨(R (R u56 (R Z2862 u24 24) 56) u64 64),(R (R Z7825 u44 44) u108 108),(R (R u56 (R Z2862 u24 24) 56) u64 64),(R (R u56 (R Z2862 u24 24) 56) u64 64)⟩⟩,⟨⟨Z491,Z4426,Z491,Z491⟩,⟨Z1415,Z5550,Z1415,Z1415⟩,⟨(R Z2213 u44 44),(R (R (R Z7336 u24 24) u44 44) u108 108),(R Z2213 u44 44),(R Z2213 u44 44)⟩,(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩,⟨⟨Z696,(R (R Z4746 u8 8) u72 72),Z696,Z696⟩,⟨(R u29 Z1566 29),(R Z6296 u80 80),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2435,Z7513,Z2435,Z2435⟩,Z3574⟩,⟨⟨(R u93 Z1070 93),(R (R Z4858 u8 8) u72 72),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1789,Z6608,Z1789,Z1789⟩,⟨(R u113 Z2602 113),(R Z7674 u24 24),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3884,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1134,(R Z4937 u84 84),Z1134,Z1134⟩,⟨Z1837,(R Z6752 u24 24),Z1837,Z1837⟩,⟨(R u49 Z2687 49),(R (R Z7714 u44 44) u108 108),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R u65 Z226 65),Z4119,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1342,Z5159,Z1342,Z1342⟩,⟨(R u39 Z2035 39),(R (R (R Z6975 u24 24) u44 44) u108 108),(R u39 Z2035 39),(R u39 Z2035 39)⟩,(R u124 Z2986 124)⟩,⟨⟨Z522,Z4510,Z522,Z522⟩,⟨(R u124 Z1458 124),Z5667,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u45 Z2306 45),(R (R (R (R Z7427 u24 24) u44 44) u80 80) u108 108),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3325⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z4790 u8 8) u72 72) u84 84),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1639,(R Z6400 u64 64),Z1639,Z1639⟩,⟨(R u113 Z2510 113),(R (R (R Z7571 u24 24) u44 44) u108 108),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z3992 u8 8) u72 72),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1172 u24 24),Z4966,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R Z1869 u108 108),Z6795,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2779,(R (R Z7750 u44 44) u108 108),Z2779,Z2779⟩⟩,⟨⟨Z292,Z4162,Z292,Z292⟩,⟨Z1360,(R Z5377 u84 84),Z1360,Z1360⟩,⟨(R u109 Z2116 109),(R (R (R Z7195 u44 44) u80 80) u108 108),(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R u124 Z3033 124)⟩,⟨⟨Z562,Z4588,Z562,Z562⟩,⟨(R u93 Z1492 93),Z6008,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2331 45),(R Z7463 u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3451⟩,⟨⟨Z934,(R (R Z4814 u8 8) u72 72),Z934,Z934⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6480 u24 24),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2526 49),(R (R Z7612 u44 44) u108 108),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3719⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4013 u8 8) u72 72),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1200,Z5003,Z1200,Z1200⟩,⟨Z1948,(R Z6823 u24 24),Z1948,Z1948⟩,⟨Z2828,(R (R Z7799 u44 44) u108 108),Z2828,Z2828⟩⟩,⟨⟨(R u65 Z446 65),(R Z4296 u84 84),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1400,Z5475,Z1400,Z1400⟩,⟨(R Z2183 u108 108),Z7243,(R Z2183 u108 108),(R Z2183 u108 108)⟩,(R u124 Z3096 124)⟩,⟨⟨Z599,Z4708,Z599,Z599⟩,⟨(R u93 Z1527 93),Z6156,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2383 45),Z7492,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3512⟩,⟨⟨Z992,(R (R Z4838 u8 8) u72 72),Z992,Z992⟩,⟨Z1755,Z6556,Z1755,Z1755⟩,⟨(R u113 Z2558 113),(R (R (R Z7653 u24 24) u44 44) u108 108),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3765⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4048 u8 8) u72 72),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u93 Z1299 93),Z5093,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z1976,(R Z6862 u64 64),Z1976,Z1976⟩,⟨(R u49 Z2895 49),(R (R (R Z7831 u44 44) u64 64) u108 108),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z497,Z4442,Z497,Z497⟩,⟨Z1421,Z5576,Z1421,Z1421⟩,⟨Z2230,Z7373,Z2230,Z2230⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨(R (R Z720 u77 77) u80 80),(R (R Z4754 u8 8) u72 72),(R (R Z720 u77 77) u80 80),(R (R Z720 u77 77) u80 80)⟩,⟨(R u93 (R u79 Z1582 79) 93),(R Z6317 u80 80),(R u93 (R u79 Z1582 79) 93),(R u93 (R u79 Z1582 79) 93)⟩,⟨(R Z2459 u64 64),Z7518,(R Z2459 u64 64),(R Z2459 u64 64)⟩,Z3582⟩,⟨⟨(R u93 Z1083 93),(R (R Z4869 u8 8) u72 72),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1811,(R (R Z6632 u44 44) u108 108),Z1811,Z1811⟩,⟨(R u113 Z2612 113),(R (R Z7681 u24 24) u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3852⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3970,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1142,(R Z4945 u84 84),Z1142,Z1142⟩,⟨Z1848,(R (R Z6772 u44 44) u108 108),Z1848,Z1848⟩,⟨(R u113 Z2719 113),Z7718,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z244 u77 77),Z4130,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1346,(R Z5330 u84 84),Z1346,Z1346⟩,⟨(R u56 Z2044 56),Z7010,(R u56 Z2044 56),(R u56 Z2044 56)⟩,(R Z2997 u126 126)⟩,⟨⟨Z542,Z4515,Z542,Z542⟩,⟨(R u29 Z1471 29),Z5778,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2314 109),(R (R (R Z7433 u24 24) u64 64) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3333⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z4798 u8 8) u72 72) u84 84),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1647,(R (R Z6424 u44 44) u108 108),Z1647,Z1647⟩,⟨(R u113 Z2514 113),(R (R Z7577 u24 24) u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3672⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z3997 u8 8) u72 72),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1180,Z4973,Z1180,Z1180⟩,⟨(R u45 (R u39 Z1885 39) 45),Z6802,(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,⟨(R (R Z2784 u120 120) u126 126),(R Z7758 u64 64),(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩,⟨⟨(R Z296 u72 72),Z4171,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1375,Z5418,Z1375,Z1375⟩,⟨Z2136,(R Z7203 u24 24),Z2136,Z2136⟩,Z3043⟩,⟨⟨Z568,Z4603,Z568,Z568⟩,⟨(R u93 (R Z1499 u77 77) 93),(R Z6028 u64 64),(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u62 (R u45 Z2335 45) 62),(R (R (R Z7468 u44 44) u80 80) u108 108),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,Z3458⟩,⟨⟨Z945,(R (R Z4819 u8 8) u72 72),Z945,Z945⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6500,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2530 49),Z7618,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4022 u8 8) u72 72),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R (R Z1251 u72 72) u120 120),Z5022,(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨Z1957,(R (R Z6832 u44 44) u108 108),Z1957,Z1957⟩,⟨(R (R Z2836 u103 103) u120 120),(R Z7807 u64 64),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z459,Z4336,Z459,Z459⟩,⟨Z1407,Z5510,Z1407,Z1407⟩,⟨Z2187,(R (R Z7272 u44 44) u108 108),Z2187,Z2187⟩,(R u124 (R Z3103 u108 108) 124)⟩,⟨⟨(R (R Z614 u80 80) u108 108),(R (R Z4737 u8 8) u72 72),(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u93 Z1532 93),Z6192,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2394 45),(R Z7500 u64 64),(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3538⟩,⟨⟨Z999,(R (R Z4843 u8 8) u72 72),Z999,Z999⟩,⟨Z1761,Z6580,Z1761,Z1761⟩,⟨(R u49 Z2578 49),(R Z7663 u24 24),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3774⟩⟩,⟨⟨⟨(R Z164 u8 8),Z4066,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1317,Z5108,Z1317,Z1317⟩,⟨(R u39 Z1987 39),(R (R Z6866 u44 44) u108 108),(R u39 Z1987 39),(R u39 Z1987 39)⟩,(R u113 Z2933 113)⟩,⟨⟨Z501,Z4451,Z501,Z501⟩,⟨Z1430,Z5591,Z1430,Z1430⟩,⟨(R Z2236 u108 108),(R (R Z7399 u24 24) u80 80),(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3242⟩,⟨⟨(R u79 Z768 79),(R (R Z4758 u8 8) u72 72),(R u79 Z768 79),(R u79 Z768 79)⟩,⟨(R u93 Z1592 93),(R Z6328 u80 80),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2475,Z7534,Z2475,Z2475⟩,Z3596⟩,⟨⟨Z1105,(R (R Z4883 u8 8) u72 72),Z1105,Z1105⟩,⟨Z1815,(R (R Z6648 u44 44) u108 108),Z1815,Z1815⟩,⟨(R u113 Z2616 113),(R (R Z7690 u44 44) u108 108),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3877,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1119 u24 24),(R (R Z4897 u8 8) u72 72),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1822,Z6668,Z1822,Z1822⟩,⟨(R u56 Z2647 56),Z7700,(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨(R Z189 u72 72),Z4087,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1328,Z5128,Z1328,Z1328⟩,⟨(R u39 Z2000 39),Z6875,(R u39 Z2000 39),(R u39 Z2000 39)⟩,(R u62 Z2952 62)⟩,⟨⟨Z506,Z4470,Z506,Z506⟩,⟨(R u124 Z1443 124),Z5616,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u45 Z2297 45),(R Z7412 u80 80),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3263⟩,⟨⟨(R u79 (R Z776 u77 77) 79),(R (R Z4767 u8 8) u72 72),(R u79 (R Z776 u77 77) 79),(R u79 (R Z776 u77 77) 79)⟩,⟨(R Z1627 u24 24),(R Z6356 u24 24),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R (R Z2486 u80 80) u108 108),Z7552,(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,Z3617⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z3978 u8 8) u72 72),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1147,Z4954,Z1147,Z1147⟩,⟨Z1857,(R Z6782 u80 80),Z1857,Z1857⟩,⟨(R u62 Z2743 62),(R (R Z7734 u44 44) u108 108),(R u62 Z2743 62),(R u62 Z2743 62)⟩⟩,⟨⟨Z267,Z4143,Z267,Z267⟩,⟨Z1353,(R Z5351 u84 84),Z1353,Z1353⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),(R Z7127 u64 64),(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,(R Z3020 u60 60)⟩,⟨⟨Z547,Z4536,Z547,Z547⟩,⟨(R (R u29 Z1483 29) u61 61),(R Z5984 u24 24),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u109 Z2320 109),(R Z7439 u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3351⟩,⟨⟨Z908,(R (R Z4803 u8 8) u72 72),Z908,Z908⟩,⟨(R Z1656 u80 80),(R Z6452 u24 24),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u113 Z2519 113),Z7584,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3684⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4003 u8 8) u72 72),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1190,Z4984,Z1190,Z1190⟩,⟨Z1924,(R (R Z6811 u44 44) u108 108),Z1924,Z1924⟩,⟨(R u56 Z2792 56),(R (R Z7778 u44 44) u108 108),(R u56 Z2792 56),(R u56 Z2792 56)⟩⟩,⟨⟨(R (R Z321 u8 8) u15 15),(R Z4264 u84 84),(R (R Z321 u8 8) u15 15),(R (R Z321 u8 8) u15 15)⟩,⟨Z1384,Z5434,Z1384,Z1384⟩,⟨(R Z2158 u44 44),Z7224,(R Z2158 u44 44),(R Z2158 u44 44)⟩,(R u124 Z3082 124)⟩,⟨⟨Z577,Z4670,Z577,Z577⟩,⟨(R u62 (R u29 Z1504 29) 62),(R (R Z6076 u44 44) u108 108),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u109 Z2356 109),(R (R (R (R Z7473 u44 44) u64 64) u80 80) u108 108),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3495⟩,⟨⟨Z980,(R (R Z4827 u8 8) u72 72),Z980,Z980⟩,⟨Z1735,(R Z6532 u64 64),Z1735,Z1735⟩,⟨(R u113 Z2551 113),(R (R (R Z7636 u24 24) u44 44) u108 108),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4027 u8 8) u72 72),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u29 Z1266 29),(R Z5073 u84 84),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z1967,(R (R Z6841 u44 44) u108 108),Z1967,Z1967⟩,⟨(R u56 Z2846 56),(R (R Z7819 u44 44) u108 108),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z486,Z4420,Z486,Z486⟩,⟨Z1412,Z5527,Z1412,Z1412⟩,⟨(R Z2210 u44 44),(R (R (R Z7300 u44 44) u80 80) u108 108),(R Z2210 u44 44),(R Z2210 u44 44)⟩,(R (R u62 (R Z3179 u61 61) 62) u64 64)⟩,⟨⟨Z682,(R (R Z4742 u8 8) u72 72),Z682,Z682⟩,⟨(R u29 Z1555 29),Z6260,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2420 109),(R Z7509 u24 24),(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3566⟩,⟨⟨(R Z1015 u24 24),(R (R Z4852 u8 8) u72 72),(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨(R u39 Z1771 39),(R Z6600 u64 64),(R u39 Z1771 39),(R u39 Z1771 39)⟩,⟨(R u49 Z2590 49),(R (R (R Z7671 u24 24) u44 44) u108 108),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3881,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1125,Z4908,Z1125,Z1125⟩,⟨Z1830,(R Z6712 u64 64),Z1830,Z1830⟩,⟨(R (R Z2677 u84 84) u120 120),(R Z7711 u64 64),(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨(R (R Z193 u72 72) u84 84),Z4102,(R (R Z193 u72 72) u84 84),(R (R Z193 u72 72) u84 84)⟩,⟨Z1335,Z5141,Z1335,Z1335⟩,⟨Z2030,(R Z6947 u24 24),Z2030,Z2030⟩,(R Z2970 u60 60)⟩,⟨⟨Z510,Z4488,Z510,Z510⟩,⟨Z1451,Z5656,Z1451,Z1451⟩,⟨(R u45 Z2302 45),(R (R Z7422 u64 64) u80 80),(R u45 Z2302 45),(R u45 Z2302 45)⟩,(R u124 Z3309 124)⟩,⟨⟨Z796,(R (R (R Z4787 u8 8) u72 72) u84 84),Z796,Z796⟩,⟨(R (R Z1631 u24 24) u64 64),Z6384,(R (R Z1631 u24 24) u64 64),(R (R Z1631 u24 24) u64 64)⟩,⟨(R u113 Z2507 113),(R Z7563 u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z3988 u8 8) u72 72) u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1169 u24 24),Z4959,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R Z1866 u108 108),(R Z6788 u80 80),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u62 Z2752 62),(R Z7747 u64 64),(R u62 Z2752 62),(R u62 Z2752 62)⟩⟩,⟨⟨Z283,Z4152,Z283,Z283⟩,⟨Z1357,(R Z5373 u84 84),Z1357,Z1357⟩,⟨(R u45 Z2084 45),(R (R Z7181 u44 44) u108 108),(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R u124 Z3030 124)⟩,⟨⟨(R u79 Z555 79),Z4565,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u93 Z1488 93),Z6000,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 (R Z2328 u77 77) 109),(R (R (R Z7454 u44 44) u80 80) u108 108),(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,Z3427⟩,⟨⟨(R Z931 u84 84),(R (R Z4808 u8 8) u72 72),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z6468 u24 24) u44 44) u108 108),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2523 49),Z7601,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4008 u8 8) u72 72),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1197,Z4993,Z1197,Z1197⟩,⟨Z1943,(R Z6818 u24 24),Z1943,Z1943⟩,⟨(R u56 (R u39 Z2797 39) 56),Z7784,(R u56 (R u39 Z2797 39) 56),(R u56 (R u39 Z2797 39) 56)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4288 u84 84),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1394,Z5455,Z1394,Z1394⟩,⟨Z2179,Z7239,Z2179,Z2179⟩,(R u124 Z3089 124)⟩,⟨⟨(R Z591 u44 44),Z4691,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u29 Z1508 29),(R (R Z6144 u44 44) u108 108),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2362 109),(R Z7489 u24 24),(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3503⟩,⟨⟨(R Z986 u84 84),(R (R Z4832 u8 8) u72 72),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1750,(R (R Z6544 u44 44) u108 108),Z1750,Z1750⟩,⟨(R u113 Z2555 113),(R (R Z7642 u24 24) u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4032 u8 8) u72 72),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u93 Z1287 93),Z5088,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1973,Z6857,Z1973,Z1973⟩,⟨(R (R u56 (R Z2864 u24 24) 56) u64 64),(R (R (R Z7826 u44 44) u64 64) u108 108),(R (R u56 (R Z2864 u24 24) 56) u64 64),(R (R u56 (R Z2864 u24 24) 56) u64 64)⟩⟩,⟨⟨Z492,Z4427,Z492,Z492⟩,⟨Z1416,Z5554,Z1416,Z1416⟩,⟨(R Z2214 u44 44),Z7349,(R Z2214 u44 44),(R Z2214 u44 44)⟩,(R u62 (R Z3183 u61 61) 62)⟩,⟨⟨Z714,(R (R Z4750 u8 8) u72 72),Z714,Z714⟩,⟨(R u29 Z1568 29),(R Z6308 u80 80),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R (R Z2456 u44 44) u64 64),(R (R Z7515 u44 44) u108 108),(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,Z3575⟩,⟨⟨(R u93 Z1076 93),(R (R Z4862 u8 8) u72 72),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1799,Z6612,Z1799,Z1799⟩,⟨(R u113 Z2603 113),(R Z7675 u24 24),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3885,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1135,(R Z4940 u84 84),Z1135,Z1135⟩,⟨(R Z1840 u44 44),(R (R Z6757 u44 44) u108 108),(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u113 Z2708 113),(R (R Z7715 u44 44) u108 108),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z227 65),Z4120,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1343,(R Z5314 u84 84),Z1343,Z1343⟩,⟨(R u56 (R u39 Z2036 39) 56),(R Z6976 u24 24),(R u56 (R u39 Z2036 39) 56),(R u56 (R u39 Z2036 39) 56)⟩,(R u124 Z2987 124)⟩,⟨⟨(R Z533 u15 15),Z4511,(R Z533 u15 15),(R Z533 u15 15)⟩,⟨(R Z1460 u84 84),Z5671,(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R u45 Z2308 45),(R (R Z7428 u24 24) u80 80),(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3326⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z4792 u8 8) u72 72) u84 84),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1641,(R Z6404 u24 24),Z1641,Z1641⟩,⟨(R u113 Z2511 113),(R Z7572 u24 24),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3645⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z3994 u8 8) u72 72),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1173 u24 24),Z4967,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R Z1870 u108 108),(R (R Z6799 u44 44) u108 108),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R (R Z2781 u120 120) u126 126),(R (R Z7751 u44 44) u108 108),(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨Z293,Z4167,Z293,Z293⟩,⟨Z1362,(R Z5381 u84 84),Z1362,Z1362⟩,⟨(R u109 Z2121 109),(R Z7197 u80 80),(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R u124 Z3034 124)⟩,⟨⟨Z565,Z4594,Z565,Z565⟩,⟨(R u93 Z1493 93),Z6012,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u62 (R u45 Z2332 45) 62),(R Z7464 u80 80),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,Z3452⟩,⟨⟨Z936,(R (R Z4815 u8 8) u72 72),Z936,Z936⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6484 u24 24),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2527 49),(R (R Z7614 u44 44) u108 108),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3721⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4014 u8 8) u72 72),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1229,Z5011,Z1229,Z1229⟩,⟨Z1951,(R Z6824 u24 24),Z1951,Z1951⟩,⟨Z2831,(R (R Z7800 u44 44) u108 108),Z2831,Z2831⟩⟩,⟨⟨(R u65 Z447 65),(R Z4312 u84 84),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1402,Z5476,Z1402,Z1402⟩,⟨(R Z2184 u108 108),(R (R Z7258 u44 44) u108 108),(R Z2184 u108 108),(R Z2184 u108 108)⟩,(R u124 Z3100 124)⟩,⟨⟨Z605,(R (R Z4733 u8 8) u72 72),Z605,Z605⟩,⟨(R u93 Z1528 93),Z6172,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 (R u39 Z2384 39) 45),(R (R Z7494 u44 44) u108 108),(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,Z3528⟩,⟨⟨Z993,(R (R Z4839 u8 8) u72 72),Z993,Z993⟩,⟨Z1756,Z6560,Z1756,Z1756⟩,⟨Z2575,(R (R (R Z7660 u24 24) u44 44) u108 108),Z2575,Z2575⟩,Z3767⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4050,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1304,Z5096,Z1304,Z1304⟩,⟨(R u39 Z1978 39),(R (R Z6863 u44 44) u108 108),(R u39 Z1978 39),(R u39 Z1978 39)⟩,⟨(R u113 Z2921 113),(R Z7845 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z498,Z4447,Z498,Z498⟩,⟨Z1424,Z5580,Z1424,Z1424⟩,⟨Z2231,(R (R Z7377 u44 44) u108 108),Z2231,Z2231⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨(R (R Z721 u77 77) u80 80),(R (R Z4755 u8 8) u72 72),(R (R Z721 u77 77) u80 80),(R (R Z721 u77 77) u80 80)⟩,⟨(R u93 Z1583 93),(R Z6320 u80 80),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R (R Z2460 u44 44) u64 64),(R Z7521 u64 64),(R (R Z2460 u44 44) u64 64),(R (R Z2460 u44 44) u64 64)⟩,Z3585⟩,⟨⟨(R u93 Z1088 93),(R (R Z4870 u8 8) u72 72),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R Z1812 u103 103),(R (R Z6636 u44 44) u108 108),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2613 113),(R (R Z7684 u24 24) u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z3974 u8 8) u72 72),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1143,(R Z4946 u84 84),Z1143,Z1143⟩,⟨Z1850,Z6775,Z1850,Z1850⟩,⟨(R u113 Z2720 113),(R Z7722 u64 64),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z247,Z4132,Z247,Z247⟩,⟨Z1347,(R Z5340 u84 84),Z1347,Z1347⟩,⟨(R u56 Z2047 56),Z7013,(R u56 Z2047 56),(R u56 Z2047 56)⟩,Z2999⟩,⟨⟨(R u79 Z543 79),Z4528,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u29 Z1473 29),Z5801,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2315 109),(R Z7435 u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3335⟩,⟨⟨Z883,(R (R Z4799 u8 8) u72 72),Z883,Z883⟩,⟨Z1650,Z6428,Z1650,Z1650⟩,⟨(R u113 Z2515 113),Z7580,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z3998 u8 8) u72 72),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1181,Z4978,Z1181,Z1181⟩,⟨(R u109 Z1905 109),(R Z6805 u64 64),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R Z2785 u126 126),(R (R Z7769 u44 44) u108 108),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R Z297 u72 72),Z4172,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1380,Z5426,Z1380,Z1380⟩,⟨Z2144,(R (R Z7208 u44 44) u108 108),Z2144,Z2144⟩,Z3044⟩,⟨⟨Z570,Z4619,Z570,Z570⟩,⟨Z1500,Z6036,Z1500,Z1500⟩,⟨(R u45 Z2336 45),(R (R (R Z7469 u44 44) u80 80) u108 108),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3475⟩,⟨⟨Z958,(R (R Z4820 u8 8) u72 72),Z958,Z958⟩,⟨Z1712,(R (R Z6508 u44 44) u108 108),Z1712,Z1712⟩,⟨(R u49 Z2531 49),(R Z7622 u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3737⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4023 u8 8) u72 72),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R (R (R Z1252 u72 72) u84 84) u120 120),Z5023,(R (R (R Z1252 u72 72) u84 84) u120 120),(R (R (R Z1252 u72 72) u84 84) u120 120)⟩,⟨Z1961,Z6833,Z1961,Z1961⟩,⟨(R (R Z2837 u103 103) u120 120),Z7808,(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨Z471,Z4342,Z471,Z471⟩,⟨Z1408,Z5516,Z1408,Z1408⟩,⟨(R Z2188 u108 108),(R (R Z7273 u44 44) u108 108),(R Z2188 u108 108),(R Z2188 u108 108)⟩,(R u124 (R Z3104 u108 108) 124)⟩,⟨⟨(R (R Z616 u80 80) u108 108),(R (R Z4738 u8 8) u72 72),(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u93 Z1534 93),Z6200,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 (R u39 Z2396 39) 45),(R Z7501 u24 24),(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,Z3540⟩,⟨⟨Z1003,(R (R Z4844 u8 8) u72 72),Z1003,Z1003⟩,⟨Z1762,Z6584,Z1762,Z1762⟩,⟨(R u49 Z2579 49),(R (R (R Z7667 u24 24) u44 44) u108 108),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3787⟩⟩,⟨⟨⟨Z165,Z4070,Z165,Z165⟩,⟨Z1321,Z5114,Z1321,Z1321⟩,⟨(R u39 Z1989 39),(R (R Z6867 u44 44) u108 108),(R u39 Z1989 39),(R u39 Z1989 39)⟩,(R u113 Z2934 113)⟩,⟨⟨Z502,Z4452,Z502,Z502⟩,⟨(R Z1437 u60 60),Z5598,(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R Z2237 u108 108),(R Z7400 u80 80),(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3258⟩,⟨⟨(R (R u79 (R Z771 u77 77) 79) u80 80),(R (R Z4759 u8 8) u72 72),(R (R u79 (R Z771 u77 77) 79) u80 80),(R (R u79 (R Z771 u77 77) 79) u80 80)⟩,⟨(R u93 (R u79 Z1593 79) 93),(R Z6332 u80 80),(R u93 (R u79 Z1593 79) 93),(R u93 (R u79 Z1593 79) 93)⟩,⟨(R Z2482 u108 108),(R (R Z7539 u44 44) u108 108),(R Z2482 u108 108),(R Z2482 u108 108)⟩,Z3613⟩,⟨⟨Z1114,(R (R Z4884 u8 8) u72 72),Z1114,Z1114⟩,⟨(R Z1817 u103 103),(R (R (R Z6652 u44 44) u64 64) u108 108),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2617 113),(R Z7696 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3878,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1121 u24 24),(R Z4905 u84 84),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1824,Z6676,Z1824,Z1824⟩,⟨(R Z2652 u60 60),(R Z7704 u64 64),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z4094,(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z1329,Z5129,Z1329,Z1329⟩,⟨(R u39 Z2001 39),Z6912,(R u39 Z2001 39),(R u39 Z2001 39)⟩,(R u62 Z2953 62)⟩,⟨⟨Z507,Z4471,Z507,Z507⟩,⟨Z1445,Z5619,Z1445,Z1445⟩,⟨(R u45 Z2298 45),(R Z7415 u80 80),(R u45 Z2298 45),(R u45 Z2298 45)⟩,(R u124 Z3296 124)⟩,⟨⟨Z789,(R (R (R Z4784 u8 8) u72 72) u84 84),Z789,Z789⟩,⟨(R (R Z1628 u24 24) u64 64),Z6360,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R (R Z2487 u80 80) u108 108),(R Z7556 u64 64),(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,Z3618⟩⟩,⟨⟨⟨Z35,(R (R Z3979 u8 8) u72 72),Z35,Z35⟩,⟨Z1148,Z4955,Z1148,Z1148⟩,⟨Z1860,(R Z6785 u80 80),Z1860,Z1860⟩,⟨(R u62 (R u56 Z2748 56) 62),Z7735,(R u62 (R u56 Z2748 56) 62),(R u62 (R u56 Z2748 56) 62)⟩⟩,⟨⟨(R Z270 u8 8),Z4144,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1354,(R Z5353 u84 84),Z1354,Z1354⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R Z7130 u44 44) u108 108),(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,(R u124 Z3026 124)⟩,⟨⟨Z548,Z4551,Z548,Z548⟩,⟨(R u93 Z1484 93),Z5988,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2322 109),(R Z7440 u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3357⟩,⟨⟨Z926,(R (R Z4804 u8 8) u72 72),Z926,Z926⟩,⟨(R Z1657 u80 80),(R Z6456 u24 24),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u113 Z2520 113),(R Z7587 u64 64),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3688⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4004 u8 8) u72 72),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1193,Z4990,Z1193,Z1193⟩,⟨Z1936,Z6812,Z1936,Z1936⟩,⟨(R u56 (R u39 Z2793 39) 56),(R (R Z7779 u44 44) u108 108),(R u56 (R u39 Z2793 39) 56),(R u56 (R u39 Z2793 39) 56)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4268 u84 84),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1385,Z5436,Z1385,Z1385⟩,⟨(R Z2159 u44 44),(R Z7227 u24 24),(R Z2159 u44 44),(R Z2159 u44 44)⟩,(R u124 Z3083 124)⟩,⟨⟨Z579,Z4672,Z579,Z579⟩,⟨(R u29 Z1505 29),Z6080,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2357 109),(R (R Z7478 u64 64) u80 80),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3496⟩,⟨⟨(R Z983 u84 84),(R (R Z4828 u8 8) u72 72),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1736,Z6536,Z1736,Z1736⟩,⟨(R u113 Z2552 113),(R Z7637 u24 24),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4028 u8 8) u72 72),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u29 Z1267 29),(R Z5076 u84 84),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z1969,(R Z6847 u64 64),Z1969,Z1969⟩,⟨(R u56 Z2852 56),(R (R Z7821 u44 44) u108 108),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z488,Z4422,Z488,Z488⟩,⟨Z1413,Z5535,Z1413,Z1413⟩,⟨(R Z2211 u44 44),(R Z7308 u24 24),(R Z2211 u44 44),(R Z2211 u44 44)⟩,(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩,⟨⟨Z694,(R (R Z4744 u8 8) u72 72),Z694,Z694⟩,⟨(R u29 Z1557 29),(R (R Z6265 u44 44) u108 108),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 (R u79 Z2421 79) 109),(R Z7510 u24 24),(R u109 (R u79 Z2421 79) 109),(R u109 (R u79 Z2421 79) 109)⟩,Z3568⟩,⟨⟨Z1042,(R (R Z4853 u8 8) u72 72),Z1042,Z1042⟩,⟨(R u39 Z1782 39),(R (R Z6601 u44 44) u108 108),(R u39 Z1782 39),(R u39 Z1782 39)⟩,⟨(R u49 Z2591 49),(R (R (R (R Z7672 u24 24) u44 44) u64 64) u108 108),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3882,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1132,Z4911,Z1132,Z1132⟩,⟨Z1831,(R (R Z6741 u44 44) u108 108),Z1831,Z1831⟩,⟨Z2681,(R (R Z7712 u44 44) u108 108),Z2681,Z2681⟩⟩,⟨⟨(R u1 Z201 1),Z4103,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1336,Z5142,Z1336,Z1336⟩,⟨(R u39 Z2032 39),(R Z6959 u24 24),(R u39 Z2032 39),(R u39 Z2032 39)⟩,(R u124 Z2975 124)⟩,⟨⟨Z511,Z4492,Z511,Z511⟩,⟨(R u124 Z1452 124),Z5663,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u45 Z2303 45),(R (R Z7423 u24 24) u80 80),(R u45 Z2303 45),(R u45 Z2303 45)⟩,(R (R Z3314 u120 120) u126 126)⟩,⟨⟨(R (R Z798 u8 8) u15 15),(R (R (R Z4788 u8 8) u72 72) u84 84),(R (R Z798 u8 8) u15 15),(R (R Z798 u8 8) u15 15)⟩,⟨(R (R Z1632 u24 24) u64 64),Z6388,(R (R Z1632 u24 24) u64 64),(R (R Z1632 u24 24) u64 64)⟩,⟨(R u113 Z2508 113),(R Z7567 u24 24),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z3990 u8 8) u72 72),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1170 u24 24),Z4960,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1867,Z6793,Z1867,Z1867⟩,⟨(R u62 Z2754 62),(R (R Z7748 u44 44) u108 108),(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨Z290,Z4155,Z290,Z290⟩,⟨Z1358,(R Z5375 u84 84),Z1358,Z1358⟩,⟨(R u109 Z2110 109),(R Z7189 u80 80),(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R u124 Z3031 124)⟩,⟨⟨(R u79 Z556 79),Z4567,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u93 Z1489 93),(R (R Z6001 u44 44) u108 108),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2329,(R (R (R Z7461 u44 44) u80 80) u108 108),Z2329,Z2329⟩,Z3433⟩,⟨⟨(R Z932 u84 84),(R (R Z4812 u8 8) u72 72),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6472 u24 24),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2524 49),(R (R Z7605 u44 44) u108 108),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4011 u8 8) u72 72),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1198,Z4995,Z1198,Z1198⟩,⟨Z1945,(R Z6821 u24 24),Z1945,Z1945⟩,⟨(R u39 Z2804 39),(R (R Z7797 u44 44) u108 108),(R u39 Z2804 39),(R u39 Z2804 39)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4292 u84 84),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1395,Z5457,Z1395,Z1395⟩,⟨Z2180,Z7240,Z2180,Z2180⟩,(R u124 Z3091 124)⟩,⟨⟨Z593,Z4692,Z593,Z593⟩,⟨(R u62 (R u29 Z1509 29) 62),Z6148,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u109 Z2364 109),Z7490,(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3506⟩,⟨⟨Z988,(R (R Z4833 u8 8) u72 72),Z988,Z988⟩,⟨Z1752,Z6548,Z1752,Z1752⟩,⟨(R u113 Z2556 113),(R (R (R Z7645 u24 24) u44 44) u108 108),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4046 u8 8) u72 72),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u93 Z1292 93),Z5090,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1974,Z6858,Z1974,Z1974⟩,⟨(R (R u56 (R Z2865 u24 24) 56) u64 64),(R (R Z7828 u44 44) u108 108),(R (R u56 (R Z2865 u24 24) 56) u64 64),(R (R u56 (R Z2865 u24 24) 56) u64 64)⟩⟩,⟨⟨Z495,Z4434,Z495,Z495⟩,⟨Z1418,Z5558,Z1418,Z1418⟩,⟨Z2215,(R (R Z7355 u44 44) u108 108),Z2215,Z2215⟩,Z3211⟩,⟨⟨(R (R Z718 u77 77) u80 80),(R (R (R Z4752 u8 8) u72 72) u84 84),(R (R Z718 u77 77) u80 80),(R (R Z718 u77 77) u80 80)⟩,⟨(R u93 Z1580 93),(R Z6313 u80 80),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R Z2457 u44 44),Z7516,(R Z2457 u44 44),(R Z2457 u44 44)⟩,Z3577⟩,⟨⟨(R u93 Z1077 93),(R (R Z4863 u8 8) u72 72),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1800,Z6620,Z1800,Z1800⟩,⟨(R u113 Z2604 113),(R (R Z7677 u24 24) u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3847⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3886,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1137,(R Z4942 u84 84),Z1137,Z1137⟩,⟨Z1845,Z6759,Z1845,Z1845⟩,⟨(R u113 Z2713 113),(R (R Z7716 u44 44) u108 108),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4126 u84 84),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1344,(R Z5318 u84 84),Z1344,Z1344⟩,⟨(R u56 (R u39 Z2038 39) 56),(R Z6977 u24 24),(R u56 (R u39 Z2038 39) 56),(R u56 (R u39 Z2038 39) 56)⟩,(R u124 Z2988 124)⟩,⟨⟨(R u79 Z539 79),Z4512,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u29 Z1468 29),Z5716,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R (R u45 Z2312 45) u61 61),(R (R Z7429 u24 24) u80 80),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,Z3328⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R (R Z4793 u8 8) u72 72) u84 84),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1643,Z6408,Z1643,Z1643⟩,⟨(R u113 Z2512 113),(R Z7573 u24 24),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3651⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z3995 u8 8) u72 72),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1175,Z4968,Z1175,Z1175⟩,⟨Z1871,Z6800,Z1871,Z1871⟩,⟨(R (R Z2782 u120 120) u126 126),(R (R Z7752 u44 44) u108 108),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨(R Z294 u72 72),Z4168,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1368,(R Z5383 u84 84),Z1368,Z1368⟩,⟨(R u109 Z2122 109),(R Z7199 u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u124 Z3035 124)⟩,⟨⟨Z566,Z4596,Z566,Z566⟩,⟨(R u93 Z1495 93),Z6016,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2333 45),(R Z7465 u80 80),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3454⟩,⟨⟨Z941,(R (R Z4816 u8 8) u72 72),Z941,Z941⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z6489 u24 24) u64 64),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2528 49),(R (R Z7616 u44 44) u108 108),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3722⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4015 u8 8) u72 72),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z1248 u72 72) u84 84),Z5015,(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨Z1953,(R (R Z6828 u24 24) u64 64),Z1953,Z1953⟩,⟨(R (R Z2834 u103 103) u120 120),(R (R Z7801 u44 44) u108 108),(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨(R u65 Z452 65),Z4320,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1403,Z5480,Z1403,Z1403⟩,⟨(R Z2185 u108 108),Z7266,(R Z2185 u108 108),(R Z2185 u108 108)⟩,(R u124 (R Z3101 u108 108) 124)⟩,⟨⟨(R Z612 u80 80),(R (R (R Z4735 u8 8) u72 72) u84 84),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1529 93),Z6180,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2385 45),Z7495,(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3531⟩,⟨⟨Z997,(R (R Z4840 u8 8) u72 72),Z997,Z997⟩,⟨Z1759,(R (R Z6573 u44 44) u108 108),Z1759,Z1759⟩,⟨(R u49 Z2576 49),(R Z7661 u24 24),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3771⟩⟩,⟨⟨⟨Z141,(R Z4058 u84 84),Z141,Z141⟩,⟨Z1307,Z5101,Z1307,Z1307⟩,⟨(R u39 Z1983 39),(R (R Z6864 u44 44) u108 108),(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R u113 Z2927 113),(R Z7847 u64 64),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z499,Z4448,Z499,Z499⟩,⟨Z1425,Z5588,Z1425,Z1425⟩,⟨Z2232,(R (R (R Z7382 u44 44) u64 64) u108 108),Z2232,Z2232⟩,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨(R Z722 u77 77),(R (R Z4756 u8 8) u72 72),(R Z722 u77 77),(R Z722 u77 77)⟩,⟨(R u93 Z1590 93),(R (R (R Z6321 u44 44) u80 80) u108 108),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R (R Z2461 u44 44) u64 64),(R (R Z7532 u44 44) u108 108),(R (R Z2461 u44 44) u64 64),(R (R Z2461 u44 44) u64 64)⟩,Z3589⟩,⟨⟨Z1091,(R (R Z4871 u8 8) u72 72),Z1091,Z1091⟩,⟨(R Z1813 u103 103),(R (R Z6640 u44 44) u108 108),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2614 113),(R Z7685 u24 24),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z3975 u8 8) u72 72),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1144,(R Z4951 u84 84),Z1144,Z1144⟩,⟨Z1851,(R Z6779 u80 80),Z1851,Z1851⟩,⟨Z2731,(R Z7726 u64 64),Z2731,Z2731⟩⟩,⟨⟨Z255,Z4138,Z255,Z255⟩,⟨Z1348,(R Z5342 u84 84),Z1348,Z1348⟩,⟨Z2067,(R (R Z7020 u44 44) u108 108),Z2067,Z2067⟩,Z3012⟩,⟨⟨(R u79 Z544 79),Z4531,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u29 Z1474 29),(R (R Z5926 u44 44) u108 108),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2316 109),(R Z7436 u80 80),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3337⟩,⟨⟨Z894,(R (R Z4800 u8 8) u72 72),Z894,Z894⟩,⟨(R Z1653 u80 80),Z6432,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u113 Z2516 113),(R (R Z7581 u44 44) u108 108),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3677⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z3999 u8 8) u72 72),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1182,Z4980,Z1182,Z1182⟩,⟨(R u109 Z1906 109),(R Z6806 u24 24),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R (R Z2786 u120 120) u126 126),Z7772,(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩,⟨⟨(R Z299 u72 72),Z4187,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1381,Z5431,Z1381,Z1381⟩,⟨Z2146,Z7212,Z2146,Z2146⟩,Z3051⟩,⟨⟨Z571,Z4620,Z571,Z571⟩,⟨(R u29 Z1501 29),(R Z6056 u24 24),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u62 (R u45 Z2337 45) 62),(R (R (R Z7470 u44 44) u80 80) u108 108),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,Z3488⟩,⟨⟨Z959,(R (R Z4821 u8 8) u72 72),Z959,Z959⟩,⟨Z1723,Z6516,Z1723,Z1723⟩,⟨(R u49 Z2532 49),Z7624,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3738⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4024 u8 8) u72 72),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R (R (R Z1253 u72 72) u84 84) u120 120),Z5028,(R (R (R Z1253 u72 72) u84 84) u120 120),(R (R (R Z1253 u72 72) u84 84) u120 120)⟩,⟨Z1962,Z6834,Z1962,Z1962⟩,⟨(R (R Z2838 u103 103) u120 120),(R Z7811 u64 64),(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨Z472,Z4346,Z472,Z472⟩,⟨Z1409,Z5520,Z1409,Z1409⟩,⟨Z2189,(R (R Z7276 u44 44) u108 108),Z2189,Z2189⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R (R Z617 u80 80) u108 108),(R (R Z4739 u8 8) u72 72),(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R Z1552 u126 126),(R (R Z6208 u44 44) u108 108),(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u109 Z2409 109),(R (R (R Z7505 u24 24) u44 44) u108 108),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3543⟩,⟨⟨Z1004,(R (R Z4848 u8 8) u72 72),Z1004,Z1004⟩,⟨Z1763,Z6588,Z1763,Z1763⟩,⟨(R u49 Z2586 49),(R (R (R Z7668 u24 24) u44 44) u108 108),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3793⟩⟩,⟨⟨⟨Z176,Z4074,Z176,Z176⟩,⟨Z1322,Z5116,Z1322,Z1322⟩,⟨(R u39 Z1996 39),(R (R (R Z6868 u44 44) u64 64) u108 108),(R u39 Z1996 39),(R u39 Z1996 39)⟩,(R u113 Z2939 113)⟩,⟨⟨Z503,Z4466,Z503,Z503⟩,⟨(R Z1439 u60 60),Z5599,(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨(R Z2238 u108 108),(R (R (R Z7404 u44 44) u80 80) u108 108),(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3259⟩,⟨⟨(R (R u79 (R Z772 u77 77) 79) u80 80),(R (R Z4761 u8 8) u72 72),(R (R u79 (R Z772 u77 77) 79) u80 80),(R (R u79 (R Z772 u77 77) 79) u80 80)⟩,⟨(R u93 Z1594 93),(R Z6336 u80 80),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R (R Z2483 u80 80) u108 108),(R (R Z7546 u44 44) u108 108),(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,Z3614⟩,⟨⟨(R Z1116 u24 24),(R (R Z4888 u8 8) u72 72),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1818,Z6656,Z1818,Z1818⟩,⟨Z2626,Z7697,Z2626,Z2626⟩,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3879,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1122,Z4906,Z1122,Z1122⟩,⟨Z1825,Z6680,Z1825,Z1825⟩,⟨(R u124 Z2662 124),(R (R Z7705 u44 44) u108 108),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R Z191 u84 84),Z4098,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1330,Z5137,Z1330,Z1330⟩,⟨(R u39 Z2002 39),(R Z6936 u80 80),(R u39 Z2002 39),(R u39 Z2002 39)⟩,(R u62 Z2964 62)⟩,⟨⟨Z508,Z4479,Z508,Z508⟩,⟨(R u124 Z1446 124),Z5653,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u45 Z2299 45),(R (R (R Z7416 u44 44) u80 80) u108 108),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u124 Z3297 124)⟩,⟨⟨Z790,(R (R (R Z4785 u8 8) u72 72) u84 84),Z790,Z790⟩,⟨(R Z1629 u64 64),Z6368,(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R u49 Z2505 49),Z7558,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3619⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z3980 u8 8) u72 72),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1160,Z4956,Z1160,Z1160⟩,⟨Z1863,(R (R (R Z6786 u44 44) u80 80) u108 108),Z1863,Z1863⟩,⟨(R u62 (R u56 Z2749 56) 62),Z7738,(R u62 (R u56 Z2749 56) 62),(R u62 (R u56 Z2749 56) 62)⟩⟩,⟨⟨Z281,Z4147,Z281,Z281⟩,⟨Z1355,(R Z5354 u84 84),Z1355,Z1355⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R Z7152 u44 44) u108 108),(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,(R u124 Z3028 124)⟩,⟨⟨(R u79 Z550 79),Z4552,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u93 Z1485 93),Z5992,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2323 109),(R (R (R Z7446 u44 44) u80 80) u108 108),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3372⟩,⟨⟨Z927,(R (R Z4806 u8 8) u72 72),Z927,Z927⟩,⟨(R Z1658 u80 80),(R Z6460 u24 24),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u113 Z2521 113),(R (R Z7590 u44 44) u108 108),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4006 u8 8) u72 72),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1195,Z4991,Z1195,Z1195⟩,⟨Z1937,Z6813,Z1937,Z1937⟩,⟨(R u56 (R u39 Z2795 39) 56),(R (R Z7780 u44 44) u108 108),(R u56 (R u39 Z2795 39) 56),(R u56 (R u39 Z2795 39) 56)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4277 u84 84),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1386,Z5442,Z1386,Z1386⟩,⟨Z2170,(R Z7232 u24 24),Z2170,Z2170⟩,(R u124 Z3085 124)⟩,⟨⟨Z582,Z4675,Z582,Z582⟩,⟨(R u29 Z1506 29),Z6084,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2359 109),(R (R Z7482 u64 64) u80 80),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3498⟩,⟨⟨(R Z984 u84 84),(R (R Z4829 u8 8) u72 72),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1737,Z6540,Z1737,Z1737⟩,⟨(R u113 Z2553 113),(R Z7638 u24 24),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4030 u8 8) u72 72),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u93 Z1281 93),(R Z5078 u84 84),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1971,(R (R Z6849 u44 44) u108 108),Z1971,Z1971⟩,⟨(R (R u56 Z2861 56) u64 64),(R (R (R Z7822 u44 44) u64 64) u108 108),(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨Z489,Z4424,Z489,Z489⟩,⟨Z1414,Z5537,Z1414,Z1414⟩,⟨(R Z2212 u44 44),(R Z7320 u24 24),(R Z2212 u44 44),(R Z2212 u44 44)⟩,(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩,⟨⟨Z695,(R (R Z4745 u8 8) u72 72),Z695,Z695⟩,⟨(R u29 Z1564 29),(R (R Z6268 u44 44) u108 108),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 (R u79 Z2424 79) 109),(R (R Z7511 u24 24) u64 64),(R u109 (R u79 Z2424 79) 109),(R u109 (R u79 Z2424 79) 109)⟩,Z3572⟩,⟨⟨(R u29 Z1044 29),(R (R Z4854 u8 8) u72 72),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u39 Z1783 39),(R (R Z6604 u44 44) u108 108),(R u39 Z1783 39),(R u39 Z1783 39)⟩,⟨Z2600,(R Z7673 u24 24),Z2600,Z2600⟩,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3883,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1133,Z4915,Z1133,Z1133⟩,⟨Z1834,(R Z6749 u80 80),Z1834,Z1834⟩,⟨(R u49 Z2682 49),(R (R Z7713 u44 44) u108 108),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u65 Z221 65),Z4118,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1341,Z5147,Z1341,Z1341⟩,⟨(R u56 (R u39 Z2033 39) 56),(R Z6974 u24 24),(R u56 (R u39 Z2033 39) 56),(R u56 (R u39 Z2033 39) 56)⟩,(R u124 Z2976 124)⟩,⟨⟨Z512,Z4496,Z512,Z512⟩,⟨(R u124 Z1455 124),Z5666,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u45 Z2305 45),(R (R Z7426 u24 24) u80 80),(R u45 Z2305 45),(R u45 Z2305 45)⟩,Z3318⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z4789 u8 8) u72 72) u84 84),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1637,Z6392,Z1637,Z1637⟩,⟨(R u113 Z2509 113),(R Z7570 u24 24),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3639⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z3991 u8 8) u72 72),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1171 u24 24),Z4965,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R Z1868 u108 108),(R Z6794 u24 24),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2770,(R (R Z7749 u44 44) u108 108),Z2770,Z2770⟩⟩,⟨⟨Z291,Z4156,Z291,Z291⟩,⟨Z1359,(R Z5376 u84 84),Z1359,Z1359⟩,⟨(R u109 Z2115 109),(R Z7191 u80 80),(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R u124 Z3032 124)⟩,⟨⟨(R u79 Z557 79),Z4587,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u93 Z1490 93),(R (R Z6004 u44 44) u108 108),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2330 45),(R Z7462 u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3434⟩,⟨⟨(R Z933 u84 84),(R (R Z4813 u8 8) u72 72),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6476 u24 24),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2525 49),Z7606,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3718⟩⟩,⟨⟨⟨Z87,(R (R Z4012 u8 8) u72 72),Z87,Z87⟩,⟨Z1199,Z5001,Z1199,Z1199⟩,⟨Z1946,(R (R (R Z6822 u24 24) u44 44) u108 108),Z1946,Z1946⟩,⟨(R u39 Z2807 39),(R (R Z7798 u44 44) u108 108),(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4294 u84 84),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1396,Z5468,Z1396,Z1396⟩,⟨Z2182,(R (R Z7241 u44 44) u108 108),Z2182,Z2182⟩,(R u124 Z3093 124)⟩,⟨⟨Z594,Z4707,Z594,Z594⟩,⟨(R u62 (R u29 Z1510 29) 62),Z6152,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨Z2382,Z7491,Z2382,Z2382⟩,Z3509⟩,⟨⟨Z991,(R (R Z4837 u8 8) u72 72),Z991,Z991⟩,⟨Z1753,Z6552,Z1753,Z1753⟩,⟨(R u113 Z2557 113),(R Z7652 u24 24),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4047 u8 8) u72 72),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u93 Z1293 93),Z5092,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1975,Z6859,Z1975,Z1975⟩,⟨(R (R u56 (R Z2866 u24 24) 56) u64 64),(R (R (R Z7829 u44 44) u64 64) u108 108),(R (R u56 (R Z2866 u24 24) 56) u64 64),(R (R u56 (R Z2866 u24 24) 56) u64 64)⟩⟩,⟨⟨Z496,Z4436,Z496,Z496⟩,⟨Z1419,Z5571,Z1419,Z1419⟩,⟨Z2229,(R (R Z7363 u44 44) u108 108),Z2229,Z2229⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨(R (R Z719 u77 77) u80 80),(R (R Z4753 u8 8) u72 72),(R (R Z719 u77 77) u80 80),(R (R Z719 u77 77) u80 80)⟩,⟨(R u93 Z1581 93),(R Z6316 u80 80),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R (R Z2458 u44 44) u64 64),Z7517,(R (R Z2458 u44 44) u64 64),(R (R Z2458 u44 44) u64 64)⟩,Z3581⟩,⟨⟨(R u93 Z1082 93),(R (R Z4867 u8 8) u72 72),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1801,(R (R Z6629 u44 44) u108 108),Z1801,Z1801⟩,⟨(R u113 Z2605 113),(R Z7678 u24 24),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3848⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3950,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1140,(R Z4943 u84 84),Z1140,Z1140⟩,⟨Z1847,Z6761,Z1847,Z1847⟩,⟨(R u113 Z2714 113),(R (R (R Z7717 u44 44) u64 64) u108 108),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4128 u84 84),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1345,(R Z5320 u84 84),Z1345,Z1345⟩,⟨(R u56 Z2042 56),(R (R Z7002 u44 44) u108 108),(R u56 Z2042 56),(R u56 Z2042 56)⟩,Z2992⟩,⟨⟨Z541,Z4513,Z541,Z541⟩,⟨(R u29 Z1470 29),Z5737,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2313 109),(R (R Z7430 u24 24) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3331⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z4794 u8 8) u72 72) u84 84),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1645,Z6416,Z1645,Z1645⟩,⟨(R u113 Z2513 113),(R Z7575 u24 24),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3656⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z3996 u8 8) u72 72),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1177,Z4969,Z1177,Z1177⟩,⟨(R u45 (R u39 Z1873 39) 45),Z6801,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R Z2783 u120 120),(R (R (R Z7753 u44 44) u64 64) u108 108),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R Z295 u72 72),Z4170,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1369,(R Z5389 u84 84),Z1369,Z1369⟩,⟨Z2133,(R (R Z7201 u64 64) u80 80),Z2133,Z2133⟩,Z3038⟩,⟨⟨Z567,Z4600,Z567,Z567⟩,⟨(R u93 Z1497 93),Z6020,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2334 45),(R (R Z7467 u64 64) u80 80),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3456⟩,⟨⟨Z943,(R (R Z4817 u8 8) u72 72),Z943,Z943⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6497,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2529 49),(R (R (R Z7617 u44 44) u64 64) u108 108),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4016 u8 8) u72 72),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R (R Z1250 u72 72) u84 84) u120 120),Z5020,(R (R (R Z1250 u72 72) u84 84) u120 120),(R (R (R Z1250 u72 72) u84 84) u120 120)⟩,⟨Z1954,Z6831,Z1954,Z1954⟩,⟨(R Z2835 u120 120),(R (R (R Z7802 u44 44) u64 64) u108 108),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R Z455 u77 77),Z4322,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1406,Z5493,Z1406,Z1406⟩,⟨(R Z2186 u108 108),Z7269,(R Z2186 u108 108),(R Z2186 u108 108)⟩,(R u124 (R Z3102 u108 108) 124)⟩,⟨⟨(R (R Z613 u80 80) u108 108),(R (R Z4736 u8 8) u72 72),(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u93 Z1531 93),(R Z6185 u24 24),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 (R u39 Z2393 39) 45),Z7496,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,Z3536⟩,⟨⟨Z998,(R (R Z4842 u8 8) u72 72),Z998,Z998⟩,⟨Z1760,(R (R Z6576 u44 44) u108 108),Z1760,Z1760⟩,⟨(R u49 Z2577 49),(R Z7662 u24 24),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3773⟩⟩,⟨⟨⟨Z161,Z4062,Z161,Z161⟩,⟨Z1316,Z5106,Z1316,Z1316⟩,⟨(R u39 Z1984 39),(R (R Z6865 u44 44) u108 108),(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u113 Z2928 113),(R Z7850 u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z500,Z4450,Z500,Z500⟩,⟨Z1427,Z5589,Z1427,Z1427⟩,⟨Z2235,(R Z7398 u80 80),Z2235,Z2235⟩,(R Z3237 u61 61)⟩,⟨⟨(R u79 Z767 79),(R (R Z4757 u8 8) u72 72),(R u79 Z767 79),(R u79 Z767 79)⟩,⟨(R u93 (R u79 Z1591 79) 93),(R (R (R Z6324 u44 44) u80 80) u108 108),(R u93 (R u79 Z1591 79) 93),(R u93 (R u79 Z1591 79) 93)⟩,⟨Z2469,Z7533,Z2469,Z2469⟩,Z3591⟩,⟨⟨Z1095,(R (R Z4875 u8 8) u72 72),Z1095,Z1095⟩,⟨(R Z1814 u103 103),(R (R Z6644 u44 44) u108 108),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2615 113),Z7688,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z3976 u8 8) u72 72),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1145,Z4952,Z1145,Z1145⟩,⟨Z1854,(R Z6780 u80 80),Z1854,Z1854⟩,⟨Z2734,(R Z7729 u64 64),Z2734,Z2734⟩⟩,⟨⟨Z256,Z4139,Z256,Z256⟩,⟨Z1349,(R Z5343 u84 84),Z1349,Z1349⟩,⟨(R (R Z2077 u103 103) u120 120),(R Z7030 u64 64),(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,Z3016⟩,⟨⟨(R u79 Z545 79),Z4532,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u29 Z1475 29),Z5956,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2318 109),(R (R (R Z7437 u44 44) u80 80) u108 108),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3339⟩,⟨⟨Z906,(R (R Z4801 u8 8) u72 72),Z906,Z906⟩,⟨Z1654,Z6436,Z1654,Z1654⟩,⟨(R u113 Z2517 113),Z7582,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3680⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4000 u8 8) u72 72),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1184,Z4981,Z1184,Z1184⟩,⟨(R u109 Z1917 109),Z6807,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2787,(R (R Z7776 u44 44) u108 108),Z2787,Z2787⟩⟩,⟨⟨Z300,Z4188,Z300,Z300⟩,⟨Z1382,Z5432,Z1382,Z1382⟩,⟨Z2156,(R Z7215 u24 24),Z2156,Z2156⟩,(R u124 Z3079 124)⟩,⟨⟨Z573,Z4652,Z573,Z573⟩,⟨(R u29 Z1502 29),Z6068,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2338 45),(R (R (R Z7471 u44 44) u80 80) u108 108),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3489⟩,⟨⟨Z960,(R (R Z4825 u8 8) u72 72),Z960,Z960⟩,⟨Z1729,Z6520,Z1729,Z1729⟩,⟨(R u113 Z2549 113),(R Z7626 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3739⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4025 u8 8) u72 72),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1254,Z5041,Z1254,Z1254⟩,⟨Z1963,Z6835,Z1963,Z1963⟩,⟨(R u56 Z2841 56),(R Z7814 u64 64),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z475,Z4350,Z475,Z475⟩,⟨Z1410,Z5521,Z1410,Z1410⟩,⟨Z2203,(R Z7286 u64 64),Z2203,Z2203⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4740 u8 8) u72 72),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1553,Z6224,Z1553,Z1553⟩,⟨(R u109 Z2411 109),(R Z7506 u24 24),(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3563⟩,⟨⟨Z1005,(R (R Z4849 u8 8) u72 72),Z1005,Z1005⟩,⟨Z1765,Z6592,Z1765,Z1765⟩,⟨(R u49 Z2587 49),(R (R (R Z7669 u24 24) u44 44) u108 108),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3794⟩⟩,⟨⟨⟨Z182,Z4078,Z182,Z182⟩,⟨Z1323,Z5118,Z1323,Z1323⟩,⟨(R u39 Z1998 39),Z6869,(R u39 Z1998 39),(R u39 Z1998 39)⟩,Z2942⟩,⟨⟨Z504,Z4467,Z504,Z504⟩,⟨Z1440,Z5602,Z1440,Z1440⟩,⟨(R Z2239 u108 108),(R Z7405 u80 80),(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3260⟩,⟨⟨(R (R u79 (R Z773 u77 77) 79) u80 80),(R (R Z4762 u8 8) u72 72),(R (R u79 (R Z773 u77 77) 79) u80 80),(R (R u79 (R Z773 u77 77) 79) u80 80)⟩,⟨(R u93 (R u79 Z1595 79) 93),(R (R Z6348 u64 64) u80 80),(R u93 (R u79 Z1595 79) 93),(R u93 (R u79 Z1595 79) 93)⟩,⟨(R (R Z2484 u80 80) u108 108),(R (R Z7550 u44 44) u108 108),(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,Z3615⟩,⟨⟨(R Z1117 u24 24),(R (R Z4889 u8 8) u72 72),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1819,Z6660,Z1819,Z1819⟩,⟨Z2628,(R (R Z7698 u44 44) u108 108),Z2628,Z2628⟩,Z3875⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30712 ok30712)
