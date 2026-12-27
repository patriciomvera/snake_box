import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1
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
private def s34871 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277173) (lf 101166881636408) (lf 57349)) (node (lf 97318524510375) (lf 94564442800144) (lf 97318524510375) (lf 97318524510375)) (node (lf 62128917192777) (lf 1135006070600597556) (lf 62128917192777) (lf 62128917192777)) (node (lf 9445818464107210014928) (lf 138002668650576) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 1188989884648439812) (lf 94563100622883) (lf 1153035866970128452) (lf 1188989884648439812)) (node (lf 135802102669463) (lf 136353669611536) (lf 135802102669463) (lf 135802102669463)) (node (lf 1827037) (lf 16643784768) (lf 1827037) (lf 1827037)) (node (lf 136905775554745) (lf 9076861008551869251592) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 12282159251) (lf 963877534855512118) (lf 12282159251) (lf 12282159251)) (node (lf 8523341871) (lf 1080958476085723180) (lf 8523341871) (lf 8523341871)) (node (lf 15638241445) (lf 1135024762298269782) (lf 15638241445) (lf 15638241445)) (node (lf 3326217) (lf 891802890870751252) (lf 3326217) (lf 3326217))) (node (node (lf 11879637129) (lf 6443073603) (lf 11879637129) (lf 11879637129)) (node (lf 48933166948361) (lf 1117009267498057774) (lf 48933166948361) (lf 48933166948361)) (node (lf 62129722662989) (lf 140754333909014) (lf 62129722662989) (lf 62129722662989)) (node (lf 3293509) (lf 828759099465728036) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1597575) (lf 3383707) (lf 140750777352262) (lf 1597575)) (node (lf 8781505959783715618958) (lf 95665967710224) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1744981) (lf 900819989488533558) (lf 1744981) (lf 1744981)) (node (lf 68727329415221) (lf 1130534364192292972) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 13624270987) (lf 819750794189783086) (lf 1071965570348023878) (lf 13624270987)) (node (lf 171528109367348) (lf 16644030480) (lf 171528109367348) (lf 171528109367348)) (node (lf 8389369941) (lf 1117009269242888264) (lf 8389369941) (lf 8389369941)) (node (lf 1040507) (lf 6051207674188580175886) (lf 1040507) (lf 1040507))) (node (node (lf 157234323701774) (lf 109964249595968) (lf 157234323701774) (lf 157234323701774)) (node (lf 1630403) (lf 1135001672419639340) (lf 1630403) (lf 1630403)) (node (lf 7986798663) (lf 1130511267736879112) (lf 7986798663) (lf 7986798663)) (node (lf 3408159) (lf 140750642249748) (lf 3408159) (lf 3408159))) (node (node (lf 1044936280432230564) (lf 116554675683395) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 128106595131529) (lf 136351119818798) (lf 128106595131529) (lf 128106595131529)) (node (lf 1135039063399416036) (lf 1130511269750145062) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3244369) (lf 9076689887159191650340) (lf 3244369) (lf 3244369)))) (node (node (node (lf 11074084997) (lf 109955995164688) (lf 7674728341350577111096) (lf 11074084997)) (node (lf 8929043885775664726162) (lf 963870381587218448) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 65426915254343) (lf 100064014630966) (lf 65426915254343) (lf 65426915254343)) (node (lf 136905641074869) (lf 1153011673687425032) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 3154239499) (lf 136351120121902) (lf 1062977062656868440) (lf 3154239499)) (node (lf 1564861) (lf 7379508371979579588652) (lf 1564861) (lf 1564861)) (node (lf 843843) (lf 117654187327564) (lf 843843) (lf 843843)) (node (lf 9445872513900345000124) (lf 747675609374965774) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 55528894341157) (lf 16643522595) (lf 55528894341157) (lf 55528894341157)) (node (lf 954873085387358340) (lf 819750793988456494) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1621357445551800420) (lf 1130493675953225742) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3195179) (lf 140753863868436) (lf 3195179) (lf 3195179))) (node (node (lf 1417261) (lf 117656200593475) (lf 1417261) (lf 1417261)) (node (lf 100344827939109294114947140) (lf 98962489475124) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 132507192058031) (lf 138004548419692) (lf 132507192058031) (lf 132507192058031)) (node (lf 3490139) (lf 891809494383247398) (lf 3490139) (lf 3490139)))) (node (node (node (lf 4765048839) (lf 131948912074768) (lf 1153049060304551992) (lf 4765048839)) (node (lf 1098981675520925874) (lf 954873077803057168) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 999917328870719638) (lf 131948912148544) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 69826975031351) (lf 1153029265873731592) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 14161207443) (lf 107214464090164) (lf 14161207443) (lf 14161207443)) (node (lf 8389107757) (lf 9297978762848117375020) (lf 8389107757) (lf 8389107757)) (node (lf 1990819) (lf 136353669709908) (lf 1990819) (lf 1990819)) (node (lf 3219847) (lf 882783598196326414) (lf 3219847) (lf 3219847))) (node (node (lf 10847144907794593103878) (lf 1080973872671359048) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 8486466154191170060422) (lf 136351119310894) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 136905372803273) (lf 138004682096660) (lf 136905372803273) (lf 136905372803273)) (node (lf 3277113) (lf 1153029266813255702) (lf 3277113) (lf 3277113))) (node (node (lf 130304812916909) (lf 131949851967555) (lf 130304812916909) (lf 130304812916909)) (node (lf 14966907023) (lf 136351522062388) (lf 14966907023) (lf 14966907023)) (node (lf 132507192107185) (lf 1130517868833275972) (lf 132507192107185) (lf 132507192107185)) (node (lf 3211625) (lf 9002902911963730853926) (lf 3211625) (lf 3211625))))) (node (node (node (node (lf 286727) (lf 3309943) (lf 1107986675215024184) (lf 286727)) (node (lf 131403519221927) (lf 94566456066064) (lf 131403519221927) (lf 131403519221927)) (node (lf 12396716473473078755400) (lf 963870381587300406) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 9445818463007429755056) (lf 140754334384208) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 13490004103) (lf 94564442988588) (lf 1107993268392230980) (lf 13490004103)) (node (lf 135802505322663) (lf 1080981565829988368) (lf 135802505322663) (lf 135802505322663)) (node (lf 1827027) (lf 1135039055815114816) (lf 1827027) (lf 1827027)) (node (lf 141303956283625) (lf 1153022669072302092) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 14429905047) (lf 107214598307894) (lf 14429905047) (lf 14429905047)) (node (lf 1441187619047702584) (lf 954857685445673004) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 16443547845) (lf 138555109113952) (lf 16443547845) (lf 16443547845)) (node (lf 3326223) (lf 936839987327189012) (lf 3326223) (lf 3326223))) (node (node (lf 15637733513) (lf 131948912148547) (lf 15637733513) (lf 15637733513)) (node (lf 57729796874249) (lf 8855401021365870575662) (lf 57729796874249) (lf 57729796874249)) (node (lf 62129722466349) (lf 1130511269615927332) (lf 62129722466349) (lf 62129722466349)) (node (lf 3260743) (lf 1062946280089419812) (lf 3260743) (lf 3260743)))) (node (node (node (lf 7158066364012550996100) (lf 3539327) (lf 1098992670099800144) (lf 7158066364012550996100)) (node (lf 16174686383) (lf 98961147199504) (lf 16174686383) (lf 16174686383)) (node (lf 64327403610133) (lf 136351656280118) (lf 64327403610133) (lf 64327403610133)) (node (lf 13724904574675183108148) (lf 1130537662861443182) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 42332338626571) (lf 900815587817930787) (lf 8781695123058330501190) (lf 42332338626571)) (node (lf 1515703) (lf 783720897457799212) (lf 1515703) (lf 1515703)) (node (lf 2072797) (lf 1135017065582428232) (lf 2072797) (lf 2072797)) (node (lf 2072701) (lf 7305586271203111387150) (lf 2072701) (lf 2072701))) (node (node (lf 157234323701774) (lf 13086851136) (lf 157234323701774) (lf 157234323701774)) (node (lf 46734412161093) (lf 1135043457082949676) (lf 46734412161093) (lf 46734412161093)) (node (lf 16577798375) (lf 137997836812296) (lf 16577798375) (lf 16577798375)) (node (lf 3522847) (lf 1071965570347876372) (lf 3522847) (lf 3522847))) (node (node (lf 1044936280432214152) (lf 136353670520916) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 1044949476249747592) (lf 819754093328646196) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 1135037413930598572) (lf 1130531060959739942) (lf 1135037413930598572) (lf 1135037413930598572)) (node (lf 3359063) (lf 8707800041680603316260) (lf 3359063) (lf 3359063)))) (node (node (node (lf 13221798021) (lf 5100822544) (lf 891813887195267128) (lf 13221798021)) (node (lf 31339638464533) (lf 1135007169977434128) (lf 31339638464533) (lf 31339638464533)) (node (lf 65426781003799) (lf 1135043457754038326) (lf 65426781003799) (lf 65426781003799)) (node (lf 134705544077493) (lf 882802293115224072) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 11745222791) (lf 107214061682734) (lf 9076861061328427384936) (lf 11745222791)) (node (lf 1564851) (lf 8855247897879028072492) (lf 1564851) (lf 1564851)) (node (lf 1925349) (lf 117656200593484) (lf 1925349) (lf 1925349)) (node (lf 1720444884832075838) (lf 882802293517877262) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 10773348927598900822020) (lf 138549404860480) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1630279) (lf 7896026214343152943150) (lf 1630279) (lf 1630279)) (node (lf 1621357445551784008) (lf 1130533258372415502) (lf 1621357445551784008) (lf 1621357445551784008)) (node (lf 3375405) (lf 7305658333195195957270) (lf 3375405) (lf 3375405))) (node (node (lf 11068532865973856059428) (lf 131954482479200) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 100344827939107644646129676) (lf 98964502741044) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1080995317913796782) (lf 17181925552) (lf 1080995317913796782) (lf 1080995317913796782)) (node (lf 3408225) (lf 140749300875302) (lf 3408225) (lf 3408225)))) (node (node (node (lf 13355786375) (lf 16644595728) (lf 7674737355146901635140) (lf 13355786375)) (node (lf 1499191) (lf 136352864206864) (lf 1499191) (lf 1499191)) (node (lf 9076798001593970114710) (lf 963886874261880896) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 136905775440087) (lf 8707754990291166740488) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 1243022085866012676) (lf 136352529547316) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 1548461) (lf 954857684640202796) (lf 1548461) (lf 1548461)) (node (lf 7852597349) (lf 1080980467258097748) (lf 7852597349) (lf 7852597349)) (node (lf 3318163) (lf 891790797451083790) (lf 3318163) (lf 3318163))) (node (node (lf 15503581351) (lf 1135017068199903304) (lf 15503581351) (lf 15503581351)) (node (lf 57729259987013) (lf 900815589428756526) (lf 57729259987013) (lf 57729259987013)) (node (lf 9150666052579048063176) (lf 1130493676490096662) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3506491) (lf 8707754997987748134934) (lf 3506491) (lf 3506491))) (node (node (lf 6936768500368374268044) (lf 16644030531) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 999913480043151502) (lf 963869282746941492) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 141303419363505) (lf 1130534361507938372) (lf 141303419363505) (lf 141303419363505)) (node (lf 3244397) (lf 8707800042780114944038) (lf 3244397) (lf 3244397))))) (node (node (node (node (lf 1106053) (lf 3219847) (lf 107763951403076) (lf 1106053)) (node (lf 96218744414351) (lf 900815587817930768) (lf 96218744414351) (lf 96218744414351)) (node (lf 5839167571) (lf 1135007169977516086) (lf 5839167571) (lf 5839167571)) (node (lf 16577896691) (lf 138005084799064) (lf 16577896691) (lf 16577896691))) (node (node (lf 1646729) (lf 136352529481772) (lf 1153051260133146692) (lf 1646729)) (node (lf 9076653869361651925142) (lf 131948912312336) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 2056403) (lf 138546921832512) (lf 2056403) (lf 2056403)) (node (lf 1153058410315284712) (lf 1044912086343942156) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 1515671) (lf 136351656099875) (lf 1515671) (lf 1515671)) (node (lf 175926223028280) (lf 954857687458938924) (lf 175926223028280) (lf 175926223028280)) (node (lf 1892455) (lf 136355549003888) (lf 1892455) (lf 1892455)) (node (lf 3178773) (lf 11811880980) (lf 3178773) (lf 3178773))) (node (node (lf 12416491657) (lf 138549404860492) (lf 12416491657) (lf 12416491657)) (node (lf 114912455614661) (lf 1080959575597514798) (lf 114912455614661) (lf 114912455614661)) (node (lf 110016382146554406048989228) (lf 1130531060825522212) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3195211) (lf 7305793448880598712356) (lf 3195211) (lf 3195211)))) (node (node (node (lf 2483101701) (lf 95660598910992) (lf 17181311064) (lf 2483101701)) (node (lf 3691421747) (lf 1080962874132037648) (lf 3691421747) (lf 3691421747)) (node (lf 102762974726248130400632852) (lf 9298113876334496874550) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 139104664576213) (lf 140754334679156) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 9887652990688889487364) (lf 107214061273134) (lf 9076870049835984470086) (lf 9887652990688889487364)) (node (lf 16711622837) (lf 7895990184446622285868) (lf 16711622837) (lf 16711622837)) (node (lf 1585320401323098192) (lf 1135043458961997896) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 14020088513050675216444) (lf 792723703900438542) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 352291) (lf 117658683621440) (lf 352291) (lf 352291)) (node (lf 97926681115943860034904130) (lf 810743595539005486) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 16040911047) (lf 1130537656016338952) (lf 16040911047) (lf 16040911047)) (node (lf 3309861) (lf 1044949469739221012) (lf 3309861) (lf 3309861))) (node (node (lf 7181017131) (lf 117654187327523) (lf 7181017131) (lf 7181017131)) (node (lf 5167996939) (lf 8855256909476329340980) (lf 5167996939) (lf 5167996939)) (node (lf 69826572574823) (lf 1130538757541249062) (lf 69826572574823) (lf 69826572574823)) (node (lf 3211609) (lf 1153035864822644772) (lf 3211609) (lf 3211609)))) (node (node (node (lf 1543577607) (lf 117653515821072) (lf 1153030368606601272) (lf 1543577607)) (node (lf 64324987297813) (lf 116553870213136) (lf 64324987297813) (lf 64324987297813)) (node (lf 12618104419557713788950) (lf 963880277192015936) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 9150688575524852891828) (lf 7305739390291907379208) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 44531361882121) (lf 900818892459933748) (lf 1153056760375722092) (lf 44531361882121)) (node (lf 2056371) (lf 819749694476828716) (lf 2056371) (lf 2056371)) (node (lf 1925351) (lf 8456503372) (lf 1925351) (lf 1925351)) (node (lf 141304157634800) (lf 1044931880103510030) (lf 141304157634800) (lf 141304157634800))) (node (node (lf 15369347237) (lf 8456265792) (lf 15369347237) (lf 15369347237)) (node (lf 12027736550504384708614) (lf 9297978763947629002798) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 136904835915977) (lf 16845766676) (lf 136904835915977) (lf 136904835915977)) (node (lf 3457327) (lf 936845489583292438) (lf 3457327) (lf 3457327))) (node (node (lf 11068532865973856010252) (lf 16644595808) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 14966988999) (lf 900818887963639860) (lf 14966988999) (lf 14966988999)) (node (lf 62129856913489) (lf 138001058037816) (lf 62129856913489) (lf 62129856913489)) (node (lf 3539297) (lf 7305793449980110340134) (lf 3539297) (lf 3539297)))) (node (node (node (lf 11208417415) (lf 10939777040) (lf 8781541999571487998020) (lf 11208417415)) (node (lf 65424767508519) (lf 117653516156944) (lf 65424767508519) (lf 65424767508519)) (node (lf 53332287332425) (lf 1135023662652096576) (lf 53332287332425) (lf 53332287332425)) (node (lf 1117028513516142806) (lf 936823495189987336) (lf 1117028513516142806) (lf 1117028513516142806))) (node (node (lf 1243039680132456452) (lf 100059853537315) (lf 1243039680132456452) (lf 1243039680132456452)) (node (lf 4362592311) (lf 136350985093164) (lf 4362592311) (lf 4362592311)) (node (lf 7315693637) (lf 1080981565830070358) (lf 7315693637) (lf 7315693637)) (node (lf 3449251) (lf 9076689875064563744782) (lf 3449251) (lf 3449251))) (node (node (lf 100617059360903) (lf 116559171977292) (lf 100617059360903) (lf 100617059360903)) (node (lf 44535120453641) (lf 963865983540887598) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040960235) (lf 1130511268676403222) (lf 16040960235) (lf 16040960235)) (node (lf 3408193) (lf 8781587010278994346006) (lf 3408193) (lf 3408193))) (node (node (lf 8707709974640019669132) (lf 783720896249823248) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1071978770662473870) (lf 1080962874132398132) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 132507057856689) (lf 1130517868967493702) (lf 132507057856689) (lf 132507057856689)) (node (lf 3285391) (lf 1153035864956862502) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1597573) (lf 3473789) (lf 108863463030854) (lf 1597573)) (node (lf 7010555477762724118670) (lf 95663954444304) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 16309215443) (lf 900819987475267638) (lf 16309215443) (lf 16309215443)) (node (lf 16577880243) (lf 1130534363923857512) (lf 16577880243) (lf 16577880243))) (node (node (lf 9597722763) (lf 107213927465004) (lf 8781587036667273412678) (lf 9597722763)) (node (lf 1515577) (lf 136355548889104) (lf 1515577) (lf 1515577)) (node (lf 6510321749) (lf 1135017065582264392) (lf 6510321749) (lf 6510321749)) (node (lf 1153058410315186360) (lf 96766552866830) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 1548429) (lf 1135007172595253302) (lf 1548429) (lf 1548429)) (node (lf 581699) (lf 9298122878036193493036) (lf 581699) (lf 581699)) (node (lf 7047274535) (lf 1130493675550572552) (lf 7047274535) (lf 7047274535)) (node (lf 3162391) (lf 140749836845076) (lf 3162391) (lf 3162391))) (node (node (lf 15637881009) (lf 8456339523) (lf 15637881009) (lf 15637881009)) (node (lf 114912455614601) (lf 1117024660661076014) (lf 114912455614601) (lf 114912455614601)) (node (lf 139104396091621) (lf 1130538757407031332) (lf 139104396091621) (lf 139104396091621)) (node (lf 3391821) (lf 7674737337554715590692) (lf 3391821) (lf 3391821)))) (node (node (node (lf 2483200005) (lf 4295254032) (lf 140753461706862) (lf 2483200005)) (node (lf 16308936883) (lf 100059853537296) (lf 16308936883) (lf 16308936883)) (node (lf 120960574963908) (lf 963870384271835190) (lf 120960574963908) (lf 120960574963908)) (node (lf 139104933028053) (lf 1153003977105915912) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1171471) (lf 95663954616366) (lf 8781695128555888640080) (lf 1171471)) (node (lf 499755) (lf 9297942734051098345516) (lf 499755) (lf 499755)) (node (lf 843877) (lf 1080980466318344268) (lf 843877) (lf 843877)) (node (lf 141304224719069) (lf 792724803412082702) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1400995) (lf 6442999872) (lf 1400995) (lf 1400995)) (node (lf 125908377215173) (lf 8855247898978539700270) (lf 125908377215173) (lf 125908377215173)) (node (lf 15503777959) (lf 1130494775330652172) (lf 15503777959) (lf 15503777959)) (node (lf 3227943) (lf 140751447654420) (lf 3227943) (lf 3227943))) (node (node (lf 15772000427) (lf 1080981571400237142) (lf 15772000427) (lf 15772000427)) (node (lf 59928551710789) (lf 900818886352961588) (lf 59928551710789) (lf 59928551710789)) (node (lf 13503521126143666995246) (lf 138001998282822) (lf 13503521126143666995246) (lf 13503521126143666995246)) (node (lf 3359067) (lf 140748494929956) (lf 3359067) (lf 3359067)))) (node (node (node (lf 2617368583) (lf 6442999824) (lf 9002947957855609290808) (lf 2617368583)) (node (lf 134702591025317) (lf 16643522576) (lf 134702591025317) (lf 134702591025317)) (node (lf 135804653068487) (lf 109959619084352) (lf 135804653068487) (lf 135804653068487)) (node (lf 69826975260759) (lf 882780299661443080) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 1225023080250834952) (lf 107214463926324) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 4362575917) (lf 7896026213243641315372) (lf 4362575917) (lf 4362575917)) (node (lf 1990891) (lf 138555109113932) (lf 1990891) (lf 1990891)) (node (lf 141304157634800) (lf 7231952417295469838350) (lf 141304157634800) (lf 141304157634800))) (node (node (lf 125906229502117) (lf 954873085252239432) (lf 125906229502117) (lf 125906229502117)) (node (lf 127008023060679) (lf 954858784151830574) (lf 127008023060679) (lf 127008023060679)) (node (lf 16175145189) (lf 138002668584980) (lf 16175145189) (lf 16175145189)) (node (lf 3408183) (lf 7674674279463350894614) (lf 3408183) (lf 3408183))) (node (node (lf 95119232770189) (lf 10939777120) (lf 95119232770189) (lf 95119232770189)) (node (lf 14966988943) (lf 954862082686812212) (lf 14966988943) (lf 14966988943)) (node (lf 1657386792527921232) (lf 1130537659237564472) (lf 1657386792527921232) (lf 1657386792527921232)) (node (lf 3260771) (lf 7674737338654227218470) (lf 3260771) (lf 3260771)))) (node (node (node (lf 1122313) (lf 819749701120606252) (lf 936856480538820676) (lf 1122313)) (node (lf 93696104730989123407855638) (lf 138546787221520) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1549291054346960968) (lf 136353803845696) (lf 1549291054346960968) (lf 1549291054346960968)) (node (lf 1117028512710705334) (lf 1062924286098604040) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 3691175943) (lf 900827140072210486) (lf 3691175943) (lf 3691175943)) (node (lf 4228309039) (lf 9298059827641410191404) (lf 4228309039) (lf 4228309039)) (node (lf 6778560549) (lf 1117024663345430614) (lf 6778560549) (lf 6778560549)) (node (lf 3178761) (lf 9076734911060837531662) (lf 3178761) (lf 3178761))) (node (node (lf 12416508069) (lf 117658683621452) (lf 12416508069) (lf 12416508069)) (node (lf 48933703852101) (lf 1135002771931103278) (lf 48933703852101) (lf 48933703852101)) (node (lf 9224444023324234301610) (lf 1130533258909286422) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3547567) (lf 9076861016248450646038) (lf 3547567) (lf 3547567))) (node (node (lf 61026049777679) (lf 900814488306286608) (lf 61026049777679) (lf 61026049777679)) (node (lf 44535388905489) (lf 9298239976024551850036) (lf 44535388905489) (lf 44535388905489)) (node (lf 141303419314385) (lf 1130534361642156102) (lf 141303419314385) (lf 141303419314385)) (node (lf 3457393) (lf 1153055656166457382) (lf 3457393) (lf 3457393)))))) (node (node (node (node (node (lf 155653) (lf 3211639) (lf 1044936280431722552) (lf 155653)) (node (lf 97318524510351) (lf 1080958476085461008) (lf 97318524510351) (lf 97318524510351)) (node (lf 53331750363153) (lf 900819985864589366) (lf 53331750363153) (lf 53331750363153)) (node (lf 9445818464107210014896) (lf 1130531063778312272) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 1188989885118226438) (lf 107213927055404) (lf 1044942872669519940) (lf 1188989885118226438)) (node (lf 100617327796375) (lf 1135023662652096528) (lf 100617327796375) (lf 100617327796375)) (node (lf 1810643) (lf 138546787385408) (lf 1810643) (lf 1810643)) (node (lf 141303956300009) (lf 1153055654153191432) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 14429642899) (lf 100062001020963) (lf 14429642899) (lf 14429642899)) (node (lf 1040447) (lf 136350985191468) (lf 1040447) (lf 1040447)) (node (lf 16443613413) (lf 136355548889184) (lf 16443613413) (lf 16443613413)) (node (lf 3195149) (lf 936838887815544852) (lf 3195149) (lf 3195149))) (node (node (lf 15637815463) (lf 13087014988) (lf 15637815463) (lf 15637815463)) (node (lf 57729259970569) (lf 9298113871936450363438) (lf 57729259970569) (lf 57729259970569)) (node (lf 62129722662957) (lf 1130494776941264932) (lf 62129722662957) (lf 62129722662957)) (node (lf 3342661) (lf 891809494249029668) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1204363) (lf 3408255) (lf 114361021169744) (lf 1204363)) (node (lf 8781505959233624260750) (lf 819754091852234768) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 64327135158341) (lf 954863182198439990) (lf 64327135158341) (lf 64327135158341)) (node (lf 68727329300533) (lf 1130537662727225452) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 909820592747806859) (lf 95661806960675) (lf 1098987168514900038) (lf 909820592747806859)) (node (lf 12416639157) (lf 138546921832464) (lf 12416639157) (lf 12416639157)) (node (lf 8389369933) (lf 1117010368754532424) (lf 8389369933) (lf 8389369933)) (node (lf 2072827) (lf 6124994650483552600078) (lf 2072827) (lf 2072827))) (node (node (lf 19193315342) (lf 5100797987) (lf 19193315342) (lf 19193315342)) (node (lf 1663171) (lf 94566456492076) (lf 1663171) (lf 1663171)) (node (lf 7986798631) (lf 1130512367248523272) (lf 7986798631) (lf 7986798631)) (node (lf 3440927) (lf 936857579513495572) (lf 3440927) (lf 3440927))) (node (node (lf 1044931881714614408) (lf 116561319559252) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 1044949476249747652) (lf 1135002772065714222) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 9298240007368016167084) (lf 1130512369261789222) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3391829) (lf 1153030367264423972) (lf 3391829) (lf 3391829)))) (node (node (node (lf 13221568645) (lf 109964249595920) (lf 882806687940509752) (lf 13221568645)) (node (lf 1482805) (lf 100062001020944) (lf 1482805) (lf 1482805)) (node (lf 48934106488855) (lf 1117024661197946934) (lf 48934106488855) (lf 48934106488855)) (node (lf 139104664461525) (lf 7231871349203642138632) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 3154239495) (lf 1135002771930857507) (lf 140753058463832) (lf 3154239495)) (node (lf 1548467) (lf 810742496027377708) (lf 1548467) (lf 1548467)) (node (lf 942147) (lf 1080981565829988428) (lf 942147) (lf 942147)) (node (lf 9445872513899808129212) (lf 8560036925811680657422) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 10773132750418740527108) (lf 16644333632) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1026930679425286276) (lf 7379517380278345973806) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 13282160193960349040712) (lf 1130494775464869902) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3244331) (lf 7305649325995941199894) (lf 3244331) (lf 3244331))) (node (node (lf 59926403964965) (lf 117660831432790) (lf 59926403964965) (lf 59926403964965)) (node (lf 100344237589254090412032012) (lf 1080962874132135988) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16175194287) (lf 138004682637422) (lf 16175194287) (lf 16175194287)) (node (lf 3539291) (lf 936845490657034278) (lf 3539291) (lf 3539291)))) (node (node (node (lf 9597689991) (lf 16643285008) (lf 9076861034940148318264) (lf 9597689991)) (node (lf 1098979476296319140) (lf 963880277192015888) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1108007568553951382) (lf 16643620928) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 13798700558169410289718) (lf 7674737322161552801800) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 115460667523219) (lf 1080971125033140276) (lf 115460667523219) (lf 115460667523219)) (node (lf 12685058221) (lf 819749698637578284) (lf 12685058221) (lf 12685058221)) (node (lf 8929278100447367282850) (lf 116556689047636) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3260675) (lf 8560172033800502018062) (lf 3260675) (lf 3260675))) (node (node (lf 10847144912192639614982) (lf 1080973874818842696) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1646665) (lf 1135002771931004974) (lf 1646665) (lf 1646665)) (node (lf 16712081641) (lf 138005084798996) (lf 16712081641) (lf 16712081641)) (node (lf 3309881) (lf 7674737329858134196246) (lf 3309881) (lf 3309881))) (node (node (lf 130304007577741) (lf 138555109433468) (lf 130304007577741) (lf 130304007577741)) (node (lf 16040648847) (lf 1135006070465986612) (lf 16040648847) (lf 16040648847)) (node (lf 141303419363561) (lf 138001863344196) (lf 141303419363561) (lf 141303419363561)) (node (lf 3260777) (lf 1153030367398641702) (lf 3260777) (lf 3260777))))) (node (node (node (node (lf 548871) (lf 3342711) (lf 140749837828152) (lf 548871)) (node (lf 105015240155279) (lf 810743593928343568) (lf 105015240155279) (lf 105015240155279)) (node (lf 16174948553) (lf 100062001102902) (lf 16174948553) (lf 16174948553)) (node (lf 1990771) (lf 138004279394392) (lf 1990771) (lf 1990771))) (node (node (lf 13490004103) (lf 107213927219244) (lf 140750642413636) (lf 13490004103)) (node (lf 135801968320663) (lf 136353803845648) (lf 135801968320663) (lf 135801968320663)) (node (lf 1827019) (lf 131949851967552) (lf 1827019) (lf 1827019)) (node (lf 141303956283577) (lf 7305793435686459179020) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 118209782145171) (lf 1080963977066709046) (lf 118209782145171) (lf 118209782145171)) (node (lf 1441187619047702584) (lf 8855392013067104190508) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 16443547813) (lf 16644030560) (lf 16443547813) (lf 16443547813)) (node (lf 3375377) (lf 101166881374228) (lf 3375377) (lf 3375377))) (node (node (lf 12416589989) (lf 131954482479180) (lf 12416589989) (lf 12416589989)) (node (lf 57730333745161) (lf 1117010367009701934) (lf 57730333745161) (lf 57730333745161)) (node (lf 68726792429645) (lf 1130512369127571492) (lf 68726792429645) (lf 68726792429645)) (node (lf 3293511) (lf 140749300858916) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1089541) (lf 117660831105059) (lf 1107999869354557520) (lf 1089541)) (node (lf 16174686381) (lf 954862082686615568) (lf 16174686381) (lf 16174686381)) (node (lf 64327135043605) (lf 1135007169977614390) (lf 64327135043605) (lf 64327135043605)) (node (lf 139104933028083) (lf 1130538762373087342) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 42332338626565) (lf 900827139535339566) (lf 9076843028238220197958) (lf 42332338626565)) (node (lf 16711622839) (lf 7379481350381815316524) (lf 16711622839) (lf 16711622839)) (node (lf 1827031) (lf 109959619280968) (lf 1827031) (lf 1827031)) (node (lf 68727329366077) (lf 7674521152677973508110) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1335331) (lf 116553870213155) (lf 1335331) (lf 1335331)) (node (lf 55531042086981) (lf 136350985601068) (lf 55531042086981) (lf 55531042086981)) (node (lf 15638257863) (lf 1130531058946473992) (lf 15638257863) (lf 15638257863)) (node (lf 3178789) (lf 1098987168514752532) (lf 3178789) (lf 3178789))) (node (node (lf 1400875) (lf 1135023662652096579) (lf 1400875) (lf 1400875)) (node (lf 1044949476249731208) (lf 7822239241346715402292) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 1135039063399366828) (lf 1130533259983028262) (lf 1135039063399366828) (lf 1135039063399366828)) (node (lf 3424599) (lf 8781587017975575740452) (lf 3424599) (lf 3424599)))) (node (node (node (lf 882795696314450053) (lf 13086851088) (lf 8560181064089500958776) (lf 882795696314450053)) (node (lf 64325255864357) (lf 100064014286864) (lf 64325255864357) (lf 64325255864357)) (node (lf 65426780905495) (lf 136351656689718) (lf 65426780905495) (lf 65426780905495)) (node (lf 9298276040563618513108) (lf 1044931879700856840) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 95667109314694) (lf 819754091852234787) (lf 1153055660595642472) (lf 95667109314694)) (node (lf 1564843) (lf 1116991675177533484) (lf 1564843) (lf 1564843)) (node (lf 1990885) (lf 131948912312396) (lf 1990885) (lf 1990885)) (node (lf 14093884496544902529086) (lf 891809492772634638) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 88255274414894044026257412) (lf 138551552344128) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12027736550504451858498) (lf 819750796135940142) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 136905372803303) (lf 140754333843470) (lf 136905372803303) (lf 136905372803303)) (node (lf 3391789) (lf 7674593214670058078230) (lf 3391789) (lf 3391789))) (node (node (lf 11068532857727317475340) (lf 16643784739) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 100344827939109294114897932) (lf 900818886621462580) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1974385) (lf 1130511270958104632) (lf 1974385) (lf 1974385)) (node (lf 3473761) (lf 7305739406784581795878) (lf 3473761) (lf 3473761)))) (node (node (node (lf 10134610055) (lf 138546786885648) (lf 891820484265033796) (lf 10134610055)) (node (lf 31339772796967) (lf 1135017065582231568) (lf 31339772796967) (lf 31339772796967)) (node (lf 53332287348821) (lf 116554675683392) (lf 53332287348821) (lf 53332287348821)) (node (lf 136905775440055) (lf 9002902895471056437256) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 1243039678052057092) (lf 1135006073083625524) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 16980091053) (lf 963864884029161516) (lf 16980091053) (lf 16980091053)) (node (lf 7047258181) (lf 1135043459767304276) (lf 7047258181) (lf 7047258181)) (node (lf 3326211) (lf 8560181040999756775438) (lf 3326211) (lf 3326211))) (node (node (lf 12282290311) (lf 109959619084355) (lf 12282290311) (lf 12282290311)) (node (lf 40136939708425) (lf 8855337970971087274030) (lf 40136939708425) (lf 40136939708425)) (node (lf 7449976939) (lf 1130494776001740822) (lf 7449976939) (lf 7449976939)) (node (lf 3522875) (lf 8781541974282720559126) (lf 3522875) (lf 3522875))) (node (node (lf 8707709976289488486564) (lf 16644595838) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1071971074081079438) (lf 8855401024664405458996) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 132507191877809) (lf 1130537660042870852) (lf 132507191877809) (lf 132507191877809)) (node (lf 3162479) (lf 8781587019075087368230) (lf 3162479) (lf 3162479))))) (node (node (node (node (lf 1138821) (lf 3375485) (lf 1044942877501489220) (lf 1138821)) (node (lf 131403384971407) (lf 95662612267024) (lf 131403384971407) (lf 131403384971407)) (node (lf 14430150867) (lf 100064014368822) (lf 14430150867) (lf 14430150867)) (node (lf 16443662547) (lf 138005219033176) (lf 16443662547) (lf 16443662547))) (node (node (lf 1138699) (lf 1135001675037114412) (lf 1153055658179723332) (lf 1138699)) (node (lf 9076626847213796245654) (lf 16643784720) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 2056395) (lf 963880277192048712) (lf 2056395) (lf 2056395)) (node (lf 9445854497302812360888) (lf 9076861010750892507148) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 12416376969) (lf 136351656992822) (lf 12416376969) (lf 12416376969)) (node (lf 175926223011896) (lf 963864884700430380) (lf 175926223011896) (lf 175926223011896)) (node (lf 7449944167) (lf 138555109130364) (lf 7449944167) (lf 7449944167)) (node (lf 3195157) (lf 17181310996) (lf 3195157) (lf 3195157))) (node (node (lf 15637880997) (lf 138546787221571) (lf 15637880997) (lf 15637880997)) (node (lf 128106595147973) (lf 136351119573038) (lf 128106595147973) (lf 128106595147973)) (node (lf 139104396091627) (lf 1130533259848810532) (lf 139104396091627) (lf 139104396091627)) (node (lf 3244363) (lf 7674728330355460833316) (lf 3244363) (lf 3244363)))) (node (node (node (lf 4630585349) (lf 95668450738192) (lf 1099008063262589036) (lf 4630585349)) (node (lf 92487031301390908245950482) (lf 136351521865744) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 134704470319301) (lf 963870382258569270) (lf 134704470319301) (lf 134704470319301)) (node (lf 139104664576181) (lf 140754334695542) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 11610988683) (lf 954858784151683107) (lf 1044949469739286608) (lf 11610988683)) (node (lf 16711622837) (lf 783720899605282860) (lf 16711622837) (lf 16711622837)) (node (lf 193520556802136) (lf 136352864649288) (lf 193520556802136) (lf 193520556802136)) (node (lf 14020088513050138345532) (lf 7231862345302922264590) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 417827) (lf 117660831105088) (lf 417827) (lf 417827)) (node (lf 97926090784102505085681668) (lf 7822230230848925761582) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16040911015) (lf 1130538755527983112) (lf 16040911015) (lf 16040911015)) (node (lf 3326245) (lf 1062963868517138452) (lf 3326245) (lf 3326245))) (node (node (lf 90068884478223274941366282) (lf 117658683703382) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12175328511995280900106) (lf 1116992775226048564) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 69826572574767) (lf 140754334040102) (lf 69826572574767) (lf 69826572574767)) (node (lf 3277145) (lf 1044925280483475492) (lf 3277145) (lf 3277145)))) (node (node (node (lf 2617319431) (lf 117653516083216) (lf 8560226100085774745656) (lf 2617319431)) (node (lf 93091568025198314593337380) (lf 117653516058640) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 135804116164807) (lf 109957605818432) (lf 135804116164807) (lf 135804116164807)) (node (lf 9298262528114529304756) (lf 1153022668803866632) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 1224988445433233416) (lf 900827139937992756) (lf 1153055660998295662) (lf 1224988445433233416)) (node (lf 2056363) (lf 7379517379178834346028) (lf 2056363) (lf 2056363)) (node (lf 1990887) (lf 136355548889164) (lf 1990887) (lf 1990887)) (node (lf 17249042680) (lf 1062946278613024782) (lf 17249042680) (lf 17249042680))) (node (node (lf 12148056197) (lf 13087260736) (lf 12148056197) (lf 12148056197)) (node (lf 14430052551) (lf 819750798149206062) (lf 14430052551) (lf 14430052551)) (node (lf 16712016103) (lf 138001057775636) (lf 16712016103) (lf 16712016103)) (node (lf 3506479) (lf 96767090294806) (lf 3506479) (lf 3506479))) (node (node (lf 97318390292645) (lf 138549404860512) (lf 97318390292645) (lf 97318390292645)) (node (lf 16040730823) (lf 1117002670830846004) (lf 16040730823) (lf 16040730823)) (node (lf 62129722695761) (lf 1130531062167699512) (lf 62129722695761) (lf 62129722695761)) (node (lf 3162467) (lf 7674728331454972461094) (lf 3162467) (lf 3162467)))) (node (node (node (lf 13355901063) (lf 8456265744) (lf 9002902928456405270596) (lf 13355901063)) (node (lf 65424767508503) (lf 6443073552) (lf 65424767508503) (lf 65424767508503)) (node (lf 12691792317210438565960) (lf 116556688949312) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 1117028513516142774) (lf 8560226073697495678984) (lf 1117028513516142774) (lf 1117028513516142774))) (node (node (lf 1237015) (lf 100066497396790) (lf 1237015) (lf 1237015)) (node (lf 4362592303) (lf 1135001672419377196) (lf 4362592303) (lf 4362592303)) (node (lf 7315693605) (lf 136353803927638) (lf 7315693605) (lf 7315693605)) (node (lf 3482023) (lf 936826793724870670) (lf 3482023) (lf 3482023))) (node (node (lf 127005875364007) (lf 116553870311491) (lf 127005875364007) (lf 127005875364007)) (node (lf 57730333745223) (lf 95663954690094) (lf 57730333745223) (lf 57730333745223)) (node (lf 15906726091) (lf 1130512368188047382) (lf 15906726091) (lf 15906726091)) (node (lf 3473729) (lf 1153035863883120662) (lf 3473729) (lf 3473729))) (node (node (lf 8707709976289488437388) (lf 810742494416699408) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1712209) (lf 136351522226228) (lf 1712209) (lf 1712209)) (node (lf 141303419347153) (lf 138001997561926) (lf 141303419347153) (lf 141303419347153)) (node (lf 3309935) (lf 1044926379995103270) (lf 3309935) (lf 3309935))))) (node (node (node (node (lf 1138823) (lf 3506557) (lf 1044943977013116998) (lf 1138823)) (node (lf 8781505959783715651750) (lf 1080959575597105168) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14430134419) (lf 8855337975369133785142) (lf 14430134419) (lf 14430134419)) (node (lf 9224480056519836713138) (lf 1130537662458789992) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 11476770955) (lf 810743593928343587) (lf 9076734941847163109446) (lf 11476770955)) (node (lf 35737953558581) (lf 1135039055815114768) (lf 35737953558581) (lf 35737953558581)) (node (lf 6510321741) (lf 109959619117128) (lf 6510321741) (lf 6510321741)) (node (lf 1153058410180968632) (lf 882783596853755918) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 1810573) (lf 100066497904694) (lf 1810573) (lf 1810573)) (node (lf 614467) (lf 963864886713696300) (lf 614467) (lf 614467)) (node (lf 7986864231) (lf 1130494775062216712) (lf 7986864231) (lf 7986864231)) (node (lf 3277079) (lf 891820483057057812) (lf 3277079) (lf 3277079))) (node (node (lf 15637815433) (lf 13087260748) (lf 15637815433) (lf 15637815433)) (node (lf 128106595147913) (lf 9298239972726016966702) (lf 128106595147913) (lf 128106595147913)) (node (lf 132507057823917) (lf 140754334023716) (lf 132507057823917) (lf 132507057823917)) (node (lf 3457357) (lf 891802892078989348) (lf 3457357) (lf 3457357)))) (node (node (node (lf 4630683653) (lf 10939269136) (lf 140753864360052) (lf 4630683653)) (node (lf 12282388627) (lf 900819985864507408) (lf 12282388627) (lf 12282388627)) (node (lf 134155184283858) (lf 1080963973644025910) (lf 134155184283858) (lf 134155184283858)) (node (lf 139104933028021) (lf 7231862342004387381256) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1140973579) (lf 107214061436974) (lf 9076861048134287851600) (lf 1140973579)) (node (lf 1007677) (lf 783720901618548780) (lf 1007677) (lf 1007677)) (node (lf 942181) (lf 136353669611596) (lf 942181) (lf 942181)) (node (lf 141304224653533) (lf 7231871352502177021966) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1466531) (lf 13087014976) (lf 1466531) (lf 1466531)) (node (lf 117111478853765) (lf 1116991675311751214) (lf 117111478853765) (lf 117111478853765)) (node (lf 9076870068535266164902) (lf 1130531059214909452) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3260711) (lf 129749620555796) (lf 3260711) (lf 3260711))) (node (node (lf 11745452171) (lf 136353804738646) (lf 11745452171) (lf 11745452171)) (node (lf 59928820162629) (lf 98961147297844) (lf 59928820162629) (lf 59928820162629)) (node (lf 16175194347) (lf 138002669371472) (lf 16175194347) (lf 16175194347)) (node (lf 3391835) (lf 9076861023945032040484) (lf 3391835) (lf 3391835)))) (node (node (node (lf 4764852231) (lf 13087014928) (lf 1153035866164822072) (lf 4764852231)) (node (lf 134702859460773) (lf 138546787123216) (lf 134702859460773) (lf 134702859460773)) (node (lf 122609976533143) (lf 116553870311488) (lf 122609976533143) (lf 122609976533143)) (node (lf 69826975260727) (lf 8560172030501967134728) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 1543675923) (lf 98962489376803) (lf 1543675923) (lf 1543675923)) (node (lf 8389140541) (lf 819749696624312364) (lf 8389140541) (lf 8389140541)) (node (lf 1925315) (lf 16644030540) (lf 1925315) (lf 1925315)) (node (lf 3162371) (lf 7305739393590442262542) (lf 3162371) (lf 3162371))) (node (node (lf 8412526040113556504708) (lf 963880284506996808) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 118210990497927) (lf 963865983540789294) (lf 118210990497927) (lf 118210990497927)) (node (lf 136904835899593) (lf 16845045780) (lf 136904835899593) (lf 136904835899593)) (node (lf 3424567) (lf 1153022669743390742) (lf 3424567) (lf 3424567))) (node (node (lf 103915728511141) (lf 8456503363) (lf 103915728511141) (lf 103915728511141)) (node (lf 16040730767) (lf 963869282075770932) (lf 16040730767) (lf 16040730767)) (node (lf 132507192107241) (lf 1130538758749208632) (lf 132507192107241) (lf 132507192107241)) (node (lf 3309923) (lf 891803991590617126) (lf 3309923) (lf 3309923)))) (node (node (node (lf 40133315338247) (lf 94562295316515) (lf 8560226106682844512324) (lf 40133315338247)) (node (lf 93696104730988573316399126) (lf 8456339472) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 761931) (lf 1135024762163740736) (lf 761931) (lf 761931)) (node (lf 1112522164304265398) (lf 1098953083654438920) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 5838659591) (lf 100066497495094) (lf 5838659591) (lf 5838659591)) (node (lf 516151) (lf 954857684640301100) (lf 516151) (lf 516151)) (node (lf 15906709733) (lf 9298239994716249522262) (lf 15906709733) (lf 15906709733)) (node (lf 3211529) (lf 9076861011850404134926) (lf 3211529) (lf 3211529))) (node (node (lf 11208532105) (lf 117653516156995) (lf 11208532105) (lf 11208532105)) (node (lf 57729796874309) (lf 95665967956014) (lf 57729796874309) (lf 57729796874309)) (node (lf 1941613) (lf 1130534358420930582) (lf 1941613) (lf 1941613)) (node (lf 3195205) (lf 1153055655092715542) (lf 3195205) (lf 3195205))) (node (node (lf 11142112669538808283150) (lf 94563100622864) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 62128917192781) (lf 1080962875072053300) (lf 62128917192781) (lf 62128917192781)) (node (lf 141303419314353) (lf 1130537660177088582) (lf 141303419314353) (lf 141303419314353)) (node (lf 3482023) (lf 882806693846089784) (lf 3482023) (lf 3482023)))))) (node (node (node (node (node (lf 90119) (lf 3252619) (lf 1062950678941237304) (lf 90119)) (node (lf 105015240155303) (lf 136350984929296) (lf 105015240155303) (lf 105015240155303)) (node (lf 62127843385361) (lf 100060658925622) (lf 62127843385361) (lf 62127843385361)) (node (lf 8892402629997261095088) (lf 1130533262801600592) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1188989885118226436) (lf 954857684640038947) (lf 1062957271447437380) (lf 1188989885118226436)) (node (lf 135801968418983) (lf 116556688949264) (lf 135801968418983) (lf 135801968418983)) (node (lf 1810635) (lf 8456503360) (lf 1810635) (lf 1810635)) (node (lf 141303956299961) (lf 7674584201973245181964) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 12282159239) (lf 100066497658934) (lf 12282159239) (lf 12282159239)) (node (lf 12819292335) (lf 1135001672419475500) (lf 12819292335) (lf 12819292335)) (node (lf 15906676933) (lf 1135039055815114848) (lf 15906676933) (lf 15906676933)) (node (lf 3211535) (lf 90165859352596) (lf 3211535) (lf 3211535))) (node (node (lf 12416508041) (lf 131948912148515) (lf 12416508041) (lf 12416508041)) (node (lf 57730333810761) (lf 954858786970566702) (lf 57730333810761) (lf 57730333810761)) (node (lf 68727060930637) (lf 138000521789476) (lf 68727060930637) (lf 68727060930637)) (node (lf 3162439) (lf 936845490522816548) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1335435) (lf 3441023) (lf 1044949474571255888) (lf 1335435)) (node (lf 11879702701) (lf 98960341893136) (lf 11879702701) (lf 11879702701)) (node (lf 64327403610181) (lf 100062001201206) (lf 64327403610181) (lf 64327403610181)) (node (lf 68727329169461) (lf 1130538762238869612) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1155085) (lf 95668450885678) (lf 1107994367903858758) (lf 1155085)) (node (lf 12416639157) (lf 6641611587432091074604) (lf 12416639157) (lf 12416639157)) (node (lf 16980353237) (lf 9298122893429356281928) (lf 16980353237) (lf 16980353237)) (node (lf 2056435) (lf 792716007318929422) (lf 2056435) (lf 2056435))) (node (node (lf 19193643030) (lf 10939367488) (lf 19193643030) (lf 19193643030)) (node (lf 1728707) (lf 1117024660526858284) (lf 1728707) (lf 1728707)) (node (lf 6912794663) (lf 1130517864806744072) (lf 6912794663) (lf 6912794663)) (node (lf 3473695) (lf 108857557303316) (lf 3473695) (lf 3473695))) (node (node (lf 1044936279761125512) (lf 1080980471888609364) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 936859236700815496) (lf 819754092523339828) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1080994218402152620) (lf 1130517866820010022) (lf 1080994218402152620) (lf 1080994218402152620)) (node (lf 3424597) (lf 936838888352776228) (lf 3424597) (lf 3424597)))) (node (node (node (lf 11074117765) (lf 5100560400) (lf 1153029269094957112) (lf 11074117765)) (node (lf 31339638579237) (lf 1080963973643681808) (lf 31339638579237) (lf 31339638579237)) (node (lf 65426915254295) (lf 9298239977124063477814) (lf 65426915254295) (lf 65426915254295)) (node (lf 139104664461493) (lf 7305658325498614562824) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 9961448974183116652550) (lf 1135002774548742190) (lf 1108015258624950360) (lf 9961448974183116652550)) (node (lf 1548459) (lf 7896017206044386557996) (lf 1548459) (lf 1548459)) (node (lf 106994141370981130044981282) (lf 136353803845708) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 9335178535360133824700) (lf 8781397854696597929998) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 10773348927599370608674) (lf 16644595776) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 8412670170696942895236) (lf 819750794793762862) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1621353597059760200) (lf 1130511268139532302) (lf 1621353597059760200) (lf 1621353597059760200)) (node (lf 3309867) (lf 7674584207470803320854) (lf 3309867) (lf 3309867))) (node (node (lf 59926403915789) (lf 131952334995552) (lf 59926403915789) (lf 59926403915789)) (node (lf 100344827885064449117683724) (lf 136351521964084) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16040943791) (lf 138005085290612) (lf 16040943791) (lf 16040943791)) (node (lf 3318163) (lf 96768164036646) (lf 3318163) (lf 3318163)))) (node (node (node (lf 10134560903) (lf 16644333584) (lf 1153051259327840312) (lf 10134560903)) (node (lf 1098981675319574692) (lf 109957605818384) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1108003719927611542) (lf 138546787221568) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 136905775538391) (lf 891787498916200456) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 46732801122323) (lf 136351522775092) (lf 46732801122323) (lf 46732801122323)) (node (lf 1548469) (lf 900814488306450476) (lf 1548469) (lf 1548469)) (node (lf 1876069) (lf 1117024663211212884) (lf 1876069) (lf 1876069)) (node (lf 3285391) (lf 8781532962685419290638) (lf 3285391) (lf 3285391))) (node (node (lf 12282355879) (lf 136352864952392) (lf 12282355879) (lf 12282355879)) (node (lf 44535120453701) (lf 95665967857710) (lf 44535120453701) (lf 44535120453701)) (node (lf 16175145161) (lf 138005219033108) (lf 16175145161) (lf 16175145161)) (node (lf 3359035) (lf 891795195497594902) (lf 3359035) (lf 3359035))) (node (node (lf 130304812884133) (lf 138555109113923) (lf 130304812884133) (lf 130304812884133)) (node (lf 16040845455) (lf 98964502839348) (lf 16040845455) (lf 16040845455)) (node (lf 132507192074417) (lf 1130531062973005892) (lf 132507192074417) (lf 132507192074417)) (node (lf 3309929) (lf 936839987864404006) (lf 3309929) (lf 3309929))))) (node (node (node (node (lf 286739) (lf 3449251) (lf 891820490170613828) (lf 286739)) (node (lf 131404458762415) (lf 819750793317302288) (lf 131404458762415) (lf 131404458762415)) (node (lf 16107839688) (lf 1080963973643763766) (lf 16107839688) (lf 16107839688)) (node (lf 7986913395) (lf 138004547862616) (lf 7986913395) (lf 7986913395))) (node (node (lf 1122437) (lf 1080971124496269356) (lf 1153049061109858372) (lf 1122437)) (node (lf 7010591510958326464662) (lf 1135024762163740688) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 2056415) (lf 138555109113920) (lf 2056415) (lf 2056415)) (node (lf 136905641238713) (lf 882782498684698636) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 963870385950048390) (lf 1080963973643788342) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1441187619047702584) (lf 1117009267363840044) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15369543845) (lf 138546921832544) (lf 15369543845) (lf 15369543845)) (node (lf 3457297) (lf 108863462883348) (lf 3457297) (lf 3457297))) (node (node (lf 11879620745) (lf 16644333644) (lf 11879620745) (lf 11879620745)) (node (lf 99135754527527676485877828) (lf 9298122879135705120814) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 68726792429613) (lf 1130517866685792292) (lf 68726792429613) (lf 68726792429613)) (node (lf 3342663) (lf 7674674287159932289060) (lf 3342663) (lf 3342663)))) (node (node (node (lf 872488965) (lf 131952334995523) (lf 140751448440912) (lf 872488965)) (node (lf 131953275027628) (lf 963869282075574288) (lf 131953275027628) (lf 131953275027628)) (node (lf 102762974726248130400632900) (lf 100064014467126) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 136905641320661) (lf 140754334629998) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 42334217707533) (lf 95668450983982) (lf 1153049061244076102) (lf 42334217707533)) (node (lf 16711622839) (lf 783720898263105580) (lf 16711622839) (lf 16711622839)) (node (lf 53332555800657) (lf 1117024662405906504) (lf 53332555800657) (lf 53332555800657)) (node (lf 14020088513050675347548) (lf 8559964868217642598414) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 303139) (lf 116561319460928) (lf 303139) (lf 303139)) (node (lf 46734412128261) (lf 1135001672554086444) (lf 46734412128261) (lf 46734412128261)) (node (lf 15638257831) (lf 1130533257969762312) (lf 15638257831) (lf 15638257831)) (node (lf 3195173) (lf 1107994367903711252) (lf 3195173) (lf 3195173))) (node (node (lf 3154485291) (lf 116556688949315) (lf 3154485291) (lf 3154485291)) (node (lf 1663051) (lf 7896026217641687826484) (lf 1663051) (lf 1663051)) (node (lf 1957999) (lf 1130534359494672422) (lf 1957999) (lf 1957999)) (node (lf 3539287) (lf 9002947946860493013028) (lf 3539287) (lf 3539287)))) (node (node (node (lf 1105927) (lf 116553870237712) (lf 8781541992974418231352) (lf 1105927)) (node (lf 64325255864341) (lf 109955995140112) (lf 64325255864341) (lf 64325255864341)) (node (lf 12618104419557713788998) (lf 1135007170112225334) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 9298276040563618513076) (lf 140749300629512) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 9346855575561) (lf 819754099167117364) (lf 9076870070726705397868) (lf 9346855575561)) (node (lf 2056383) (lf 9297969755648862617644) (lf 2056383) (lf 2056383)) (node (lf 1876163) (lf 16643784780) (lf 1876163) (lf 1876163)) (node (lf 141304224751857) (lf 936845489046421518) (lf 141304224751857) (lf 141304224751857))) (node (node (lf 12148121765) (lf 8456241187) (lf 12148121765) (lf 12148121765)) (node (lf 12027736542807803314182) (lf 8855256906177794457646) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 132506789404873) (lf 137999715434516) (lf 132506789404873) (lf 132506789404873)) (node (lf 3457325) (lf 828759098526203926) (lf 3457325) (lf 3457325))) (node (node (lf 11068532865973856059404) (lf 16644333664) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 14027415751) (lf 7822320306140008218676) (lf 14027415751) (lf 14027415751)) (node (lf 62129856946281) (lf 1130512370469748792) (lf 62129856946281) (lf 62129856946281)) (node (lf 3490145) (lf 7674674288259443916838) (lf 3490145) (lf 3490145)))) (node (node (node (lf 11208351879) (lf 138549404860432) (lf 8560181070686570725444) (lf 11208351879)) (node (lf 31339772796951) (lf 109959619084304) (lf 31339772796951) (lf 31339772796951)) (node (lf 48934106603593) (lf 1080980466318344256) (lf 48934106603593) (lf 48934106603593)) (node (lf 136905775308983) (lf 9076689871766028861448) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 1243039680132456466) (lf 98966986276916) (lf 1243039680132456466) (lf 1243039680132456466)) (node (lf 2072765) (lf 94564442964012) (lf 2072765) (lf 2072765)) (node (lf 7047258149) (lf 136353669955668) (lf 7047258149) (lf 7047258149)) (node (lf 3350935) (lf 8707754993589701623822) (lf 3350935) (lf 3350935))) (node (node (lf 15503646887) (lf 109964250038344) (lf 15503646887) (lf 15503646887)) (node (lf 48933703852103) (lf 1117002670428192814) (lf 48933703852103) (lf 48933703852103)) (node (lf 7315742795) (lf 138000521674774) (lf 7315742795) (lf 7315742795)) (node (lf 3350935) (lf 1153030366324899862) (lf 3350935) (lf 3350935))) (node (node (lf 8707655931444491223180) (lf 138546921832515) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1071978771065159822) (lf 9298122882434240004148) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 141303419347177) (lf 1130538759554515012) (lf 141303419347177) (lf 141303419347177)) (node (lf 3211631) (lf 9002947947960004640806) (lf 3211631) (lf 3211631))))) (node (node (node (node (lf 1204357) (lf 3391869) (lf 140750643134532) (lf 1204357)) (node (lf 105015105872015) (lf 954858784151683088) (lf 105015105872015) (lf 105015105872015)) (node (lf 16309199059) (lf 7822320307239519846454) (lf 16309199059) (lf 16309199059)) (node (lf 16443662515) (lf 17181925464) (lf 16443662515) (lf 16443662515))) (node (node (lf 1006739467) (lf 1135001672419401772) (lf 936857580050448454) (lf 1006739467)) (node (lf 9076653869361651826838) (lf 138546787385360) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1126021967398977738) (lf 1080973869248512072) (lf 1126021967398977738) (lf 1126021967398977738)) (node (lf 1153058410315284664) (lf 675618010907705358) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1515657) (lf 136352529563702) (lf 1515657) (lf 1515657)) (node (lf 1597507) (lf 8855401020266358947884) (lf 1597507) (lf 1597507)) (node (lf 7986815079) (lf 137997836255240) (lf 7986815079) (lf 7986815079)) (node (lf 3277077) (lf 936849882931986452) (lf 3277077) (lf 3277077))) (node (node (lf 15637717129) (lf 138551552344140) (lf 15637717129) (lf 15637717129)) (node (lf 110514274869385) (lf 1135002771931267118) (lf 110514274869385) (lf 110514274869385)) (node (lf 132507057873069) (lf 1130534359360454692) (lf 132507057873069) (lf 132507057873069)) (node (lf 3293515) (lf 882795692824231972) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1409392645) (lf 98966985670672) (lf 1108015262517346412) (lf 1409392645)) (node (lf 12282405043) (lf 1135006070465789968) (lf 12282405043) (lf 12282405043)) (node (lf 134705007206597) (lf 8855401025763917086774) (lf 134705007206597) (lf 134705007206597)) (node (lf 134706483601589) (lf 6124994647185017716744) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 11610988677) (lf 95663954444323) (lf 140751447720016) (lf 11610988677)) (node (lf 2039993) (lf 8855220876281263800364) (lf 2039993) (lf 2039993)) (node (lf 193520556802128) (lf 963886874261880908) (lf 193520556802128) (lf 193520556802128)) (node (lf 114852565098911132447113276) (lf 7305649321597894688782) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1351843) (lf 6442975267) (lf 1351843) (lf 1351843)) (node (lf 97926681079912863791333380) (lf 7896017207143898185774) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16577781959) (lf 140754333794312) (lf 16577781959) (lf 16577781959)) (node (lf 3162407) (lf 1071971067906097172) (lf 3162407) (lf 3162407))) (node (node (lf 11745468587) (lf 117654187327555) (lf 11745468587) (lf 11745468587)) (node (lf 1925323) (lf 9297978767246163886132) (lf 1925323) (lf 1925323)) (node (lf 69826438324271) (lf 138001058758712) (lf 69826438324271) (lf 69826438324271)) (node (lf 3293529) (lf 1062939679261392932) (lf 3293529) (lf 3293529)))) (node (node (node (lf 4764803079) (lf 117660831105040) (lf 8707800052675719594040) (lf 4764803079)) (node (lf 134702591025331) (lf 6442975248) (lf 134702591025331) (lf 134702591025331)) (node (lf 118211661586583) (lf 136352864206912) (lf 118211661586583) (lf 118211661586583)) (node (lf 9298276040562678857908) (lf 7305793433487435923464) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 1225023080250851340) (lf 98966985867316) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 1126004373065187498) (lf 819749695282135084) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 1892547) (lf 1135039055815114828) (lf 1892547) (lf 1892547)) (node (lf 17249042672) (lf 1071953477867782158) (lf 17249042672) (lf 17249042672))) (node (node (lf 15369412773) (lf 109956263641155) (lf 15369412773) (lf 15369412773)) (node (lf 15503794375) (lf 900815587818078254) (lf 15503794375) (lf 15503794375)) (node (lf 15638257865) (lf 138001863180308) (lf 15638257865) (lf 15638257865)) (node (lf 3195187) (lf 1107982275423682582) (lf 3195187) (lf 3195187))) (node (node (lf 97318390292621) (lf 138546787385411) (lf 97318390292621) (lf 97318390292621)) (node (lf 14027382927) (lf 9298059832039456702516) (lf 14027382927) (lf 14027382927)) (node (lf 13577312605488510992464) (lf 1130533261190987832) (lf 13577312605488510992464) (lf 13577312605488510992464)) (node (lf 3195235) (lf 882796792335859750) (lf 3195235) (lf 3195235)))) (node (node (node (lf 13356032135) (lf 13087260688) (lf 9076689904751377694788) (lf 13356032135)) (node (lf 65424633258007) (lf 131948912148496) (lf 65424633258007) (lf 65424633258007)) (node (lf 1549287205854937160) (lf 117654187327552) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 1117028513516011702) (lf 1153035862943596552) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 3691175955) (lf 107214598045750) (lf 3691175955) (lf 3691175955)) (node (lf 532543) (lf 94566456229932) (lf 532543) (lf 532543)) (node (lf 7852564549) (lf 1135024762163822678) (lf 7852564549) (lf 7852564549)) (node (lf 3547567) (lf 8560226076996030562318) (lf 3547567) (lf 3547567))) (node (node (lf 8486322024707295297670) (lf 116561319460940) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 48933166964745) (lf 1080959575597350958) (lf 48933166964745) (lf 48933166964745)) (node (lf 15906726059) (lf 137998776336406) (lf 15906726059) (lf 15906726059)) (node (lf 3506497) (lf 1044917583902081046) (lf 3506497) (lf 3506497))) (node (node (lf 1433647) (lf 819749693805658128) (lf 1433647) (lf 1433647)) (node (lf 53331750395977) (lf 1135006070466150452) (lf 53331750395977) (lf 53331750395977)) (node (lf 141303419347121) (lf 1130531063107223622) (lf 141303419347121) (lf 141303419347121)) (node (lf 3342703) (lf 140748629147686) (lf 3342703) (lf 3342703))))) (node (node (node (node (lf 1204359) (lf 3539325) (lf 1071965574777389126) (lf 1204359)) (node (lf 8781442908838841073806) (lf 136351119163408) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 16309182611) (lf 1117002670965063734) (lf 16309182611) (lf 16309182611)) (node (lf 2007157) (lf 1130538761970434152) (lf 2007157) (lf 2007157))) (node (node (lf 13624254603) (lf 810743601377476654) (lf 1153035867104346182) (lf 13624254603)) (node (lf 171527639580724) (lf 131949851967504) (lf 171527639580724) (lf 171527639580724)) (node (lf 8389402717) (lf 7896161336625625464904) (lf 8389402717) (lf 8389402717)) (node (lf 2056315) (lf 891790796242714638) (lf 2056315) (lf 2056315))) (node (node (lf 1810621) (lf 100064014393398) (lf 1810621) (lf 1810621)) (node (lf 680003) (lf 1080958476085887020) (lf 680003) (lf 680003)) (node (lf 7449927751) (lf 138000521560072) (lf 7449927751) (lf 7449927751)) (node (lf 3326231) (lf 936856480001851412) (lf 3326231) (lf 3326231))) (node (node (lf 15637880969) (lf 963886874261880899) (lf 15637880969) (lf 15637880969)) (node (lf 128107132035269) (lf 1080959576537169966) (lf 128107132035269) (lf 128107132035269)) (node (lf 139104396091565) (lf 138000521805862) (lf 139104396091565) (lf 139104396091565)) (node (lf 3490125) (lf 8560181053094384680996) (lf 3490125) (lf 3490125)))) (node (node (node (lf 4630814725) (lf 4496818192) (lf 140753998577782) (lf 4630814725)) (node (lf 16308953267) (lf 100060658843664) (lf 16308953267) (lf 16308953267)) (node (lf 134155184283844) (lf 136351656443958) (lf 134155184283844) (lf 134155184283844)) (node (lf 136905641205973) (lf 7305649318299359805448) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 1140973575) (lf 1080959579020197934) (lf 9076870055333542608976) (lf 1140973575)) (node (lf 516139) (lf 6715425585324827770924) (lf 516139) (lf 516139)) (node (lf 827427) (lf 1135023662652096588) (lf 827427) (lf 827427)) (node (lf 139104664527037) (lf 7305658328797149446158) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1351717) (lf 131952334995520) (lf 1351717) (lf 1351717)) (node (lf 125907571875973) (lf 9297969756748374245422) (lf 125907571875973) (lf 125907571875973)) (node (lf 1908841) (lf 1130533258238197772) (lf 1908841) (lf 1908841)) (node (lf 3309863) (lf 17180590100) (lf 3309863) (lf 3309863))) (node (node (lf 15772016811) (lf 1135024762163740739) (lf 15772016811) (lf 15772016811)) (node (lf 44535388872717) (lf 954862082686713908) (lf 44535388872717) (lf 44535388872717)) (node (lf 132507192090799) (lf 16845766744) (lf 132507192090799) (lf 132507192090799)) (node (lf 3440987) (lf 1153055656032239652) (lf 3440987) (lf 3440987)))) (node (node (node (lf 2617434119) (lf 131948911812624) (lf 1044936275599753272) (lf 2617434119)) (node (lf 846777897163571364) (lf 8456241168) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 135804116066455) (lf 117653516156992) (lf 135804116066455) (lf 135804116066455)) (node (lf 69826975162455) (lf 9002893888271801679880) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 3422740499) (lf 98966986031156) (lf 3422740499) (lf 3422740499)) (node (lf 4094074925) (lf 8855256905078282829868) (lf 4094074925) (lf 4094074925)) (node (lf 1925283) (lf 138546921832524) (lf 1925283) (lf 1925283)) (node (lf 3187075) (lf 7674674275065304383502) (lf 3187075) (lf 3187075))) (node (node (lf 1368103) (lf 109957605818435) (lf 1368103) (lf 1368103)) (node (lf 15503909063) (lf 95663954591790) (lf 15503909063) (lf 15503909063)) (node (lf 16712016101) (lf 138004279394324) (lf 16712016101) (lf 16712016101)) (node (lf 3178809) (lf 7305793441184017317910) (lf 3178809) (lf 3178809))) (node (node (lf 97318390243469) (lf 13087260768) (lf 97318390243469) (lf 97318390243469)) (node (lf 13624729743) (lf 98962489573428) (lf 13624729743) (lf 13624729743)) (node (lf 141303419363565) (lf 140754334187576) (lf 141303419363565) (lf 141303419363565)) (node (lf 3342691) (lf 8560181054193896308774) (lf 3342691) (lf 3342691)))) (node (node (node (lf 1188959098322862084) (lf 94568939257900) (lf 8707800059272789360708) (lf 1188959098322862084)) (node (lf 101717107859607) (lf 116554675683344) (lf 101717107859607) (lf 101717107859607)) (node (lf 680011) (lf 117656200593472) (lf 680011) (lf 680011)) (node (lf 141303956300021) (lf 1107960283043397640) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 5838921751) (lf 100060658950198) (lf 5838921751) (lf 5838921751)) (node (lf 8523341879) (lf 963864884029259820) (lf 8523341879) (lf 8523341879)) (node (lf 16443580645) (lf 1080981566769725526) (lf 16443580645) (lf 16443580645)) (node (lf 3260681) (lf 1153055654555844622) (lf 3260681) (lf 3260681))) (node (node (lf 15637733541) (lf 117660831105100) (lf 15637733541) (lf 15637733541)) (node (lf 44535120437257) (lf 954858784957300782) (lf 44535120437257) (lf 44535120437257)) (node (lf 68726792478797) (lf 1130537656955863062) (lf 68726792478797) (lf 68726792478797)) (node (lf 3227973) (lf 7305658340891777351716) (lf 3227973) (lf 3227973))) (node (node (lf 11142328850567594852366) (lf 954857684640038928) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 53331750395921) (lf 1135043457619820596) (lf 53331750395921) (lf 53331750395921)) (node (lf 132506789224625) (lf 1130538759688732742) (lf 132506789224625) (lf 132506789224625)) (node (lf 3195253) (lf 891813893100847160) (lf 3195253) (lf 3195253)))))) (node (node (node (node (node (lf 155655) (lf 3277175) (lf 1098979475960266808) (lf 155655)) (node (lf 97318524477583) (lf 1135001672419213328) (lf 97318524477583) (lf 97318524477583)) (node (lf 62128917192721) (lf 954863182198341686) (lf 62128917192721) (lf 62128917192721)) (node (lf 9445818464106941382832) (lf 1130537660848177232) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 1122439) (lf 94568939520044) (lf 1098986069003272260) (lf 1122439)) (node (lf 105015642742935) (lf 117654187327504) (lf 105015642742935) (lf 105015642742935)) (node (lf 2056413) (lf 136355548889152) (lf 2056413) (lf 2056413)) (node (lf 136905775456441) (lf 140749300662284) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 14429642887) (lf 100062001127478) (lf 14429642887) (lf 14429642887)) (node (lf 12819284142) (lf 94566456328236) (lf 12819284142) (lf 12819284142)) (node (lf 15906676901) (lf 131949851967584) (lf 15906676901) (lf 15906676901)) (node (lf 3244303) (lf 891803990382395412) (lf 3244303) (lf 3244303))) (node (node (lf 15637880999) (lf 131952334995532) (lf 15637880999) (lf 15637880999)) (node (lf 48933703852041) (lf 963865984212058158) (lf 48933703852041) (lf 48933703852041)) (node (lf 68727060930605) (lf 1130504672546062372) (lf 68727060930605) (lf 68727060930605)) (node (lf 3211591) (lf 96768029818916) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1597579) (lf 3506559) (lf 1071971072335528016) (lf 1597579)) (node (lf 132503030849709) (lf 900818886352863248) (lf 132503030849709) (lf 132503030849709)) (node (lf 48933972254741) (lf 1080963973643862070) (lf 48933972254741) (lf 48933972254741)) (node (lf 13724936101522781798452) (lf 140754334613612) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 24740152582155) (lf 107214061174830) (lf 140750776631366) (lf 24740152582155)) (node (lf 136901614297269) (lf 6715398563727063498796) (lf 136901614297269) (lf 136901614297269)) (node (lf 1810645) (lf 136352864403528) (lf 1810645) (lf 1810645)) (node (lf 2056427) (lf 6789077437138304417806) (lf 2056427) (lf 2056427))) (node (node (lf 19193643022) (lf 5100822592) (lf 19193643022) (lf 19193643022)) (node (lf 1613893) (lf 1080958477025542188) (lf 1613893) (lf 1613893)) (node (lf 16040927463) (lf 74775045799944) (lf 16040927463) (lf 16040927463)) (node (lf 3490079) (lf 1044943972181000212) (lf 3490079) (lf 3490079))) (node (node (lf 1044936280432230536) (lf 136353670258772) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 1044945627757707400) (lf 7379517383576880857140) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1135039063399415980) (lf 137999850078246) (lf 1135039063399415980) (lf 1135039063399415980)) (node (lf 3473749) (lf 8560226089090658467876) (lf 3473749) (lf 3473749)))) (node (node (node (lf 13221601413) (lf 10939367440) (lf 7674737348549831868472) (lf 13221601413)) (node (lf 64324987412501) (lf 136351656099856) (lf 64324987412501) (lf 64324987412501)) (node (lf 65426781003847) (lf 1080963974583681078) (lf 65426781003847) (lf 65426781003847)) (node (lf 139104664330421) (lf 828759097586679816) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 11745222795) (lf 95668451393582) (lf 140753863868504) (lf 11745222795)) (node (lf 2056381) (lf 810742497369554988) (lf 2056381) (lf 2056381)) (node (lf 1892581) (lf 1135024762163740748) (lf 1892581) (lf 1892581)) (node (lf 1720444884832141374) (lf 828759097989333006) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 10773348923200854310916) (lf 138546787123235) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1026937276495052932) (lf 7822239238048180518958) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1621357445551800392) (lf 1130531059349127182) (lf 1621357445551800392) (lf 1621357445551800392)) (node (lf 3326251) (lf 792724803948953622) (lf 3326251) (lf 3326251))) (node (node (lf 11068316684945203691532) (lf 131948912312387) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 100344827939109294114947084) (lf 1135006070465888308) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040911023) (lf 138005219508342) (lf 16040911023) (lf 16040911023)) (node (lf 3375457) (lf 1107982276497424422) (lf 3375457) (lf 3375457)))) (node (node (node (lf 11208302727) (lf 16643547152) (lf 1153055657374416952) (lf 11208302727)) (node (lf 1098981675520925860) (lf 1080973869248479248) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 1108007568553853078) (lf 8456339520) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 136905775538359) (lf 8560181037701221892104) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 46732801122309) (lf 136351521988660) (lf 46732801122309) (lf 46732801122309)) (node (lf 16980091061) (lf 94563100786732) (lf 16980091061) (lf 16980091061)) (node (lf 7315726437) (lf 9298239993616737894484) (lf 7315726437) (lf 7315726437)) (node (lf 3293443) (lf 7674737325460087685134) (lf 3293443) (lf 3293443))) (node (node (lf 11745419399) (lf 136352865214536) (lf 11745419399) (lf 11745419399)) (node (lf 48933166964805) (lf 900815588086579246) (lf 48933166964805) (lf 48933166964805)) (node (lf 16712016073) (lf 17181925396) (lf 16712016073) (lf 16712016073)) (node (lf 3391803) (lf 8560181045397803286550) (lf 3391803) (lf 3391803))) (node (node (lf 130303739076749) (lf 16644333694) (lf 130303739076749) (lf 130303739076749)) (node (lf 1071978771065159878) (lf 954862083492184116) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 141303419363537) (lf 1130533261996294212) (lf 141303419363537) (lf 141303419363537)) (node (lf 3342697) (lf 8560226090190170095654) (lf 3342697) (lf 3342697))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3187075) (lf 936856486444400708) (lf 77978150488493595035746308)) (node (lf 131403519221903) (lf 95661806960656) (lf 131403519221903) (lf 131403519221903)) (node (lf 1728595) (lf 136351656181814) (lf 1728595) (lf 1728595)) (node (lf 7986896947) (lf 138004682096728) (lf 7986896947) (lf 7986896947))) (node (node (lf 13490004101) (lf 136350985904172) (lf 9076861041537218084932) (lf 13490004101)) (node (lf 9076653869361651925158) (lf 117656200593424) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1728715) (lf 16644030528) (lf 1728715) (lf 1728715)) (node (lf 141303956185273) (lf 891789697939456012) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1237129) (lf 1080971125167358006) (lf 1237129) (lf 1237129)) (node (lf 175926223028284) (lf 9298113870836938735660) (lf 175926223028284) (lf 175926223028284)) (node (lf 9003074085041038983332) (lf 1135043461646352496) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3522833) (lf 114361021104148) (lf 3522833) (lf 3522833))) (node (node (lf 15637815461) (lf 16643620931) (lf 15637815461) (lf 15637815461)) (node (lf 99135164195684672269221896) (lf 963865986225324078) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 68726792233005) (lf 137999715860516) (lf 68726792233005) (lf 68726792233005)) (node (lf 3457353) (lf 1153022670682914852) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1409359877) (lf 94568939094032) (lf 127555160834136) (lf 1409359877)) (node (lf 1466419) (lf 98962489376784) (lf 1466419) (lf 1466419)) (node (lf 102762089264516544363790356) (lf 1117009268034928694) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 136905641320629) (lf 1130538762775740532) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 42334217674757) (lf 95662612439086) (lf 9076861042636729712710) (lf 42334217674757)) (node (lf 1515701) (lf 7822203208151649861676) (lf 1515701) (lf 1515701)) (node (lf 1585320401323098192) (lf 9298239987019668127816) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 14020088513050675347516) (lf 8781325797102559870990) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 319523) (lf 117653516058659) (lf 319523) (lf 319523)) (node (lf 55530505150469) (lf 810743594733699118) (lf 55530505150469) (lf 55530505150469)) (node (lf 16577847527) (lf 1130534357481406472) (lf 16577847527) (lf 16577847527)) (node (lf 3260709) (lf 140750776483860) (lf 3260709) (lf 3260709))) (node (node (lf 3020251147) (lf 116561319805012) (lf 3020251147) (lf 3020251147)) (node (lf 7181279307) (lf 819754094670823476) (lf 7181279307) (lf 7181279307)) (node (lf 69826572574827) (lf 1130537658029604902) (lf 69826572574827) (lf 69826572574827)) (node (lf 3178841) (lf 9076734923155465437220) (lf 3178841) (lf 3178841)))) (node (node (node (lf 1006706695) (lf 116561319460880) (lf 9076689898154307928120) (lf 1006706695)) (node (lf 64325524299797) (lf 5100797968) (lf 64325524299797) (lf 64325524299797)) (node (lf 12617969311018801217558) (lf 109956263641152) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 9298276040563618382004) (lf 7231952413996934955016) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 44531361898505) (lf 107214463828020) (lf 9076897092324469669996) (lf 44531361898505)) (node (lf 1466539) (lf 810742499382820908) (lf 1466539) (lf 1466539)) (node (lf 1876131) (lf 138546787385420) (lf 1876131) (lf 1876131)) (node (lf 141304157634800) (lf 96766553423886) (lf 141304157634800) (lf 141304157634800))) (node (node (lf 11611185285) (lf 10939777088) (lf 11611185285) (lf 11611185285)) (node (lf 98531217821732469624815622) (lf 1116992774823395374) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16175145191) (lf 137999849668628) (lf 16175145191) (lf 16175145191)) (node (lf 3506477) (lf 891809493309505558) (lf 3506477) (lf 3506477))) (node (node (lf 90673421238057828838834188) (lf 16643784771) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14027415695) (lf 7896107282434980642868) (lf 14027415695) (lf 14027415695)) (node (lf 62129856946257) (lf 1130517868027969592) (lf 62129856946257) (lf 62129856946257)) (node (lf 3514795) (lf 1153022670817132582) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13355835527) (lf 138546787147792) (lf 8707755023276515573828) (lf 13355835527)) (node (lf 31339772698647) (lf 116553870311440) (lf 31339772698647) (lf 31339772698647)) (node (lf 53332287348809) (lf 136353669611584) (lf 53332287348809) (lf 53332287348809)) (node (lf 135805995245751) (lf 1153030365385375752) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 10182981059645083369476) (lf 107214464335924) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1564735) (lf 1080958476085624876) (lf 1564735) (lf 1564735)) (node (lf 7852630117) (lf 1135023662786642004) (lf 7852630117) (lf 7852630117)) (node (lf 3416479) (lf 8781541969884674048014) (lf 3416479) (lf 3416479))) (node (node (lf 15503515783) (lf 116553870311459) (lf 15503515783) (lf 15503515783)) (node (lf 57729796874311) (lf 954858784151928878) (lf 57729796874311) (lf 57729796874311)) (node (lf 7449960523) (lf 1130504671606538262) (lf 7449960523) (lf 7449960523)) (node (lf 3375425) (lf 8560226081394077073430) (lf 3375425) (lf 3375425))) (node (node (lf 8707709976289488486540) (lf 138551552360572) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1071978771065127054) (lf 963869284760207412) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 132507057856721) (lf 140754334285892) (lf 132507057856721) (lf 132507057856721)) (node (lf 3244399) (lf 9076734924254977064998) (lf 3244399) (lf 3244399))))) (node (node (node (node (lf 1335429) (lf 3416479) (lf 936857585956028486) (lf 1335429)) (node (lf 131403384938639) (lf 963865983540641808) (lf 131403384938639) (lf 131403384938639)) (node (lf 14295916691) (lf 7896107283534492270646) (lf 14295916691) (lf 14295916691)) (node (lf 16577880275) (lf 1130533264412213352) (lf 16577880275) (lf 16577880275))) (node (node (lf 5033287691) (lf 94568939765804) (lf 8560226107782356140102) (lf 5033287691)) (node (lf 9076653868811560468630) (lf 8456503312) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1810525) (lf 136352864239688) (lf 1810525) (lf 1810525)) (node (lf 1121531563521933496) (lf 747675606019375118) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 12349259912) (lf 1135007169977434147) (lf 12349259912) (lf 12349259912)) (node (lf 565315) (lf 1117010366875484204) (lf 565315) (lf 565315)) (node (lf 7047274567) (lf 1130485978969063432) (lf 7047274567) (lf 7047274567)) (node (lf 3293461) (lf 101160975794196) (lf 3293461) (lf 3293461))) (node (node (lf 12416589961) (lf 10939777100) (lf 12416589961) (lf 12416589961)) (node (lf 128107132035271) (lf 95665968119854) (lf 128107132035271) (lf 128107132035271)) (node (lf 139104127639725) (lf 1130537657895387172) (lf 139104127639725) (lf 139104127639725)) (node (lf 3375437) (lf 1153029267752779812) (lf 3375437) (lf 3375437)))) (node (node (node (lf 2483134469) (lf 100066497314832) (lf 140753327489132) (lf 2483134469)) (node (lf 12148170899) (lf 98964502642704) (lf 12148170899) (lf 12148170899)) (node (lf 1098999269653364932) (lf 9298122883533751631926) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 139104933028069) (lf 7305586267904576503816) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 94567463469188) (lf 95668451147822) (lf 8707908152260916215888) (lf 94567463469188)) (node (lf 516157) (lf 1116988376642601004) (lf 516157) (lf 516157)) (node (lf 193520556769360) (lf 116554675683404) (lf 193520556769360) (lf 193520556769360)) (node (lf 141304224719085) (lf 7674584203072756809742) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1368227) (lf 10939531328) (lf 1368227) (lf 1368227)) (node (lf 97926681115941660810297348) (lf 810743596881182766) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16577781927) (lf 137998104690700) (lf 16577781927) (lf 16577781927)) (node (lf 3211559) (lf 1098992666072973332) (lf 3211559) (lf 3211559))) (node (node (lf 11611234443) (lf 117660831187030) (lf 11611234443) (lf 11611234443)) (node (lf 1663115) (lf 819754096684089396) (lf 1663115) (lf 1663115)) (node (lf 110621361578709332567834670) (lf 138001864065092) (lf 110621361578709332567834670) (lf 110621361578709332567834670)) (node (lf 3342681) (lf 1098968476817227812) (lf 3342681) (lf 3342681)))) (node (node (node (lf 1543626759) (lf 10939531280) (lf 8781587028970692018232) (lf 1543626759)) (node (lf 134702322573477) (lf 131948912050192) (lf 134702322573477) (lf 134702322573477)) (node (lf 135804116164759) (lf 1135017065582231616) (lf 135804116164759) (lf 135804116164759)) (node (lf 2023543) (lf 7674728314962298044424) (lf 2023543) (lf 2023543))) (node (node (lf 1225023080250851336) (lf 98961147322420) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 4362575925) (lf 7822239236948668891180) (lf 4362575925) (lf 4362575925)) (node (lf 1892515) (lf 131949851967564) (lf 1892515) (lf 1892515)) (node (lf 17249009904) (lf 140749300678670) (lf 17249009904) (lf 17249009904))) (node (node (lf 99517413499013) (lf 109964249628744) (lf 99517413499013) (lf 99517413499013)) (node (lf 13490512007) (lf 95662612414510) (lf 13490512007) (lf 13490512007)) (node (lf 136905372803301) (lf 138001997414420) (lf 136905372803301) (lf 136905372803301)) (node (lf 3391797) (lf 140749300744214) (lf 3391797) (lf 3391797))) (node (node (lf 130304007577771) (lf 138551552344160) (lf 130304007577771) (lf 130304007577771)) (node (lf 16040845521) (lf 900818889976905780) (lf 16040845521) (lf 16040845521)) (node (lf 1657386792662171728) (lf 1130534360702631992) (lf 1657386792662171728) (lf 1657386792662171728)) (node (lf 3228003) (lf 1153029267886997542) (lf 3228003) (lf 3228003)))) (node (node (node (lf 7305658333200028598407) (lf 783720904101576748) (lf 1153030369411907652) (lf 7305658333200028598407)) (node (lf 65424633159703) (lf 16643620880) (lf 65424633159703) (lf 65424633159703)) (node (lf 1549291054346977352) (lf 1080981565829988416) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 9150697582724241866934) (lf 1044909887320686600) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 5838659603) (lf 900819991971561526) (lf 5838659603) (lf 5838659603)) (node (lf 8523358271) (lf 1117002670293975084) (lf 8523358271) (lf 8523358271)) (node (lf 7852564517) (lf 117656200675414) (lf 7852564517) (lf 7852564517)) (node (lf 3383707) (lf 8781587005880947834894) (lf 3383707) (lf 3383707))) (node (node (lf 11879637157) (lf 117653516156963) (lf 11879637157) (lf 11879637157)) (node (lf 57729259986953) (lf 136351119409198) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040943787) (lf 1130531059885998102) (lf 16040943787) (lf 16040943787)) (node (lf 3522881) (lf 140747555405846) (lf 3522881) (lf 3522881))) (node (node (lf 61026049810447) (lf 94562295316496) (lf 61026049810447) (lf 61026049810447)) (node (lf 62127843418185) (lf 98964503003188) (lf 62127843418185) (lf 62127843418185)) (node (lf 132507057660081) (lf 1130533262130511942) (lf 132507057660081) (lf 132507057660081)) (node (lf 3375473) (lf 9076861025044543668262) (lf 3375473) (lf 3375473))))) (node (node (node (node (lf 1335431) (lf 3359103) (lf 1098987172541661254) (lf 1335431)) (node (lf 8781505959783715651726) (lf 1135002771930857488) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 8929188018558074372242) (lf 9298059833138968330294) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 68727329415253) (lf 140754334580840) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 11476787339) (lf 819750800632234030) (lf 1044943972181147718) (lf 11476787339)) (node (lf 171528109367350) (lf 138555109113872) (lf 171528109367350) (lf 171528109367350)) (node (lf 6241820749) (lf 954873078608461896) (lf 6241820749) (lf 6241820749)) (node (lf 1024123) (lf 936826793187508238) (lf 1024123) (lf 1024123))) (node (node (lf 14765490316) (lf 107214598553654) (lf 14765490316) (lf 14765490316)) (node (lf 1614019) (lf 136350985355308) (lf 1614019) (lf 1614019)) (node (lf 7449927719) (lf 1130504670667014152) (lf 7449927719) (lf 7449927719)) (node (lf 3359007) (lf 107758045659156) (lf 3359007) (lf 3359007))) (node (node (lf 828759099600830600) (lf 963886881576763476) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 114912455598217) (lf 1135043457217167406) (lf 114912455598217) (lf 114912455598217)) (node (lf 139104127590573) (lf 1130504672680280102) (lf 139104127590573) (lf 139104127590573)) (node (lf 3539277) (lf 8781541981979301953572) (lf 3539277) (lf 3539277)))) (node (node (node (lf 9463472261) (lf 13086752784) (lf 7305793459875714990136) (lf 9463472261)) (node (lf 16308920467) (lf 954863182198259728) (lf 16308920467) (lf 16308920467)) (node (lf 1761367) (lf 1135007169977778230) (lf 1761367) (lf 1761367)) (node (lf 136905641205941) (lf 7674584199774221926408) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 3154255887) (lf 136351119163427) (lf 1153055658985029712) (lf 3154255887)) (node (lf 11585104751533025017898) (lf 810742495222071340) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 942183) (lf 116556688949324) (lf 942183) (lf 942183)) (node (lf 9445872513900345131196) (lf 7674593210272011567118) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 29140078338053) (lf 131954482479168) (lf 29140078338053) (lf 29140078338053)) (node (lf 1026937276696404162) (lf 810743598894448686) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 13282160193960349040712) (lf 137998238908430) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3326247) (lf 1108015258624950292) (lf 3326247) (lf 3326247))) (node (node (lf 8633859947400709554314) (lf 1135024766928781398) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 59928551661581) (lf 963869282075672628) (lf 59928551661581) (lf 59928551661581)) (node (lf 16175194343) (lf 138004279984232) (lf 16175194343) (lf 16175194343)) (node (lf 3473755) (lf 828759099599945766) (lf 3473755) (lf 3473755)))) (node (node (node (lf 4764917767) (lf 131952334995472) (lf 140749837107256) (lf 4764917767)) (node (lf 9002857885867424759972) (lf 109956263641104) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1108007568553951430) (lf 6443073600) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 69826975162423) (lf 9076680864566774104072) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 12013723795) (lf 98962489499700) (lf 12013723795) (lf 12013723795)) (node (lf 8389107765) (lf 1116992774689177644) (lf 8389107765) (lf 8389107765)) (node (lf 1990851) (lf 1080980466318442580) (lf 1990851) (lf 1990851)) (node (lf 3195139) (lf 1153022669206519822) (lf 3195139) (lf 3195139))) (node (node (lf 10846928735012479320070) (lf 109964249792584) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 14430036103) (lf 1080959575597252654) (lf 14430036103) (lf 14430036103)) (node (lf 15638241481) (lf 138004547862548) (lf 15638241481) (lf 15638241481)) (node (lf 3211577) (lf 882787996242837526) (lf 3211577) (lf 3211577))) (node (node (lf 130304007577765) (lf 131952335110256) (lf 130304007577765) (lf 130304007577765)) (node (lf 16040681615) (lf 1080962874132234292) (lf 16040681615) (lf 16040681615)) (node (lf 132507192107217) (lf 1130512371275055172) (lf 132507192107217) (lf 132507192107217)) (node (lf 3178857) (lf 8781541983078813581350) (lf 3178857) (lf 3178857)))) (node (node (node (lf 9740205138888510980100) (lf 900827139401121836) (lf 9002947964452679057476) (lf 9740205138888510980100)) (node (lf 135802102669479) (lf 1080980466318344208) (lf 135802102669479) (lf 135802102669479)) (node (lf 1558312547454173258) (lf 131948912312384) (lf 1558312547454173258) (lf 1558312547454173258)) (node (lf 136905775554793) (lf 140746615881736) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 10256777044238822162438) (lf 954870335600754742) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 516143) (lf 94564443062316) (lf 516143) (lf 516143)) (node (lf 15638241477) (lf 136353804173398) (lf 15638241477) (lf 15638241477)) (node (lf 3293449) (lf 936831191234035732) (lf 3293449) (lf 3293449))) (node (node (lf 12416589991) (lf 10939531340) (lf 12416589991) (lf 12416589991)) (node (lf 57730333745221) (lf 8855392014166615818286) (lf 57730333745221) (lf 57730333745221)) (node (lf 68726792478765) (lf 1130538756467507222) (lf 68726792478765) (lf 68726792478765)) (node (lf 3260741) (lf 7674593222366639472676) (lf 3260741) (lf 3260741))) (node (node (lf 11142328850567594819598) (lf 963864884028997648) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 62127843418129) (lf 136351522471988) (lf 62127843418129) (lf 62127843418129)) (node (lf 141303419117745) (lf 140754334302278) (lf 141303419117745) (lf 141303419117745)) (node (lf 3228021) (lf 936849889374634040) (lf 3228021) (lf 3228021)))))))
set_option maxRecDepth 524288 in
private def p34871 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3aec1c882290819447e76785448fa70ccc068807b009e01e4004800102221f4c88f8ecd1d3e3b74104818302ee3bdc77a8eb70a2644aa88fc04d0a720c84103900f1e1e3ffc811911f204a0e4c27f817d06c23e1421f82492232108419f5119800e000488c515190221c4a88fc2071b760854108804d026e0c8429e8d45835201241ee83e1018e44fc01447eb901e1faa1e8c3cd07a2115424a47d3809e029419987d30a72013403c877f064245441b0477f87a20f341038321072235143bf80df01c2447c10251518452453e1a9840ca25713b412490a18a8a0524767d1530fc11f4e0888321009e01e41ea8ec9072210343c081a90bf23b5a3c0c50d00920d0a36ec71301d116de28d800b0012139c2e6856b0a8a1f7c36e87d30fd6131432d85b68e671f143c04333866609a4068805100a6015402687331d9e3d8c8998f4a9d9f034403d805300aa013485090171fb2425409b81750a6614b40bb90991d9e425a850c0d100f6014c027804d22663afc7f28f090196008c086843f1f391cce199826900f601440298055009a3ba48508f4f1e9204dc0ba85330a5a05dc7b58f670e663d0a850c26906663ba40288053009e01348998ea387aa3a8a774c07b00a6015402681112256454477480cb004600941ed810d087e3c9c7ed8f9d1e0d412e25484949f3b109c0038001229d3c9e0268007000205d429681772142427c8258f271f3a109c124911981de446423a50a1801200042758f011f3e4284794904d0492109c23a81490f62454e408872c9e033b3c3998f9a9d9f3b3c39984271e013ba603d805300aa013c0268ebd1dd23a7409b8175084e14cc2968eef1d9e3baa8a8c07b00a6013c026913307aa0f4c7608e971d8a109c7678ec30bfa0e5c206514d887e11d2895c05300aa013c02691171d963f04786901907b604dc0ba8427203a14b4767901aa22f44cc779c3d51d710cce13480d100f601440298055009e0ccc38a9149229a0f541e98ea31d5e060c0bb8ead1d421cce28984eb0012000488b8545015a1f9c0a386ed8dda1cca38ac33301a2014c02a871522a23bcc8958fd89de7034403d8053009e0134003800106423bcc75f8f091fca083c2138feb1d9e3f9c2958361087e453a779c209040e3bdc74f8ef3084e060c7678ef4a2a30c9c0688053009e01e402683a507560d4c0c18ebf1b4a082c10183e107ba451e086913f81be0384896c2d5223f047424a4715866601ec052805300aa013c38a911d22563af47838fdb041e109c7ef8ecf223e3f72895c07b00aa013c10482071dde3a7477484271d9e060c775511d864e01ec029804f00f201341e683d507a6447474b8ec11d8a109c7678ec3223f17f4206511d864204dc100853906c205dc081804b014600a238ac71506651dfe09b8201014605dc02580288e2b0c9c03d80a500a6015403c800b000e000488e83a703063c1c7ed842701d61c54372877f066e13e48a3511d80f6014c027804d079a0f541e983d106a60e5c08680df01c21eac243811d040a3a5c7608ec31d8a3b4e2138ece840b081410082d4866703440288055009e44ac068807b02220ccc768c05300aa013c005800700023b3480b8fc31e1e3ffc81183e3084e409c767902502fa3b447c24333822201ec0298055009e002c003800106663a647658fc11ffa3c3480c83db084e4074767901b02fa3e0c768c4f9049244b419b4ecf801600048a84e9980f6014c027804d06420f5475c8ecf1d3214e42138361087e447c1df840d1da644742f78ed0866701ec02a804f1daa44fc1994ed5801600041ea83d3072e3b3c74c8ed11daa109c8a8c4eb0a26151488a8336a29f11d43d888110e2603aa8a6cea9040e3d228a5c7f10f6544fe056913ea23b13ac0058001223a0cda3d5c495058e047a38fc7ab0e3d452675582071e950cce005800700023c341999018a28f0e5c8a2c18f1ef944f61ea913ca26f44dc38f51438b5a087a8a0c11f090e0b5237bc71f0dee1f1c25a513f864e014c02a80790012001c0008fc11e1a0e9c80c842701d605f438a8f830dca13e43978146a2573d44752cf4f07aa3a92199c42701d644ac199513d87a6087a89dc13702e944e60da8225043d44de41087c6a26b448c25a5133826e14e40ba51318ef620443af51178a26445a897c4eb09e2176221ec4a7087944b6077912b8efe44a63f887148fd320143f4511ba23611ca88cd1190e25449e35186c2a24b20443bd47a990421ea23a5c8170e95448e87387c88f57208440946f18de21eaa890c7810f8a1cc288fc00b00020ccc88ec47522371dec88cc8110f61445e005800109d60cd42a291158ef620443f047f98ff2175a889c1b5043544462638672903f14bc33947f9903e20843fb46f38de61fe2887c297221b0b3c111510b827204ec16a5109836a07ba883c0b904454416379870d01a9440e879830aa203053417181e8a1ff1dc43abc8170ead43f61918325092943ee2088450a1f3187421d50f7846a43d60da82e305a943ce8738770a1e30bcc1788b42a1df1cac876c80f0e6943ae414877786161bd637a87768ea31fec3a850e9882610ea873c8171029439617a90e3861e438609390df8ede4376410871ea1b7209c393c7cf0e4d4366410881ea1af1f7c40787d286270c3c188c81f10421dba15bc313056e0c4286ac2f50249) (ReplayFast.packedGroup 6 0x82c10180c7044a457c0ad80df04860b5474d81db08523fb235ecfe502223f347848da5064210fc22d845502123e747e9835307ba12548aa8c1508523fb4284833e872f03ac027805307aa3b040888e9700f6013435e83970dc91c4e3208696872f0c841cb852b06c11b96027805307a63b1419080791d8606947698ebb07221e0235ec0eb009e014c1ea8ec11d2e096c03d8079087e3e743e9460b846a0a3a12dc0eb01a2014c0278eb907aa3f0a0f2c2db061d076e284804903b6096c0ad40eb9a8a0a0c143828b04fa07943bf85390642083c068807b009e01e40268009000204241b080eb1dba3be474f818302ee3bd42db8eb681d714e409b8321009a0024000820707ba0f8c065818302ee027c1d580eb217a3eac79a9057217216de28a912a81d7002400380011ab2172c3058f151f1a373c82984ed05aa144c2a387e10dc21c4c3968149028e090c12881c520b203ac82a8509084217d435e85b68c17001c000860b1e623e9c36ec249053a1d7c37086dc8c17172c28985470fc61b943b0829d0a26172c2a387e10dc21cb400480010c1613b48ac8147038a3ccc2fa8f388c173c0c6c6824d1f5a14247d885f50af23ea4005c4e30c16002a6acc009000235647c6905309da144c2a287e1045a1b840e08ea49ab33a646ac8d8d22b2380a74cc00900020b5411681c103c215e474c8f311f4e42dc12484f3053a0524750d1530ebd3a662898e9909c6182c0058f3322b23ea2005c513001600242b585cd09ce131486b85469d33002400084e50a1215143f087e30dc21b943968761028e0a74781824d1f5935160f2877f01a201ec027804d2266081c104818302ee05fc76e8ef71dea3adc8ac8e9e83cb1dfc29c8137041e034403d804f1d9a3a648078d4504fa0a2c143828320563ffc6dd8321009a04240808f0f06c20f8c1c99027204a146c8ac8f850a1a01248af809f05aa3a8475785cb0c0a151c0f287e302b61b94121876105393abe36a902c9d430b9c175815a9a8b1dfc0688e99201e013c7668539026e0c84107807b00f201348998211042a04447878fff204635141c9817d06c23e1421f8249183a4464214902d0d1240a26a2c1111b760c846a247b38dca1ecc23a4e9b800e000488b829c9d331dfc068807b02223b423bfc53900f6013c0268e9907aa3a843bf913304fa060c0bb8e9a9d4f07041164ea58e5a051a74dc321009a04241b083d307223b9476c8ee31d66456474d477f9d3201341148ea1014a013c03c877f08193a8674c83d50a7204dc190804d1d420d841e6840b1d4a44cc0bb8ea69d5b13e40058001084e092419b913105393a9e19380a500f20134080804b0052028c0db822c9d4b059438a4ea19d3202940268ea1021244ca750c35322393a6629c8321041e01ec0278079009a0f5474c8ec907220d842068781022204240d4856318393a66027807b0a720c840268e991daa0d8274cc3531d313a563f887608b6f1a6432a420f84d2034403d805100a60154027804d0012000410785b71ec63aa47a78f49040e04dc0ba84c709a2144429681771ece3d0c27685450fc21b843968147038207148ae8f688b6f09a40288053009e01342db8f511e96452489945b780f60144029804f1d460cce0288055009e0f541e98ea51d5e060c0bb817f1d5a3a847538ef304923a52107c26901a201ec0298055009e01342db820f1dce405c7ec8207026e05d4299852d02ee05fc84c90971f32411c8ac8f22841f16dc199826900a60154027804d1db63f447e08ebd041e032c088801300463c1c0868fefa2c610fc02980551fb6013c75e83d9079e368c03c9147092a104c7f79165863e0d1a8a3c05300aa3f2c18f8079228e3fbc1a3514780f6014c02a8421086a44641268fe0841f014c02a85b71db63f040278ebd0406082c6d18269009a0f3c1ec91470b6e014c02a804f1db63af41998fd11f82031c1078fdf00f6013408881031e0e3f2c8af8f7d04923bcc7ee91638bfa45861ce840ca2bf0c7c09a804900513b6e2db833304d201ec02a804f009a002400081371db605d426384d10a2214b48a88ecb1dd605dc75a84ed0a8a1f84370872d028e07040e28eed22bb17dc2d25151826e01340ba852d0a6614dc06583d90222004c011810d08be104c8a89071201a41b478d903f02ee45647c8515189aa131c1a34edb8b6e015402791511d9608247778055009e3a760888e9d1db601ec02a804f030605dc7758eb522b30924779515180aa16dc1038db90666403410b8215042209a403d804d079e0f6406390a1228d445e07791510ebd42860888ffd1e1a0c7c80e8137009a040c01480491f060924779901b073a10342fc90209de70024000851309da42822dbc33304d2034403d8053009e01e402683210b6e44cc7798fd31d7e369406583dd07c2044400980231e123f347f2810d087e11541a9849522aa0d1427f8fef8a1a0692779c2692266445c1ea87d39d7604441c88321081a1e042fe81a48b6f1f4c199826901a2014c027804d1de63f0c75f8da50416080c1ee83e1228e014c068804f0fa60ccc7798ebf00f607d47e98f0902223f347f28fc3041e3fac1f083dd1b4a0c8421f845d08aa0d4c7f7849522aa45647f485b71fce456e27f833ea2b3141419f51578a0a0d1a8aac421086a44641268fec9de7014c0278ef307aa)) (q (ReplayFast.packedGroup 6 0x4bc7834739825e09c40b18ea30a8d1c1e39c88050e0d3c3609781611e133aac0404f078a3201740b14f018c221a0433b4eff825e036c137816301fe3be639d8ef78fe21c6a133c15304c7099c16182629deb1a8418186c71de7436c0924ef189560d4c22f465585b60b5c16c8acc8c9f0bd436e45ab8caa132c32745a78b5613242d34eef8d3e128c05686bd0b1e0734776c8190e9b1fec3a640a187de0f9c05080ca9dd7145c2a24ee98a1a056a773c5710b913b96308864c9dc71844284864c9dbb0c141464edb898e13242e44ed98eda1f9a0a3c12d006e07140a34ed58132032a769c099016d3b4635186d28cf3184432846758cea134c33c4ecd826e3b2e29b81748ed720a415f87790ed5209613c880d904a1d6e406875a9d930c7c265841d068e3b16253843a9d8719cc338828b08c13b0620a861a8ffb20443fe41b7827206dc0144e9f80aa3a7a75fc27102c53af600f84e29d7714941a6c3190699083610685c89d730c64030834e9d6b1cbc400c7f110013ace11a82d49d5f04dc29984e29d5b058c755d0ed0df13aa603f872d8e5a3a9640886fa9d4743b43ef4e9f86320d3403f8e9d8f0a203c37c4e9987120dbc6914e979bb209246b147a5901a1e926acc0430689185e27186a50c2e12520a5c12d006e13b40a54815801e1cac40786da8ddf205437787c90965351624e86ac866b0c5c19a4c1586320d2a3e9c80f0f091dfe09681468d5f1a7c35746ad8d3e1ab2309c6a50c251c5e18b84eb06f60cd2309c61309291c5612484ed00720522378c4eb06fe1512374c29d0e6a203c3ae46e5836a027c06546e18c8e1b0236fc3fd01a91b7623d84b283cb0bcc0f246c38c8618c427146bd85c2163c35945b7896a11ee18783cb8f9a1f3c3ba43c5878a11ec1e54451893211c425744338d46129431c86c4873b11443788722872f1a8c36086c30c22140c27143338df609f600786e10dbd083e04e80b680f712d4364800ba1b21f1a004c4ed028d001e068805100aa013c003800b1ec63aa400483db1ed500260038051001601540298f491e9e060c7b38513000e0144005805500a63d247a7804f1d52081c0c18f6701a23d8c03d8009000205dc7a184ed0a8a1f84370872d028e07040e2822d0bee3da2005c00701a201ec0288053009e002c7a88eab1e96060c0bb817f1e8a083c1f18f7084231ba438b420f9ede144c2768f59001200042a287e10dc21cb40a482491dfd002e003805100a6013c0058ea284171a2c36b40df80f2045a005c00700f60cca003c0d100f6014c02a804f009a0024000800b000e3b9c80b8fd9040e04dc0c1909701be4264299817504fa0a2c0bb904721363e6428a84ed0a8a1f84370872d0292092479140df8306425c0888f23208e45640bb8f98800f002c0298055009e037c75e800707b63f7a003c00b00a6015406f8fc1041e01ec003821100a601540278ebd009a032c7838fdb0026014c02a8397041645121cbc29900a601540278ebd07b20f3c6d180791fba06947698fd10a1a45942108e9b049a3f8412dc433086a1252003c00b00a6015406f8007042304447e540078016014c02a804f01be3af403d820f1f82001c06381011e0e3f6c1088fdd0bfa451402a80531d5a45847e8421180f6014c02a804d1da645647e8915f1ef9082e013801300a601547568249073a3f42003c00b00a6015406f81111f96001c026804f00aa014c00580df1f82044475e80cb0026008c774810d1e0e3fbc7e840078016015406f8053009a013c7e08f071d7a031c1ec83cf0406082c6d1820f000e000438a8fd1227e457c36e8f7c81bf002c02a804f009a04dc06f8ecb04b63bbc1048533030605d4775828b1de21454108425b8016015402780df1d3a3b2a108c055009e3b2c0c18eeb00f6002400081771d6a13b42a287e10dc21cb40a381c1038a08b42fb8eec81bf002c03d8055009a084412d80df040e032c1ed83cf07b2008c088810d05160a1c14185b71bf20e5a2dbc183072e37346ab8df522b205dc6c543978012000416a912d03061af40bb8397216242a47cf8f290b6e41321cbc397215a414428d8699001200047808fa309da15143f086e10e5a0524121824b04923cac78d85090c2610cc32846bd8bfe1af21cbd04f1e5a42ac8ac81771f41037e02a800b203204447fe8f0d1b72096c0268211041e01ec1ed83cf07b2407406f82870506040416a83970196004c013912d00aa3ff4372817d1f063ab4124900d073b3a6c1ce84ff08420d12372c0551ffa01e480d81a91da640342869165084210cc74d824d203d0e5e1ed901d018e0e5c80d90210bf21af617686d4872f01347699159201a457c7c140df87b20f3c6dc804d0422043401180df01c2032c10a912c84b7002c03d805504b6081c1ed843f026e04440848f2722a1084604f82110195096e21f800b00f601540848f0d20323e748069151042e031c85040eb8cc612ec2a2400b81d6083c068807b00a6013c12d83971d7e3f940888fcd1e120c8402686bd00163f9c295836107263f4c756818f1efd076e11e82d480170f8c7f5804d22b23b4c7bf8fd30016076c065400b87c63fac7698fd322b23dfc286813507ba0c8404f86e500160d543c046e58a1a012409a81df02b6090c74d842122ad002e7f58da51fd215e400541db8a1a012409a8da5009a) (ReplayFast.packedGroup 6 0x3ebc28a87e70a8a13a47d68fab8a8e172c7be8fa91f621adc36a476380ca202c08b85391c7e3e347c28ecb20b2081c7d58eb70a26013c85b86778dfe1f143b187010eda1f9c03285451efa13942748fa91f5a18447d8867d0d6e19dc7e6864c901738fc7cc8055101642da075c51501d50cde18b8336a26304bc0b150d7825e146489841d78aea075a84dc2e705a941661048eca9fbf04bc85581f91fbd414e28b8d58a09f033403f4ecb80e204dc1458eca9f9b09a47e6480b8e021db43c680650a2e0d32075c7e7101603aa826c4e91dd540a60178080a04f031c014501f88860d3a7b5c5171ed53b663808ed90a853e9e752808088b3116486b40659f4e40a40324fd387c212527a8c32100e611741b04eff8a361fbe2b587d58b7213143f688110fa91c7602e8efe80cb3e9c84d87ef1efe3e3438e8e3f00a601940398f451ea23ebc2918fa5088a12f27a8cfa71fa63d42032ce3f0fde3dfc7c68fa70e3a14ac190806506c60d8421f901f204e3eb480e8faf08ba045a813cfa7209e3d463f78e3f1f4e1c740328fa507023e4c7a88734a03b014c29190589ea3414c0cf47ef9ea23e9a006c51b00190fbe126877a87d70fac24583ee8ef709c437480848ecb20143f7471d9f3201947d38fa506ea452225eceff1e05061e4108765057d00362b586631006202c408876d0faa1c74262800d01fd01967d384bd00ca40a403a8f7f00d238fc0398f45009a3e343bd9027030d1ec62ae84e28ef73dfc7c68f4504de3e140c385230a3e3ebc7d585e51f4a1cd47c9803301021bec37f88110f8a1dec39e8f631f5a3ec427e861120391cd6295904c830f09bc09781630f621cd2032c4bd00ca04540c3515581b6109c01d80ee9fbb10a423a41879f4e061c25e471b8c2219c20c3c0650222061c7bf804d1e8a38fc7cc852506323e94221834f0f621e120c3c18700cb3e647ee80671efe14947c680651e8a09bc18c804d0e353fbe2218fee8bb713ec2b885db0b493f7671f8f99009a045c0388fdd1efd45460178f9e9fdf0c642928fef229b09bc7f044bd9f4e12f48a4d09b1c7d451e02e85231dfd4166042860d0cc6416439f50bd8cda0a4a84dc19b1f093d660308f589ffb120422f471b9f4a110c1a787890fe21c6c7fe50998cda119282ac31f06893fbe7ce834e9ecf123c245845e8e331dec408806120a919e64078718897b3e9c8148f8d21323fbc7b3852b064219e425e84b91ea23dfc02980810dfe1f1439e808502c63ebc80f867f06c23eb41c984f51f25426684d86791fde451c7a290bd1f5e3d9c04086ff0f8a1cf40429098a17b3d9c2958321097a12e422e836107263e4c27a8fad0c2219dc134828b1efe014c85e51478cf23d9c02880810dfe1f1439e913f213145161398662a27f12f425c913184de058a896c48f08bd44ae18f80470685445e0fa85b89fdf3e647b380550cf212e47d04f599fb23e7404247b1901e1be485b46798cf21ec47f74085825e02123d8cf850cf2159c2a981831efe04bc02987b11f320c841b0901f1ece020437d87010dfe20443b687c50ef61edc39e81630a463ebc33f8fa51eb23eb280fc27104de407c7d747b19f0a060c7bf80530cf23f4c7d791170e7e1db43c690a91f4911e63bd842710221ec423c45918ad6164288ec0db01fd19e684d8f511efe19e47d78f671f0a3c2488bc523025e058c13881991f1942f67848162a0570c6413b8f2b1fc23e767ce878a9fd3014c04046799ea23dfc85e8f991fd219e47c24fe9864200ac0198f9309fe0e4c1a14679a0563e9402980810df61bfc40887c50ef61cf43b18fe900a604bc2948163053a130428f82431f5619e42f28f93209b13fc82650d788a6125285ecf511efe014c7eecfdd00a642da85cc4ab092942de7b38080a163014c7cfcebb1f3e1e12855c51d0699080e408877b1ec5075e10181d7013e06fa854c0551fb1428630a82d485130a1414482d4a137014c84ccf511efd41663b6880aa0af20443ea84c49fdf3fbc7c650558f0e3aea829c5fb1f613fb600180fe9eb314ac7f683931f260c5c0198f589fdb0c841b08fed2299413e3448fb09d7f04bc02980858a463afa041c08300020212826c3930ad1411e18b8033066d40ae7c6902983323e12813c5231fa63eba7f4c26904de3fa480fc45d1e894076097852b02c6147c7d585e30ad20d4c3384ffd81fe036c7814fef8d1e3ec27f6c4291e053fae0de82d49fd314ac19083610cee0e4c3088f931fce3eb2752cea50ef53f9e0198f628cf300cc19b8f6308423eb427e86789fcb146c2dc4fe1825e14940b14ead825e09bc75680829fbf1e2c7ce81609fbb1c043b6878d1d753f6618c852108820d3a7e9c6831f613f36121829c9f970e2c7d24f2d9e5a1cfa7e1c0811f831c043b687e70a893e866ac80809f3f203c37c80809f3b1f1439e4f8389b217227bec4e70a893dc67b485449edf15147b5c34d1ed31f4c3ef4f67805e3c0a7b1c31709ea3d6621283369ea3060c7c24d598e021db43c6834c88cf0c841ca8d5888cb119424484669e9f104c2314f4b8c2214242714f43884e0cda79ac05101fe000c0404f3380660202798c2771e1d3cb63b687e70a813cae290844b069d3ca677580551e4f1f940408f238f8a1bfa14ac53500d20d82149c29305920a5278ac03f1da51c5609687149e1f))) (q (q (ReplayFast.packedGroup 6 0x3b3c7ef505982923eea7f7d05921763fbc77d80591e7e43140cd90c906e614648578197031a418c7dd87150e5643b40b081f907a64332007c03b062e036c0079154a0b343141c2819b21914136255845ea03f17a48684719884e1c6419b4fef9e7e065c831819b219243140c68fbb203e1c548a987e11fbe0e141b98fef217540ae894872ea03f146480ec1811fed3ff61378f50840f081c0654fef87aa42ba7f0c7151e7d3f7e0c68fbb09da15127eec51902c11d663ac82789f9b014c8144fcb95163e36549846b1501085e10b8533227530567c68c1484b7017c12d4fb18f8e12ca7d7c4b30ece1f227d6c23504b93eae11e8e849f5306f42714fa5843e0b3c0dd802901c63e66244848f07d93e4e22286629edf145c2758f6e8a7f445429f471787761c5a7c6d14b0f113e1602e90d688f311e40ba4e3f89d638fa7bfc5490fbe3dc63e987e69ea313ac0b140af815e09f27a5c4e90a893d160218f4389fe0d0a3d0c26f1e011c6e294867f0e351df63d0877c8a93152425c85469e57328c07e8c1c9e5301a440b4f0f9b161252786c305221d3c1e1678296877b0ef419a4f0389d6150a780c7e71df33e7475b4eef8d36184434c4ee98a0a0d0a764c489091e0fa2383c1f9018a1c1c0b04ec39d863e6c1b28f949d870de41b68f90902312044084ec181d2003e894800e904314e41b048178a560d82408c48507d1203e29b8ec28e73146439c480780a63c32402c3771e511bfe28c86fe8ff714747ef47f180a61dea3eec0611fdd1f6e1708eee8fb3005476447d786e641323e7c27120390fbe02983ee8f9b017489f47c5863e3d2a3e1c06120551f0618c8f2a8ef301848a6420d8bd20832004c12d00111af634f86bc8dc31a8c37046b58d3e1ad20a2c12d0289050e0968142829304b40a44331862e0cc20afc12f02bd0d3e18c834e82c304bc0b046cb8d421b2a363c6a10d8d1ac634f86b086a30c641a846b38d3e1aca364c6a10d9105d61bf81748e531de4394470f8ef21c3a3b4c7cf0ed11e763e787cc8edb1f3c3ce46e38eda1b8a375c76d0dd51c263b687088e031db438047478f8a1d1a373c7c50dcd1ed63e287b48f171f143c5479b8ff61e6a3c7c7fb0f1d1c363fd870c8ecf205c3b34745902e1d123ccc8170f311e4641087908f7f1fc440343b3900a0eca3a1c8050e851e8640287a08eab20443aa4233902208ca3a0c8110e811c0e40887028db7203c36d44c58fba13123dec7db09891eee3ec84c48f731f5c262447f8f8611fa3cac7bd08fd1e4e3df847e8f231ee423f47698f8211fa3b3c7bb08fd0ece3c983b28eab1e441d947478f2a0eca15fc769057d1d163b382be84671d5411941b38e8a06ca3a1c74303651d063a081b28dc71d1c0d9400f8dc6003a36dc6db001d1b9e373800e8dd71bac0074ebb80b642aa75bc0611fc13a8e1ba90a89d3704d47744e858d4a3b020a3c4f3028d1f9e0308eba8f6f0c7c8ad461b8d4a186a0dfc139037d056e09a815a86830c7c1a045798d4e15e2360c6a30d811afe35186be86c30c841b042418276090220fc325083d1b1635186c486870c7c1a1433f863e0cfa3c2c5351ea11e0603a91328ec30c7c3c04677859e0b2c147434b8a2e0c647b8834a83e70dfc3b040eb8dae18e436a406581d6043c03241638a3204bc33b816283db07b416281f28ec712141f640659d0a019239fc5c30c0901963c28064897b173429f429580ba04bc88e8ef91e0d01967a28f7f00ba1d8c03285191f1a1cfc1b18fa5097a0c8414a80ea8e7f3e947a28763064203ac0328f8d1d0a3dfc097851904de3c1c39f876d0f6e1f9c37885451f2613941ca8467084211d414ac43f088a0a547d74e8581d606047c24175807605d271fc5150cee3cc26c6c5052255202e18290f68f5f1db439f47a389063ff23c2c11501d51d8e7cc80651f4a0dcc7818517063203ac3b18f4508860d3c3c2880f0f5e11d42108429084e3eb47c9878d8a120d1618f804301220d123b1c10f01d51d8601d86f1222a05d237fc0850cef3a8c2a24347891e11a2141c4ab08c503ae71f80651f9603aa105c42d03c31f240ebc8170f4503ae71f81e11efe014c7818e3f1f4a075c07581e11efe019428c843f20521c043b687b70fce3f742a38fad0b96082c7d841e1850603aa0bac31709d63d0a075c1d7087e3e1471f806510160784026805300a2013c7bf8f451d6e04dc29c845d040e3ebc0ba826901d61db43808083000e3b5474241e190163e9471f806503ae10fc78190290e021db43db87e71fba3eb408b845d1f5e14547d541d783ae04447a281d7068e3dfc71f8fa500a242dc03285190e021bfc3b687c50fce1cf42a28f3109d23ebc0f08fac868f075c141c17f1f09078603281e11efe146438086ff0eda1f143c6873d1e1e09a478085351f32096e18c901e83c314dc13f8f0083af38fc0eb8f7f00a6019428c880b1f1a3c0c81486ff0f8a1cf40428faf0a6a19da0ebcf03022e202c29c8073026e3e1471f8fcd009e3adc103817505060a1c134832107ba0f8403287631f5e145429e836107563e3412d81d70fc61f943f887c50ec21bfc14e8083049a001c7d68e850a12011c1a341d780ca36342a28f7d0a8e13a47d485cb1f623eb40eb86b705aa07842d3425b9b1a108474d824d04b63eb27e6ce3f216e1d8c380876d00ca) (ReplayFast.packedGroup 6 0x3a02003c00701013a4e1f190ae8e0700cc7d38f628bcb1464378443589b219421dec1870e920732058c02f070242a204acf3f1fbe3a047e09063077a3fdc0178efb009e179425c84352176033c03e86fb0df2454c8768161206a07d4058822d038202540a18fba8163407c03f40959fbe3a0479f802f1df6013c067807d0df61c0c0e081dd1d26025405844358bca12e479f8fdf1d023f0483183bd1fee00bc77d804f1fa640d421a8081100e1bec0fa870322a608b40e081431fc23eea753c76f061d050e1248142886b40d479f8fd31fbe3a047e09063005e3bec7d090c9086a1bec37c818f22a643b47dd902b049207d475345e59e7e3f7c740802f1df6013c75d90c90bca3d0c04045e5877a3fdc75d90c90bca42ec81a8f3f1fa63f7c7408fc120c600bc77d804f0df61be4381915321da1c547ee8fbb03ea08b40e08fe183ba3a4c04a80cd01613aee2f290bb206a3cfc7e98fdf1d0200bc77d84350df61be48a990ed1fc207d481544359fbe3a04027807f086a02040668e931fde3aea815c3bd1fee3f7c7408efb009e01fc0b085251d753f4e03f85eb2069179679f8fdf1d020ef47fb802f1df6013c03f80cf00fa3c8c3f28fd30b9640d42f290c90a320e242a14fd3a06a3f7c740914d1f82418c1de8ff71fbe3a0479f802f1df6013c067807d0df243b437d91531fa643247f081f502be1f4c89287e7215e4314854908f072629340c7829b20b13f86116818f03821dfc7dd4fd39fbe3a0479f802f077a3fdc77d804f019e01f479187e50a320e242a24fc19fbe3a0479f802f077a3fdc77d804f1f82432428c9035218a0e2c7e686fb0df23c8c8a990ed0fca3f740fa8fd30a86172c116818b038200247dd4fd389da062c7dd4fc38a1a40aa7e0c19920693de630a82409db33a5414e43bd877a40d22bbc50d009245922a3c7e50a9106fe2bb81be877b0ef40c190c8877b01fc77d8fdf1d020ef42a3838906ee42ec75dc3d3215d151e7ef8e81009e05dc7dd84c9806202021dec3bd02ee3eea1dec6fb22a605fc7f09062840f1364264865080ff01fc76c8efa80ff081c1de90c9219a3de42a38fbb09da144c03f85430ba242ec7e99132840f43341de90c91ef2151c7dd807f09da144c2a185d121763f7c740804f00aa44fa03fcf79040e3a4c7ef8e810fca3c8c0038fdf1d02081c7498f790fca3c8c75d8efb0fbe43341de90c90a8e3eec276807f1f8642ea76cc3bd2192151c7dd84ed1ef2081c74990cd0a263f7c7408fc11d7700b4027904e8a8f43148a486f90fa63de41de90c9219a45542a385d121763b648678efb1d7642ba2a3d1491e461f947bc90cd077a432428985469db3452437c87d3077a432486685d11db242ea8aad1491e461f947bc83bd219243347ef8e8100aa42bc2a485d1219e42ea8a4cf79040e3a4c7ef8e812266001e0038082a2673de47ef8e81040e3a4c0168080a19f433c847911d87221d82867cf230fca43341de90c90a261bc2815c04920a93f4e37c8fc38fa63b667bc90cd077a432428983d5069a42ba03fc02d0a2603442e88ed900fd3e867ef8f431d013de67ef8e81077a3d0c8644207877a43247ef8e81040e3d0e1c590c481df03bc0a44207a06a3f7c7408f43009e3bec04c80531fee01341034f43877a43247bc8fbb09da3d0c86685131fbe3f0c7404f799e863f7c7408fa11df6013c0408fa11df63de481a4fa1808a40d40ee8ed29ef33f7c740804f077a432486686f921da05dc7fb81f91fb93d0e7ef8eab1d013ab61c8912a9d5700bc79f43bd877a40d274fc4ff223938961ee8fd28f6f092c8aa470789fa1a242b444359fbe01f474043bda19a3f7c740902b1e863a4c0c18ff70a3e0ef421a8efb012a033438344359fbe3a0489990af07aa453485d43bda19a060c7fb851f1fbe3a047a18e93005a40ac1de90bb086a3bec1ea8fa08a3b13e419a44358a3e00b40668eaa877b43340c18ff70a3e0664831818f1f763f7c7408f431d2600b48158e2501a214748a48e9f00fe3ab477d90af0df63de4037912522a6205c1de845b08aa0f7484784951e7e09240a484f7219e10d43db515589ee05227d0cfa1215d14761b18fdf1d023d0c749802d20564334068807f0df644941de851d211d0ef627c83bc8a3b0e4c857851d1d3f00b40688e9ea27f44fc8574ea19d420a72815cfdf1d02014c0c18ff681df40ac0774f43a19a060c7fb851f1fbe3a04029818f1f7600c48aa8f4302c207e477d83d5215e3fbc7cf4f719ee21be27a1cfdf1d0200c439e8f2301020d8c8628381211e011c7a14fef9fbe3a047f7836b008e423a8aacfdf1d0242ec8a690cd03063fdc28f8fdf1d02014c0c78fbb0062066483190bb22923bec04c915501021be4876910f1ef201ac0654ea79d4e050a8aacfdf1d0207d4403514d870e43128a4c51f00a6033c755c1f900fe3aac0b0513f87aa3bea899cfdf1d020dd4862511d87260d0a7f7cfdf1d020d8c1b58fee8a7f14fc19a403b807609240a4510f80ba09bc89850f7807a0da40a48ecf1dd5435e11a8305052143462408462a173040c071471980761c6285bc413217142ae01e84f9215209243c186ed029142a62138336a03b3dc43954fdf9fbe40d27f7cf43211d3f7e7ef901c8f67096c22187898f661e227efcfef1e7e066c0cb818d2192418c7dd85190e2a)) (q (ReplayFast.packedGroup 6 0x6840e48b22a49b128c6684f438566321416d92311e862c8c9268c4105e20c3c3b890e70d7a3342927c1550351199e114830502ca18141478667243d3d0e1158f42a49b48c492652439a1a1b541599242a49b08d490c524b89c648ec0b9828ea49305542715247859e07c2921d243248b159c34d5243990a48c616d9231103a1bd4920c2f5061d48fe20991f6a463187432092310d6148f609e81caa477199c33584e2a47302b40e6523787e648d603c80d8a46716ec2df84e2a4631284671522f85ca047a915c22b245548b62058606a4570244914c14d0351489e25583eca44b0b8c1138159244706d40f5522186a6119290fc5bd0b82138a36fc2ff0dbd3f861808fe080f71a8403d51cd8a324732854c2db215146ee1ba91baa1ef13e487b447986fe11e27a8c37f1ea13dbe1b48f6e90ab190442a521d8a120cfa8fbc4a723ed47fe11391fe897b144c25e521b89d246f28edc4f723b545ee20d917aa36b00bc8da521985ca0982815c2e320553f361c58fcc828700e40a14233826608ca0d9c13103651b8e09886e28e8704c43a1474182621d021d9c31b07651d5618d87548e8f0c6c3a34f3f85fa3cfa8fac2e723e9147601e851c9d77018475d514989524522867c4a1219d3f9e1c08fe6a29b0b848a647c180be1f028f1c50723c5460e25491829e8b0e847a2482180ea208274dc0491d35485e18190dd21b2485690681250cae03cc231521389360fec25a52118ec236340f44855846a2152907c81d0dea0792906c3030d8d482e173864704c148260b28edca40f0b641845205a1ba436409282730d8d480e8ff84e30d4a08e487a5201846e02628ffc1690b82444a1cec39d024947f625991fb80161b1a87dc46b21f53aae1828eaaa3f3120424491f78c8210ea8fac63b0d7d47ce16782c31fdf05340f540998436087c04c8fee9e870b8c158814d1e8640aa8f8c3ff01a947be06a870b21ba049a8f6c06d1d9947968f283eca3d71bdc09351e9949a479e1fe8c4ea3cb3b5403783e684d70bc40d68309057e09ac0fd51e3808a079c0ad51bf8a0646fa8f0c03309d620128efc03109da201225ec4e7097947761cd8f44a3b709440a451d984de058a8ebc6390d814756035810ca3a7043c23147fb80c21fea75ec03d09f21dfa010c0211d7900ee27c803aa3a3141475651cf87223ba289ad1350d6503be27b825101dd3aa627c803d1d521dfa8e6c4e70a85472e86f830ca3931d343b947dd86ea1f728e3c4431d394716292871c873f1414021839f0685470e084866d052121561538260909f2154235884e800f00b400351c180aa0d3a8dfc5711d5d46f628a8544a377015404051b989a216a2376c6ed098946de2208e9ca36b014403e51b3877e0e0c19a51b187aa01928d7c32107e146b617a830c8dc3129417386e08f1311043c48fd8a357059415481a6a3530abc08b51a788e229a28d2c2b5022d468e192832108c146862828503086d42a624e90a8a2931b348a4519f8d9a0bb42549183224e18ac8ca519d827204dc10c519b8c8210f28ccc4130871465e0dd821ea32b16642c984e2a32718cc32284e2a323134c26386508e1f1c3c3e8518f8a9a0d641d1448b891e122c231518d824e074689b84b28397074415c81caa30b08a48c2518ba1b24374181916b024e16b405c83f0868f12ac1a383f0a313104c25583531de211848c3c65701e63bd28c2c1650439460e17686c09e53128c794914ca30312a48a4515585b245528bfc50b02b545f60b3819e844312ac1af83f0843b0884165821ca2f712ac0818462a2f3059414946138c26107a8bbc5ab207519de0b28677043545d637a847e86170c2c8b9c3110d8d072609e81c8a2e306b43ed516f8836038a8b6c5b322d70c0c36451698b1232628b3d0050d6e401a8b1c3b7014545861fd87f8886b140c21a85a49f07134c7c1515d89461aca1dec1ad0779450e05c9142a2b718ec12f515983fa1c9c3a951578a16141c3625155835a07328a6c58f09461ad28a4c2ed224d1af625186bc8f3f1bd43cf513f82e23b72899c6e70f7944862cd859509c543ce17b86c6a19f0b7c31286b0a19b08d4864c14d04b9431687986b0a177440c35850af8cae03cc14950a98616426e87986b2901b1db41e0475b901a1b1a391c75b0e45423e2848342a0c7436436450598476105c071504fa1ce1ac281ac14d20561adc0f5502b829a097a80fc41308c13fde1ae84e29fdf01b40144fe18b661fe27efc5850d593f7604381a89fa70d7c08384649f8316748934fbb90361e7425747f98ff21b227d0c3030d8e436c0934f498c26194267cc66119f13d0e16781ea8f4b1e942164f3f8cc21b1a3b6c76d10353ca640c879b078d3bee079865705213aae0b282188dbf02b405f81270dbe38de38687249c6b3aac71b806100be38d271bceab1c8a017471b4eab80a2014c02a8f489d3b014c1ba852501023a741a74e8187363ca26acc7b704963a8204ac03d0f6e44847b1407f9fbe3a04755807f012a0f8c8578fdf1d020f6c85d83711ab13aee29281609d27194432582352135356681a8d59012a060c7fb8e9300fe3f7c74083e31f3e42ba749c07f012a3f7c7498e809ab3025403f8fdf1d023564749c0551d25356604a807f1d263f7c7408eab1fbe3a0486483770a2e356475d421780da085a75dcfdf0102) (q (ReplayFast.packedGroup 6 0x191c32291651f523fbc36b918103c6079c789900b202a3e2c0a1872f22524bb40014fef836a0b9c2ce82271fdd3ea607090cd0c76495c7d49038a19b0b9c984503985ce12a408f86d72302165c0f181e71a062e4c92385b31dae40e493e85c90a4e3f727d4c0e105ce433407082e70952047c35183071f524baa8f9d1f325ff1dbc15b52eba5720b5291cc1ad24714b1e32b920ca4cb03cc9104fa98b3a4b1a070d25705ee03844e989d705ca4bac59082d925fe34241599315046a486412e863f0c5e04f49328b95060a492c35384d11f5149960d692650e92071a98ac0e124ae4bac59092ff1a120acc16c9315187d4c5e91a8116a62b0bdc187876f0ee6437486c870d1e7e33d4093920d22d6049405c86570b5a03cc255848b022e48dc1f65313846a202c18286a724954bae97582b301c20b9466789d713a6495c17b93131a0a1b541ff814d04ba0b3c11b9315172a08948169101081a02cc05a8567254200a298acccf07fe16cc932870b0fee175c2bd81f1014a02fc06a531393ae274c15982e5029a08ac2b1825d03523f741678237011a00a40599100a62312ac410530f8c82098a986c52f0cf54c2e32b85ad0d954c0e0668e52a4af342c15993030c760b9c9858b2305b212a48c186c5247a0bd492b530ba6060b9c685863b05664c262548263023e079c36253078ac20ea2982c63b24314c0e0708d0ca603162466752ff815a333a97ec63f02aa098a97dd15505b2495e3a59256a5f30c3c16c8b1ea5ef0ffc66052f58d8a4bc48c952f39e2a069a978c1bd0af14a169428460a5df0ffc8f752ed884e40c291ec2e50952047c052857b0d6e48f2975c0e11a114ba68aa92650e914b9e1a983a4a5bf054c12e529985e64382070c2af01c14a467a18ccca5071dbc8f9d0dd235749845c94fe58716329a078d28701b1038617291f301c20b6c35480f105ee1b54187876f0ee243643a590e725223f942c386b3218a4b7a7f2cb1f241a4a6432b869481c33f940708235060a4864114816524120a3c23cc1090e36043c8d540e181e20bdc8f98fe505b6038411492830ac64b9c3ed830f0ede43646129205241a3c2c801865720021a5c3898479243a3fea973c2290b860b6c445888715b64ad457f84a30d62187490c826305920b3c11b8153204e087a941d1f325054b7e35792df039503867f285c30d52102c114856501224a7c30381a9034e1b4c0a98167022e0eac1d48353021a03848fb9164a5cb0d4c1f552e38c5e4862970c10706b6119292ec3f924030ca41e240f1a3e64972076c2c9059e4802001c0f1000603b296fc13d0c3a098a96ecef324193bee9068efb02494b662b18602a4af1dc418751f39fca495c17b82db061e1dc487382e3044a47ca95ac2f725bd450e8b59143024d495e7f286a90486072492b8cab0daa341c202840d044a40b292bc2db25b249027f2cfe505b6495c17b830f0ee2439c96982db24f6495e7f282db172e341c92b81e4a54f0b6c93dc2f721c3438418750c5892e4a1a7f2cfe5046a486430e82db218a0bdc95a830f0ee2439c35884a324c22dca862c2db172e33440f284a32189438e35392a69fcb438c93d82db25ba2e5c5a58fe525bf204c40e8777a40a1dda7f2d2b5024e02ec5b984a30382172c16d869f0d661ac42be861d24320c3c117876f030e4364371916b241a1fd47f252b585b64ad296ec2db03ca4b663b890e725b14b6e2b08696a5b30b8c11591f3829a47ca96bc127017e2aca91ed23d04c54b5616d90e483ff1d440ff52d397223d0c5b952d18c3a4aba955c1592515438e87180bf255544168828724a3e7097413191f30c3a15ec35752cf86124b3686f8124a05718fc81552cb8c3a4b262098ec4a1c749ec16d90e2a58f08ac8f952c5a4ce317a813c0c9204d4b0e0488116a58304f412e52bf817e0bfc09352bd8aee0eaa95dced500223b4a95cc2e303b2097295bc64b04c14ad686f830ea4db1594114926ca56703cc08b52b181e60492957c14d04c5432617190c8a55b0bcc0f290e1817e4382955cab30fb62dca954c2e321994a9e0dc82d4a54b159c34b52938b0a4a4a951c23724310b1616782c51f514a860b3808b03494a7e0aa8091035146be19191aea53b0b3c1628260a53318743209298a53708e430d52998d5e1ac42c384a116114a5e443888b09c54a564e289c909c54a4e2c38afea523332c3ed8b1ca51f1acc92dd25b10394a360f38262a51718fc1314579876a15e2944c237005143d617190f5221608e42715287814a047a942c48f07cd3ea68858fa905a949ee179927aa5072c7c3ed8ccca50345941d5527f8c3a1aba93ec6e51daa440293dc2f1169549e611c82d4a4ef0c7c19083a2a48f02fc5c94265a48e099293ac4a7023d49ce0239164a4e30acc640526f8942161c359526d82ca49ae04881a6a4d302441d552678b1e48e2932d0dd24c1498e1789102a4c302fc093525f85ea049a3ddc7bf0f7507260e48bf6a4bb2c8c66887db85b61af43ed881d057a496e37a830ea4b30c3c92bc77121ce49567a18cd0a4a71d348aa5251837215e20e4c1c91a1548ae2b2922aa49b0a6415b5243814a48f2918c0fd024945768f982649e8716148ae41c99a1a321416d92430ac20acc7a1857b246249343598819103a1d3437a81e5061e2e5c15e82f10452310411a81652056) (ReplayFast.packedGroup 6 0x2e4959817b04394d9e0dd9162a6cb04e409b821aa32f409c8cb5363876a42da9b0c16909c5431617087491026072c86286b2a68b141c2d1532f82d20872991c2350c7e18bc9254feb8d4e3faa2e3c5c50b8e138a93cd0d926461a8417d90dd21b2049c13a80b9030e06ac10f5197843a465c0b8802884eb0bf49068275024948b635292788efb011413141bf813e06fa204c77d081144462b2922c8c030abc300464b8c22444432552b185ca4b7a188c31126bd18069a282ff0c02000c99746018c024ac43669338a6bf0b64187535d815a4bba9adc1350276097a8f8c0ad23e13fde1f683eb076a3fda9acc64124314d5e2f38ec8a5d70bfc9754efb8606437486c8efaa6ab12a4917535184ba142c13052b1a6a2180400192b0a6a7195c23452b196ba4ac45ae803715da24dc49d91830c6646042bd919518be02b40d68301017e498439087250e961c343a881cb01a607ec09e807902ba153c0d2535180063212776c79903ae0f0c23e842c8c0300dc9a282ff26a23bb49a941fd835a1c84392874b0e1a1d4406a81fd07e616b4300857b039a45541708c82a6a706b40019219190608bc34f82e1057f0afc9304eed8c3a3bb29a8caed16422c8c16d934921be4b5a776c0370006320c5ae8aed035a3bb462f5249a432098c11c92489fdf02fc7f79260857f1c9c15f534f834206a4033913aa69b02fc7d04e379c6e034a9a5c0bf25dd4d2617b830e838f06b40e353478ac21a6a9a2c00316b918062b18600a6870eec28e53418c7e18bc9194eed85c245347769266a67f14d4339433386660202975d2eb1a194cf632b8698a60f102c983533b890210e2335c66b0d314ce60018c80a66f106c2305335836a08940f553338a7a069201bc003006d49c61f983a2806f49c401b533180c6019c10c513f820a44fa866c2cf04ae07aa01bc0370006320431d90cca65f2d74642927d18fd4cb617181e7023d4cae31d8c80a65345942bb804703d1055e171815702954c9e29985c8a64b0c0c11a828f263e4b7632b80f325b900de0019271006e0b2486453238b5a45aa958c12118fd46fe1aa83eaa1eb152c34c4fdf8832199440ac62f2535132e89080f98af2138a036c6890d9d00de0019271006e43d40018937127620540018c85060643d407c893b006e06d497c82e318fe01b410f85330b8a4ac4265815903d646fc131406d926e24ec05c806d018e049c7ef8720a607000c93850f5844a00da07cc00324e2000c01b80f9248e3212779c3031de645aa07cd303000600dc2e285c7190224ec07c82d121e94c0e0018037036a088c05c9303181608d414786571f423212981c037036a088c001822725f20bec05c8c7f126e24ec0938721018e03247efd0e72606317c30e84a31fbd20560da82e3029a20540f552b1a5623aba990c8230d8d491e1819246a1eb4aac87a531f846a0a3201bc00324e200da98dc32920f148f640990d91e7d00de171814d1f5a00dc91e814d263606a4296913b00e2045a98ec10f033d48f60018937127600dc0a6819f010e0534171923ca637053409b82e300ce44ec26a923da50648f298cc481090a0fc298ac6e51daa07ba981c2e304c609840ab9288a5530d4c942c4ab07cd00de0018037190145062559284806f0acc01b4935a6063a22356c5290ce5107e20f849483a70c0c0e4cf3f01fa3bca090c2ff24f903e6171825d03ba074c8a040a98c3a1a5a01bc003045600dc9548c0a806f000c63f8b5d05fe49f405f814d048607240018c7f18a6101449c893525f2070412182630c3a317c20684a30b0a019435688131032437438686f3024203542ec80f501f202a401b53138ace0692984c56718a54a0e05a9282a5f3000c64152f38cae1b2a0ffc0bf24c216cc0ff8724a48f06d410c9113017216b49238126a5db02e42e1821ea5d749f468252b18d4a43d2941c2e301664a2412e52038e4609ea40ac8150b2a480a93ec5b324af4984923d0db22d548962bd85d8902b166c912414b816a07a201bc14b006e205291ed101059e09728accec908c140ae11a902b10161a9498951299d6a18a27d4c2db0d61222e31d88878d9a460a0a1c22902d2153c979821c81c31d343924003855e050c00180e105ce12a408f925705ee3ea418782d91116221c97c863b2432098c16482cf046e01148948727104e48348b586570b5a03b40c78696a253221c4458125204e03cc08b818d02f608627d4c1430006038417384a9023e495c3b7877121b21d2c7d4863b2432098c8c186c502760b241678237008a48f4445916b204e16b481cc22302ee087a7d4c76f21ba050c92b82f71f5208d495892089f53038492b800302863ea431987710e961dbc86c90dd05ce12a408f80a505ee2c7c16c90390dae46042bd81cb039a04f40d5825d0592049c8b58125017216b40798223043e060408b50398ede436486e82e705ee049c906916b024a02e432b85ad01e627444e68c3d1e7e33cc1a3835d232a4bd27d4c2e70952047c90c826323061b1416482cf008a1b5c2fa85dd1da6087a0a1d25705ee050c14c82b323e5050e00180e109520b9c92b82f7028618ec8c186c50d9a3ea418782b905b22acc96b8b1d017e3fbe2d991589f531dbc3b890dd0e9648f496b41438006495c17b928305ee4be2001c2af01c20b9c254811f016a070412190cd0c76))))) (q (q (q (ReplayFast.packedGroup 6 0x302c1188c8505fa1a845768c5f015a453479488131032102c1d690dd030e1e6c629923103560f1463a92ed06520b346358617894e42da1dec0031782302c1188c8505fa1a845ae8617230215ec2ce8c5f15da02b416e83bc8c2f2d742b180031782302c1188c8505fa1a8449b893b19060b7c30b92610e42439c23c874515da06ac1748c5f09464e3c35a857b0c0607ac2df85bb02a23bbc271461780062f0464182df16ba302c11882fd0d4208ac57681ad057d165629a861683fb320406b89371276158c15581fd0cd6467a0fec0d7190a000c0fe93bf0ac60aac1148165034e0684020815b0a0e3fba0fec00301ae2f0464182df0556158c49b893b190a2d7417f81fd24c21c84393874b21ce209c3498c5f0946165430185ad0d951a4e5ae8aed035a4b122cac57b0b2a166c1ce923b0d2507f606b8b5d04562bb417f80bf24c207f40568c5e9fdf170c3014479835a0b743a2439d85be1ad206bc479190224dc49d8c852302460c28182ed0952000c31582b501ae0e742cb822509c6154c0b481a123c6047a1cecc85060646048c185030c56035c7f78c0b056a0bb48eb8c6b18fe2bb462f85a526ba13442b885730172180463a867b0cc203f4208839d08da4c2434c4fefa30618ac49b893b2302140c0b283051fde171c8754fef98be31fc57685a526ba15c4357c1bd220d07fe2a9869881af0ad41818c7f126e24ec5ae80bf1fde49840ff81ad0e4a0574576870d0b2e035c27185530d5d4ce615592088c0312ac3009226a567000c563936b166d49fe334835d08c9431605a811e8d5f069c0ef81a488f3000c6428bc118fe04845ae8479044a4efc6058c81056a32141818c8305be31fc862920510263d0c62f447980061abc6058c8103a631d46418c7f15da161c1818bc105be0ad49598479240a129c409927f21d14ace6418c7f15da161c99c46af8d5e3202786c0b91e191abe63f8c8302422d74182816515da161c0018bc105be0aac96e82cf0ed61fdc40986af0c3a491434d8c530a7a4aca96ec30502ca0c0c90492dd051d4e0e0019383166d4dae0d68feea5274a4c9b58b1ca79f0bac31586c0a3970a6c8e550dfa1be07229e6c2eb05a94f2e155828ea79305440d053c7822a068a9e2c2b50ac6069a9d2c025003e032a06bc07901224e9406b53c39dc610ea9e0c6150c994eb664093ad18794efe1128165060a491a129c23104a51d8e2408762a1d708940b283052225186e17b90ea883b107430d53bd8d4a08fc16a5143a1ba43648a1533d984a30ec7a18c3e8d974cf436553bb86a60ea2304c60907b6180a87fc231053643fa9dcc65708c94ede0a793b5811a06a29d9c135026e06828ebc4a523ad4ec611d8290a75f15ec2eb53ad85362fca9d5cd071e7e33c29d4c2f105ee31029d3c00327422fda3b5d0dd21b249bc8b580b90ed54cce03c813d26654e962028c52a7470a6c61d504f8172413a9c6c1a1271a069a9d0c2f721ca0c3c05c876f21ba4364092920d22d63c3607986570b5a3c323b5c5ad0445070e0e1876aa73f18443394fef85fe3fba9cec30321ba049407990d9053248349028657169605b4149539b8a56138a9ccc611232219ca9cbd0df24614e4e9c98eaaa72b070c1294ce3a19e338a976d0dd25d94e4e1679208a7232b6c14d8aeca71f187434d4213847648220dfc213037d4e36020917e904b0bf433088251e7d1a4e30e8692a71714f434c52eda5da49ba9c4d0dd21b23bec1679142a70f187434a4f4f89563d3a31ec63d0d35450e1819142a4630bec91847238a5219ea13cc0fd04f21c8c09250ff861243fc129538589fa19329c1c00317ee4e060908bf0a6ff18f4271537d808a09729bdcc3d1a1619846795355881a4cae2d692268c03453c1f8403785b20732001c003055e00dc9aa893712761804995921904ce098c16482cf047208dc81381550b8e03b49bcc17704454dde2b983f0a6eb1b34640537385ce098200dc01b002202da9b8c5c7265d4dbe1818124a6db0b9c32384a50d894c961819204a4df0c0c093447985f60b84902876f10264d24635926f18fd080625590fc806f180401b8305046a11e4152800305ca24ec49b935104024c946424201846a0c147f58173040248b4271536b8b1e332a9b4c3ff015a0362981c359075107261788308806f000c6408003181600dc64282fd26061b549b481c918e94da65768c8318fe161c17e82b305c248fc63584a10d66204c90293398b4e4192981c601045211e297cc35322b14ace20285d8a2b312ac8ac4479a60611e293cc5ad01720872827c5c3043911e68278601060a08d40b2828f241211e490c504fa09e4be2862c6d52015413e827936905ca180401b800315da302c9598263027a31fc2c382e1190a49e486252b3806e000c5768c7f0b0e0b8460586010c3a321435792791025413e97c800318160bec01b8aed209e4da4300933926d6170c1318c0b05f64acc39090e70d7a317a9b5c239059e04ec30e893b0c7e487c10f80b9024e1c84873914d18bd413e97c904f267143ae87586c8a09f180401b800318160bec827536985ca00dc16482ef00062bb46418c0b190a097409e936918fe1b542c3900b240a43129b4c003190600dc3008c81209f2bb417082e504ba4d4490c861d126e24ec320862f18d6487c25092b3209e1c82959c127024a) (ReplayFast.packedGroup 6 0x224e16c82db11254a2624e8fa883b302cc172910b2512076494153019d8a10e4324912a879b104c85b83cd08c14bfe24e849b18c94bbe2018c98a5130b94885928905a9493637a924ca5db1e7425a51a7a34e2a02975c2e50352069c0a9878107e21214107811ea5d312141f340a1a5a6028296bc2c905de486430e925b85b6496c7d452d380d6018c08b52c587fa2c1295bc2f523d54ace637847118a94a4e17f918c9ea73f141378f52a523147c38e526b85b216da5b3c40307fa2d9a930c7d124b31bd415b5255893a126c24c8cbca46f0bd40939235a1ba4bfa90ac46b18dd47ce17a918ca3e3123c1f851d584c218449a892b6a3571e7425b519985b20b6c503510788060ff464b50ff808a06a2870c62d26fd413e1f68495082a171a794c4a50d861b02777c78108c93b06082817105253a1e285864c9a07129c8cc49c9a74a27242714bf185ae43925f3c9cb23a92c7615892fc8297053c0a549dd894e10e249ac9351dbd272e011801d019527260108027019527162cf86370d7d18660d0819f012215a2120c619048109e611882fb04f122ee2528436904b09247c542138202084a365c64104c11abe07e88248d2704541d341ff81e6195c05c85ad03fb122c30041af894e0ba486241ab8602498206bc3052711029e0fe8d0b01ae07f400180a7275a06bc9df80d703fa06aa0d7c003275a06ac0b28003275a06bc56382d9274d06be00188bb275906ae68182f724fa2e4a053c1ab03fa1a4c25482ed230215ec05381af044a340c15b876f0ee21dcc86c87990de63c4c08f9031014a33348b583ff078a16c40f985d8835f06ac17b81fd23e5029e34991810af60bb425481ab03fa000c15b87710e961abc365900b022a044458f8f13023e39347ab82d9014e036c052802f00a2073409881ff035e237c76041ff856e1dbc86e81fe8d971abc0d581fd0d26000c1168bf3035f0adc3b8874b0ede436486e91810af6460c30e82d71d0e2c7c05382d705ee273c4e58c3d21fe49bc8b5920d024a04fc0a080bd0b6216bc32d80f52265029e0d780a703991abe0fe8d028d2706ac0fe8d03056e1dc48738d0905b64a420ffc2f7235507f60d5800303fa2fdc4ee89d903fe0a6414d8c410d26460c8c086370c561abc2cb8eef09c51abe6838b230d5e2e5c17f8cd1015a4d2a357cb232302460c31b8d0702ca0c142d28cd10ae206f4056822301720bd4977469380062fdc68382d71a1a0bd492c41ff835607f434981ff0d95180e052923483ff460c31586372302341c0018bf705ae27644ee8603044a2c8c35793a918820c243b7877321ba1c349188cf70b8e07fc2718cd10ae647c405c860083ff0ad433481fe8d5f0bd40018d070c060c140b282251646460c315863723022fdc16b89d913ba0c243b9870d0b4a33442e386ae8d27000c0fe8bf70356343468382b70ee2439c16b925483fb06ac00181fd1e522fc417691832302475c31b862b138a0a6434981b5044a165c99490151392238446e8be717ba138c194855302d249ac5e849c985ae0a6c8728909120a02e49b884e28d27000c17b8693175e2b1c902876f26bd1a4e00191830c6e18ac17b869305320b5c14d9391061e439448489050ede1dc43b980b9017a02ec2e390dd21b21d2c3cc870d0de60494906865703fe24144818907121246042bd91830c5618dc2718c250ae60ffc05693690c0217641e281cb006230cc1c180f7066527165f88f2903fa06ac36591830c6e18ac17b89c5056e1dcc379876f21b2437415a89c9024a48340798277022e06047e749c9856a46042bd920d0cae30941ff938b0bb1271611282ed09520bdc4e289c918762c74903876f0ee64374386811f014a0ad4918926f024a171c67880b901e612ac08b92371fed2fc679481ab00062fc482782d705b62fd2827c2f7061e1dbc3b8920521ce4cf25f8cbf10d95337e255921697e306ac79481fd044a2fc42d38cdf056a4192682c4450249337e949930116412fc615b877121ce1dbc86c90dd00060bdc5f88d051876433c9d58cdf082612ac90a4f2983fa06ac0b283051e5208949234f2980063ca47f7c2d705b22b1a794c16527413bbe91d81fe8d5f1abc8f84e8782ca22ee16b93a08d6b4d242cdc30502ca0aac3b792dd059e1daa0fec1ab05ee000c2cd86b503fa180c365c2b5201507f62cd81ab05ee000c0fe86b58d2649f459b829b16951a4e9d18bf083fb0adc3b890e703fa1b2c16d8f4302422dca2cdc1ab05ee000c2cd9183230218dc31586930c061ad42cb86cb11760c3c16b927d166d22ee3b7927d116e22ec9ce84e28d970bdc0018bf117220b5c87046b585560bdc35a86cb2566332e16b830e8d9746042bd80030ede1dcc86e90d90e1a1bcc96b916d16e60ffc05693690bb23a1c03c853d23c606a235acb91230215ec17b8b1d199602b497446938556402c301d18105da12a411681e3023d166e0d5938305ee0b5c187876f0ee2437487381fd24c24b4a1dec2db0d6507f69758b948357320406b81fd056a06aa1cec6650cd244820d5c563126e24ec00183bd045206ac8c19181233e16740b4938c83570ef42e180031782158c641938f077a08a449b893b190a180c2bd81ab036a166c62f84a3073a204c86e926f209e05a477784ca8357158c1de82290c0e0fcc301857b00062f04641938f05be)) (q (ReplayFast.packedGroup 6 0x4a6c98c811f003600540868235256248649a89371278a02dc317816d004e026c07c420f855e07642f985ff013e012c1728ed10da6045c254912d023e1914319801b002a0a1c08684ab07a20fc487f820e850f08d495881a7016e0a1c04d8e9283b347ec04f82af009607641f58f990ec60b9408b811f0f0a01cc2cc86d30d2e18bc31f91b8a53720840d351b987d646e497683608b330b942fa83210b32164c35b935b2536069c333c53909c5076602583eb06421d8c8fd809f055e0b9408b811f002a03cc3c2807325d21b3434b92550c3a18bc31f92ed10420d8408684d7046a199c30582ef03b24bf689b84b4a5d31d8c172811f014a0fac039878501e60054369912d0c8a18cc9768821021a4ba430591851f964acc177910721aa1c9486e870d0ede03549af80bf156d4bb61f583210956489c7fb83b7002e02da974c3eb00e61e14079876305ca047c00a8821021a182c17781d125bf126c24c8cbaa3f7027c025840b07520d5c1a983ab055e0b9408b938324c247ea96bcb8308d62e3295ccc7108d631ea945cad103a62baa935c2f526bd49862bb928b22c947ee1d5876305ca047c93983a906a60d5c08b93830da64e8c896409f855e012c2b285e30bf20fac1908f990ec617b417291fb0da6045c08f8073013e12ac40b44cb8276132a8fdc6830d124a6c9b451e9a44e0d82265c2cf047203e21a0ce4f06d239420acc63f02b10996132834082b3056428741b989c606e426544ad9cb212b473b515f891e121421d512d85ce1b12866d2ed104d418e8fd84b497cf418c3e3481585920b0412f43e5a25a0fc2144c2f724d506fe17b85b68047498425b40158046005405b409f8bf20fb41f583b5076e14ac9ce80b680970a2402585e9037e177417185c3013e4c521efc13525bd0a260df82e300960f942dd85bf07be170c2ee93a505664334369421789521b120dfcbe7009617a42dd85bf0b86178c8af82e5037e4aec08f8483090e069c927821713920a2440a515f80960f942dd85bf07be170c2ee86d305ce4e94866d04b09520c949c74be7809606fc2e185dd04ab0acc12a86d2867f0bdc03d404b80960cfc866915f219a2f9c02550cd809643341ee86d2a1e3123424983e6a19b0cfc02590cd21e2457e06480c70c823b14131843d082e457a878c04b219a2f9e19f8641022e0b9442a92c917cd433619f804b206a1b4c32393a6a06b0b9493a4e85a6da1b4a19fc04b05660cfc3694c9984723a12425c38320f10f762ce936c867f0b9493a936d0c8e4e24023843c8403212c1fa8842813f01ac08b404b813e08ac02541d9a1e2326496b91e880970f7404f82e3206a0acc955833f219a012c12e92d3022e0b2416782d1046a08dc0f4810d023608040ec50cd829a027a025c0b5009540d604f9035044e1b4c2ce82e30952047c0ea8ed500d6045c12ac2a5060e095281ac09f05c61b4c254811f0b3a1b1486682af257240d21ecc3d921060dac84f52df827207aa3adc3d91cb212b61b48e6487b30ddc1c1906a842b126c24c8c5a8287126c24c8b6e813f050c1ee86cd042a17ec2ff9255056602e408b92d301e64ba49b5861d05ca02e43ad82292576032c25690f1023e027c11a8c99090e0b5496b8ae5149a2d548b88c4e842b050c366821524aa0f3c1ea83d907e602e496f425785b64d2210ac14307ba4eac36691b90bda0acc172938b022e4ba40d381a925fa085412b8feb0b514ba617293a70d2e047c3c292e8a7174aec08f92e900de0d8408b810927154eae0a185630c094b7e95b84b50f8e1f248c590e719222bd435e8c668eb74b7c3ad53a994f60fd4536475b8eb60fd48f98a4ca74f1df476944ada1e212b29c5c1a70c0a46e489d53698a96155c34485ed04c204ec16780f88287050c36950b9883642e298fc2f326bd4bd616c934882870b9c15784a9023e3b4c95d81430032005c13386b725e91d6e3ad8a7aa5bf100c1fe875b19354af624d849914dd1d6e181918c84ab0b9c35184a905aa095436246bb82124c7a35cd36914d10f762b2840b07ba0ea2309c49d093231c220fc66118f109ee3ad827a87bb107c11485f50aca102c1ee83ab05620d5403786130f0215dc0d24613846a032c90c809f0c5e18fc2bc89c887c30bdc92d43dd883e102c2b283ab0da60b9c1a983e107ba17d435c82370c251ae615782e725be1aec35c938a8d770b9c2bb825e883f159420f82b10352102c95e441f8aca102c1d4840b0aca18141ee83e106a61b4c35d86b7083e0abc90c426580920992866c2e3219925d624d849912e94e2e173938b0d8a4e8e3229164a74333fc2358ceca73b005c00c939185ce4e3e8c986c4a5d312049745383802a4e0a20fc237083d4e2e2cc9164883f0b4411c841ea71312a42ce8ed3023d4e0e0248fad0219184e369904b0952184c362504b8da63b44825537f85de03cc0e85371826a04dc0d2533d826a4cf29b5c6f702454da61fa8a76a6bb0d0c00b84e29e5711bc79550b9846e42e28dcc4c723714d2e324825e9d0b18d47425309893a126c53c40138026004406550f187ea100c98444ad895a32648f490f124b5326653583fd19314cf609b819ea653141419f52738a0a49ca89bd137024907460e8812484cb0b8c0238264a613293c53c8a1305e6496a8aec2e302b213f48ae5215a42a31e2712c4531c49) (q (ReplayFast.packedGroup 6 0xdac6954409a6860eec2044e399c720da41b98e8c9c733a2c1bf8e8e926b0fec2c28eca8ffb1ff454d858f14e91ff62c4858714f11f3627583691dd51e0e21284f50c511c4628c854480bf017c22583508e0319fc77246878b6601ea108c407017e084225fc2f50b6d0e4e17085871d95084624e91ea81d3036c01c80e90e22084487687310f9a05220a3c0df0d0e19fc34183630ac6051c1c984bf0e0206242068ff08ebf1e0c7448e6e8e031a0c1b18563028e103449a44bf8d0619fc06f814706c612fc84990150336063c3c18e611f2e41dc01887851ab209bc7b044bf8d0619fc06f81470ebe0d8c1c08367097e1e14737819b0e0112fe341867f01be051c3af83810ffa12fc0ca8f8e8ffb1a0c33f80df028e1d7c1c08e83033640ea25fc6830cfe037c0a3875f084a0e043fe824b097e38e40cd8f568ffb1a0c720819b1f151d7e1b1908b218e1d7c3c18e7f214e00cc3c28f7704de3b7c6ac818f1f711d7e0cd903087270d8c1f98935072606540cd81891d021e1421f875f20620de48498f9724523d843ae826f00ba19e47f68d588ebf3f5c1bc8ff4828f1a1c3418f71028e1d7c7fa818320611d7e3af836306da39d43c287fc9ceb39d40c48fe28ffb477408b475f9fe2060c81641479ee20d8c06f855d0d0e19fc341875f1cea010c0ca9055028e476c85f8421097e043c7b941478d063dc43af8e75033640c47b886830ebe39d40cd836d028d1d7e341867f1ee21ff43af8fcf1f72063c8184fcf8d0619fc7b887fd0ebe3f3c1c38065031e40b27e7d1dd0d0619fc7b887fd0ebe39047c7c18f1c9912fe137829d0eba12fc87687cc8ffb431c85f838723ba3a0a3afc0df0d063dc41b187851f9e09bc2ae824b09ee3e3c82a8421053a12fe3af875d0ffa43b425f4fcf9ee63ddc1c391dd1c713e3e0158d589ee3158c7adc36308191ba63748eb69ceb39d47ad90a706e242d27adc375070e427273ace7f1cea0db473743938726427483b8379214d3c66124824b1e811c06818870120413b7e1c090309d1341dc1c090a6926b24d47308e7f06f239d249ac935070e0e048404935a1160df485a47b3806235623c1c7831cfe0dac845478386ce0dd4730470186ce40521c9c39321160d9485a439386920db491a4147a3ba408206fc0df06c61c04343867f0d06419c82f855d028e012402380431e323e3c7298fa506ea1cc48288f230f0a1e0c8da8f5a828f4984729838706ea416c8288ead239e0f54744878320ca3b7c016804f00fa1bec8a981470725037e343868301be394c3d9810f1eb51ece34186870e02037c72991dd20a2417c33f90671ee206247e785250f651e0e03c8e89126a03441ea905a87273e3c0c7900a81bf1a1c06f87010d0e1a0c3c1905107261e127b8c4291e311e0e34186871ee21e0c7e74f718d0e1a0c0c1900a8f071a1c3418f7100aa1e0a380c6870d061c048054783a0523c62380c6830d0e411482f867f20ce4a0c7298fe70f061c04019926d03063fa47e752838d061a1c9304eb98a4a3ae2936c6870d06411482f83811ca649860cd900aa49f41441b39044a46b42041b3909ca45341148498f971ec23f5c137824b053912fe31484bf221d3ad675a8148a3f7412481f83811ca1401e80384251ff545ce17b917304ad433686690f29cbb3f8c1b38fd6801712d4005920c9c7b39741258e4e9c7738ec1b38e3ca3e347c453383f514e947c620183fd192947a6200840714bd476e03290bf0496416a7d1cfa306ce3e5a8ddc2db05ee12d43e387c90fa2436487386f521e61ac418686570c3a0a6434b51b9846a0a9413040ed8472171c076509b85b6161c84d935ea25b18ec89651af8a9e18128d2d1e907d5467618091fca2bb0ad49225135855249b287fc0312375271617589c484270aa4109509985ca21527d2c03923b510760639366847f08fc20e45c58b8a4bc23a9d19d1f4909ae3a9826a81334d9404c4ecb893a44d2749c08d23493a16336845e97cf2f9c25949719cb20dec73b481185c21ac2322c49b093225c2317c1092131177695a86bc8b7719ec34b4599850e256c235895889b3256c47c81d312d9132e159930e850f11bc238899e84ab48d4937420f817e4a4a0ecc30323f9075635e89f6813f2d045b281d316b5012e24983ec802b00542fc85ff013d006e2558460802b0054171804b003617a42fa822707d61d8c190811f03aa077412a8117021a01cc941410d85c603e609a813b04b9006e00d809f802a0abc914401b802a012c2f183eb0ec60c8429585fb05c617b41ef85e322ba06e426584d927221b4c347868924310056157804b002a045c00d840b0bfe179c2f985f926da1b4c32092c905ca4a6c98c809b087610e4324834300224e0a04dc48923e1006e1578015022e012c00d85e30b8617a404d87131d96069a04dc0150096006c2ee8e8480371d8c7cc843b0c82191c3694015855e012c04f809b0bce170c2df85e901f2045c0ec8015020e042489d81a6802b0b942df820f1022047c00a801b021a08d490c937d26e202dc0139340841f01cc1b041d9822e0b941d483ab06a60d5c9c1926081f3026c2dd85bf0bba0b9436984a9225a4e7408f86450c6602dc01280272465026e04f82af009647ec0ec85ff0be6083c08b809b1fbe12ac08491af26e24f1492792eb25e24d8204dc11705ca) (ReplayFast.packedGroup 6 0x149c1bd873b053a1de43e68dab09ce17343e0838b1b4d1f3614e87790b5a14541bd865700a63afc39e90ed1e461f7c40387f104861f3460d8de68f9b1de40c78e750a763a6c0ee8d3d005a001c03e8389019a38141ea8d48853b0dec2e5822b053a15241c4838306ee1efc3e18de10bfe37ba3e1c7cd1d351efe6d28da1223a368a14ec7df0fc61f948768e951e463afc6b5805104e60a7460d82431d36368239dc52700be0dec3e1873b1b5a17a46d9473b8e76014c39c838b07061efa3e6c2430fe11f0e39d87790f9a139c3e18daa8f9b14542a087df21da1f041c48ebf0f9a36b23e0c5150a821f0402986fe8f831f9479187df0cf235ac1398f35088a369a39dc5150b961de43e18dab1ad636b427385d300a21f342a287df0fca1f4c79187c118361cea3e6c38306ee1cee39d8da28ef31a9c35187788f87014c04290ed0fbe1cf479185150fe2090c3e186ff0102001c7be84e50056056c0ef81dd1a791f0e02980850e7a3c8c60d838b0f7f0ddc25d473b8a6239d474544bb9be6378c70785311ce90dee0c781911a56346c68b837b09761e8469785311a461f0c1b98d2889773cc487687df0e761efc13885190322150425d8663088a34a23d0c6a70d46172c2e68d2d0ef3077c9a2437b9e6243b43ef851903221a9c35281351cea34842758e3f0f9a15041bd8d231a4a0c8427185071a5a17341e98d2e8a4f017c0c781910a4e1de46958d1b1a2e34cc28c8f850a6a43b473a87df1a421bc4694477986421a9c249848d090e04d43bc8da91ad636c402885350b2a39d42858da11b5e306c6d38b430df51de602987790a6a38746bf8f850e7a3c8c3d0838b1c25306e1c18f328ef3014c19086a70d4a04d473a84e309ca142c3bc8c1b0a32014c8ec85451ae235f46ba8b430fc1306e3bc8de51c3600cc04086fb1c162d0e8928fe68ef31de46f287dd8702382a3bcc38b0706378a293c05f031e0b44166828d0322149c73a85e51c6a2d0c3bc8d2b1a363ff4690477996861de43ee4b438d4a35dc6bf8d731ae239bc33d843f069e3da43e6477984de2d0c3bc8f851be92d0e352873b0e7a3bdc7918f35010210fc019867b1bd91f766d48da323c23682293c1911c6a017c0c785110a4e36a468d8d6b1b460ddc5a187dd0df12d0e1bb8081005e353a3eec7d304b6369a293c1911c6a017c0c785270a5e38746998d7f1bfa0ddc7c2873d1e461e86040802f1ac9149e28881911c6a017c0c782d1059a0a3429d852704de345c6bb8d7306ee1f7433a8f6b0f411f76246849108c1149e246849108c2144489890ed0fbe1cec74a84c7031e064435386a30cea306c29381f5044a08a42d187dd168634ac6978d2d100f139c2e685408fbb14440c887dd1a563df469647dd898e144440387dd0539306e28881911bea306c7a58dff0cfa37ea60dcd2312030e2c6f945278cea144489890ed0fbe1cf4791873b1d2a131c0c781910f42149c2e5822b12022d0c695837306612d0e0c88377053a39041218e9a920306442a48d2b053a02043eec2430056056a3d0cd171aee0ddc7a58d810cfa35f2293c52706c61e82293c6a30fba149c6978e1906ee0a7c60f91731841149e4808c390a4e3082480c5b31836149c61a47dd96862d24293c4430663382c1bb8d2880bf0b44166828d032212342488135034e140419889010a22154c2a785270a5611a402f8d331bb636c46bf8dfd0fba384a02fce35059a0b441468db51b720b4c166821b00be35ac6d6827308962d3c61c85b31869017e042873d0f16017c6b64e899bde0dac69a4901826a0b44166828d0322069c28083310d4e1a9473a84e306420b44166828d0bca3a242b389011a3e367c6b78dd11b9a3b7c6e54901891a124419084691dca35ac6d18da71b62110413989009dcb0c842f28ee51afe35d47ac8d729dcb09bc48a4edf8066471a744c48d09220c8423482d1059a0a3447c895b12da19846ed8db104de35fa2f2c5e51a5237cc1b58de28bcb179469083751bbd17961b383811a450cc635386a5091a14a433d91a309c506460c683310bca064474485351cea3b7a747ce8f1bc60dec7004edf9b7a0dfc6db4e899d1236e2746cdd106e637320c8c10f0bca0cc40c8818d02f63a347378e891be637346d18d731bfa111438e8d569d1b05ec0c8810f0bca0cc40c68041026a3a346dd83851b793a3e1bf83851bc13a361b18069091a12442318361098e144419082d309260b441ea80e30052028c8958dbd06fe37b46b88da11b963554222871c9d170f4c6f04e8986e636f273fce7f06d20dcc6f14e7f9be60dfc6ef47e7873e388a2f2c18d032a36fa198c195031a36fc73f8191031a05ec19843999b9a01846cf4331a1da36746da85190662371c1388eb71b7201046de83991b6e14341ca8342873307cc6a84331a1da36d42f287e1224a3e146b687d30d4e124c2468487026a36f43f38db9064214d43c285951cea0e64283850b1b6e36ec6e083311b89179609a85e49cff06440c6817b032a04d43ef8dbf1b3a36d42f2ce7f1b8e36f428c8f4b1b8a1a9c2f28db70a923df43e28dc10a5e0e7c6e185d11b7539fe28c85490a8a3df42758dc11b6e39d41cf8dbd1b763d642e88db90a62370a73ac6a70d4a04d418f850d09c50cc6277842507760cc2737c5170a32368a730cdf7073e37c2720cdf51bca)))) (q (q (ReplayFast.packedGroup 6 0x1a8c168828f1c3a148c1388ebf0c1a1ebc6248adf0afe1312068c4bb000e140473a8da9032237d472080d10a6b1a943388673087e09a4275450187b6001c25d8da901a214d46fa85010cea09a4780852786ea382a280c43f1c163a740178d5c81a3001c25d8da90322069c1ed80cd0926123416682d1051e387413885010452387c2ff85e91c06291c06891e51a75140635186d11c3d12ee1ed848d059a0b442488135031e140414e84bb0aa6153c2948555051e1cec22f8527183a32cc65186611c651cee09a8501053a36e41ba8e150a4f1a8c36744bb826a140414e818f07b6033402f81910d4e1a9473a84e30976377c01985e50d4a1cec29386831bfd1cee6d18dfd0e733afc39e86ff9e463fa225dc48d059a0b4424884bb06d61bfc1478dc70e72159c4b688f90cc2117c4ad47398e7227ac24684910cc2117c4dd473985a20b3414789148dff12ec1b5848709221bfc341867f0ace10dc4ac8e15084a38c237fc6a50a4f19c4084867289d73be475c44bb8d4a368429284bb1bda13ac3388673087e09a42f28eb71f3a4702275c6831bdd12ee6d08ebf0e7a1e2c7518de287b7001c0c88d2b031e347214ec6a70d4a0c849cd40078322001c14e8d1b1a42064428c8d2903e6345214ec007032214f40d3829d00aa3dbc1bb851706f60f6c2a4437b86ee01547b5429d800e064429e81a7019a017c09a829d1b42377c029851906f63afc87687df09760e246f083d31bd2201c6f385f70ef112ee28c873907b73df42e587791bcd0dee6ef86a51bda0f6c22e85350f0a139433d836304d2058a14ec1910a7a069c2758383053a44943f085490a8a1c442e585131cde1de46d68dab07a6174c6d2429d819a0a741c184eb09763c8c3f2871106f512ee066829d09760dee6d78fe71b4d0a761c184eb00661a9c35286a30a160dec28a85450fc21f7c3f2912521da3c8c8238ebf0842194c0a9814d0b5236ac14e80811a72013c7698d4286f7142c1c184eb0d4e124c352848d090e04d41bd832109c6165428885450fca3c8c293437b870613ac0198da30e221f94791837b1be5149e6d884bb80a6306a1edc6a7092612342438ded1bbe0c842ca407f9f4e411a003c0cd032214f40d3800700fe0ddc02a83db1a9e00bc81485271e461de43f285cb0a910f6e1bb8e75009212ec01783db1ab607747ac8ed31aca34fc29787fb1ac1149e6d584e7100912ee1bb90b087b700b40178d3680ff001c0c8853d034e033468d81911cea34a41b98f591a6614bc69787a11efd001e73a85110a1a0c7c0c8853d034e03343538493091a0b3424382d1026a001c68d8d23025e1654298828f1a6634bc13887a11a6a01fc3bc8c47121a34b4273856b100e1f8482b865906ba30d203fce750a22064411585f51d3634b412188071db21f8a003c1910a7a069c003807f1bee1de42fa8dfe80ff001c06681910a7a069c1ed850d063e1a9c249848d090e04d42ca807f03be1de474d85f5048636cc3f88e3280ff36ac03f8e0d00a60e2c39c4007819a064429e81a707b6017c2938e750a6212342868135063e121c35384930b2a01cc27385110dfe12ec2a08dad1b4e1f7c3f2856b07161fac7918007010634e47568da5019e350c88b8ed48dff39d42888db11c260e2c7be87e51e463f346b24527819a064429e81a707b6368c29387e51e4637cc7e68d568a4f24048e644bb9e5a3afa1edce75064e172c3bc83db1b4637dc02984e70b9a37e429784bb1bf90f6e73a850d063e1a9c249848d090e04d42ca853107b638ac2e6807e87b739d4298832707b638846d684e700a612ee37f838b09750f6e28683270b9a17443df8e051d7e3ab439e8d3d1e4600b4706837b87163fa2066c1911a3e367c0668dcb1cea0f6c6e6852b0a62069c6e98dd70a4e39d42958dd306f61f947918dd11f9a354a1bdce750a56374c1bd87c087b71cec1ed8dd28e7703346e58e750322347c6cf80530a7a0ddc0d3873b1ed61f068e68dd50ef217d46ee473b8a22172c3bc8dd51ed63df2066c0cd1b9a0f6c6e9819123c2347a1edc18f1b69033635386a5026a0c840668dd30a024e6a066cd9f026a017c0c88d1f00a603346ed8523064214f41c181a707b614c46eb87cd1e06149e2e585cd0ef237521edc4eb0a46064468f8033062e014c09786a70d4a04d427185070a1637546ec83db0c1a1f843ef9057224a43b42b5871702c2375c6e781f50bd61722066c3210d4e124c352848d090e1e1422e85350b2a0d8c33d867109ca157413481631ba5017e0c8805f031e033468f8d9f1ba635bc02985190a4e376c39d87c11b962d0e3e184eb0a891f3602987c38fca3c8c60d47c18322347c2468135063e121c35384930a1a16546e68d53005e471c6e8473b87060ddc6e58dcd0a6a39d2293c191019a347c6cf80531ade017c0c78dd31e621cf4791837b2052354a1edc4eb070615121bdc38b1ba10a7601684e72365033602f818f03221a9c35281350a4e195c1bd829d1b52014c75f87370e7a3c8c39d8de5062e00cc040807d1c820df41908e030fe2090c06687c102a20f6c27147c18a4604bc8bf815b1c361394283860d1c2e415c2b583d31c3103360228d3b019a0f546a3473b831e36a475f873d1e46195c73a87c307b7063c6d4805303ba34ec016807d019a03446a38e0307aa0f6c29d429d80be) (ReplayFast.packedGroup 6 0xdd4190831f08de11c43e78fd102fa3e4401884f70f6e092c89446e9863e0c8400283d906c6133426a85210d1f15a42eac68f0ebd148618f8321000a13d41ec84ad8bf21d7a1ecc3d906ea0e2c1c0906c800b13d4002856d0bf21484256456d863e0c843af452186420c7c4d2836706e6396a211c639084513d63d0890e895b0c8418f84ac800b0d8c26a8321063e001427a875b168639da27ac321063e001426a83630dd20d9c1bf8b431ccd11b626d84d5099a137c94a89830b0a275a002c6e909b61354266832109be001421f846d06ce11bc14392950846260c2d089d70b0a39a2236c363081a243a211c31f064a22ea18ac8150c1500162368e7b12fa268c4cf86e908460ca44db8499137220ac26684d506c60c7c190875b1cee15a427a890f07e639946938315028e114473e87c70f96148430687910de600142b7856d0ba9001682b87bd0f0e1d1c0028350934711b418f83210eb639dc26684d506c615a419083250956268a4bec4cd09aa0d8c236831f06421d6c73b856909b60c9421b8481094a168473c89a312f911b637484db099a0c8418f832506ce11b41438437094a16844be8e6888db133426a836306421ba41b3837f1cce15a4735831f064a11b421b84811347051c22f446d899a13541b183210dd20d9c1bf8e670ad2109415a862f1ca223fc496832106ce0dfc733831f0536051c736860d04e21de4722817d1c750a1e14389b708da268a5a1c7070ebd26fe1908325209925f64be89b90b0a26fa374c31f1c920c7c72c83211caa0dcc72d81990306063c72186e91c75216e053885a8dd30c7c7278363099a135472c83211caa0dcc72d85690ebe051c3838e5f1c7a1ba24d2ce5506fe399a487c321063e243c72c8e6506ca39c2487c321063e243c1b8837d20d5243e190831f20f20dac84a490d85f64bf2480c561074523e619083251d09213e87787b6900b238c4878815046a4f2a3f5c7a106420c7c834837f212e066c80b47a18f420c8418f87ea8ff716b48d246e984e21ba23f5c7eb1caa0db472b47eb86f20d9c73147a187021e8235dc2a50d751f763e484b68f9b04c4099874484230bfc10847c386420c7c3e0c56701220e9a3dfc85b000623823d7c7bf0f5e26e23dfc46b134a1ebe203884e8f430c8418f838706ea41a2346c68d0c991e2626384d10b491e0e0a385688ef313dc01e8eb50f05132602884c88a8713b42a1473b88264cec80f46678c8e46e22e9c2e10b0e127435945a9807a0cda2aac66908bd149e2218d8080c7018c76a452387fa334a25ec4bd1bf1147e2e785908a1b17fc0c845018bfe1b5225dcf63222a1bc225cc56124ed0f6e22091190f110dee2148d54851717ac0c542038d4a064e29b827f0ce5064635186d483171a9c104932682ef044c69a412f825e348c6f883871be504be0978d2506da34a2097c37106ea3802068ce991a4a0ddc6f840078322001c0be80d107b614e473a812f02ee1f74695417787060dfc694412f9a4237941c58de281a304bc1bd80d10326062c003817702fa04d40ee85070a16080a12cc0511835080e6df82031b8209646dd4203806637142a48dbd04061f8212cc5cd07a6370a0efc3d31c510346068812f000e05dc09a81de8327062c003817702fa04d40c9825907b614e40ee8e7509ca36fc2e985430fc244941458db687b704bc1bdc00702ee36e2145c0330e2d077e28681de84b3001c0bb82590a0e370212cc12f000e05dc09a81df9b72077635386a50642199a0c9c18b025e001c0bb817d0d4e1a9409a85111cea064c0ee8df51c2e0c8428384e283bb001c0be81770316144473a81930a2a04bc00381770d4e124c2468487026a36e46e38dc10642141c2ca41938326174c6df41939b6e12e401983bb066a44943f085491b7d062e003817703223472097c00702ee06440978d1c82bf12748dd412f800e05dc0be8dbf000e05dc28b8377025e14341bd8f7d0a92172c35386a30b423702097d1e101a3001c0bb8db6805b1a9429b828b0cf5001e003818b1b3a0644016800703163472066c6a5267d012669283851a5100b60168007031601241c58dbc81630f4c6f44049800e062c01680490a32014c5a18db680bf1f0c2a24049805a001c0c586a709261a9424684870d4604d418f850d0092017c2ca8dc72436371412c8e870d16372202fc0531b72414c6a88fcd1b7901263f28f2300a640a46a8402d800e064c0c58dbe800f064402f80cd000e0f6c25d81a71b5203440588e1d02be0124016812f1ab900b670e8ebf0e7a3c8c11581dd1a7600b40ef8fc30d2e03ac34c41df86c63fa20afc0b11bca00cc70e8ebf0e7a3c8c02987dd010104be1f787f11c36090c8bf40b1891a04bc09a84870d4e124c0588de5063e16546fa852701623794246812f026a121c3538493063e16546fa805322a23572058c12f03220c9c019815f1c163fa437d912503be385c27880b11ab9077e35386a303be16a20afc3630f0a3902097c05303221a94263850b0a1a3794019815f1bea3904292812f226209a433d843f1d3a382a0afcde500a61a9c352878508ba0d8c33d8269025e44c40af851f03ea38642e485e922b904be0198f0881a312ec1ed8007019a017c35386a5026a140473a8de5062e034419084e309ca141c28581511c2e386c097845d0ce104be6d4812f059a)) (q (ReplayFast.packedGroup 6 0x234c470849d05b60c8418f856107460fcc25f419d8f86001418f832512be06744ee849d06a225641b7c7c921ce433a1b3c4b306da12d218ac2db033a0d9c24e832523ee0c5425f836d8b320c8418f83f312021eba18ac49d09661f4437a831486d70ff42db436784861efa1a8c59909650c5612b800506a10716235864e833b0b6c190862f033a247c17b830f062a1dba0cec005038a06741a841c5800a1f0c4af419d800a06740e2829b0f86234a0e2c2db03890a1e86e90d9050d067624e82db033a1acc7d4861d056600143e18263029a21fc2c7895686cb0ff425a419d800a204c0ce83518f8625b218ad0d921ba0c84317891f050f43cc32b846501e643520e2c1c90ede067686c90f30cae26fa0cbc65721e5006600c84a91295006649d831f064a06740cb893308d600620cbc4811276065c49f819d128a24a42c284db099a1aa42d08321063e0c9422f88f90daa254c32b88f521220bf4363882321ce351421284a7125906760ce893b032e24fc354849709b6133418f89290b42161484284af0f92439c6a284a7125a10ac79d419d9276065c49f83fb1251065e49d8929107e0ff449d80051242125c24083210646102c1f389530b5a063e2e1807b0602229a0c6c56108160e8a02dc99b0d7a226201dc0bf1191009e013898b0b1e2232013c5850b0e220a00cc9dd1259001600c805b06da063c01d8027063e00140cd900e8077006402d8373031e00ec18f818d1eb617fc809418d807617e47ad405b863e063c1908197207e001408982b5031a016a0cbc31f031e0c840ce906d032e00ec00282870b9617cc2f3906f20e2139c28985410fc207148a98fd11e3605ec38a8f90850f0d8c2068196838b0c7c0c78321033a41b428c8005021e06347ae871d1e3506760c7800506420c7c0cd900c832f063c01d8019000a0d8c26a84cd06420c7c0139069033a40fc0cb85690e0e06540c4868320e60dbc7e89075049609c4402840111c20c544844197863e063c190800500760064013819d207e178c8388189021e3f447ae8f1b031a4a420c7c01906ce0de43f5818f007600641bf8367000a0d8c26a8321063e0c94087901b0bf21c1c21e801b050d063e00c837906fe0d9c01d800506c60c840cd90970bfe103201dc005022a00640c6818f00320014190831f032e41dc1bf810f215a3db4797819503123e8c72e8249007609bc750419786420c7c1b38373211a043c0c48f611e42471472e418f86420c7c927418d803210fc18f832513ba0a1a02dc01906420c7c4e889bb08e21cec4d4402786420c7c013906d070a41a2013c37306da41ea00cc005063e0efc00c818f03360d9200cc005003206740c4819b077e40047e280270e5643b475b810f1ea5009e18f80050032066c80881951f0e0674800803b1e2100661df8005063e065c1b48019031a3e5200cc05b03820f6418f83bf032e0da484283210032009c0e280b71c71016e1df831f06d6065c1b48ee100b6145c2118f95088e002439587d306a20efc18f8369000a10fc1f790890896043c7af4447863e00e478f4423877e0da4002831f031b063480843ef863e108c1f78fd488471cac87684d509be3adc134867a832f0c7c1ec83bf000a420c86084f1205e065c0c6818120ba3ecc7f9803d0a4a108c3bf872b21da443c0878f748847006401381c1038a02dc748436b86d63d6a1f7c18120210dae1df836b0bfe1d6c1b4902e86d70f64002831f08460fbc223818d21160efc1b48e911f6643040e2836a888f0f6430443ef87b20fba211c0051e2a0fbe115860887b30d8c1ec840d0be6430c18f83bf06d2422a1ecc5ef08190efe0028321077e3f6c0c09018877f0c841df8f9b000a045482490190336427c0878f651e4a3e148778714877f0c84002818d20310d96811836520210dbe190831f1d8601921b5c3bf1105063e0c7907906d242ca0c7c36f06ca420a002c4f5063e0c8400283d9095a0c7c190800507b2133426a83630ad215b40c784230da9063e18f8321000a0f6426684d506c615a42b686830e0e1754374852108da1b5435483ef088e0dac85290a30c1a189c7cd818f2031111e236831f064200141ec84f507e641ac84490870c1a189c7ca817d0d1e3f5412682710f9e23fc223849908a20784217462780621edc27b824b0e5e200431343ef863e0c8400283d9099a13541b185690ada1a0c38385d50dd211b413483ef210e1cdc3d98f948e6f0c7c843817d0d1e093478f43ef84d20c7c190800507b2133426a83630ad215b434187070baa1ba4236803306d642948518d591f3605f47ed83ef1e491a3e84487f11fa91756266831f064200141ec84d506c61a3a290c4cd063e0c8400283d909aa0d8c2b485210baa1ba6236800506420c7c824836b20851486236831f064200141ec836309aa14841b586e921121d7c0c1818f1faa3e5475f80310e6e454c3db90870e0e216a3afc46d000a14841b5875b863e4042374c005099a135418f832107b20d8c3c14521899a0c7c190800507b213541b18569028e0c7c190800507b213541b1846d0a422d0c8514521864211b48528005063e41ac01983d92032060c0c78fdb1f36213c75f446d863e0c8400283d906c6136c26a84cd06ea0e0429085690dd247ec3af81470e0e41d4839875b137e0a1c21185a108da41ba3adc60d0702) (q (ReplayFast.packedGroup 6 0x1c6cd818d1a6a0b341688db3051e0a343c28070809b001c6cd818d1a6a0b34168804d04d201bc6d9828d00e601c66ff8eb700fa1cf2037c16b009b37740c68d350d4e1a942468491009a01d40388dff1b0201bc719846904e6112c60b816f1d120ddc01084ff1c3d01be03a8dff1a6a001c6cd86a70d4a14dc01086730aba477c70f404d800a013400f8ddd0d4e124c24684871b6601bc71980851bfe01cc06685951b0238542ae869b0a1209bc70f8f511bdd02160378e331b6637743538493091a0d2429280850e7a3aec88781f51b0201ac6a581f91b9238b429785c90bd60fa2042c0071b36063469a807d9e4643fc70a406f9b6601346ee818d010a1cf43c5806f00e6033c6ff406f9bba001c6cd818d1a6a00c46d9804d010a1cf43c58f2304e201f40678dff06be01ba067cd351d463852037cd811b6601340038d9b006204b416982cd00de352c0678e0907a638b411181f911422d2407b80bb0dcd06360c68dc8863f1a9435642018a5e1a9440f867b087e0d3c1b981471c3d06366ee80071b36063418f81811b66066c70f85191c2a0dcc1bf8dff1bde0f4c1cf8e2d1c4e0804403431f86420c7c0cd8e1e863f0c7c6ee418d9bba06340cd8e1f063e0c860c08db2863f001c6cd84ed0a321514100c7e122a61c546b3419d8a5214d20c6ce090336387c1c28e1481e3101c2db405b86ba0d1a00cc2f503a100160c68019000a259a01dc2a521ad00660c680f100760bdc00c84db09aa1334190832309be080420592a907d643c405c89c924de3e8486e805b0ede0674448830f10160b5c474420184020d9c2234201888e03c401d87af07e612d43e390d921e6195c4df8447031a0c7c192836d13ba08021b6c0f10076111c3d783f3096a1f1c86e90d921e643540c686d70642429c22589ba831b111c0c6836789ce25d20c6c367031a1f1c2238019064612cc25a83f309ce4aa41b64367831a1f1c002844709ce256424c84b509720d9a0c6c521031a148419080f1088e00ec86c90f30cae437486a80f308ca001426c82ad09ce256424c83670fa21bd442181ab033a22ac43f822701ad148619080f1088e00ec86c90f30cae437486a80f308ca0bdc36480050f86256c26c8963088a0ab427385b312b222ac24c90d711a613ce16b86dc87df18ec13143b9825a13e401e9132833b4bd4078403b807627bc0ce89ea807713cc07882f5088e1a8c43a84e7135e12641dc89c308d607448f984b301fa00ec3e8891f0dea49ac187889905ae202c47743b9888e03c400c8321064612ac95486e907e103c64a280f10a420fba078c447128a139c496849912a60c0c350883f00320c8418f893306ce074c23584110f8e23d48c681d123fa3ebc15680b9017e112c1f59319114e0c1477d82c3000a2484205906b127e24a41dc80f08047101c01146878cae43ea313c2f7093a1e0a2f0c6e107ba1b5a2efc407096d12e600c832106460fcc942427b846209ea1b4c40706030c0434342bf893a2042100c9a908d626ea0f7c6a106060afa0c7c6ef0d650476169811c80b724544f5866113750066223831f064a277400c805b0b5a25d4181807a8033063c00c81ef040212e4434420180b600642d683fd0b8622c4180925683df08041fe840312ad016e00c818f1336016c2f185e906420c7c0f78321063e0fd4812900f06d2405a02dc99b00b60ff443a405b831e40b400c899b093612d43e490e70bc208ac02d418f8032063c20584f3800a25b202dc05b230227ba0c7c0190bce177c27983f30b5a0cfc0c744f3a302189a1f7c19d12950f5e17e807a83df0e8c4b6411d800e07aa013c30317cd00663d983d709e643f422383ef0b5a189c1f987bf00320b6c08e80271d9504763d983d707de136c26a85c909e643f408e811b099a16840da822503dd13ce22387b307ae0fbc2d6800509b613542e48627099a16841f98321063e0b1c16980070daa389c70a8def1bfe366c27987bf004e07ac1048db30e32359a3dfc94b067e27ba3d9c5ad000a1ebc4b187b30f8e111c90989568f5f0c8418f87ae8f6743640028321063e45ac4b687af81220e923d0c2db1e851e0e16d86dc8ebf0a6c16b90df24611d6e15591788e77127416d84be8e6f127416d864e8e5f47c41fd91e88e5712c438ec79b0f951ba605c83f3256d1afe1e5830c8d1f4c741464627893a126c4ca4609a30617d436245d58b3a45222ccc2eb0b3a1afa2b6c2eb1f81150690786b08a4312ac1f744f58b3a488a278c63b2305139e18f832513b912b6176811e86830d041bb8383207d11b636b80a6888f00144af87c313a1108e16d90ba88030b7c88190ce87df1a8c25490fc87cf0ac495743bf86022f9a18ac2f723f903c62038321063e12d43e5870d0de6176429e83a700f203c20cec31f064a067418a893b093a0efc49f89dd125a433c40d879d107e0f6620384b4877f067400c831f064a10e41908005033a248418f8561074e0efc18a82430d52133426f8653022a4d1a1dfc19d127612740028921062a1aa4190831f064a277449690cf10361e7436a856107460d461f984b4862b00140ce8921033a0c8418f818d12760064467893f093a0b9408f883f014a101c25a87cb0e1a1bcc49480d90b0a01e42ec853d074d0636190831f0319067618a82db033a23841a888e3126a23621a8c19d000a) (ReplayFast.packedGroup 6 0x92c3f841619bb236bc39c8e2e80e30b341688785051a01c2042cdaf049602544688da109fe0a72040c0310bf637646cf8053010a1bec0404085800a13dc35386a50d4644948a98f630efe372c0e084ff010a138c6ea89610b0e25a202ac03102c201546e68d9f07323e7a0b0c0311ba238446f98da7203a1eda02ac03100aa37ec6d1812f8f6e1cb47f440558062015487f86fb0df2454c3e987b71fb236bc71781138d060672036c04d019e00242fd86a300d9008606780090d46044c02680cf001201642fd86a30da217ec295870703061a9c352848709221a0c2ae829d0042005c40b843f025e10ec82a412f82c204bc1c08deb1bda1f3c6d0412f9c22384c3e78da68227140409740cf809a033c02c81130d4a1a9c002933d00f9044e351800900b2044c2ac86ce82c337446e583811a3d044e00280070d4e1a9499e84e30a5a067a067c04d00b2002400386a5058e0b3435182d1021e09740c4828d00e2033c06680d18d124e12067c491091a118c00382d1058e09746da8dbd059a0b441468d6d1b8e09cc2228bac819b001c0668d871b2e09346a640cd9d2e092c1288d52810b13ec2f685a280fb154c3d84073800e36641248d6480e31a0c18f404d9b7e001c02c800900e2069400280071b2234ac0188dd30d4e1a943518137009a35dc028807309921bec37c912522a61f4c28087b71c06386c03e81dd09c637d4288834c80fb001c6c885090a0637949a18e1680e734ac2868e03070e382a026c137000e364469580311ba604b416382d1009a1e140ee8e1d09ca382c0398381070e379470185090a0a0a2c12f8e1b0d2e385c70c824b0f6e1834473851b0ad61bb2039cdd31c16001c6c882c705a201cc6f2850904be386c34b824b17a501ce0038d9121563572026c0071b2234ac0188dd30d4637d402a804d01021bec37c912522a61f4c3db8e1b00e6379427c90470292108412185ab1c1619f47ec8e1c80e7001409b80071b22374c35386a5058e1a8c168850904ba35742718653049214dc2108e1d07b6382a026c6a30a020132038c0071b2201646e9810f1aba35dc124818101d236a202cc009056a3b42024c04907120e2c700404d81a2380c69583711be900260048e1f009a06646e4400980b237fc0038d9b09da38541b980091c660186220834a801301646ff8e1506e6013403882031b6614d426380090cea09a4140852709d5002602c8dff00c238b470a8373000e366c28b804d091a124421f84611d72044c00480311a6901c61b98517000e366c27686810a8a38c43f091531f4a359a030c0591bfe38541b98517009a1a94246849100c236cc2998071101e09fc0c286810cf634d4718843f23823da43eb4071800a1a9435380591bfe38540308db31d5e14cc09b83730a7a12342488e3308be1104651869121c2142464e8def084e359a030c373000e366c276806100e238cc8de8f691fb101c603080071b360dcc28b84ed0e22058c3ef82690fa60802004c0071b361a9c35187870f16454c3f280090a8607042e585cd0b46389a037c50903b9016670a80711c66123416682d1092201646f7806f1b02118c22288211b660a5c13b8c1706fe0e0470f8e811a6901be02c8def009a01bc1c0817680df00140388e3300b201bc70f852b0d4e1a9403e807309c501f66f78487092213f47188437084a1574650406f9bde14540f98d6680b301c402c85390a56387c037807d0716043c69a407d80e2016429c852b00de36cc06680851a6901be7198e1f1b6636042228277052a359a02cc0711c66001c6cd848d092201f470f84ed00b246f43ef90ed00de36042318f31104236ca037c07100fa016402680851a6a01bc066c0071b3638cc70f84ed237a00c437f87e4810b044c026405980e238cc03e8e1f0a2a01341c583851a6a38241e9839f07aa38b47138d4b100e06143ef8db321da07e402c816080fb001435386a509fe4d72039c04d056a2592038c04d053201c470f80df05520c7a038c04d00e2045469a4071809a38543c28d81000e366c018838b00a2020479187e509da1c44037cdb302fe3722026c0071b3637740c68d35009a01bc0388e1f09da01cc03e8dff0f0a38546c0838b00a213248ec8f231b661f9476685450352144c1048e2c80fb001c8ef8d9a80e701c434c80711c3e01bc0c68d35000e366c03991df1bfe01f409b81dd0f02385428181a9041208a41c58e271c5a1734656407d800e0692039c0711c3e37740038d9b031a34d416382d11c62097c1258bd307163852038cddd000e366c0c68d35058e0b4470a80711c6601cc718825f0d2a092c3068bd311ca1fc43bc83751b6637bc6ff84ff03b901ce00280711c66063469a8e15000e366c01886a70d4a13f403984e3053a14b46ff91b71b6501ce0388e33031a34d46ee80071b3604dc6d987f10492359a038c00500de37740038d9b0d4e1a9416382d10a520c7c2ae867f028e138c718825f04962342037c18d1a6a01cc70f806f026e01c46ff81dd000e366c6ee803104d2356471885091bde0e0c410843f059a1a8c16881091b020a44264866d0dfa38546598cb11d2a452c14f8477093a0f82039c06f026e01c46ff81dd1bba001c6cd818d1a6a00c427e84ff1c6237bc3db87310e663f9c70a407180de01c470f81831b9101c60038d9b031a477c69a406f84d2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x307422082fd04f5000600382d1058e016412f802109da012c01e80310a7a01246ea8df71c46145c775824b0fc21f7c5e991530fa61a5c0a4825b000235e41a7843f0059012602c80cd000e0b44163805904be0084276804b006214f45e986970cae01240a28ac122a6047411587e103163bac25e404980622f5c5dc82f7062243ca01ec031004201640038d8f1ba213b401e8df31dd61f848a987151ab500f601080071b1e01646e880090062012c09b853d058e1a7435182d103ba208428285091c1a097c708806d17ae2f545e986ab0d2e19b432b87850f022e9c6ba933505fa09b456081c324190026018804b026e008402c8009000e014c6c78de300de077401e86fb0fc2018c3c28d7509920122031c0071b1e13b48de8e12807b001c6c7803d09da1a8c89291530a3a3af40a4806300d901be0038d8f007a13b435286a31be643dc775824300da1f8489291530b52147475e84210ca6018e2818e0d0e2e16242c78dbd01023802029c0310096008402c800900a6018c276806f1b96377c77587e122a61c546aa406f80de373428b81f31aa501be27686a5091a124404a806f00fa47846fd8071007a13b435286a3224a454c2d4851d1d7a052421082430ca6140c6fb87170b12163c6dc8df1010317fc657407d89da1a9424686a30922348c69890f71dd6090c3f0912522a616a428e8ebd0842194c2d585030cfa34b422f8d330b1e110465240718fc246f46fe867d101d01be85581811aa1018e0038493091a121c2488d891e1e478468c81811b09014e018804b0042001c0298d891b0a001c410843f026e077427281811a3200cc03185490fc21f8c3f2912522963c8c19a84771836020c02783fd23623502031c0070b96062c6ca85130b9a12ec6c985031b2d014e025813703ba00c4010805900121a8c029818100c6172c0c5806f1bd217442808de080df13940378ebd0e62454c79187e10de246f42898d2f1c5609643c28d7a80df172c35181c10b4e1a8c03783d500e238842e88e0480e3161c8b4406f89261234351850107d9018e09b81dd00c6139429e86a30a921f843f2912522a63c8c38a806f195e355401e83351d7a163c0e085a71abd01be0c0813703ba139403a88210a72001c2fa850f045244ec0378d21099204246b8406f859a1a8c168803d0b5205242108243238616aa031c4e51b9600f4031806f0bea17fc2f48dd51b9e375c1dd85130a7d01be01e806309ca1a8c657818b1bae144c25d8f030a7e37643f0850322a637542c78ebc80c7172c0c58dd70a26173425d8dd50a063762029c0591b6a008429e8059000e06a4010804b026e077427288210062016400486a300a636dc01e806f0292454c3f085490b963714031863f0da101be010803100b2012c09b81dd00a636dc85588210012090c6b18063807a139435180630b56108419b91250fc215242e586ce80c719f4248848d23a5014e00382c7090e0b44248861d0496025412f843706f62f32018c04b004200c4029838b06fe34840c08db680a7378c1c1804980fa34a2018c00900b20084025806300de04dc029807103ba1414706807d000e363c0248d2907a600c470787b70a263b3c40340719be614f403e833080a70e2c1b980531a4606046dc4053870a0e2c0298071009206046dd407187a634bc0c08dc280a704dc0ee85050716014c69681811b81014e28983850716018c037861d000e0b44163825f09d21a8c03880491a32092c40387e122a605140e08d1d0bfe014a038c181010a36ea031c063030236d2037c13700de37447468dd906fe07742848dca80df01bc038813701020dcc1c2837f0162033c068811303ba398473f41138a12140c6f340d19c0e1f9c6f540b186fe0e141b9813701a20774058850903be381a058c0b11d1d034600286a70d4a39fc6fd8df90a123aba067c08106e6001c28980cf1b16355c4038ecf0e29033e040838500de01c409b81dd010a381c2848e8e810b001c1698181104214e429e82cd227a4d3c16682d123863b42040c06f00e201f60c08dbc80df04dc1c58377070638446f9806f1bc501c609b8d291a620dcc1bf8d2300de3482025c0210a7a0164003804b0349018e6e8838b1a3d013625083e08097124c24684870922013403882290096018c3d5404b80120134038848d0bfe17a4025407180b2001c010853d034101360c8800880430134067819b004101b66e8824b1c2101566fd824b1b99014e02980551586161456440558b1e161c5ef405397c62b342c48bf88043013400480cf00b2008400386a5058e1a8c168818300a634c412e80d080a7001468d80071a32347c35386a5058e0b34168861d0496097c0298d330d0614a40388bd311ca138c27f85e480a7001432b8271051e233403e8bb280430134067800900b2060c00380211b1e015403680531b2d01560038d831b0e0b4c16682d1070e0e041ba80651b12362c1ea83d309fe01c414e8d41044636541478d9903f209c444f4053800e360c0298d870926123424384910e06362427f80551e1e3d640898d9880ab001c6c18d87059a0b44038829d051e366413888f680430134067800900b2060c018802100da015403881610102376c0978db0810300c402a807102c20b44166828f000e0b1c12f80811ba2369c1258271174d0206295800705a20b1c12f8081010a) (ReplayFast.packedGroup 6 0x484c0e9890d001601ec3e3893101e6195c2d690dd024e02e40fe416b802e04d417582d106ce05ac25a83990fa24934086416b89ba135c26784e1093619141bd8d0302d6104c25484d709c20bf43398ef0873312d43e886f50f8e16dc15b82d711da48144664025802e0bbc1758139026a0c1c1f2859d03e202940128399116e2294456837111390e661cc839d124a0ff41a6439d869a4a6416b839c8733237449b839913b10f9626e84d7099e13841ba83e5116e276493e929487cb005c1e9825a87b702fc95b43d386ce0294012834d115a22f444e849b01bf0b5c0784025854a043200bc017004a037a1e8c2d925310eee17684a90c110e7646e83fd11a906161a9818487330b5c93d439785ee0bcc463437b91f6265c0e9897886ef24f445285b3129d0dd6452883b127a49f44a7437390da217c16d8935108d0dc616b820886db0d4c04d434f869e21941b3c3fd080e261a1a7c86511820d3695f80bf22090cde23581d086230ab4188428185460a02190c2b506410cc63f685b8858b0a6c160c2db24c61ac20f7d26f24f245aa00fc01f03de2192146c49d0965007e15a801e83df007c15a81ee848b127492d41ef911e250c16c89cd0412263206fc2ed095202dc08f401f826e007c09d8135004a4cf406f810f06620cdc347829324120b1416080cb04ba219414682d91182279c47281ad03de02fc75882451d8d0cde08784d7026e1384489867303190cc64a180dfa766037c34486830ace158c99e8079026e04d40878263052606341a688cd11e621e441b8331120a0b7419b891b05ee0c3c0788773092e1c3406c82ed250d0cde43c84dd099e04d42d1833720663e24125900481bf4ecc2b3933d021e037a1a6c13705260634485426fa01604dc09a8f571f923e2c789805d04de092401c877b1ab240f433f903a81bf04dc06f867f20163d5c8188fc9207a3c4c222914681bf04d41318695026a037c0a388d11e323e2a13bc2e1126906361a6818f031a3d320c7c277031e3efa1a6d009031e3d521a5c6c90b9e12d219bc9190b0e242a19ac9e311ca18944d3433191ee100c482432587a20f92191c29b056d0aae15592a48643158c9d9431f81224c4a188c10921790bf631c90e885a3089c27a42cd8d460bb488542c589ae04dc270867105250a7e1248ea10e290a764f189e7254e230214bc6d7224d0a5605f8254851b195c09b813b0212225c76e934d10ed09e614d82788517191c874428182ca182a13fc7fd13f6280c2c28a0684f7001c35386a503424ecc0b4803084e3466c3b084ca84db1a7c250876684b30f0c23e842e8233291412c8c450232096e25484ac84b3303412c8c3a823330ec6068a450232311412cc2db04b104665228c3b0232046c606890b04b62b7405a8c2709360ff410484b5256e0b5c3e880bf17621bd45a682b70532097c8968c4284bf167c0f181e7000a097212dca45181a30ec16c82598412309a126c46f080612da104c49b07fa12fa101c49b05ea08062c781dc83e7485c247918a83bf45641f580f30b5a3bca0eec2db251d070e24c86ef219d06e61a9801a836f078421840c7836a02cc0639162833b485c937916b091e02e4995419b88263bc20c8c71d0781063e139826f1f8d06367aa82711e8d062e0538856811f023c0448028830b3b24778407189a20a9c11a84d3098e01c20c1c2eb279e271489385970061060627c84c91d4a16a20bfc5710a6200c20bbc2db248105be24c84b282db44dc25840ed808e49cc8b285090d89001600280ec82d700149ae4163800a06e20b0c005272105260028f28828b0014827412f800a4382089c005073903460029196819f001499140cd800a171a058c005249102660028ff6812b00149194085800a409a041c00505890206002902a80fb001404c4073800a4482038c005249501be002921e80db001491d4063800a467a030c00523290166002919280ab00143a94053800a06da025c0051d5d012600286c2807b00141cb4031800a138a014c005005100b62b485fd033d0086276911f0e29002624e818e8003002402c804b026e00040ee85090062008400382d1058e097c29e802d0d2e03345e9402d80b20024025813700020774284800705a20b1c12f8505104200c424686a3092200b45ea8bd317ae19b43c093351582485c40986bd179500b609b81dd0a120332000c03d001200c40258137004214f402c80070d4e124c24684870922000478785170092090c01685370f8a0332016c4910926001c24684871e1e00b435286a308be328c34b85090ca6108460a84748093012c01e80010922124c003848d090e3c3c016805900620b1c16880490cae117c12e8bce80930014025803d000212442498007091a121c787802d004200c409b86a70d4a366429b84e309ca0d2a016c007087e11042218d99005a35a2000c00500b200840258009006204dc00386a70d4a0b1c24682d1092213b4000850909c6097428885370a8a117c3f0915300922f5c5e7814902da00e45d386611ac90126002802109da016402580310d4a1a9c09b8009000214242718537007a01240308dcd0492355a024c0731bb50006002802109da0164025803d001200c409b815d0a7a001c35386a5058e1234168849104be000428284e30a2214dc2a2845f0d2e1f7c6518cb317a61f4c0b6805504b6)) (q (ReplayFast.packedGroup 6 0x11fc394812487a73d9c954439785b646b20a4c2f50d3e0c7418d87670292208c3908d0521e5052616d869f063a0c6c3b38149072d0f362229172872f0bd426184c110461c843b8920d024a45148d641df86a6077a1bbc31d063203f422787ad0e5248c21b9c7a50f2901fe27c838100fd0d9e11581510ab206a21a7c61d10210d2e0018a94858706d4161823b03d612ec022802885df4bbc66742cd846a4dca14ec22700da4b62149c4a306c900061e784a706a6000200bc3cf094e104c7788001800242dc1da801684df0c6c18e876684bf0c1433b420d97e633843128d0883f3089475541a389360d920c6c59d002a46020c1c2c9221905fe3ba879d0ede436417b849d069613220b1c2db037d0586912821682571614095414988ee1ed440441458ae24dda09dc60d1f25005e00b83cc8273005c12f408f802e023a09bc01702fd04d600b818280e3005c0384005802e0012097c01702c5044e00b8160821b005c0a440f9802e0512077c017025d033e00b8112819b005c06740b1802e033204cc0170161025600b8098810b005c04a4081802e0212039c017010101be00b807280db005c0374063802e01b2030c01700c5017600b806080b3005c02c4049802e1f1201ec017009100e600b803c8063005c0184029802e00a200fd0a10d81005e07c84e1026a04ec09c810d02220abc00b847d20763c4c7c58f57206210a401c80ee802f043415a8115022204e409d80f9003e135c2678137026a005c106856906c63c4c7c58fc91eae40c4726803900ba471c14e87352041043609b813501f2067c0878139027609bc07c801f021a04e41a788e4827703e409b8135278e4eca09cc0f9003e0ba407c801f027204ec0c6910b07323b440fc86d4831b03e409a801f07be04dc177818d022a0ad40d185ed0dad06362bd80f909ae133c09b81350342067c2f6810f0c321a0c149818d120a20dc00b82cc869f03e409a900b104a3c4a19ac49b06430b5c0df42cd91e6132448c429d81f2007c0e081351c9a3e2c754901483f303e419041f18bf617c48c0418b89362432095c4a303b903e607c822901f20b340c5812b10da08944a4889304122642095c12b107604ac49e818b01f208941c9887c8257062c07c81f505b6127417a81f105b60c3c3b790d9093a077492d84ef025606fc36490f30ad6173c28d860d105a1f520c5c18b059a1b520f8c87101e2277a07cc4e709c60b3426e84cf01f20ad436c85a1031607c4052834e81f3138c07c84e7059a04340fc8857116e24dc48288dd017e0a6c91b41f983f20a7439d836706e50a7649e883b042222920fcc86d12922314475816b817e2fc207cc4e302d6139426e84d709ce172416686d5000238b41bb83970daa062c26e84d7099e13844e482a9012203e42b3937082d7138c27382cd05de1b540b5818b03f221b442f88470b0a13620fcc4dd099e16841e981f081f3137426b82e90b9203e40fc8865066a129c1e9811e83f3133c270864d026e3fe477e90d303f20a7441944e78456138a272c2e92215138e16684e309d2139c16684e309d2224c27584e5253221da275d2991189139616684e309ca13a6436882f1076080c42344e3859a138a273c87d114a1b7c49244e5859a1f6c44992991159138e26e84d7099e138442b89d3116e4a5c8b8897e86f7436486e837b02490e4e203839289bf12747dd90ce89b703cc9a940f985ca03e20f8c139026a0ba40f844d990ae132624e81dc859b0b3426444d5a1ba43649b7837ba15e4832166c017059a20ec15a837b106a0b5c42b82ef061e1dbc3ba90dd21b21e7486a80f309aa0c1c114885f2426211a26ac1370526195c87988708993005c43243f182a24cd21e7c41309560d742aa427b82ce032410e41a7856a08a42b193b3034e19a413d85c5079b04bc964427b8ac608a40d385c30cca4ecc1e784d50be6132413d866909560fc425383cc89ab104c3b191a101310fc620984ab08ba0fc498c8439076a1f148af43cf8452158c2e1841309561364264860704f60f3c26a44d9834e19f496441a7882612ac0d386a7076a13562538494834f069c1148320834f104c255845f06ba158c09782b50d2d01062b18229034e01040d040db81b6015c36d44d1847645ba266c7e90ffd03be06d80ee8993157431e41478d2a051c34d44bd8c72221a25dc2272211085e176821680a3014479391bc80ff00cc03f40ff81b609cc07f44b985ea12b6966935e89270acc9824491817212361f992f881a30c1406840cf854e033a23ec4fd0d1911d62898806886f157c21b437b85ce0dea17ec4a505f9112e1738666858f13f438040838596020a08ec2c7023909ae3ba826a888f10fc79540d1a6ca0342067c305019d0266255809888870bcc97d4265a65209920b1c09502c51106170926681030a9c0404437855e4a7a169c2b30d95020e169808287db104c0dc43e58d7e12ca106c2eb04190e761fe890c87331a8c9e640f9855e03e21b0c36107d50dee09d813522b50dd611886ae85a30bd48e59230841b16741ef416b86ea0bfc452402585d60b4200bc2cd05de005c17584dd09ae04dc09a802505a20c140b5800311ba24dc4ec8905014e0b5c14d81d321ca0adc4d980b90ede12ac86e90d9242e07bc247820d0c0105ae00b813505d60b441b3816b124a253c479893d0936) (q (ReplayFast.packedGroup 6 0x484c53843c994e2126c0df83f307ea298c8df806115150f0e5168a5303ea2144543817f82920c0c16b830f0ede436436486c70a360914264817f0c42188c3f7431d950e2a3c18e8a8d0d460f0c5448a53079227fc4058a4114e2484c3e387d1264a49621e4ca8f063a2a34529830326be1dc43a58a8b09520b94159912d0af60fbc921811e87870c74546888b15150c7618e8a8914a60dce0bf8256863b052424e81f5060621442e58a5303ba496c12b84ef0ede436436386c90c1a3bfa18dc63b05ce46e218bcfdf23ea18ec159805d0cd21a52137c6690cca00c2136c41319bd078630e91b8832f167c36241918db2029a0a4c191139e06440a489a1032e275425089db099e204c8678372832f06444ed8191029207840cb89b509d609b20cbc14909d6064418e831b062e1b344ed86a106061da413788270e4245ac90685ad0cae49bc05c819703f90c5e0a484eb0322260418b84cf13b50c5e8c0857b062e0c6c3cb83c906ef029412d41498322216449c837713aa1a7c25381e1062e0c7418d898109ea13dc3c8879707860fe40a489da86ef06444c0893905da276c17b84330af612f44e3831704b62164052837707fe1302136c6a108ed065e07983de832307840c8826d032e1a8426b84e9093211ac26c83fd12f513a64ce86a109d211da273d35f06f61dba26bc19109d609b40cb86a109ae13641fe840312a91386245922689af09b41a986a106060f7c13780f310464b1c23243d38ac211fc076869286330d4c36486c70b5a195c1e94197907a06440f081970632213423883531081065e136819103c20c6417b86a1109a12641ef826f01e6208c0cb846484db064413681e113da26b4238846b12d627a44e083530c5e24744d6849912a221cc17884e109ca278407884b50576135a272c561081603b41d144e187fa266226cc4b509af09bc3e443c1a43a0f0412d44c389fa13ec10b433b86be006a0c8c26d09b20cec4f682ed086615ec25e89e10322266219dc4d904da078426b82ed086615ec270833b124e064618b831b09360fec0c892128677138417e82ed086615ec31c86a30d42129c762825b22be10f46c6833b0672130c4298849093611da261c0a5082e122417b84c3080e0d343fc88af0b5a020407c8ead0135138625e825b10c2262405284c289af1a8400b89bd09ae11da00bc413002e00048c3801a89b309b44f2825b014a219c4c784c3862e0c6c24d83fd07861c7425a426d893a1a7c18e831b0f221f1c136869f093a0c6c18e87910ede05da23bc31d06361d9c411830309850c66429846b109909b626c84b483c3078413684770631136641e83fd124d11de31386a109b2126c493431984da0784350831908ee136424d897a88ef1a8423b84d909af126c4c9447789ae0bf423b44d78d4213ac26c44778d42136424d898e84db078418c826c889b0d7c1a3426d936a1134136829908ee273c23fc6cd00c219a487a4477938e216400188df04da0a6449c846d0536048448388b9021219b48bc444d889a27521b9c37311bd113649c82db05ee3a9c350831d063613d43c8426d8d4224e413689d508fe2602136c26d094e24e418186a305da0a2c46f82d7089a4b3c8d6861b01e61dbc2d690dd21b249bc87990b70172195c1da805b002e1b5c086444d84da12f44e7426d92722684136844d13a909b618e831b072e09b43b8444d862e11340769042889b1a8418b831d0636096c052844d0af6260427584ec889b460410b868b139d0f06939821686e7000c42c41e183c227a2145c4a90515078618c81e113da13944ed41e193320dcc17683170636276c4f0849b07f607844d684330af611341e041e189360c5c18e831b089a0f042bd82170c3a10b40f084b6889b1e643ee4373862e0c7418d9149097a221c030857b01da13ac30e89ad085a1e9c3cd83c113b60fcc1fa89c1231e25aa18cc37310b224e417a83190ede0dde0018ccb11bd0c661bb890712720bd442c831d063243743d48125257e113407988b90cae1d6c4e7437386e611dc26b825b014a249c273834d115e138417a837711fa0c7418c84e90896235c16b84b70f8e1f4486e87a90dea0494226830d01e6195c14c917889cf101c4c484e109d212f44c744e189661f1c267899889af11dc1b983fd09360c5c18d84d688ef11dc42444d789ae096a23bc49b09b21a84439437389c213d427384e109ea21644c0893908ee000c27b84a706e511de34f8317063a0c6c3c9879b078611dc4ed44f7814a02b408f82e9111111de1fc895d07e611dc4e382db0d3e0c7418d89cf0ac24a9c3c888b910261acc2bd858f1112089c39f44e190de264c4ea849b07fa0c5c18d84f709621f243cc83c3015a2254174811f094e13844d544f793aa126c1fe83170636135a27ac49d09462602276c7910f2e0f22275c4e91342127c4c044e98932126c4b9437393420dcc46f44e78d3e1362270c4e10d4227b2272c31b063a1a7c24e87670f920a321b9c69f062e0c7418d84a10c4a0dca271c2ad06f705941bd44e18932136226ec6d5014d03b617684a901da096a26cc31d06363eba26bc0a50e560f0a267c31d06361a843c844c387be1116222920c89831e7c1e2447f863a0c6c2519175072d11de16d84a308ed11f630e842c88ef0c5c18d83ff0b0a20347a1444f8af6085a1efc31d0636) (ReplayFast.packedGroup 6 0xe0c02f4141806631d4057800317d20b5c6788cf705ee0c3c3b790d90282483432b916b0b5e16c486e936f01e649bc05e80bb03ea1dcc37987710f3211b44d883410382031c6608519052230cc13a80f50cb606cc37184f9098a02ac897858107890a4618282ad1d820a421b4c0b50051050667b80af19e204845c34033806602bc67e8c7705ee0dc458a935f0eea1e740d18cc28067050405783710a6e00ca0a0c0af06820da41b8803305ea101c25482ed0d4605041ef849909362bf465a82d926be18e42198ec522be43943b7825b087a122405c80470a0a0d0c8c5839101f10f7e17a82ed051206fc00584b505ae1f1c3e88ac521ba1bd431d8125056e46e41398ad882832c6c29c8cc8806731f4575803318b904fe2c181410395014609f81410a4900ce203849b015a162490987c70f921f2c86e87990e1a1bcc1e280d90bb244bc1c180330606002c028812486e30da41a086a3015e0f7c67e8cc303461f1c86c920d06e2202c276853286e30dc463b43df86d202bc274853d082a0f7c2a1c49b19890f7e057834106d214f427484150dae460417684b507be1f4437a825b056e02d414c8138882b0d0417684ed07be126424d8cb5035e18e42198ec5082a096c21e859f082e02c427a91d10102026a1efc0af05ea0d0407884b505ae1f1c3e88bef21ba1bd4063800b024a0adc32b80f305320f7c76083050523096c14880b5047600a229ec369015e13a463e8c5d0606126c909807b00161f1c3e487cb0b5e16c486e87990e1a1bcc092812700ae02ec63c80af18ba0d042a1918104b6029429e80d88a8703cc12d80a501b201e429e82170d16045a29ec0a5125e06d42bd81e3078a450c8978033060a302432d80f50a49058629e868902c113b6254863b056644b4946825a86d302bc1a084e906d215545c44369815e0d04274856906d2126c27685428ad333240908b7089db13b407884b505ae1f1c3e890dd0dea0adc14c92bf171e2cd49929305046a2d222afc529074d15561bb834c8a934adc25f80bf05b22ac22a2cafd07a22dc22a1d2b7017e2e2a29fc0b504b514de58b82d90a6d14e690982d90f921f443a586f5039a0af49af436998ee31f42038b5b06d23f8424c857b18d246040758216839b02b42c481cc86e3330c1b88bea8a6b167c2cb80308a6733f467c8c3489af059c04393c48983158c15a93b687bf2eb49928bee879316242eb434186820f240578b1919ea130463d43c989ae0d0467a80af18f60f7c0da82271a020f243e387d121ba43648a186f521aa43cc18282b704e630da1efc341015e0f7c67a4515a57e11de86e847689af0d040578cc719ea126c67d840718f6082495b82d7242602fc5f687c70fa22e3437a82b70532135c61b8305046a3bec68044d7a64a34021a0c53503ea0d0426b89b119ee077466044d7893a14d40fa80af06820b6c17a85b709920fcc1fe857b0a6605f416d849d05ea03c428a8afd12ee135a0bec2f5061e1dbc86c90dd036a089c17481eb199207bc0be873e8a6f08246624535868214d45c392ad015d13b617b84ec8a6b0d0405782db05ea0c3c3b790dd04124afc5b84533893a0b6c27484be8a5b1d1c27f452589f213fa1a0cc7918ea14940578c5d07fa14b41a08aeb0a63127425a91230d790d0663a80af18ba0ff424e84b50f8e0ba463e82b521ba4364906936f044e07bc0da80d7181209cc8058fff0bf217cc205900303d63144410876102f60d02296c0af18ea31741fe8c770b0a3b2c909839305be1f245758bbf21ce0acc9688d448a5708ac9e4452784ea1d0c2864525815e31d45ad8c5d093a14861fe851d8dee4afa28cc40725ed077617a812b09460b6c0ee925b061e162c2be876f21b243cc8b5851b0c1a145e2dc87650a19145666487db1635076e35281da8a27038c01441498fd2143206dc14901b50ee60a483b886670524199450f82921baa006c149001914360a487b889ff05243de44fb8292415a262c149098913e60a486e684fb052413e4441835a110227bd10524dd13d67cc8417010113b61798b8e86d331f45ad836918ed13ae2b1871289d3101c1fe8cc289b30b7c49a44d78292127417a825703ba496c3b784ef0afe4364879916b0c1a146c3ea44cd8b22133431444cf82920b84181849d096a01ec3e387c921b2439c90688110d66183428d84ef0afe1f52260c2d90412331a1efcb8d257e43741ef44778f8e068a1efc7c70793068c66342c380de0b0a18ec2b325550c4e17b831322d907de17985b6827701b410f40dd8c4a0912057ca8f063a285c0578a8922da209c3ce83de815f02bc06e8a8d0baa2a2a06ec149151e0c7450b83030d4221445298257241e0b6c3b7877121ba436493786c70d92146c0fb85b504ea1d143078a7109460ef47d484ef20ae200c33140af951e0c7450b89ff035a294c16c83030d424d7c3b7818704ea43749b780dd24de030c06090d90d921b1c28d860f0b6a45b4544813b151a2a2c0a488512292198c2bd8a71100602bc221413b82924d7c3b890e710a22a1c15f8627099204ec2c687ba84eb0c0c35090dd21b209d40c342a3846a0a8c96e43c3836a0c144059247245a04740b9806e863b2a3c18e8a5307860f2454643df94e2484c54343c9860628b416b830f0ede436436485ad21ba49bc05c87750f3a2a1c16b83c91512)))) (q (q (ReplayFast.packedGroup 6 0x9cc1b68be116760ff41ed436d85ae4a641b2c20916ed088606382e9044109ce21f801707a609cc5f083fd06ca15243e387d117fa1bd41b68bb3264a0ada139c1b507a6005c17b843f05ae1554078851319b2343c1b282270f8e1f4486e90d922861bd486a920d060a0c341398c488a27005c1e980c705d2144c110c02503e6011427282208a270bdc16b80f10b9e334a110c25b016a031c2e1859d044e088410b84190c2a09ec28943d385d20f4c2a1c4a7035e047c05984e50003104c000801a89cb041c27243d3802e0f4c24d849905ee49545ec85d505ae439405c830f0ede12ac86c8287242e45ac1af835306ba123c2d6840d23490f4e00b85430b7e17441e985cf0b8e175e2038bde87a7031c2ea83d317c5174606382f7087e0b6c2a480f107e6100c1fe8bcb17be16842b085c3044e033c30245bf887e0b5c2aa80c70b7e175407685c707e61cbc1a992e70b0e106c04745c789560cfc95b85c70969173e25585d08b7f12ac17b80f10b7e174466a45bf818e170c1e984bf07e60bbc1a985a10b0e115c8a043d389560d943e38287242e0d7c20d845507a5150e21f84ab0b7e175c2a18b31167a0ff41b285d50b9d150e09080bf0a864adc2ea83fd17bd175e953854907fa2cc22dfc43f05ae15542eb85d50b7d175e17b80f1253212ac5ba85d187fa0d942e7c33f256e171e3e385ad0172485c24786008b7f4a642d4c20916f1155616b92990a920ff42aa45a385b603c22d0d17b05d24b8477880290906431200bc0171a0606bc964850923120d0a00bc215002d038e1a98350802f005c5e2801718de005c181853d23fa463405f81d101e6195c5f385ad01720d1c1af81c3191a2d84063825b016a038a29ec2e925660d4c2c883510906106c0838527823e0da6059836886db0ba40da830503b6088436b91832302167c32842218b3a009410b850b0ca107ce2ce84ba802f005c10a81f3042a0c0c0e880f323fa195c2458be70b5a463405f80b90a4e0db41108b588a4f122c5978221a2f6088406383d39d2600a21b6c2150606074407991fd0cae122c5f385ad231a02fc05c84b30f8e0ba40e184ab00b645ec1108601242e175420c8b6300de031c1b484ba83e70db45de8bbb08e20d942558bb903e61f1a1b6c53d06060ba425585a1018e0db462d83fd06ca01ec3e385ad21ba436490b926f26de48342478419083602e407986570442016c300802900de02d425d436d8956070423883d30f8e1f2486e90d9242e439c937916b091e433c05c85ad06da175430043d3834612d4627840706a631841e9862f0a4e31922d0c4ab16ae2d641b284710f8e07cc5aa453da57e11dc2ea853c81c700a420d80e3059244e22ccc3530c5d16568bd80c706d2096a274c49909d116462558587242e0d4c3e39107096908ee11d83988b0f12ac00d918708bd160e059802886a312ac232801b0cae123c7d0918b01721f1c1a891588ad3127424d8cdc8abf3f7c0ac86690b7e016a0acc06f025e155c0ac4555860609140bf862512dd152619f84b5256e1f1c3e487d1017a439c37a8545a1b2483486e90d525120ef41cb860d09de4c940064543817e4a9c94c92b705ae0ff45f1447782424afc23b8c6086db49541818c6518e20ff41b28471095601ec3e38c570b5a0db490b45278a7a4dbc079926f01764afc92a852718b62eec2558471219e313c40981f386a607ca293c30307fa0d9403d87c70f924364873920d0cae146c2328527177a11c41a98bb88a4f0b7c86786b10d6624ac60386230c4215f4293453d8e42437487387c7034614de6328c5b219e2eea299d183042e167436b4519836a089c0f444e9893632fa184c40d061111461fa845089cb040c014441587e61cbc047835b07490f7e2af867286e329dc1fd8a9886330d4c1d3430988e24c6a14ec40b06310a4695f80bf1c6d017e17591d6806f1b342ce8599138a18ac14e403380be330463a80af00062fa4019834105222c4c0568037170e170c67b830919e6017c66080af162602b4019834100c245242bd837086130bd416b87490e9643743b8926f061202e414d918518650dc62a581cb027a0cd61148169056a068201bccf305222c4c0d691490af633dc01b80e103550a462ea8cf282fb126c23883290962050638e83c480bf017c019833502fa0d04057837102820a4425e85368283170c17b814107e60ff42018afd19264d7c3b790dd024e02e48df80610a6d0506144814111162c5a0bec03300be0cd41a080af07be0d0405785d50a8610542ce85c50b86089c10b83f307fa100c0be860519260b5c2a6805917b51056175859d0976029411381bf096a0b5c3e387cb0fa21c3437a80d9056e01e414c9325031a035c5d643df87be126c1488b7107ba4a6416b8bda87bf17541ef83fd19890f7e2ea84b50f8e43740d58b8a866b017c0198335015e332458d836b85ea126c16c836a86e30dc41fe854486e3151424d8548866b0d042ea8cfe8523126424d8cb482832bf419a8ac4827f01e40c6405f80660d040578c5d07fa017c57580ad03461f243cc8c79097a01848a48c690af60f141948c5106aa139202fc5d518f100ce0198c75015e000c5f482d719e233dc17b830f0ede1dc43b990dd21b21d2c3cc870d0de649bc8b580bd0b620504589800317d2330428c80ad0b1204fc06c83c50bb2) (ReplayFast.packedGroup 6 0x1d600b8a5880d3005c162806900ea29ec53683f50a5228dc5518a8508e2137a03ac069058a048c00b81590a524c2403a8a79146a29ac1fa832080eb0ba4054866d021218bc18883df00ea45ec29340a981520c741ed82db256a070c25a83f514c2433c51341c385ee1f1c3bb87d081530b6c17b84b307ca02a451f81c31445056603482c5002e4c2452d8a4d144a293c16f83f5096a1f24873818d25961ac2034c2c50246005c984923f00d229745518a8514da0b6c238864e80d3048c0348235054e4322034c01702460b1491f8265056601a45418a7914d62924194847108a2410c054d3250f8d01a6091801726120b1491f8069056609947ef82db0c4e0c7449a84611476299c95a81591f5219a4054446185b624d423883f514fe057c2a5815887b728fc2388a3a863b29bc2388a5e80d30b14091923f002e4c245288a4d149e0c0c23883f502da47f40798657056611941ef811700d2160a162c12305d2150c00b930907b629745518a8505ea0c7451b90cf0c4a204c40d82c521ba1e745258127096a0424248431d87b6005c52e8aa305b629ec0918935153a3f7c18e835308164c1c042810f22810f6e09180170b220f6c17b8461146a0b5c2a2830d0536166452445458ede0d4c143446187b6151493284608a8b195c33690f310521bd48b98a35064629221edc55f031a0c0c1ed88128903023c08b446185ee0b6c9b792cf0e420a6487392890c3a0d4634b86950ac21b520c6ca5114b6433c5124123824614a40c641938902340a0c6c123002e4c2421f91a7031a12cc3e387c90fa2437487386f515424dbc02b90d922d629642a28a9e8247048c1748351094e06bc68192c90a12047c05984e503263b8c9e092e122de0da20c9c1af05d2129c08f80b309ca4b2485c85830c6a023c1ad92e100ee064c08b4351802e2a842c8846106a62a849dc835088c32a84079846126dd16461a9801706a2195c97087a30b050d469848ef501e60d422c1c2e92172149a1efc48321a1048e09183df1a0606bc964850906a60d0a1efc0b9002e4c241ef8353024702e400b930902460f7c294cd03035e120684792c887bf469c0c6c4b30f8e43748f9926f14b9048e05c82e9031a048c68184a7035e4b2408f8ee3016613942324123802e0f7c32b846501e6048c230ca810e42439c54f90cf14650f7e7d08aa0831b0ba41ef80b3016a42e40c6445f898e14a48b283a687bf40d408f84830902118422f8109021e044432591d504c608e42bb83de8abf295c52d8a2509b2293a2add20f219d14f624e8499150507a60da822503d1099690e82648a27100c1fe8c9a88ef15442ad8030889b199433e814c882b12dc38780d883db0fcc1d5414f8806479a050c1b5044a02820a6c535042d052e05a814f03d90286174814a802f005c050814d093a126c274828b19b9053600b90b9029a104c25381af206a4c04059818d811e13948d4414d802e028485c818d18ce0ff425a87c721ba4afc0a68b64831b005c0508583031a13b420a418d8b06005c050818d082b10541fe8b7b255a337220ad2b7017e1cec5d1418da17203b412d80a5016602d4014844d08060ff420a8c9b011e0632226c34d17410db6203834c827f0ff466d409b8136006a050c01705d2028424b811f016602d4272813f068f104c0dc9300827f005c05082e9092e047c052849b093249542c18b6f02420a4409f8cb88143005c0508413094e06bc81a836d2601028600b80a1060611342c183470f8e068c25a8b5708064afc23b8591189d119e413829c868f0c747ef82b321ba4364937936f241a45ac05c80f30cae16b41a384e1022e016c1a9840d08ce0562226c01701420c0c29e918d017e144c5b040a98a9602a2050c01705ee113415984ed1fbe0c74289855f034612d41f98407095616849538b6716ea077c1a98085014116865bc82ef19aa4afc2c8d0db0539157e18e82b3087e1f1c3e487d121ba436414390e70dea435495f926f22d603cc05c80bd022e15142338b790abe173a226c01705d2160c22684b507e61644883848303be0d4c08f801306a202cc272444d85d21f1c226811f0906120490b444d816642e405a802909ca11343e345838a26005a226d0dd21b249bc906916b0172195c2d6844c8a2742e40a643dba1b20a720a6c1b5044a44040a681570b050c2685c825b016602d4272802904430d7c232414d855e08940a6808722f9005e17480170442125c1ed84e884430ba42898017044216fc5e48c7306122d9495f872121ba439c3e390cf096a324420385d519150c266398c6707fa12d43e487cb21ce1c348678c910952175407680c706120d4c2d0862f0cd2304c09a890d0d0a03cc2e8430998ce0c2462c45eb86a61f022f2c177219d16fe00b82210b7e2f941fe84b50f8e1f2c3e890dd0e1a1bd486a80f30bca1cec60045e5856e0a642e8c25b014a4c5a2dfc2d70aaa17542df8177219e082465f4177903a1bd40bb45bf85ae082466e455585ea0b5c078820919ad152633681090eb508861108c8e87a71064778422184422ffc0b58ba084430bd466d8bff19da0ff416b84b501e21f2468890e70442433c689401785d2005c24b83d307b7104c1ed8d0287a7005c1e992de802f0ba400b85138826340c25383db835e4b24284811f06860db6059827389ca06e200bc01707a6)) (q (ReplayFast.packedGroup 6 0x104432e86591f5e025c2b785b90fda1fd43aa827d09f61c2429280c5085a0ff405584ef07891b0e3618b630022287c2d4cab905b216a2361c28b16c22e0424c84b30fa21bd429cc0110d85079e36781e717322e7c019846b1702112c5bb86dd169d079e3678b9f173200cc5b08a1d16ee126c29c8019156e03f45a7825b09520b9c1528fad03ce0a5a36ec49b07f61aba36dc5df07970f2c93546cf8d9e2e7a368cb59142a2dbc29c8aae8d9f2e64145801116c22e0450e8ab709321b2e20382d9097d1b0e9358ab68d7f2d8c9358ab88d4b1a945a046af81fa2432356ca2115762e741c98ba28d57127424c8b828d4f126432746a5a4d62a9a2ebc3fd0bad1a6e0aa934a8abf157c60245b38b6616248b0469585c618d20e3c2d9038d1336586847115ed110654f8a05088229da0b1ca9f140a058c53b415b85ee1274313815b08d60ff42664403893a496c264825702b61874277876f0806436436490f30ad6195c28d860d0b724b6c3f688a909f518d6159864105a646e434d869504721c8a266c2db061e496c264876f21b213bc8b986c90cb2133230dca851e7e28fa2d0c2db0c690f9e2358cbe85e33eec2d042c18c820f9a0e4c2f105b6127485481c90582186c277876f0ad64364879860d0cbe145a23cc23105f211e43ac469d82024ec2349c2ad022d1186349838586f211841c0437986f20e141c38e5a8d2725c47384439a78610e2348c20d20cd190e2cf8643042d18c625286310be102160978085235d18fe18190dd21b249bc9b780b901e64614985863e8d1f03f49019230852f0b9c89682968c7f0c1431f404585da12a48ab8044886b1b5c21a468d8aba05440d4468b841a45da2a1c3f7240110d68c0843523050b2e17382c90596098435b854282674e5c9354131826204cc0c344418b1e110435e4685a47a1af2220d2531031103e350840f242d0f0e17183c284f3198413c40e18356038422045dd85b21772100c4a304010e0683d90b3070239ca11dc1b5060a08ea341ce4b20260e04817439785320e5a100c2f3040107e60fc80a101011a0651e8407184d09be1378a128cff12741de40d18b86034233dd23115a11916579893515dd06ee0dd86448cef18749444673943e28744458a1a8ce302b42c485d903964ccc06c441f883e303a038c30505ca0a9c03882351fbe3fac9a88030881f103c3c843cf85b624d2077c3cf01dd199e1fe85308b8308a42e0932e8cc7170c8884653817216b4300464b88d21cba0eac1d514b519161828eb28c7f05947838eaa847b001c11e463d90261af231ac2d9165918a61fd83fd143518661fa83fd13f1183e1fa83fd14d5182e05c87990c1316b41e383ad0c01181e54d86bd1405144e3e384dba1b24374255918b26de483424784da86e30b6416d8b048147144c9d4405380a6028a054c0a906e1063e32b818e826f3e0c09b44d78452135a260c22b09810fbe15792ae862f1b3418b416f88d605ba124c2b307dd03a612480e883e70bac0f945fd802200ca0fcc1b503f10a06182828080e30c14038432589560c9209cc2e7027109ae16c826a8beb0bd496745f185d6167436245d181e649fa2e7c2d90c9d172600889fa88d30c0c1a984ab21ba43640938125017203cc9728ec90b5a4bcc23445c785ce016436045bf8936126465c45a18b0a0ef2120c66d04811496196832b0a49058e17981628b231bd498f45838b0a13222afcc110d7a2b422a8cb7b0fb62aea0b1c58f0991056e24e8162808b056c022825a807f00fc12d4545895614a47a441379db604da2a1c57900b108f60da823c8a6b05ec08b430189360c02297c6a726c514ae3b0921103d5146654e83fb14f505e68ff81b502f2059c28c933506d24ef4037401f8d464604254801f0a6913e605e80bb09f10b0e1f992f90e5d08f60b882d5047a05cc16145298d46129485b44d1821e4be2021c04308710ed61da86008217042c268452789560fac1f48f67076a14bc2e445238d360e8c3c683a8884b148c21284271e6d148e83f84291e39088676a806b80d60882051c02906d2028a275c49d09362de2137c40707fa2dd2120c26f0482438a26fc5590a5512462b182b50a5511861c5837f1cad117e95f8b5e86030fec180444d8746010c1d442b1856213aa1edc35322810cf62038fe086130c2434b403d894a0ed401e843a863b0cf41d3419785d618dc0cb430985d6154434485350d8907de16b81f6858b0abc915426585d2149a0acc36902b107f6206872f21690566241811e8247041c081836904b502a6203852280d3101c1fe8cd5255a2dd200bc40707fa3182008c017002229ec24d8a5d00d22a8427685d5146e2a7416b801b87f612fa008c06900220bf40348011035e104c25486a30a6642dc1da83b7007a0d7400d4075a312064a00dc4e50035004603a80690952005c17480110baa038c8bd80a925c2149a054d2bd0151038e2548669089a04d2054c72f0b8d004603480ed002e4af429980a9234e0044091810901c5048e8d39399148e0d4c2c38465083203cc328890d098649c2008c4a90c66160c008810725c20d6c044811708be0a9433940a9802e4af403a80a914660b5c32740a980ea005c95e83150cae0c240344075802e293c24d8069060601d42ea8a5724260fec00587c700f6195c86e85ad24de4dbc05c80f303f9) (q (ReplayFast.packedGroup 6 0x59435d40cd846a0a040669208874b0e9458b43b587e624321d9cc8d0cce318a1d2c46b161906ce27c81b287472ca41b8c13318910d3639b8ae083b3301c6098499083e0762178c49d09320752167d3a108d6074c61742c1a31a47cc17d855e827708a409d428b9e7e291a105c49902de104410542578d8217cc362421997ce47f48c68f0d03a1072612b81c9264a1dba0b3c4b30f8e43743e4830317ce47f4937936f0f9a15ac28d8659089214347d78097076503360798686813312743778d4481173fac066404b8b820b940458219043e16f402586490131044e2f985e7022606f410f408b859e1a6c041407782ce022c03b420387f60bc20eaccef03a630c20e7c2f3263e0f3496641bf8d7a0b842c781be80d301a401941bf902620640c3874d045e4b040e7406980d2006414581d5037e126c2908317056648fc2fe919903ce193c10189fd140e11c490789f91f5215841a9840b0c3a0e8c2bb82628407126c100931f05121dbc1f984690c1d079e5518203141107560df849b0a420bfc18b923f0022075452e8a511026206c86c879d053a114452641bf869a0c5c179923f0bfa49541b882c1253229bc53d8471037e0c3c0f38a5e869b0c5c97f8c6705270bfc52792bf0a3a1c9c233814e85170a4c00c806905160d3215dc4690edd0a2e2fe828b093614840b1428b8936148414580ed04b64aec15d91a709661f441cec6f5263e28121a6c29300320d340344391997611c464b434d8bfa0d34145903506e2029494c8440869b0d341b8929914ed0d36076825b014a4aec15d834d0582126495e83d115f50d368d3910706990b0610785cf0b910aee1a9840b09a20e92149c01918c6004452c86df15e109fe2a683a8828f33b42388cb280d300cc0a3801905260b0415d923f0b7e004411685a70daa40dc13f80690a390d0e24e849919cd0b06630801114ae1b7c5774293828e006414982f3247e004415d925502da466413f84bf09920fec53c42bb8c760b9c27682490952085c283811f0f12169495d8ee707690a4e00c801105264bfc0b689f7149e09de13b8a5a8527004417f828b042a05b44fb8a4f0b6629720b6c4070a39051e00c8033002208b40a385a70db240dc13f80bf1dae004c769903524aa0a4c28e414780220a2c12d80a52576051c17f8011069a4af425a87c90f961e64379816d14ae27dc52785890c120f22149d2bf080e43743b78c8724d62c920b6c5b705b228120afc047016e027430b414787e61cbc1a985268033027c597809f02da051c50580191672175459e82db02bd00660b6809f1416051c203873b167a12a40cb8019166618e40d78b31167e3b1412d843d22be126c0d1833f09120d0c3e385ad23160e448f24019813e101c39d8b3d05260bd444d849908d605bc20880f1256e00643e387c9057602f405d80f721b21e640eb8791167e2cc41d7837722d6483420a85b10cb202ac29284f9078a160427f42938bfa05b604f8b2f013e2a9450582d9013e057e1048b30828f027c59d40ab865a00bc217409f815605b40a3809f05820b8c0af91b90c3a14e20afc49d0bfa0e745a98a0d168a2d1c1fe829323f2466c320915f035e057c3e38e9f23150e760e980fd14420e745bd409f85c614b45ac8641237248fc04f452d96ca0c0c451849d0d3e0acc50785fd002211ac0b78411013e47f45f381d1231a1f247d782350cb219742b780fb01ee02ec0eb921916ae10a630e84038a4a10b2160c3150bf9051e0b680ab05820acc24e852d05ea19040a382b10cae45cc21441478d521b5492281471556426c5b5431585b612740e242c1815605b4160852d05ea0b6c24e82b308060c540e2803288072e142bf8a14862b0b042e5852d05ea0acc2148315080627c218ac43f062a11c415982f50afe28442a88a0d02124b0a2bfc5cb0805154615985dd0b960bd42018a12862b0bd416d849d051a47cc0e88009062a2f9c3e481c300ae1634873800d0c3e4a22214c55114410b0629682f5093a0b0435486d505ea1ab41168627048a10a4789452d9552283c3338b568963127433383030d3e11ac208800923fa46347d7858d0afe196432e80bb0a590b06557909b16fd09be314826e831f0bd423d417d87ea05f20b6c18f02da0b04055416d831e17f400882e3015613b44618b63143e2e0c35592d716f20bd420883fd096205b43e387c901fa03dc07d90dd21b2075c5a8812723722e8c05d861d0d4248345f3842d0f22146c32c856f0a49063e055818f213248fc01985bb11162d440e98ba28b7742642d48b51246243743b786be8b5319041599219047240d491f909923364db46c687890ace16ea0c7c0ab031e172c44586730b522d8a0c7c18f0da22dfa0c7c22d056612643528ab9155227c455a831b080e2aec55390cd03a6243432b818f006603cc77746a5893208b415986c30c76092412d831b042e04f4052857b24e6072c3a4874f0e961e743b884b30d4a401c17d932526be2d92361cb63143e1b2c5cd40ab81562d8416d8365143914e617a8244815702ac5cf8539171611ac5c0844b1742074c5a7453996c20a2c5c08ba1093211c45b680110a722adc277c28903cf1dbc1f984688157079c3618b9f16c22e2c055849b16ed02ae45f82f50b9612cc8f981d10f92015c07b80fd0f32075c5a7844b17422e0435091fd17ce) (ReplayFast.packedGroup 6 0xbd486a80f302b600cc918811915c227d424e85a282b740d4253834680b30b941578059000f001c7d64153964a101c5024147897a16a2049c00f0c8e0abc133920b04c64a741648239046e0554038c0b1010240e202cc2af05ca08d410981bb227e4ac40144055819a304a007c00f00b2015401980931116022c0a3849d093201c43094147801e024c045888b00aa00cc02c81130266173c23581d51846199c51f4113819a304460388f11472304c17084b0819b0bec0e980fd066e31ca04ac1df14b9024e96f805900aa024c16c82cf0c9d024e02a8033242a12cc3e390dd0f5248c490a82af03b20a8c0668c7280ab003c02c809300aa3f7c04a90dd0ede49aa04ac2b305ea0b9486a81fd024d015602c8093001e025424c849d19d60abc17a926b0ede437486a8055024d02560078229055e016404982f50226051c0a991a7153e29dc2b28437012214c404a916503d9054e15782d90b6e0fcc8838565086e024404a9280828f044c140805901260b6400780ed028e054c52391a70386159404881ed0969054e14483f3220e1594934411380b2173c049c00f02260c5c309817b05662c741148563012a459418b8613011617ac0498c0308e2301a049c2b30452158c04a90b90102024a04ac1532769024e7ef8b1d00da0acc1728093012a056c08b41df9922199c633417b89661f248738fdf01160c5c15982e5163a0b0405c85c10126020c08b937f0275044e02c811314b2184c007817b0da6003c1148663256505ee36982290b9607d425987c921ce170c8888c8f191a1af40a7c14f1246133a089c00f0502085460782af02264acc2b2809101da045c1d5815b81e60ed2089c2fb055e07448c6805581e602e42e0817b095208a42e1827b002a0b2c01f811300a9016600785cb048601640ef803303de022c0ff82f50aa209744fa8ae102b62b8a12ec1d301fa13440e841ff83be01642a881fe83bf01642a8800f217207bc159808b1fbe077c12e82a115c22b5c571817708e23ea456985c306a6161c30e840b07b6115c1a842a1801e01642a881ef1fbe42e4159808b03be097417a82290ac62c7403682a101724adc09383f30e421814873857b077a4b1450342a1963a003c2b182290566154417285c10126020c08b81a9027603cc2bb82c921aa243490c872107e60de430e90e707563ea457c425d85ea0acc17291f303a207f605c80f3022e024e1148b1d0b82020c036813b012608720efcae913ee2b4457a81fd08e22b942b0840b06a6113404081de83fb12ac17d887b096607448c691fd17ce1f1c3e580f300ae03d405d86570cbe196c20784db0f1e045c910856f06922b9c0a7807915ca14941c741ef80b22bc42a884cd165612cc1518b2905b6070c56f40598a2601620bdc4a92302164c2e34059801e222c2668af105ea074407984b30f8e08a415782e5022e2cac86c90dd055e01640f78093859205ec12e4071826630c2007c3430abe01c4045800f0066024c17882f50b9e11ac0ea909b0232074c674409385ea15440fe809281170b9411a8305011646e20fec1d30a1a0d32007c0710686157c1598fdf0daa003c92a82d903fa12fa007c0710686157c36a8551001d07f61f985a70e5e0d4c2e284770a45024e2d08a0901e22c9a007c24321720acc58e800f07e61cbc04885672775003e17a81fd256e12d43e390dd21aa03cc02b8117011a02440438345081a00a48408f390126109c442800e83fb07440798117012207f2038c3430abe184c038803303fe184c13b816f096a31b42038a5084ef1f1c3e490dd21ce48c42bf82a3182228e41c9811883ff00cc57a8467060647f40e981d10cae1104568407180e20d0c2af861301ff03fc527827714ad03fe00b84b50f8e1f2486e90d921ce15fc181936f0d92418c0ff926e80e301c41a1855f0aa22bd45778ae913ee101c23884b508a22b92038c34300e210fc2af82b30b66090c30986d50966417c79e87c70f920a8486e90e70eba15fc33c830323fa4c949b7926f01fe02f451c45b38aa212cc3e386d515ea2b44992905e8abf0acc254825b0c760924982912d0efa4a8c94e8507000b08e416480b101024de400245138932126c57d42cf828e00cc15182ce86870d0c0a384cd0546144c16c92df0606157c08c80f1148d157e0e18539815212d2289c343028e0a8c2894527990e32341c98a588a270abc9598c0f0122045c0798215015224320a3c4cd028e0abc0488117191e12e607984b8899b133450282af0122045c57880f321aa43743e381a316050d0e28983430066149c29c85cf0546074c24c8c2e8a4f00cc64782a303a60762289c34300662cac15181d315bd0d0e29385130b66173c2af83428b67184c25987c921ce32342e98c868aff322c2e98c908a27149c28985cf093233942afd26b0eea1e742ef92bc8a73173c24c8a850db633a2289c6d7230618cc25482970a06323c10a830309662f9c289918c8a4f149c29c8af08aa3127424c8b0e8a731cdc594452789520a5c36b91830a0618cc5788b2b0a4e14b624c8b0c8a4f0bd425991f317ce144e3e380b90b5a136c8a780948a1b11ac0e98ad689a32c442358b1a88cf2ba42358aea88a30d4c28941bda5162bd202cd0d921ba450c0f781bd02d2016494e444181e600ea140c30505010f3633d8aea879331742358c5a8503))))) (q (q (q (ReplayFast.packedGroup 6 0x2006c15f24aa012c21f80dd197a29bc0068cbe81bb0014025815f04ce012c0af82f501ba3374144926b07e60aec0dd4267887e2f8c514800d17c9057e02586a304ce340c0af825a84cf099c02592df0b9e336c1c884ef24d5099e02582fd00960b64133827780c211fc14c85d10be9099e13b85bf19ae49ac14482670edd09de17a82d924d61dbc86e90d921aa049c07980b904ee13a487982870cae0d4c245935522d509de17a80f10b6e29ec133c3f30c95079e05b809d0a89072613b8a3482f711ac65d404b85b205ec019926b253208243b790dd21b2435491880f30392079c879865716ee012c61441e785b2082466d41c982f600cc0e482f524d61dbc86e81270172435407992310eea1e7486c82d904124a640f381c722d6177c14684b70b5a0fcc13384bd037630ac3498f9907d60e544ee426782320a845ba41e782f60014019926b0ede437486a80f30eea1e7412682d904120b3c64d81df81221a4a0e4c17b00660b64935929904121dbc3ba90dd0f3a48c40b78c2316de32fc1508cba82f70b6401981c902f60f2c55081d314ee126c00d84b5057e06f454c8a47226a28720bdc2d904ce4c240f381d3057e0b0400d82cb02f6077c15f82d9143e193c237913514d505ee98480050b9e05ec0ad81c70c790b2e3038a1b148a0a8440942c1a6120afc0028a29108a05fc53c41e783ce29ea133c2d905da12f431c843304b610f42bd80a50a0a011c22185a51da615c42ba826703a60b0424d801b14362914182816504450b065098a3d0b3649aa133c2d914f60b2c54e41c9839200cc16c82c105c20bbc0ef826685df2a1418a8aa285c329e418a8a6e85830b6495e82c100360b840e981c5147e29fc173c2ad0d9a01842a5866a85c30b640e28a8485834af416042cf985a0b445f242cb8936006a0efc1df0d790afe16c931f057e193a160c3cb096605bc65f926b057f071c3b742b194b6293424e846f09650abe1318c88854715bc2dc87470fe50a8618184e28503001456541c985b23f2c3538a80801b0bd4264858d05b249ac3b7869f026209141c990dd024e02f486a90d9253243cc36481c90c1a003213bc2d11491099e29e81c51505098e1b7816e84bb18941f042378b8613d20ffc2f707c907f62b382b5254107be18182ff16c90406080905883db208c39087c9038612ca0efc58f1026071c00441538d4211bc0a941379f3204dc76441d9855a041408b41cf85ae063a0e3d0dd21b2070e222936e837f0ab476083050d3a00a20ded1070d7106ee30782ef14f100f6209803d0a5106b613c8c2882f728a451a86851445058e50483fd160d056e52d82791491044e1fd832080b311bc534404b855245e2007c237011d00160078243000a01a404f804b05ca044c24b849d0936047c02c80a509964264582813d0126051a089c15b04860b94025800f000a01a404f8163022606b417282ff056610fc2659099206a4d6431a813d014a08bc36a80930562195c0a3869f05c206fc3a2932118cd051e64881d31821044e235843f028e4afc39090dd21ce1dbc98f92b902260784408416382b6090c172804b000a027c17f8069041e074425980fd0f921f4487386f5263e296c51c81e1057d056e121800500d2056c235800f087e027c0b1817b213206f49568a0903a627d20bdc4d108ce4a9c4fe416384860014034815b08d6012c007809f161e281c59690990a42074c56a415b8096001404f820f141227dc3138a0682a700242c68166828f2a0c54281cf14a1012e0078243000a01a404f863b04b6222c10b831b014a051c2bd804b0932054c2218a5106da31b20a9c9fd06da2c2a025c04b08d6054c22180cc82ab32e48b68cbe819b03346034153887e1434268400f800a003c04f815302aa05ec956816282ab32341e88a9e82a72ca457892ad140904ce38f92be801f003c9b6857b000a027c81a80a50266126c2908a5908862812099c00f206a02949b6857b000a027c581844318c5012e17f820f096607443e480fd0e9628e48aa89f4801f003c121800500d210fc04f805900963f2c2359215255a33aa02cc5510c260f4429e404b800a027c259820f0fa20e7452c400f84860014034843f013e003c1d28fcb07a24852007c2e704860014034809f001e0a94025849900b2096c7d680a5027a31bc049d31f2392071a02cc52d0097001404f84b3041e1f4437a804b263e2962025c243000a01a4025809e801f003c24c8b0d00b228fc1e88c0680b304cc637400f85fe0744259820f001e03f43e885911471012e21f83a5041e2812007c2ff087e0e9410781d101fa27d2002c00f00960acc32084cb04ce4a740aa903526b24a8c002404b81260abc02c815b006606ec0258153093a0e8a0a9c2f5096a12cc0a984ad01e64b0c2234153940a0ff4581404b83760bd40ad8033001e01640a98229055e024c3e387c90fa2437487386f52462049c05c86751932012c16492190c3a4a249358ae08377024c578817b876629620adc00f206a016425381530826340c96480471da64c042e0939f1de1054e049800f00b205ec0dd815302b600cc29c849d06e1056e25c815a82a7024c0bd8153093a2ca20a9c153096906ee2938af313ee2bbc24e83d882f71f1c3e886f502f649ac3e3817b012606ec13b803283774bfc07f417ba1ba003c02c809315e2) (ReplayFast.packedGroup 6 0x3463192b3242a08540028a5907fa199c25a8c8d0f8e436421a804f191d003600680950002085400d84b30f961e3c3e487990f8e437452c894118de02b41fe8c8f06062f9c9b7926f0176136c1a4835318aa03c4025925d071a0e3c01780db0fbe11d2006c0950002085400d84b30f92439c35e8c8d0002085425987c721ba00cc04a801b000a011400680f514b248c42908c0f226a2d8207ac005003610d2006c0ed006629645e28c6f18aa03c4056800d041609447ca40f198de0ca462a40958002006c631404b98de003462a4021a1263a6c7de401b8002001400d8ae7157e126c4fb83fd0a4212d455487c70f924374873802115e60b7c86786b10c8a2ba430e8ec522be4b242448aeb079a0ab41828af51df60c0c8c581c704320a1496d88208043000400d8ae7093627dc1fe84b50f8e43742908aa915ea0c0c03d906326de49bc15085ad0cae03cc05c804b0799006e000801b00421af440990d9012a14c41fd83f507fa295c0788a4c812b1af440d879d1026436486e849b0066199c25981c314b90086010801b093600040028bc7128e296c16e83fd096a1f1c3e490dd0eae0ad407c8c1105f648c448691eb0066015c07a80bb012a03fc8318275264a197c2b186570cb606c402886970c3a094a07cc49b14b60ff425a87cb0de61c343e4874b0f8e14845b181650ce23224114863f012903c652e804f86060a72013c2af18d90086010803305fa016c000801b004200cc1bb849b004e29446368c7307fa162490983030f9213dc305807a804f0014000801b004200cc1bb82ed09521a8c24d802707fa12d43e387c90eae013c2bd85890d8a2f0c64580f10c3a0b741188275264a4e52027c0010036126c35184a9004200cc1bb80ed004e0ff425a87c90f321f1c86c90dd02fa0f1c1d6804f24de194c8b5404f8bd63162013c49b14ae29742c483fb0606002c0be91eb00f6195c52680b90b5a488419281848043006c24d8001004e12f41bb804f110e1874030854b0a2245242bd86cd000a011424d816f08d610440be87c903ae10c47dc90c300420ad482f402785da006c00080270c7210cc12d843d0af6029419380dd14ae322c0d181d301e21f1a06ec3fb0282484a013c0010036126c013804f94a231cc06685210606068c1568b5906f61f1a013c16f0f8e437491887cb0e1a1f243cc846b0002006c1bb8005008a126c078858907f6150c1e283c7065a0ebc1d880dd0856013c1819063004e16c49b7865901ee03ec1dc8fb91f6a1adc7db404f94ba2f244a680e5082a0354027833281e343740008a57181a322c150845e81bb05bc3e481d708d6104424d842f065a0cac21887c721ba48c43cc83fb078e0ebc1d88f05025a03746098bc9055a092c78b40dd8606418c01385b126de196426280f701f6143a02ac05518f9006e0008a4f01ba319497f839318c2006c60280f1021219b404a82932442053a078c00101ba006c60282ad149e31941c98c6125fe00145dd82dd18ba02540a98c4f01e203cc0ef40f18606049477a87210cae439c1a792da8037293c632839318c24bfc4918005003600cc04a829316ae133c0a781a707e611a4409853681bb000452780dd180a0ab407c821501e20424336847f18ce122c00b830323d6194c03d40f985da12a43518001097a18e4219825b18ce318400b843b087a457c2bd8505014a0c0c19e91ef091216945ab80b9028a474407c40f180023174527821518b60f240b7820f0f8e2d5c1508c6681bb000400d803305fa0004527801b00660bec10a80ed18ce016c00b91eb121a0f5c83185eb017203cc2d68657081a138202dc06108fe044493f401b83a6319a000c00100362c0c00d80010936016c0e784b507fa281202dc01b00020a0200dc001000a006c32a805b093603740b18033024e03c425a83fd0c3216644fa412789360bd414d83230bea1dbc3ba80f321ba1e7409384b501720fcc97c861882c70004002801b0caa016c24d82f501e212d4259816302bf071c75340f1800a006c32a818e81bb001432a820913e5016e00289fb1586220458292ad02fe2c1a00dc00100360b5c02d849b01ba00cc078806108fe19a414c85f5235a03cc3ba84650f3a0d6430c84b481e3016c00d82d705ea000423d849b02bd037602d849b0002037425e80f102bf484c25a83fd140503c60e7801a81bb006c16b805b0002037410489fc81bb006c16b805b0936071202dc05b00660bf402d8033000227ec00d82d705ea2bec13b849901e22c0202dc00100360b5c4fd9299155a2c1c17a82d115aa0a84753401b85ea00040028ac313e6126c1fe92b7096a02e43e390dd21b22b3c86a86c921e603cc2d68657003600cc025c05b24421384030840c803700140008ac3093627cc1fe84b50f8e437486a852100322b3c07e82a115790006000849b00960dac00d926b0eea1e7425a876f07e606f42348aa08037000417a849b0096001400d926b0ede1dc43ba90dd21ce1e7486a81270d7a12d407980b9091a183a00dc36b09360b6400d80dd04ee0dac24d82d900360bd40af876f0eea43743ce90d5024e12d407980b90585057e98f83231436152408c40dd85b209dc518400d89360fd41948471001a1f24257400d8f32075c12c40018096057c17a800d25921874000824519b10006025800d24d61dbc86e90d501e6)) (q (ReplayFast.packedGroup 6 0x15e00c8a1d16c20b5c1b2404b806a00140258515097a00041ee817902d62f82025c035000a012c17684bd000249d432183dd0c6206dc00085fd03a6291c0bc8a33025e040416b864f06d212fc02c808906ae0fcc13f404b806a001425e8aa0806b001401a804b02fa0d0404a85cb0032495402b8303012e2dbc4598b5917060ff40bb867f251201ec831858b0afa188428d8516812f006406a846b04c603ec5b1409582fa0d0492a92bf0a2a083c86e846b0ede1f1c65e81e50309015e92a805700322e8c1318b8480af14541f3820e809700d40be83410096015c00c8a1504c6287a02bc17d06820c0c29e805714a22a0c16d806382be193a02bc00105d205f41a081d306061a8429e816f082211ac3e48faf231a07448ce8be703ae439c04b856f00ae03dc32e865900c6027c39b8a7910d60254524409f949e28e441c8095885246e2031c53d031a1cdc32782d71469012e0be83410a7a2a145108aa30002098c0b7846b05fe0ba451b87c903a2439c07e8a4b237219dc52e403582fa00cc2548005000217542f880750c3a00d4350804b00c600640a18b8116ee22fc5b0846b082202ac0d383fd23e643345f38faf06560cb4072865d0cb215bc27c84fe80c7145405f817b25be4632025c07502fa4af47e5918d03a247f45f38a1d14ee2a04431805701ee197432c85b50182052201ac17d09d24e84550820f1741001601a809f0096018c04a92bf0a2a437439387c7104e05bc66b81d3000a0b8c613815510aa334a04ac063006a012c54e81d3148a08d4152885d013e0bfc00282e314ea126c0ef82d314fe05bc23584110f921f448ce83bf231a07440eb86f50cb219742da80c3018203dc29281cd085a079430e82cd1535018e01a809f012a04841088062812b027c025809501ce074c180916d104e1e7400280f505c64c2451e88550a7103d62258a3c81cf025402580e7154629ec49a82db0399039e2258a4b14f6146407e818a812b012c04f8095060245b4413879d02de29ba04aca85009611ac53d80e7154602540e640e78096126404f82ff08d6074407e8a4b054a001417184a91f5a4cb414b40d586061a8424c846b082247f48c68be71f5e197405d82a2806b05f401a80d5003209bc073869f0d52127416f8341096a1f1c3e490e70d621acc311862101ea0c0c831807b038e1f3428d856b02ce13ec26c833081eb00645bd84d91739039e0be80f50606039c5b88b7903a62d145bb800105d62dd400c8b5705ae037c8728143017218e40d7843302023b1421e915f00a604dc1cf81d881cf05f401981a30f8e43749b7826f0606126c8f5807b20c6146c32b86590892039a0a4c5250155039e0d187c7038e02ec05e801901f6039c5b140fb89360c0c27940e7809e074c0d187c721ba4dbc0798b611682039c15686390d2e10f47a2869281cf126c0d187c7038e1a847d783af21ba4dbc07b87c903ae00644518b590a4a10bc05580e7048e093c00640f596f62e7424d801900ea037c5b240d582fa4afc28a80bf0e421c9c873882701aa1aa424e82110682147466b8bdf130a3e848b582df009e196432e85b50d621acc31181490a3d035695f8727104e43743e380bf0a2a018c0908fa119aa330c32b866102de09340008c2719a6055464a82eb055a475c31c84a51f560c22031d2bf0e4a1c3405f851519ba335c0b68407000213a406a82eb036500d601a80630032286c26c8a1280c7018c01a40c594f628dc26c8a9c80c705f405781df093a1aa40e686d505b607bc0dd831305a212fc9078a450e5e4a24156861d248900d60be80af00c628844188a1f1436284c13786a1060600041759213093647ac831807b0f8e1f2432c865d0b5e43740e381d726de03ec07b84491f5e0ec4062870504fa13ec2c0832f01ba029401a842f24ea2852031c1cf03be07340318a7b145203d453a406380020bac0be80af093607bc18081d314620b5c0e284bf14fe1cbc21986390b2e29142cf8063055507be51b851903ed077e5508a99060229da0e7caa315360c0453c41cd94ba295c5278301141d05e60bc8a5883870ba41b4910883770bcc5188a350b0628a20dbc49b14ed06ce0529274836318741f741a782de104423581b6831f296c1318a50830b05f4019816f096a29441fe8c5a8303187422783c482fb004400041798a2a318a0b1c5fd0001054e2bd82d92471053e24d849917b104b62a9812c828b0aa40b29209051e4e34084871a82830f5429d412d855a018c34c412784620bec34740ff844e444a07cc4e522de00a206bc1c701ae0a640ff40f585ae0c4a078cc8709b2323206dc49d05ae12fa055c46b04150256251820280ff127c055401f85d2007a03ac2f503dd01a600c8b36809f0704000404b848601a200dc2e902f1003686e830324de06cc0c340018002006c57880950936036c1fe84b50f8e199c000801b001a012c03f8c8d04b6013c0198d03008e01d464740db8002006c52c407f8842126c52c80a9190e02b425a85890f921f2c06e874b0e1a072c06a80d9017a01fa025c09509360034210801b0002001452c8bc509661f1c0258c87009e00cc1368c8e809f437452c849b0a422d849188c0f191e08a431f404b893612cc3e586f30f921d2c16e83fd015a16240e680dd0396176420a82bd070606040e8402f881a0d82006c01b0002) (q (ReplayFast.packedGroup 6 0x1bd40b8817326de0adc0798299004d00ae003801700320014181816303ea037c015807506420ff406a8cb880570c0c00281f50a72002468740198032001200bc163000e07b43cc81d30606000400880170232101c00584b523d601ec32b841f0cba19644788c050f8e02f405d85af21ba071c9b780f700561b540a384d90b0a2e9404c82b3270d00ae0b1800105d2007c06692750c7210cc052843d0af60c9c06e401f8a4a0ddc0c080aa802f001c1818005000206d40088305002e12d48f5906300f61f1c05c86570b5a43743b5936f02e205cc079803b003e2f141568027818e00bc34e8480803f001400080070606005c8f580b9036a0c140b184b50f8e1dac0b886a120c643749b784490f220eb400f807b0ade195c079803b01ee071c32c865d017602f40f690e703ae013c0fa803500ea0ab401385371df61a7426c822f00a6251c638802b0a4a0034055824f085d00d60788c62803f12a411d8264800f00140008163003e001c01a805500ae01f407e890d07fa028c1628be480fb3134616806785b6082202bc0050002007c003805502c60b5c1688209185901561748056806b001c00081630baa00d407e813f121900d6002800105d207cc0598025095217c428580350baa312a01ac1b5060a076c0368034800f007c0b18055000e019c07e890d080e0ff466b4067989a30b41e78c46800f015400f82f5000a0004174855500ce202c152800680cf2fec5f2812b1801015600f81630002001400c805500fa13b42f0806680fb175c3578bb680cf058c00282f50032015400080110dae4e848c081d101fa311c5db80230a7e0a6409c825a80ab0bd416b80df05a2311a00cc4a9000201640cb8018803f00041748005003e015402bc0c70b8600d202ac16318ce304c1fe86ae806b089c0da830503b603fc0b9823d00de07aa00fc01f02c60004174801718ce322c64884b50b0a13643e387c91792437487392311a8a0784609401f8002007c2ea8c8e803f058c0008005003e190c00b80590d5e304a00fc4a900020044002801f032e016402a401f82c6001429c87c721ba48c46258019800206d41828059098e1b5c00f40158032015c002800102c6005403382f7006a06d4174801103a6021493a81af013e4c241b980750232288c11382b30c8209c416992a325b60b2411c930d00f902160b1805703a60014000801500ce00d429e809500e629240428a3e812b14f451a8a2b010b0b6c0e24067944a01cc0e98a3880af00d40028001002a058c0da8a3715462974039849d05b60bd453d8a4b126a48c407e8a9d0e4e07444868227104e11ac1f981570c3608dc8fb4035800a000400a81630952065c2768a3703a601645114015800a058c00a82d7006a090c02b82f700ce4c2403a81c90d4207d40f687cd02fd01d600082e924ea02cc0d784a7000a06d41828101037e099432b81d920c64cc404482270e5d019e29e816305ee0b5c350800503ea07b43e6817f02c6000400293bf02b5005602b80350002058c00a818e80af00d41218163000a00040da8aa305be098c54284a714ba0314168822714960c1408082652662076201ac243000a000417480370952065c01a805700ce18e493a81af086610f476291e31dd2105c0fe826480cf058c0008005006a4af413c8059147a044c08c4059895206d417483050476076c1cc8265016205c4064818280af000400284a9006e058c5278a570936074c1fd800b1472195c11d82ad1d82099201aca5d0a3229ec16b849b097d006600c803502c600140008aa114b229dc5198a9f03a60b6c49a8a471532012e11383c2806b006400281f515422964431817f153d006600c86a30002058c55080350f8e012c2f08a3280973e3495e84b2806b001486c828b101628ca00cc019000a05f401a80010b8616743188643044e43ac09780850cea17042a78169028100d655086d7230200640be803305da0014000927503c6296454c8a7703a60b5c24d9213148e035c3e3401982c62a8400c8a8102de1f1c86c80050b860004875828a80332a8412186d7003217f421a4019a306090c8c88a8102de1f1c86c8001000a06d400f83050515003e17b80de800b012c01a80050b96003c00c84a7000217f417484eb00ea047c02b80b300b2019c0e980950012068c25a8b4502020da40ec808f16cd002616f86a10f8e1f2486c81c70262439c36486c700121ac432e86590ad6188c28b409589d600645bc8b6307fa0c82033c01917462d945bd82df0411018e04381d880b300041748057094e047c05985fd1442074c50682ad02020da40ec808f00ce284426a846f1f61003e0b18001006a012c002805905d20bfc93a80a5001e4afc28a80bf012a1c9486e8fa103a61d443e3824d00c64a6412a829105720b5c3f881fa80c70ba493a80b3180a025c627400f80b24c2400781d3002a018c16b82db013d018e17f8062813f292484c8a34802b074c1749275016628e4156810106d207640478067056213543e3400f85d249d4059843f1546297404f8a3705a61a5400a800f04e1027e17492750166036c3af80a31496025e0808369011e076202cc0590a2a025463192a719b1025628a8cdd255a319a02cc2e924ea02cc9848aa103a6296454f8a4705b612fc080864f037a0da40e3808f020a1dbc1cb8116809700d400284bd0096) (ReplayFast.packedGroup 6 0x1dcc86e90d90de64dbc906916b02c203cc32b85ad00be0bb411282b5266a07a40d08fdd0d6e0da40b4823f0299017e0018225056a14d410e4059800209e45214057800a00ec16b80070d6a000a027c2f709cd00ee000803b1816074c002403b8002320c00280070006005c02282e70006000400b8aed14aa0ab4181837b0e161d243fb800118fe0ab40b2831f18a610143388c5e800b000400380051a1a000400182d705ea00ec1688c408077005c02282e700022a5c16b80171646029c68390e524d602e43b7877321ba1bcc09280f300020ab40b293390eb60c7c0c1867d195616b410b8405275d005e254819700b1001e0008007009e005c9d683751879005e0008017008a000c00a82f5002211b458f803b053208a41098165033e00fc068403b8b86481c3b790dd24be02e48c24017800210fc01d93ad002e015c16b82f50615015e00083751815013e0008d08807700041748003060a06d40ed803b08da2a4a01dc02521d60544036403585a230f2003c0011a15000e0008007000600d200cd23d0d61000e0038019000600ec025c001005e290c0e98a96807700045178baf17820be407e80bf02521c9c96a8001145e02fc5fa8bf70d4200ec13585d5158d000e0008019000e012c172909923720c6c30e804f0006000452a8a7d05b612842a0404f80020d2a025c001145e2f0495f90dd0ede07940008a2f17824afc390874b17ea2fdc01d85d522922f740a98ac6807700049c0403580d2000c50c402f8002000a00cc007003200ae0008003152500660008bf2801b433c53e4007800200640068007172e000445a81dd16e50066015802f001a001c16f929900021d7c521801914020804539402f8002001c006802f0bca2df2017c00d005e001c16f9298805f0004006800714fa156c50c402b800e0034008800105be009e94c8b9280471aa436c801f814e2a4a00bc00126f500460008a92801b0044003801500022d7452a8c85001a2bb40708c5e801b00041748c8516ba02fc95f87250e1a0034635801724e9006617492750202018c1b440178002029462f84f701a60fcc1fc807918a6158498383ab06ae0d5419c8369025e18b43ec400d800200345ae401580023202008c0010016001c007c6a909b9003609990ce8017000452a4007800200340058007172a2e4c44391490d9a018428185930ebe04b45a5400d8002001c16b800d000e05ac000800b000e2a5c3508a93110e452436680610baa18dc2c98a01025a290c07e8661053611e2005c00100162e54003800b05ae0004006d2991529002e003800b00020b5c50c82f5061e1d7c872876f0ee21dcc5a580bd0176437486c870d0de6049407b846d172e0ab40e390f30cae197432c844906ee00045c88b9721b22864053916b0b5e11b416b800f001a2dcc5be83ff01d600ba007c001116a090c1168045156601447c3400d80021a840eb88b503822dcc1ff849f0a4a0364776842f00fe091c006400b800e002c00082d725320c4c548400b800e0b5c94c800980022a5a003c001000a320c62f8a5516ba06ac25487210e4e1d2c4138007001246042b6857b15da0b7491c400980024dd2003c00122da31fa002cc850003058c0008015000e126c24c849d0012074c0028c231856301400584bd07ba06b45d4400b82c600240e980070936301424e8c2b06060004340800f18520c3c27682d71751001600a80090606001c24e849b000a00040da82e9060a076c0058011044e012c8a192470ede05cc665806f17c6053c2198be08023001c0048001000a0c0c24e849b02c6006466a8407001e3364665807317c5003e3b78775038e46aa005c0050002005400392ff042a190c02c4009800e126c0008163000a15a4274864318ce0024616923121ba336c3b784ed06462f92004c0590001001e0b18005000206d4174804f03ea001c350830303a607b40eb800b0b96089c0078011002e007c011833f219a4adc25a80090b5a146c32c80b901761f1c10f90dd038e0b249b780f708921e442b782a30b721fb41198741030e0b6c5da891705664d6427d826103aa0cac23e4023802e0044007800b0b96058c00381ed21ce074c000800503ea0fcc1fe80d51856170c6118fa9094e06bc27a90f88013058c0e98303000a07d425a87c70012071c07d8c2a803f005c008800f02c6001c0e98c2900ce312200bc011001e002c0b1800703da1e640e986a10002175461483fd03460cfc86692b70f8e146c32c80bd017643740e3936f01ee11243c8856f01f600aa008c00f0002001400582270b96058c00381ed03ae0c0c0e986a1036a07d4008801711e230140a383fd034647ac831807b0f8e002405e80bb0cba196486e81c722862e949b782c9056603dc224935924321e44066861d0ade100a00bc16303a6303a008c5d5181d003e000800500aa002e0b1800703da1e640e980010022005c0138119080e0dcc007800b067e4adc25a86570cba19642d780bd01761f1c86e81c726de008c07b8299003e1b5448b8c4918562ed434a81d50a4a4e1c055401f82c612d43e586f3000200ac2768ba91196007c5d5805f0c7200be0b086968057058c0008533185224445d98647003e30ba013c017000e0004002802b004e02a403985d6804f00141828001036a004419f90cd256e12d42d6865701721f1c3e8822321ba)))) (q (q (ReplayFast.packedGroup 6 0xc0198d030ca2184400e825f0bf617b42fc800e803b0074020403580321b5c00180330a9a00d401e80ec806b000c01986d7003217e49734019800200340018033006a00fc087825b009a4eb4085808700523b4c04e86d7003217a42ff92268033000400893ad2726320400c8bf2809b013c01a803f000600cc02886d7006a096c01f80030066340c02685e90bfe0eec0878003006608a40438ed500a64e6427040539daa042c014809d244d01460c983c0809b40048018ffb06fe0132027c09100690136000900120063fec7858175084e446a01ac00d008a0bb40018033006a104c93a8d03022e011c2728193013a412c36b845b075217fc0d440358002000c019803500974eb401dc109022d00d607680350dae00dc2ff803b045201060008c5314ca32ac14a8b68807711841c2905d0706410a01bc00d008a06a201ac003063200ca013c0011fdd00767238ffb06fa3ffa007c001275a172c10b861d001d006600082d7004d005e0008ca6801f00048b38f811ffe3fec723837d0811003600080030066003c1748019002e0074071866d001a137406782270976047408d80b50166139425580811c4a4cda00ec0170032000c019800f003a00d408184c1010100d6001803300d600d200ec001002e007426e8a97277e003200ec003006600640358595002f00040018033001e005c336801923da038c00684dd05d2272c183803a803700046548c5316d24a9c6554017800200644e580030066003c174822124ea01ac06586e5076e005c00e84dd003604240888307023e121c16a8f790ac61a5a00dc2e9003500760008a2f1432295454a855b14f9005e25586a30952048c0cb849508ca49fc20c83e3026a005c0a6401b87be047a00cc001001e0ba400180330032006c3368665001a1374067801d006e06d411381c3020645bc16483f1027500ee2488240806f000400e801b000600cc007866d1d9a006400684dd0cca19a4248812e804b000405f88b516e62e5c0ee8b94803b000400780030066006c00c866d001a137426b800f056a000400d800f05d2007400180330cda0c1c1208019001a137404383668037000400c80030066003c00d8025006e003426e82e90076040c1b4811f090a1304029403b800600cc0128035895600d201bc109062218bc9888034804b000c7e980328037000400c800f000600cc012801b0cda199401b800d09ba089c06781c30076040c8b7403b836a0b2415a809106ce04ea01bc10706b601da006c001000600cc5178a55152a2a5c5218a7305ae4ad4251800d25963ea2012c019000600cc00782e9006e0094084810f02060c1c1b4811f090a014c00d845d0482157418e4025800600cc174800f003200dc0dc84830049006e001801b006500360008a2f001a2a5201bc01d25c20d6c044866d060e090415a85670d1a0ea41d385010a12491201ac46307be009620d826480374b841748ef122f6056200cc0030066003c254812301c611941af917b04c9005e31586b724a200c2009c4a10845003e00080170da6004c0da80030066031c008800f044e01542e193ad003208342d59067014209ec07c82c90036086a00cc413035e09cc0c940178022000400980030066048c063846d0a66089c2ce80250b86052c285827b000e194430a80f8802700045c980010022005c00a86d3001e000c01980bf003208ac76b801300564eb40848006805700043454019800209546854017802e004400a8001275a006405f9236803300045c9401785520004254801108da15b400180330246096c05a80b3021600a41af833b25a64d5c04d400787da064a002c2b304724b8a001c0050006001c045804a801f00040c840078056001600080050006003c003801700020b9c5fa8bf71782000446d81f503ba2f72007c001000a003c00bcbaf0002074c5fb400f800200145e08007145e000c1568bf709ba005c0278ac6800f00045f9800580060014003800f00020b7c0fa82d1120630940ee8c40801f000c00780410031008e00080230fb6334465b86250099008e0008aff16462c24251825c8033000400380050d5213740008003152229cc3d0881d0dea084c0fc926b1401003e000800f000e001416f8034801f00040078007000a1aa40088019041a333401187db163d008e000810100060c14174822724ea342c1b48171248d006600780050d52000c00c83050452059415486d320764e340a286150ab2193200cc003060a003c17481b503b643ac0b282a909be01b2007c00100460012003c001001e00140038aed18be000460586851909003e00180150082000452a80050002003a003c001002a001400182e9036a001c1138c8518be128c01b8c0b0cc2006430e862518d6129c93a843d087602cc2958127082e023c0ae93c480330b7c00c40378006001402a80078002003c52a40058002000c0038005007600dc54a84dd008209e461f4041855a08a410981650082034201bc03b000a001c0018057006e011402880610a960cd2028c00100b20b5c168890315b630ec93590e50ede1dc43b980bd0176437486c81c70e961bcc9b7920d22d603cc07b865d0cb216bc028805f000230ec0538c19080a058412d80a5039617347d9405f856a4b0a01bc001000e000c01b80050076015c02c80a705ae0b4461d8c2521ca0ffc92080b90ede) (ReplayFast.packedGroup 5 0x103407684ab00260064655921709b649bc8b5848f06ba0d7c05c87fa8027000405386890986085c2d285db0ae6180405c925e801f000c01985eb000f000c019800f002600540038017000600cc0078111002a001c2d582c71e9d005e9648199005500560008013001e045414c8007002e006c2d5820d21963a0c863838b002a2f4464f8ca905ea100200dc007001e04440018033094e104c21c8282802f003c08a800300664eec009840b0039001e0078111000600cc12d80171a06011c00340178026460c8c08503001e0bb42548111000600cc8c882070071004e36980030066096c0098d03008e064c00780030066004c08883ec80271b5c0078111000600cc00984c30bda00d410b401380021b5c007825b05da12a408a8013042e095c93980190756329a009c6d7001e096c052800d022a0a6400983c1002a009c17a830d0ee61c3400b801907e617fc008868301b20e2c1c190108027081c8c8800f022a000c019801300920c6200cc461070a00641c0837d210500661c4884a8027003c001803302224882007c001001a000c019800f0036043c00c8013275a09a40468091002e064c00085ab041a3d048638f7b003e432c0ca81891f7a03a47fc401f853e0dfc01040138036000c019801f0026129c20980430325004e000800f041a00046408d0919c20bd4009401f8122006e00080030066012c000800f000600cc00c801f00020064007800d003a000c01980370076417c2d5938509fa340c26981171d36041c0848a93003608a4805401b9ca6006c89d8387005a416a01dc001000600cc0078019003a00dc00f85ab058e066a01bc001006e417c7298fe520c100de00085cb20be00dc2d58690806f00048308363084211cc3da8546803f4b2434840198da6003e00080030066003c8c191810a0600649d68109022e00fc048803c8033006412d803f001e460c8c08503001a12a400181e700650076000801e8033003c00c801d006e07c48054037a306000c019918104b636346819191022e040c0848f79020e003402282ed0d4600dc0d28205227500e601c848b0a89007600791810032164c17684a9000600cc00e854d00ba00e41e9401d801e460400c859305da000c01980370bee4c0c1d5810d01d90066000801f001f000400180330032130c00793ad0212007436b85ed042e00ec01a803f032500ee001803b006500762b286d6801f0064261800300661b5c2f68217001e00fc087801d007b064c01ac65108321844141401d8a9a0e6c1d084651a064e7c3378650801f006426182ed006a003c1e0912b24e9003e01a80190dae17b410b85fb0bc617e4261800d008a)) (q (ReplayFast.packedGroup 4 0x4539400f80022802006c0011529001e00380030066003425392c90a5e03ba006c001001e005c0008015001e00340098aed178231ac6298c8318be1894056858f229a1db492e4013801e000c0198007001a004c17a801b003e1dbc3b88773003a439c386801921ba49bc1f980250452136c255921708a6106c22a835f056a3a4c34b917f005206a4301841c803f00049af8ac700462c8200ec4ab0ede1dc486e90d921ce067400c401b895619542a58557061e1dbc3b890dd21b2439c00c84db241a45ac937921708aa195c2d680b9004a10642708083006217bc2bc401980022fdc6718d0c802b00040078007000600cc00a8017945e2a5453e84a10c4a000452a8a9507c22a5a00ac01306a60244983401380021372007c001000600cc003800d01da003c0098a7d00b600045328a73065228042068a9107ee1624840907d20f21adc2124013800600cc003805b000203b4007800d008a001c20680a700262bb45e08c6b18a631fc62f8329080a162415a904100ca41f412586b720fd004e00680030066001c076800f081a12a4351802705ea0c3c3b7877321ba4364386801500f2045401f825b014a02dc769809d0956004c1f49227092a11642d684190d2e18dc05880d3000245ac05f8b96802b0004001803305ea0c3c3b790d921ba) (q (ReplayFast.packedGroup 2 0x2c16d8001000e004c25192b503621ac2002c007095200542e5800b052e000c91790b9014a00441598005049218ec27684930efa4a7409e8507001e0b240498071002d000e00180ae802b005400886cd09e2001a00ac007005e005200cc2b3021214d418840018002290a00bc001143100560008a908027) (ReplayFast.packedGroup 1 0x1c0178011000e000415382e5000600647d64001802a003c0048005001a002c00085dd002500560048005001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34871 : (runProg 6 (evenMask 217) (s34871,get4 s34871 0) p34871).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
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
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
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
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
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
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3959 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4393 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4409 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [42, 47] [16] 0 0 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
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
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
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
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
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
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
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
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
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
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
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
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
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
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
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
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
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
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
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
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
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
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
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
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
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
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h14 h15 h24 h47 h60 h64 h74 h76 h78 h80 h84 h102 h103 h108 h127
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u79 := (R u15 Z724 15)
  have u16 := (R u80 Z777 80)
  have u72 := (R u80 (R u78 (R u76 Z814 76) 78) 80)
  have u96 := (R u80 (R u78 (R u76 Z815 76) 78) 80)
  have u112 := (R u80 (R u78 (R u76 Z816 76) 78) 80)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s34871 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3847,(R (R Z7636 u24 24) u108 108),(R u1 Z3 1)⟩,⟨Z1175,(R (R Z4808 u72 72) u112 112),Z1175,Z1175⟩,⟨Z2047,(R Z5652 u127 127),Z2047,Z2047⟩,⟨Z2887,(R Z6604 u108 108),Z2887,Z2887⟩⟩,⟨⟨(R (R Z165 u12 12) u20 20),(R Z4333 u102 102),(R Z7747 u64 64),(R (R Z165 u12 12) u20 20)⟩,⟨Z1396,(R (R Z4886 u60 60) u72 72),Z1396,Z1396⟩,⟨(R u109 Z2313 109),(R (R (R Z5744 u60 60) u96 96) u112 112),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3082,Z6876,Z3082,Z3082⟩⟩,⟨⟨(R u76 Z541 76),Z4492,(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u29 Z1568 29),(R Z5477 u102 102),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2552 113),(R Z5862 u127 127),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3359,(R Z7206 u74 74),Z3359,Z3359⟩⟩,⟨⟨(R u84 Z1021 84),(R (R Z4603 u102 102) u112 112),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1833,(R Z5569 u60 60),Z1833,Z1833⟩,⟨Z2746,(R Z6292 u64 64),Z2746,Z2746⟩,⟨Z3639,(R Z7501 u24 24),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3881,(R (R Z7659 u24 24) u64 64),(R u65 Z27 65)⟩,⟨Z1199,(R (R Z4825 u72 72) u127 127),Z1199,Z1199⟩,⟨Z2136,(R Z5671 u127 127),Z2136,Z2136⟩,⟨Z2953,Z6676,Z2953,Z2953⟩⟩,⟨⟨(R u65 Z233 65),Z4375,(R Z7778 u108 108),(R u65 Z233 65)⟩,⟨(R (R (R Z1439 u12 12) u20 20) u60 60),(R (R (R Z4902 u60 60) u72 72) u127 127),(R (R (R Z1439 u12 12) u20 20) u60 60),(R (R (R Z1439 u12 12) u20 20) u60 60)⟩,⟨(R u45 Z2335 45),(R Z5771 u60 60),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7054,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R (R u15 (R Z745 u13 13) 15) u16 16),(R Z4516 u96 96),(R (R u15 (R Z745 u13 13) 15) u16 16),(R (R u15 (R Z745 u13 13) 15) u16 16)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5501 u112 112),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2589 49),Z5992,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3462,(R (R Z7256 u64 64) u74 74),Z3462,Z3462⟩⟩,⟨⟨(R u84 Z1037 84),(R Z4655 u112 112),(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨Z1860,(R (R Z5585 u60 60) u127 127),Z1860,Z1860⟩,⟨(R Z2781 u102 102),Z6412,(R Z2781 u102 102),(R Z2781 u102 102)⟩,⟨Z3691,Z7537,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4011 u72 72),Z7689,(R u65 Z64 65)⟩,⟨Z1304,(R Z4843 u72 72),Z1304,Z1304⟩,⟨Z2197,(R (R Z5701 u112 112) u127 127),Z2197,Z2197⟩,⟨Z2988,(R Z6805 u64 64),Z2988,Z2988⟩⟩,⟨⟨(R u15 Z314 15),(R Z4410 u60 60),(R Z7818 u108 108),(R u15 Z314 15)⟩,⟨(R u93 Z1484 93),Z5433,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u49 Z2497 49),(R (R Z5802 u102 102) u112 112),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3207,(R Z7100 u108 108),Z3207,Z3207⟩⟩,⟨⟨Z901,(R (R Z4541 u60 60) u96 96),Z901,Z901⟩,⟨(R Z1760 u102 102),(R Z5521 u96 96),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R (R Z2650 u20 20) u60 60),Z6116,(R (R Z2650 u20 20) u60 60),(R (R Z2650 u20 20) u60 60)⟩,⟨Z3519,(R (R Z7291 u64 64) u74 74),Z3519,Z3519⟩⟩,⟨⟨Z1095,(R Z4691 u127 127),Z1095,Z1095⟩,⟨Z1945,(R (R Z5603 u96 96) u112 112),Z1945,Z1945⟩,⟨Z2820,(R Z6476 u24 24),Z2820,Z2820⟩,⟨Z3739,(R Z7569 u24 24),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4035 u72 72),(R Z7722 u64 64),(R u1 Z104 1)⟩,⟨(R Z1356 u74 74),(R Z4861 u72 72),(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R Z2237 u108 108),(R (R Z5721 u96 96) u102 102),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3018,(R Z6847 u64 64),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z447 65),(R Z4452 u112 112),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 Z1509 29),Z5452,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2519 113),(R (R Z5844 u60 60) u112 112),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3320,(R Z7130 u108 108),Z3320,Z3320⟩⟩,⟨⟨(R Z959 u20 20),Z4574,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1815,(R (R Z5539 u60 60) u96 96),Z1815,Z1815⟩,⟨Z2671,(R Z6220 u74 74),Z2671,Z2671⟩,⟨Z3585,(R Z7361 u64 64),Z3585,Z3585⟩⟩,⟨⟨Z1136,(R Z4719 u127 127),Z1136,Z1136⟩,⟨(R u103 Z2021 103),(R (R Z5622 u60 60) u102 102),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2870,Z6540,Z2870,Z2870⟩,⟨Z3794,Z7602,Z3794,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3856,(R Z7641 u24 24),(R u1 Z10 1)⟩,⟨Z1181,(R (R Z4812 u72 72) u127 127),Z1181,Z1181⟩,⟨(R Z2051 u39 39),(R Z5657 u96 96),(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨Z2892,(R Z6628 u64 64),Z2892,Z2892⟩⟩,⟨⟨(R u76 Z176 76),(R Z4351 u112 112),(R Z7752 u108 108),(R u76 Z176 76)⟩,⟨Z1404,(R Z4890 u72 72),Z1404,Z1404⟩,⟨(R u109 Z2318 109),(R Z5748 u96 96),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3089,(R Z6991 u64 64),Z3089,Z3089⟩⟩,⟨⟨(R u76 Z548 76),(R Z4496 u112 112),(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R (R Z1627 u16 16) u24 24),(R Z5489 u112 112),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u113 Z2556 113),(R (R Z5866 u60 60) u112 112),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3390,(R Z7219 u74 74),Z3390,Z3390⟩⟩,⟨⟨(R u84 Z1025 84),(R Z4607 u102 102),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1837,Z5573,Z1837,Z1837⟩,⟨Z2750,Z6364,Z2750,Z2750⟩,⟨Z3647,(R Z7507 u24 24),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3886,(R Z7664 u24 24),(R u65 Z34 65)⟩,⟨(R u84 Z1234 84),(R (R Z4829 u72 72) u102 102),(R u84 Z1234 84),(R u84 Z1234 84)⟩,⟨Z2152,(R (R Z5677 u60 60) u102 102),Z2152,Z2152⟩,⟨(R Z2970 u60 60),Z6692,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z251,Z4381,Z7783,Z251⟩,⟨(R u84 (R u76 Z1447 76) 84),(R Z5420 u96 96),(R u84 (R u76 Z1447 76) 84),(R u84 (R u76 Z1447 76) 84)⟩,⟨(R u109 (R u78 Z2365 78) 109),(R Z5781 u112 112),(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,⟨Z3158,Z7059,Z3158,Z3158⟩⟩,⟨⟨(R (R u15 (R Z750 u13 13) 15) u47 47),(R (R Z4520 u96 96) u102 102),(R (R u15 (R Z750 u13 13) 15) u47 47),(R (R u15 (R Z750 u13 13) 15) u47 47)⟩,⟨Z1723,(R Z5506 u60 60),Z1723,Z1723⟩,⟨(R u113 Z2603 113),(R Z6004 u108 108),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3467,(R Z7261 u74 74),Z3467,Z3467⟩⟩,⟨⟨(R u84 Z1041 84),(R Z4664 u60 60),(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨(R Z1869 u108 108),(R Z5589 u102 102),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R Z2785 u102 102),Z6428,(R Z2785 u102 102),(R Z2785 u102 102)⟩,⟨Z3716,Z7541,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4015 u72 72) u102 102),(R Z7698 u108 108),(R u65 Z71 65)⟩,⟨Z1321,(R Z4847 u72 72),Z1321,Z1321⟩,⟨Z2205,(R Z5705 u60 60),Z2205,Z2205⟩,⟨Z2992,(R Z6819 u24 24),Z2992,Z2992⟩⟩,⟨⟨(R u103 Z345 103),(R Z4420 u127 127),Z7835,(R u103 Z345 103)⟩,⟨(R u93 Z1489 93),Z5439,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2507 113),(R (R Z5806 u102 102) u127 127),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R (R Z3235 u47 47) u64 64),(R Z7108 u24 24),(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨(R Z907 u20 20),(R Z4546 u96 96),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1765,Z5526,Z1765,Z1765⟩,⟨(R (R Z2654 u20 20) u60 60),Z6152,(R (R Z2654 u20 20) u60 60),(R (R Z2654 u20 20) u60 60)⟩,⟨Z3527,Z7323,Z3527,Z3527⟩⟩,⟨⟨(R Z1117 u24 24),(R Z4696 u112 112),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1949,(R (R Z5607 u96 96) u127 127),Z1949,Z1949⟩,⟨(R Z2835 u127 127),(R (R Z6492 u24 24) u64 64),(R Z2835 u127 127),(R Z2835 u127 127)⟩,⟨Z3759,(R (R Z7577 u24 24) u64 64),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4040 u60 60) u72 72),Z7733,(R u65 Z118 65)⟩,⟨Z1360,(R (R Z4865 u60 60) u72 72),Z1360,Z1360⟩,⟨Z2241,(R Z5732 u96 96),Z2241,Z2241⟩,⟨Z3033,Z6851,Z3033,Z3033⟩⟩,⟨⟨(R (R Z480 u12 12) u14 14),(R Z4460 u60 60),(R (R Z480 u12 12) u14 14),(R (R Z480 u12 12) u14 14)⟩,⟨(R u93 (R u78 Z1534 78) 93),(R Z5457 u96 96),(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,⟨(R u49 Z2524 49),(R Z5849 u127 127),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3326,(R Z7138 u108 108),Z3326,Z3326⟩⟩,⟨⟨(R u84 Z969 84),Z4582,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1821,(R Z5546 u112 112),Z1821,Z1821⟩,⟨Z2675,Z6240,Z2675,Z2675⟩,⟨Z3595,Z7365,Z3595,Z3595⟩⟩,⟨⟨Z1142,(R (R Z4727 u60 60) u127 127),Z1142,Z1142⟩,⟨(R u103 Z2025 103),(R Z5638 u112 112),(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨Z2875,Z6556,Z2875,Z2875⟩,⟨Z3813,Z7607,Z3813,Z3813⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3868,(R (R Z7645 u24 24) u108 108),(R u65 Z19 65)⟩,⟨Z1186,(R Z4816 u72 72),Z1186,Z1186⟩,⟨(R u45 Z2084 45),(R Z5661 u96 96),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u113 Z2921 113),(R Z6644 u108 108),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u84 (R u76 Z187 76) 84),(R Z4360 u60 60),(R Z7762 u64 64),(R u84 (R u76 Z187 76) 84)⟩,⟨Z1409,(R (R Z4894 u72 72) u112 112),Z1409,Z1409⟩,⟨(R u109 Z2323 109),(R (R Z5752 u96 96) u127 127),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3099 u108 108),(R Z7016 u108 108),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨(R u80 (R u76 Z597 76) 80),(R Z4501 u60 60),(R u80 (R u76 Z597 76) 80),(R u80 (R u76 Z597 76) 80)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R Z5493 u127 127),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨Z2575,(R (R Z5870 u60 60) u127 127),Z2575,Z2575⟩,⟨Z3412,(R (R (R Z7231 u24 24) u74 74) u108 108),Z3412,Z3412⟩⟩,⟨⟨(R u84 Z1029 84),(R Z4614 u102 102),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1845,(R Z5577 u112 112),Z1845,Z1845⟩,⟨Z2757,Z6380,Z2757,Z2757⟩,⟨Z3663,Z7522,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3993 u72 72),(R (R (R Z7672 u24 24) u64 64) u108 108),(R u1 Z38 1)⟩,⟨(R u29 Z1255 29),(R Z4834 u72 72),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2159,Z5691,Z2159,Z2159⟩,⟨Z2978,(R Z6708 u64 64),Z2978,Z2978⟩⟩,⟨⟨(R Z268 u14 14),(R Z4388 u102 102),Z7792,(R Z268 u14 14)⟩,⟨(R u84 Z1454 84),Z5425,(R u84 Z1454 84),(R u84 Z1454 84)⟩,⟨(R (R Z2457 u16 16) u47 47),(R Z5786 u60 60),(R (R Z2457 u16 16) u47 47),(R (R Z2457 u16 16) u47 47)⟩,⟨(R Z3181 u64 64),(R Z7083 u24 24),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4530 u96 96),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1733,(R Z5512 u102 102),Z1733,Z1733⟩,⟨(R u113 Z2613 113),Z6020,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3495,(R Z7266 u74 74),Z3495,Z3495⟩⟩,⟨⟨(R u29 Z1051 29),(R Z4673 u112 112),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R u45 Z1880 45),Z5594,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨Z2792,Z6444,Z2792,Z2792⟩,⟨Z3726,(R Z7545 u64 64),Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4025 u72 72),(R Z7704 u64 64),(R u1 Z90 1)⟩,⟨Z1327,(R (R Z4852 u72 72) u96 96),Z1327,Z1327⟩,⟨(R Z2212 u47 47),(R Z5711 u96 96),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z2996,Z6830,Z2996,Z2996⟩⟩,⟨⟨Z366,Z4430,(R Z7848 u64 64),Z366⟩,⟨(R u93 Z1495 93),(R Z5443 u96 96),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2511 113),(R (R (R Z5810 u102 102) u112 112) u127 127),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R (R Z3312 u96 96) u127 127),(R Z7112 u24 24),(R (R Z3312 u96 96) u127 127),(R (R Z3312 u96 96) u127 127)⟩⟩,⟨⟨(R u84 Z922 84),(R (R Z4551 u96 96) u127 127),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R Z1791 u39 39),Z5530,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2662,(R (R Z6188 u24 24) u74 74),Z2662,Z2662⟩,⟨Z3540,(R Z7335 u24 24),Z3540,Z3540⟩⟩,⟨⟨(R Z1121 u24 24),(R (R Z4700 u60 60) u112 112),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u103 Z2008 103),(R Z5612 u112 112),(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨Z2846,(R Z6508 u108 108),Z2846,Z2846⟩,⟨Z3764,Z7588,Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4046 u72 72) u127 127),Z7737,(R u65 Z128 65)⟩,⟨Z1369,(R (R Z4870 u72 72) u102 102),Z1369,Z1369⟩,⟨Z2253,(R Z5736 u96 96),Z2253,Z2253⟩,⟨(R Z3046 u127 127),(R Z6856 u108 108),(R Z3046 u127 127),(R Z3046 u127 127)⟩⟩,⟨⟨(R (R Z485 u12 12) u14 14),(R Z4469 u96 96),(R (R Z485 u12 12) u14 14),(R (R Z485 u12 12) u14 14)⟩,⟨(R u29 Z1554 29),(R (R Z5461 u60 60) u96 96),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2528 49),(R Z5853 u112 112),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3333,Z7143,Z3333,Z3333⟩⟩,⟨⟨Z979,(R Z4594 u102 102),Z979,Z979⟩,⟨Z1825,(R Z5553 u102 102),Z1825,Z1825⟩,⟨(R u113 Z2708 113),Z6256,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3615,Z7373,Z3615,Z3615⟩⟩,⟨⟨Z1146,(R Z4799 u72 72),Z1146,Z1146⟩,⟨(R u103 Z2029 103),(R Z5643 u112 112),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2879,Z6572,Z2879,Z2879⟩,⟨Z3823,(R Z7611 u64 64),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3877,(R (R Z7653 u24 24) u108 108),(R u65 Z23 65)⟩,⟨Z1195,(R (R Z4821 u72 72) u112 112),Z1195,Z1195⟩,⟨(R u109 Z2121 109),(R Z5667 u112 112),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u113 Z2934 113),Z6660,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4368 u127 127),Z7772,(R u65 Z221 65)⟩,⟨Z1413,(R (R Z4898 u60 60) u72 72),Z1413,Z1413⟩,⟨(R u45 Z2330 45),(R Z5759 u102 102),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R Z3103 u108 108),(R (R Z7041 u24 24) u74 74),(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨(R u80 (R u78 Z711 78) 80),Z4506,(R u80 (R u78 Z711 78) 80),(R u80 (R u78 Z711 78) 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5497,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2579 49),Z5976,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3422,(R (R Z7247 u64 64) u74 74),Z3422,Z3422⟩⟩,⟨⟨(R u84 Z1033 84),(R (R Z4619 u102 102) u127 127),(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨Z1851,(R Z5581 u60 60),Z1851,Z1851⟩,⟨Z2771,Z6396,Z2771,Z2771⟩,⟨Z3672,Z7531,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4005 u72 72) u96 96),(R (R Z7684 u24 24) u64 64),(R u1 Z43 1)⟩,⟨(R u93 Z1287 93),(R (R Z4838 u72 72) u96 96),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R (R Z2184 u74 74) u108 108),(R Z5697 u127 127),(R (R Z2184 u74 74) u108 108),(R (R Z2184 u74 74) u108 108)⟩,⟨Z2984,(R Z6778 u64 64),Z2984,Z2984⟩⟩,⟨⟨Z300,(R Z4403 u112 112),Z7804,Z300⟩,⟨(R u29 Z1470 29),Z5429,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u49 Z2490 49),(R Z5798 u102 102),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3196,(R Z7095 u24 24),Z3196,Z3196⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4535 u96 96) u112 112),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1752,Z5517,Z1752,Z1752⟩,⟨(R u113 Z2617 113),Z6052,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3501,(R (R Z7271 u64 64) u74 74),Z3501,Z3501⟩⟩,⟨⟨(R u93 Z1077 93),Z4680,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1930,(R Z5598 u96 96),Z1930,Z1930⟩,⟨(R Z2810 u39 39),(R Z6460 u24 24),(R Z2810 u39 39),(R Z2810 u39 39)⟩,⟨Z3733,(R (R Z7551 u64 64) u108 108),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4031 u72 72) u112 112),Z7709,(R u1 Z100 1)⟩,⟨Z1348,(R (R (R Z4856 u60 60) u72 72) u96 96),Z1348,Z1348⟩,⟨Z2232,(R (R Z5716 u96 96) u127 127),Z2232,Z2232⟩,⟨Z3011,(R Z6841 u108 108),Z3011,Z3011⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R Z4436 u102 102),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R u29 Z1502 29),Z5448,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2515 113),(R (R Z5814 u60 60) u102 102),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R (R Z3316 u96 96) u112 112),Z7118,(R (R Z3316 u96 96) u112 112),(R (R Z3316 u96 96) u112 112)⟩⟩,⟨⟨Z927,Z4564,Z927,Z927⟩,⟨Z1799,(R Z5535 u96 96),Z1799,Z1799⟩,⟨(R u84 Z2667 84),(R Z6204 u74 74),(R u84 Z2667 84),(R u84 Z2667 84)⟩,⟨Z3574,Z7345,Z3574,Z3574⟩⟩,⟨⟨Z1127,(R (R Z4706 u112 112) u127 127),Z1127,Z1127⟩,⟨(R u103 Z2012 103),(R Z5618 u102 102),(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R (R Z2866 u24 24) u64 64),Z6524,(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩,⟨Z3771,Z7597,Z3771,Z3771⟩⟩⟩,⟨⟨⟨Z141,Z4322,(R Z7741 u108 108),Z141⟩,⟨Z1383,(R (R Z4874 u72 72) u102 102),Z1383,Z1383⟩,⟨(R (R Z2268 u12 12) u60 60),(R (R Z5740 u60 60) u96 96),(R (R Z2268 u12 12) u60 60),(R (R Z2268 u12 12) u60 60)⟩,⟨(R Z3050 u127 127),(R Z6864 u108 108),(R Z3050 u127 127),(R Z3050 u127 127)⟩⟩,⟨⟨(R u15 Z529 15),Z4476,(R u15 Z529 15),(R u15 Z529 15)⟩,⟨(R u29 Z1564 29),Z5471,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2532 49),(R Z5857 u60 60),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3351,Z7150,Z3351,Z3351⟩⟩,⟨⟨(R u84 Z1017 84),(R Z4598 u102 102),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1829,(R Z5557 u102 102),Z1829,Z1829⟩,⟨Z2731,Z6276,Z2731,Z2731⟩,⟨Z3620,Z7390,Z3620,Z3620⟩⟩,⟨⟨Z1167,(R Z4803 u72 72),Z1167,Z1167⟩,⟨Z2043,Z5648,Z2043,Z2043⟩,⟨Z2883,Z6588,Z2883,Z2883⟩,⟨Z3829,(R Z7631 u64 64),Z3829,Z3829⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3852,(R Z7637 u24 24),(R u1 Z5 1)⟩,⟨Z1177,(R Z4809 u72 72),Z1177,Z1177⟩,⟨Z2048,(R Z5653 u96 96),Z2048,Z2048⟩,⟨Z2888,Z6608,Z2888,Z2888⟩⟩,⟨⟨(R (R Z166 u12 12) u20 20),(R Z4336 u102 102),(R Z7748 u108 108),(R (R Z166 u12 12) u20 20)⟩,⟨Z1400,(R Z4887 u72 72),Z1400,Z1400⟩,⟨(R u109 Z2314 109),(R (R Z5745 u96 96) u112 112),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3083,(R Z6882 u64 64),Z3083,Z3083⟩⟩,⟨⟨(R u76 Z542 76),(R Z4493 u112 112),(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u29 (R u15 Z1569 15) 29),(R (R Z5478 u60 60) u102 102),(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,⟨(R u113 Z2553 113),(R (R Z5863 u60 60) u112 112),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3373,(R Z7207 u74 74),Z3373,Z3373⟩⟩,⟨⟨(R u84 Z1022 84),(R (R Z4604 u102 102) u112 112),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1834,Z5570,Z1834,Z1834⟩,⟨Z2747,Z6352,Z2747,Z2747⟩,⟨Z3641,(R Z7503 u24 24),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3882,(R (R Z7660 u24 24) u108 108),(R u65 Z28 65)⟩,⟨Z1200,(R Z4826 u72 72),Z1200,Z1200⟩,⟨Z2144,(R Z5673 u102 102),Z2144,Z2144⟩,⟨Z2964,Z6680,Z2964,Z2964⟩⟩,⟨⟨(R Z244 u77 77),(R Z4377 u96 96),(R Z7779 u108 108),(R Z244 u77 77)⟩,⟨(R u84 Z1441 84),(R (R Z4903 u72 72) u127 127),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u45 Z2337 45),(R Z5776 u60 60),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7055,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R (R (R u15 (R Z746 u13 13) 15) u16 16) u47 47),(R (R Z4517 u96 96) u102 102),(R (R (R u15 (R Z746 u13 13) 15) u16 16) u47 47),(R (R (R u15 (R Z746 u13 13) 15) u16 16) u47 47)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5502 u112 112) u127 127),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2590 49),Z5996,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3463,(R Z7257 u74 74),Z3463,Z3463⟩⟩,⟨⟨(R u84 Z1038 84),(R Z4656 u112 112),(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨(R Z1865 u108 108),(R Z5586 u127 127),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2782,Z6416,Z2782,Z2782⟩,⟨Z3708,(R Z7538 u64 64),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4012 u72 72),(R Z7690 u108 108),(R u65 Z65 65)⟩,⟨Z1307,(R (R Z4844 u72 72) u112 112),Z1307,Z1307⟩,⟨Z2198,(R Z5702 u60 60),Z2198,Z2198⟩,⟨Z2989,Z6808,Z2989,Z2989⟩⟩,⟨⟨(R u15 Z317 15),Z4413,(R (R Z7822 u64 64) u108 108),(R u15 Z317 15)⟩,⟨(R u93 Z1485 93),(R Z5434 u102 102),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u49 Z2502 49),(R Z5803 u102 102),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3208,Z7101,Z3208,Z3208⟩⟩,⟨⟨(R Z904 u20 20),(R (R Z4542 u60 60) u96 96),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R Z1761 u102 102),Z5522,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R Z2651 u20 20),Z6120,(R Z2651 u20 20),(R Z2651 u20 20)⟩,⟨Z3521,Z7311,Z3521,Z3521⟩⟩,⟨⟨Z1102,(R Z4692 u127 127),Z1102,Z1102⟩,⟨Z1946,(R Z5604 u96 96),Z1946,Z1946⟩,⟨(R u103 Z2823 103),(R Z6480 u24 24),(R u103 Z2823 103),(R u103 Z2823 103)⟩,⟨Z3741,(R Z7570 u24 24),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4037 u60 60) u72 72),Z7725,(R u65 Z115 65)⟩,⟨(R Z1357 u74 74),(R Z4862 u72 72),(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨(R Z2238 u108 108),(R (R (R Z5722 u60 60) u96 96) u102 102),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R Z3023 u60 60),Z6848,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R (R Z455 u74 74) u77 77),Z4456,(R (R Z455 u74 74) u77 77),(R (R Z455 u74 74) u77 77)⟩,⟨(R u93 Z1531 93),(R Z5453 u127 127),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2521 113),(R (R Z5846 u112 112) u127 127),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3323,Z7131,Z3323,Z3323⟩⟩,⟨⟨(R Z960 u20 20),Z4576,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1818,(R Z5540 u96 96),Z1818,Z1818⟩,⟨(R u84 Z2672 84),(R Z6224 u74 74),(R u84 Z2672 84),(R u84 Z2672 84)⟩,⟨Z3586,Z7362,Z3586,Z3586⟩⟩,⟨⟨Z1137,(R Z4722 u60 60),Z1137,Z1137⟩,⟨(R u103 Z2022 103),(R Z5623 u102 102),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2871,(R Z6544 u108 108),Z2871,Z2871⟩,⟨Z3797,(R Z7604 u64 64),Z3797,Z3797⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3857,(R (R Z7642 u24 24) u64 64),(R u1 Z11 1)⟩,⟨Z1182,(R Z4813 u72 72),Z1182,Z1182⟩,⟨(R u103 Z2062 103),(R (R Z5658 u96 96) u112 112),(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨Z2893,(R Z6632 u108 108),Z2893,Z2893⟩⟩,⟨⟨(R u84 Z177 84),(R Z4352 u112 112),(R (R Z7753 u64 64) u108 108),(R u84 Z177 84)⟩,⟨Z1406,(R (R Z4891 u60 60) u72 72),Z1406,Z1406⟩,⟨(R u109 Z2319 109),(R (R Z5749 u96 96) u127 127),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3091,Z6992,Z3091,Z3091⟩⟩,⟨⟨Z554,Z4498,Z554,Z554⟩,⟨(R (R Z1628 u24 24) u64 64),Z5490,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u113 Z2557 113),(R (R (R Z5867 u60 60) u112 112) u127 127),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3392,(R (R Z7227 u24 24) u74 74),Z3392,Z3392⟩⟩,⟨⟨(R u84 Z1026 84),(R Z4608 u102 102),(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨Z1838,(R Z5574 u60 60),Z1838,Z1838⟩,⟨Z2751,Z6368,Z2751,Z2751⟩,⟨Z3649,(R (R Z7511 u24 24) u64 64),Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z35,Z3950,(R Z7665 u24 24),Z35⟩,⟨(R u84 Z1240 84),(R Z4831 u72 72),(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨Z2156,(R Z5678 u102 102),Z2156,Z2156⟩,⟨Z2973,Z6696,Z2973,Z2973⟩⟩,⟨⟨Z260,Z4384,Z7785,Z260⟩,⟨(R u84 Z1448 84),Z5421,(R u84 Z1448 84),(R u84 Z1448 84)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R (R Z5782 u112 112) u127 127),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3176,Z7060,Z3176,Z3176⟩⟩,⟨⟨Z830,(R Z4525 u96 96),Z830,Z830⟩,⟨Z1729,(R (R Z5507 u60 60) u127 127),Z1729,Z1729⟩,⟨(R u113 Z2604 113),Z6008,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3488,(R Z7262 u74 74),Z3488,Z3488⟩⟩,⟨⟨Z1042,Z4667,Z1042,Z1042⟩,⟨(R Z1870 u108 108),Z5591,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R Z2786 u102 102),Z6432,(R Z2786 u102 102),(R Z2786 u102 102)⟩,⟨Z3719,Z7542,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R Z87 u74 74),(R (R Z4016 u72 72) u102 102),Z7699,(R Z87 u74 74)⟩,⟨Z1322,(R (R Z4848 u72 72) u127 127),Z1322,Z1322⟩,⟨Z2209,(R (R Z5706 u60 60) u127 127),Z2209,Z2209⟩,⟨Z2993,(R Z6823 u24 24),Z2993,Z2993⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),Z4421,(R Z7841 u64 64),(R (R Z347 u72 72) u79 79)⟩,⟨(R u93 Z1490 93),(R Z5440 u60 60),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2508 113),(R (R Z5807 u102 102) u112 112),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R Z3237 u47 47),(R Z7109 u24 24),(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨Z908,(R Z4548 u96 96),Z908,Z908⟩,⟨(R Z1786 u39 39),(R Z5527 u112 112),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨Z2659,(R Z6168 u64 64),Z2659,Z2659⟩,⟨Z3528,Z7324,Z3528,Z3528⟩⟩,⟨⟨(R Z1118 u24 24),(R (R Z4697 u60 60) u112 112),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1950,(R Z5608 u102 102),Z1950,Z1950⟩,⟨Z2840,Z6496,Z2840,Z2840⟩,⟨Z3761,Z7579,Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4041 u72 72),(R Z7734 u108 108),(R u65 Z125 65)⟩,⟨Z1362,(R Z4866 u72 72),Z1362,Z1362⟩,⟨Z2243,(R (R Z5733 u96 96) u112 112),Z2243,Z2243⟩,⟨Z3034,Z6853,Z3034,Z3034⟩⟩,⟨⟨(R (R Z481 u12 12) u14 14),Z4462,(R (R Z481 u12 12) u14 14),(R (R Z481 u12 12) u14 14)⟩,⟨(R u93 Z1535 93),(R Z5458 u96 96),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2525 49),(R Z5850 u60 60),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3327,Z7139,Z3327,Z3327⟩⟩,⟨⟨(R u84 Z970 84),(R Z4587 u127 127),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1822,Z5547,Z1822,Z1822⟩,⟨(R u49 Z2682 49),Z6244,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3596,Z7366,Z3596,Z3596⟩⟩,⟨⟨Z1143,(R (R Z4728 u60 60) u127 127),Z1143,Z1143⟩,⟨(R u103 Z2026 103),Z5639,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨Z2876,Z6560,Z2876,Z2876⟩,⟨Z3818,Z7608,Z3818,Z3818⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3873,(R Z7646 u24 24),(R u65 Z20 65)⟩,⟨Z1190,(R (R Z4817 u72 72) u102 102),Z1190,Z1190⟩,⟨(R u109 Z2110 109),(R (R Z5662 u96 96) u127 127),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u113 Z2927 113),(R Z6648 u108 108),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z194,Z4362,(R Z7767 u64 64),Z194⟩,⟨Z1410,(R (R (R Z4895 u60 60) u72 72) u112 112),Z1410,Z1410⟩,⟨(R u109 Z2325 109),(R Z5755 u102 102),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3100,Z7029,Z3100,Z3100⟩⟩,⟨⟨(R u76 Z599 76),(R Z4502 u60 60),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R Z5494 u112 112),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2576 49),(R (R Z5872 u60 60) u127 127),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3413,(R (R (R Z7237 u24 24) u64 64) u74 74),Z3413,Z3413⟩⟩,⟨⟨(R u84 Z1030 84),(R Z4615 u102 102),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1847,(R (R Z5578 u60 60) u112 112),Z1847,Z1847⟩,⟨Z2762,Z6384,Z2762,Z2762⟩,⟨Z3665,Z7523,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z3994 u72 72),(R Z7679 u24 24),(R u1 Z39 1)⟩,⟨Z1278,(R (R Z4835 u60 60) u72 72),Z1278,Z1278⟩,⟨Z2170,(R Z5693 u112 112),Z2170,Z2170⟩,⟨Z2979,(R Z6712 u64 64),Z2979,Z2979⟩⟩,⟨⟨(R u78 Z281 78),Z4393,(R Z7797 u108 108),(R u78 Z281 78)⟩,⟨(R u76 Z1455 76),(R Z5426 u112 112),(R u76 Z1455 76),(R u76 Z1455 76)⟩,⟨(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R Z5787 u60 60) u127 127),(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R (R Z2458 u16 16) u47 47) u64 64)⟩,⟨(R Z3182 u64 64),Z7085,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4532 u96 96),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1734,Z5514,Z1734,Z1734⟩,⟨(R u113 Z2614 113),Z6024,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3496,(R Z7267 u74 74),Z3496,Z3496⟩⟩,⟨⟨Z1065,(R Z4674 u112 112),Z1065,Z1065⟩,⟨(R Z1894 u39 39),(R Z5595 u60 60),(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨Z2796,(R Z6448 u64 64),Z2796,Z2796⟩,⟨Z3729,(R Z7546 u108 108),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4027 u72 72),Z7706,(R u1 Z91 1)⟩,⟨Z1329,(R (R Z4853 u72 72) u96 96),Z1329,Z1329⟩,⟨Z2229,(R (R Z5712 u96 96) u112 112),Z2229,Z2229⟩,⟨Z2997,(R Z6838 u64 64),Z2997,Z2997⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z4432,(R Z7850 u64 64),(R (R Z374 u16 16) u24 24)⟩,⟨(R u93 Z1497 93),Z5444,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2512 113),(R (R Z5811 u60 60) u102 102),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R (R (R Z3313 u96 96) u112 112) u127 127),(R Z7113 u24 24),(R (R (R Z3313 u96 96) u112 112) u127 127),(R (R (R Z3313 u96 96) u112 112) u127 127)⟩⟩,⟨⟨(R u84 Z923 84),(R (R Z4552 u96 96) u127 127),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u103 Z1796 103),(R Z5531 u127 127),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u84 Z2663 84),(R Z6192 u74 74),(R u84 Z2663 84),(R u84 Z2663 84)⟩,⟨Z3542,(R (R Z7336 u24 24) u108 108),Z3542,Z3542⟩⟩,⟨⟨Z1122,(R Z4702 u112 112),Z1122,Z1122⟩,⟨(R u103 Z2009 103),(R Z5614 u60 60),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨Z2852,Z6512,Z2852,Z2852⟩,⟨Z3765,Z7589,Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4047 u72 72) u127 127),Z7738,(R u65 Z129 65)⟩,⟨Z1370,(R (R (R Z4871 u72 72) u102 102) u112 112),Z1370,Z1370⟩,⟨(R Z2264 u12 12),(R (R Z5737 u96 96) u127 127),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R Z3047 u127 127),Z6857,(R Z3047 u127 127),(R Z3047 u127 127)⟩⟩,⟨⟨Z512,(R Z4470 u96 96),Z512,Z512⟩,⟨(R u29 Z1555 29),(R Z5462 u96 96),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2529 49),(R (R Z5854 u60 60) u112 112),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3335,(R Z7145 u108 108),Z3335,Z3335⟩⟩,⟨⟨Z980,(R Z4595 u102 102),Z980,Z980⟩,⟨Z1826,(R (R Z5554 u102 102) u112 112),Z1826,Z1826⟩,⟨(R u113 Z2713 113),Z6260,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3617,(R Z7376 u64 64),Z3617,Z3617⟩⟩,⟨⟨Z1147,(R Z4800 u72 72),Z1147,Z1147⟩,⟨Z2030,(R (R Z5644 u60 60) u112 112),Z2030,Z2030⟩,⟨Z2880,(R Z6576 u108 108),Z2880,Z2880⟩,⟨Z3824,(R Z7612 u108 108),Z3824,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3878,(R Z7654 u24 24),(R u65 Z24 65)⟩,⟨Z1196,(R Z4822 u72 72),Z1196,Z1196⟩,⟨(R u109 Z2122 109),Z5668,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2942,Z6664,Z2942,Z2942⟩⟩,⟨⟨(R u65 Z226 65),Z4369,Z7774,(R u65 Z226 65)⟩,⟨Z1414,(R Z4899 u72 72),Z1414,Z1414⟩,⟨(R u45 Z2331 45),(R (R Z5760 u102 102) u127 127),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R Z3104 u108 108),(R Z7043 u74 74),(R Z3104 u108 108),(R Z3104 u108 108)⟩⟩,⟨⟨(R u80 (R u78 Z712 78) 80),(R Z4510 u127 127),(R u80 (R u78 Z712 78) 80),(R u80 (R u78 Z712 78) 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5498 u127 127),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2586 49),Z5980,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3427,(R Z7248 u74 74),Z3427,Z3427⟩⟩,⟨⟨(R u84 Z1034 84),(R (R Z4620 u102 102) u127 127),(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1854,Z5582,Z1854,Z1854⟩,⟨Z2773,(R Z6400 u64 64),Z2773,Z2773⟩,⟨Z3675,(R Z7532 u108 108),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4006 u72 72) u96 96),(R (R Z7686 u24 24) u64 64),(R u1 Z44 1)⟩,⟨(R u93 Z1292 93),(R Z4839 u72 72),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R (R Z2185 u74 74) u108 108),(R Z5698 u112 112),(R (R Z2185 u74 74) u108 108),(R (R Z2185 u74 74) u108 108)⟩,⟨Z2985,Z6796,Z2985,Z2985⟩⟩,⟨⟨(R u15 Z302 15),(R Z4404 u112 112),Z7810,(R u15 Z302 15)⟩,⟨(R u29 Z1472 29),(R Z5430 u127 127),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u49 Z2492 49),(R (R Z5799 u60 60) u102 102),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3198,Z7097,Z3198,Z3198⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4536 u96 96) u112 112),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1753,(R Z5518 u60 60),Z1753,Z1753⟩,⟨Z2626,Z6080,Z2626,Z2626⟩,⟨Z3503,(R (R Z7273 u74 74) u108 108),Z3503,Z3503⟩⟩,⟨⟨(R u93 Z1082 93),(R Z4684 u60 60),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1936,(R (R Z5599 u96 96) u102 102),Z1936,Z1936⟩,⟨(R u103 Z2816 103),(R Z6464 u24 24),(R u103 Z2816 103),(R u103 Z2816 103)⟩,⟨Z3735,Z7559,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4032 u72 72) u112 112),(R Z7711 u64 64),(R u1 Z101 1)⟩,⟨Z1351,(R (R Z4857 u72 72) u96 96),Z1351,Z1351⟩,⟨Z2233,(R (R Z5718 u96 96) u102 102),Z2233,Z2233⟩,⟨Z3012,Z6842,Z3012,Z3012⟩⟩,⟨⟨(R u1 Z408 1),(R Z4449 u112 112),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 Z1504 29),(R Z5449 u112 112),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2516 113),(R (R (R Z5815 u60 60) u102 102) u127 127),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3317,Z7119,Z3317,Z3317⟩⟩,⟨⟨Z934,Z4568,Z934,Z934⟩,⟨Z1800,(R Z5536 u96 96),Z1800,Z1800⟩,⟨Z2668,(R (R Z6208 u74 74) u108 108),Z2668,Z2668⟩,⟨Z3575,(R Z7352 u64 64),Z3575,Z3575⟩⟩,⟨⟨Z1132,(R (R Z4707 u112 112) u127 127),Z1132,Z1132⟩,⟨(R u103 Z2013 103),(R Z5619 u102 102),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2867,Z6528,Z2867,Z2867⟩,⟨Z3773,(R Z7598 u108 108),Z3773,Z3773⟩⟩⟩,⟨⟨⟨Z148,(R Z4325 u96 96),Z7742,Z148⟩,⟨Z1386,(R (R (R Z4875 u72 72) u102 102) u127 127),Z1386,Z1386⟩,⟨(R u45 Z2299 45),(R Z5741 u96 96),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z3051 u127 127),(R Z6866 u108 108),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨(R u15 Z530 15),(R Z4478 u102 102),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R u29 (R u15 Z1565 15) 29),(R Z5474 u102 102),(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,⟨(R u113 Z2549 113),Z5858,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3352,Z7165,Z3352,Z3352⟩⟩,⟨⟨(R u84 Z1018 84),(R Z4599 u102 102),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1830,(R (R Z5558 u102 102) u127 127),Z1830,Z1830⟩,⟨Z2734,Z6280,Z2734,Z2734⟩,⟨Z3633,(R Z7396 u64 64),Z3633,Z3633⟩⟩,⟨⟨(R Z1169 u24 24),(R (R Z4804 u72 72) u102 102),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z2044,(R Z5649 u127 127),Z2044,Z2044⟩,⟨Z2884,Z6592,Z2884,Z2884⟩,⟨Z3830,(R Z7633 u24 24),Z3830,Z3830⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3854,(R Z7638 u24 24),(R u1 Z8 1)⟩,⟨Z1179,(R (R Z4810 u60 60) u72 72),Z1179,Z1179⟩,⟨Z2049,(R (R Z5654 u96 96) u102 102),Z2049,Z2049⟩,⟨Z2889,Z6612,Z2889,Z2889⟩⟩,⟨⟨(R (R Z167 u12 12) u20 20),Z4341,(R Z7749 u108 108),(R (R Z167 u12 12) u20 20)⟩,⟨Z1401,(R (R Z4888 u72 72) u127 127),Z1401,Z1401⟩,⟨(R u109 Z2315 109),(R (R (R Z5746 u96 96) u112 112) u127 127),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3085,Z6951,Z3085,Z3085⟩⟩,⟨⟨(R u76 Z546 76),(R Z4494 u112 112),(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u93 Z1590 93),(R Z5479 u102 102),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2554 113),(R Z5864 u112 112),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3384,(R (R Z7208 u74 74) u108 108),Z3384,Z3384⟩⟩,⟨⟨(R u84 Z1023 84),(R Z4605 u102 102),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1835,(R Z5571 u127 127),Z1835,Z1835⟩,⟨Z2748,(R Z6356 u24 24),Z2748,Z2748⟩,⟨Z3642,(R Z7504 u24 24),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3883,(R Z7661 u24 24),(R u65 Z29 65)⟩,⟨(R u84 Z1228 84),(R (R Z4827 u72 72) u96 96),(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨Z2150,(R (R Z5675 u102 102) u112 112),Z2150,Z2150⟩,⟨Z2965,Z6684,Z2965,Z2965⟩⟩,⟨⟨Z247,(R Z4378 u96 96),(R Z7780 u108 108),Z247⟩,⟨(R u76 Z1442 76),Z5418,(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R u109 Z2361 109),Z5777,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7056 u24 24),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R (R (R u15 (R Z747 u13 13) 15) u16 16) u47 47),(R (R Z4518 u96 96) u102 102),(R (R (R u15 (R Z747 u13 13) 15) u16 16) u47 47),(R (R (R u15 (R Z747 u13 13) 15) u16 16) u47 47)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5503 u60 60),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2591 49),Z6000,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3464,(R (R Z7258 u74 74) u108 108),Z3464,Z3464⟩⟩,⟨⟨(R u84 Z1039 84),Z4660,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨(R Z1866 u108 108),(R Z5587 u96 96),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R Z2783 u102 102),Z6420,(R Z2783 u102 102),(R Z2783 u102 102)⟩,⟨Z3710,(R Z7539 u108 108),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4013 u72 72) u102 102),(R Z7696 u64 64),(R u65 Z67 65)⟩,⟨Z1309,(R Z4845 u72 72),Z1309,Z1309⟩,⟨Z2199,Z5703,Z2199,Z2199⟩,⟨Z2990,Z6809,Z2990,Z2990⟩⟩,⟨⟨(R Z323 u39 39),Z4414,(R Z7825 u108 108),(R Z323 u39 39)⟩,⟨(R u93 Z1486 93),Z5437,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u49 Z2505 49),(R (R Z5804 u60 60) u102 102),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3209,Z7103,Z3209,Z3209⟩⟩,⟨⟨(R Z905 u20 20),(R (R Z4544 u60 60) u96 96),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1762,(R Z5523 u102 102),Z1762,Z1762⟩,⟨(R (R Z2652 u20 20) u60 60),Z6132,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩,⟨Z3524,Z7312,Z3524,Z3524⟩⟩,⟨⟨Z1114,(R Z4694 u112 112),Z1114,Z1114⟩,⟨Z1947,(R (R Z5605 u60 60) u96 96),Z1947,Z1947⟩,⟨(R u103 Z2829 103),(R Z6484 u24 24),(R u103 Z2829 103),(R u103 Z2829 103)⟩,⟨Z3756,(R (R Z7571 u24 24) u108 108),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4038 u60 60) u72 72),(R Z7726 u64 64),(R u65 Z116 65)⟩,⟨(R Z1358 u74 74),(R (R Z4863 u72 72) u112 112),(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R Z2239 u108 108),(R (R Z5723 u96 96) u102 102),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3028,(R Z6849 u108 108),Z3028,Z3028⟩⟩,⟨⟨Z469,(R Z4458 u60 60),Z469,Z469⟩,⟨(R u93 (R u78 Z1532 78) 93),(R Z5454 u96 96),(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,⟨Z2522,(R Z5847 u60 60),Z2522,Z2522⟩,⟨Z3324,Z7133,Z3324,Z3324⟩⟩,⟨⟨(R u84 Z967 84),(R Z4578 u60 60),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1819,(R (R Z5541 u96 96) u127 127),Z1819,Z1819⟩,⟨(R u84 Z2673 84),(R Z6228 u74 74),(R u84 Z2673 84),(R u84 Z2673 84)⟩,⟨Z3589,(R Z7363 u108 108),Z3589,Z3589⟩⟩,⟨⟨Z1139,(R Z4723 u60 60),Z1139,Z1139⟩,⟨(R u103 Z2023 103),(R (R Z5624 u102 102) u127 127),(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2873,Z6548,Z2873,Z2873⟩,⟨Z3799,(R Z7605 u108 108),Z3799,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3861,(R Z7643 u24 24),(R u1 Z15 1)⟩,⟨Z1183,(R Z4814 u72 72),Z1183,Z1183⟩,⟨(R (R (R Z2082 u72 72) u102 102) u112 112),(R Z5659 u96 96),(R (R (R Z2082 u72 72) u102 102) u112 112),(R (R (R Z2082 u72 72) u102 102) u112 112)⟩,⟨(R u49 Z2895 49),(R Z6636 u108 108),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u84 (R u76 Z181 76) 84),Z4356,(R Z7758 u64 64),(R u84 (R u76 Z181 76) 84)⟩,⟨Z1407,(R Z4892 u72 72),Z1407,Z1407⟩,⟨(R u109 Z2320 109),(R (R Z5750 u60 60) u96 96),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3093,(R Z6994 u108 108),Z3093,Z3093⟩⟩,⟨⟨(R Z564 u79 79),Z4499,(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z5491 u60 60),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2558 113),(R (R Z5868 u112 112) u127 127),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3395,(R (R Z7229 u24 24) u74 74),Z3395,Z3395⟩⟩,⟨⟨(R u84 Z1027 84),(R (R Z4610 u60 60) u102 102),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1839,Z5575,Z1839,Z1839⟩,⟨Z2752,Z6372,Z2752,Z2752⟩,⟨Z3651,Z7514,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3959,(R (R Z7666 u24 24) u64 64),(R u1 Z36 1)⟩,⟨(R (R Z1251 u72 72) u96 96),(R Z4832 u72 72),(R (R Z1251 u72 72) u96 96),(R (R Z1251 u72 72) u96 96)⟩,⟨Z2157,(R (R Z5679 u102 102) u127 127),Z2157,Z2157⟩,⟨Z2975,(R Z6700 u64 64),Z2975,Z2975⟩⟩,⟨⟨Z263,(R Z4386 u102 102),(R Z7786 u64 64),Z263⟩,⟨(R u76 Z1449 76),(R Z5422 u102 102),(R u76 Z1449 76),(R u76 Z1449 76)⟩,⟨Z2446,(R Z5783 u60 60),Z2446,Z2446⟩,⟨(R Z3179 u64 64),Z7062,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4528 u96 96),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1730,(R Z5508 u127 127),Z1730,Z1730⟩,⟨(R u113 Z2605 113),Z6012,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3489,(R Z7263 u74 74),Z3489,Z3489⟩⟩,⟨⟨(R u29 Z1044 29),(R Z4671 u127 127),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1871,Z5592,Z1871,Z1871⟩,⟨Z2787,Z6436,Z2787,Z2787⟩,⟨Z3724,Z7543,Z3724,Z3724⟩⟩⟩,⟨⟨⟨Z88,(R Z4023 u72 72),Z7701,Z88⟩,⟨Z1323,(R (R Z4849 u72 72) u96 96),Z1323,Z1323⟩,⟨(R Z2210 u47 47),(R Z5707 u127 127),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z2994,(R (R Z6828 u24 24) u64 64),Z2994,Z2994⟩⟩,⟨⟨Z354,Z4422,Z7844,Z354⟩,⟨(R u93 Z1492 93),Z5441,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2509 113),(R (R (R Z5808 u60 60) u102 102) u112 112),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3301,(R Z7110 u24 24),Z3301,Z3301⟩⟩,⟨⟨(R u84 Z920 84),(R (R Z4549 u96 96) u127 127),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R Z1788 u39 39),Z5528,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2660,(R Z6180 u74 74),Z2660,Z2660⟩,⟨Z3531,(R Z7332 u24 24),Z3531,Z3531⟩⟩,⟨⟨(R Z1119 u24 24),(R (R Z4698 u60 60) u112 112),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u103 Z2004 103),Z5610,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨Z2841,Z6500,Z2841,Z2841⟩,⟨Z3762,Z7580,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4042 u72 72),Z7735,(R u65 Z126 65)⟩,⟨Z1363,(R (R Z4867 u72 72) u127 127),Z1363,Z1363⟩,⟨Z2244,(R Z5734 u96 96),Z2244,Z2244⟩,⟨Z3035,Z6854,Z3035,Z3035⟩⟩,⟨⟨(R (R Z482 u12 12) u14 14),(R Z4466 u127 127),(R (R Z482 u12 12) u14 14),(R (R Z482 u12 12) u14 14)⟩,⟨(R u93 (R u78 Z1536 78) 93),(R (R Z5459 u96 96) u112 112),(R u93 (R u78 Z1536 78) 93),(R u93 (R u78 Z1536 78) 93)⟩,⟨(R u49 Z2526 49),(R (R Z5851 u60 60) u127 127),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3328,Z7140,Z3328,Z3328⟩⟩,⟨⟨(R u84 Z971 84),(R Z4588 u127 127),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1823,(R Z5548 u60 60),Z1823,Z1823⟩,⟨(R u49 Z2687 49),(R Z6248 u24 24),(R u49 Z2687 49),(R u49 Z2687 49)⟩,⟨Z3613,(R Z7369 u64 64),Z3613,Z3613⟩⟩,⟨⟨Z1144,(R Z4731 u127 127),Z1144,Z1144⟩,⟨(R u103 Z2027 103),Z5641,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨Z2877,Z6564,Z2877,Z2877⟩,⟨Z3820,Z7609,Z3820,Z3820⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3874,(R (R Z7651 u24 24) u64 64),(R u65 Z21 65)⟩,⟨Z1191,(R Z4819 u72 72),Z1191,Z1191⟩,⟨(R u109 Z2115 109),Z5665,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u113 Z2928 113),(R (R Z6652 u64 64) u108 108),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u1 Z195 1),Z4363,(R Z7769 u108 108),(R u1 Z195 1)⟩,⟨Z1411,(R (R Z4896 u72 72) u112 112),Z1411,Z1411⟩,⟨(R u109 (R Z2328 u77 77) 109),(R Z5757 u102 102),(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨(R Z3101 u108 108),(R Z7037 u74 74),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨(R u80 (R u76 Z608 76) 80),(R Z4504 u60 60),(R u80 (R u76 Z608 76) 80),(R u80 (R u76 Z608 76) 80)⟩,⟨Z1659,Z5495,Z1659,Z1659⟩,⟨(R u49 Z2577 49),(R Z5964 u74 74),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3417,(R Z7240 u74 74),Z3417,Z3417⟩⟩,⟨⟨(R u84 Z1031 84),(R Z4616 u102 102),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1848,(R Z5579 u112 112),Z1848,Z1848⟩,⟨Z2764,Z6388,Z2764,Z2764⟩,⟨Z3668,(R Z7524 u108 108),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z3998 u72 72),(R Z7680 u24 24),(R u1 Z40 1)⟩,⟨(R u93 Z1281 93),(R Z4836 u72 72),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2179,Z5694,Z2179,Z2179⟩,⟨Z2982,Z6766,Z2982,Z2982⟩⟩,⟨⟨(R u78 Z290 78),(R Z4401 u112 112),(R (R Z7802 u64 64) u108 108),(R u78 Z290 78)⟩,⟨(R u84 (R u76 Z1459 76) 84),Z5427,(R u84 (R u76 Z1459 76) 84),(R u84 (R u76 Z1459 76) 84)⟩,⟨(R (R (R Z2459 u16 16) u47 47) u64 64),(R Z5796 u102 102),(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R (R Z2459 u16 16) u47 47) u64 64)⟩,⟨Z3183,Z7086,Z3183,Z3183⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4533 u96 96) u112 112),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1735,Z5515,Z1735,Z1735⟩,⟨(R u113 Z2615 113),(R Z6028 u64 64),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3498,(R Z7268 u74 74),Z3498,Z3498⟩⟩,⟨⟨(R u93 Z1070 93),(R Z4675 u112 112),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5596,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2802,(R Z6452 u24 24),Z2802,Z2802⟩,⟨Z3730,(R Z7547 u108 108),Z3730,Z3730⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4028 u72 72),Z7707,(R u1 Z92 1)⟩,⟨Z1337,(R (R (R Z4854 u72 72) u96 96) u112 112),Z1337,Z1337⟩,⟨Z2230,(R (R Z5714 u60 60) u96 96),Z2230,Z2230⟩,⟨Z2998,Z6839,Z2998,Z2998⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R Z4434 u102 102),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R u93 (R Z1499 u77 77) 93),(R Z5445 u102 102),(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u113 Z2513 113),(R Z5812 u102 102),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R (R (R Z3314 u96 96) u112 112) u127 127),(R Z7114 u24 24),(R (R (R Z3314 u96 96) u112 112) u127 127),(R (R (R Z3314 u96 96) u112 112) u127 127)⟩⟩,⟨⟨(R u84 Z924 84),(R Z4555 u102 102),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u103 Z1797 103),(R Z5532 u96 96),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u84 Z2664 84),(R Z6196 u74 74),(R u84 Z2664 84),(R u84 Z2664 84)⟩,⟨Z3555,(R Z7341 u24 24),Z3555,Z3555⟩⟩,⟨⟨Z1124,(R Z4703 u112 112),Z1124,Z1124⟩,⟨(R u103 Z2010 103),Z5615,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R Z2861 u64 64),Z6516,(R Z2861 u64 64),(R Z2861 u64 64)⟩,⟨Z3767,(R Z7590 u108 108),Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4048 u72 72) u127 127),Z7739,(R u65 Z130 65)⟩,⟨Z1376,(R (R Z4872 u72 72) u102 102),Z1376,Z1376⟩,⟨(R (R Z2266 u12 12) u60 60),(R (R Z5738 u96 96) u112 112),(R (R Z2266 u12 12) u60 60),(R (R Z2266 u12 12) u60 60)⟩,⟨(R Z3048 u127 127),(R Z6862 u64 64),(R Z3048 u127 127),(R Z3048 u127 127)⟩⟩,⟨⟨(R u15 Z524 15),(R Z4472 u96 96),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u29 (R u15 Z1556 15) 29),(R (R Z5463 u96 96) u127 127),(R u29 (R u15 Z1556 15) 29),(R u29 (R u15 Z1556 15) 29)⟩,⟨(R u49 Z2530 49),(R Z5855 u112 112),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3339,Z7146,Z3339,Z3339⟩⟩,⟨⟨Z988,(R Z4596 u102 102),Z988,Z988⟩,⟨Z1827,(R Z5555 u102 102),Z1827,Z1827⟩,⟨(R u113 Z2714 113),(R Z6268 u108 108),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3618,(R Z7377 u108 108),Z3618,Z3618⟩⟩,⟨⟨Z1148,(R Z4801 u72 72),Z1148,Z1148⟩,⟨Z2041,(R Z5645 u112 112),Z2041,Z2041⟩,⟨Z2881,Z6580,Z2881,Z2881⟩,⟨Z3825,(R (R Z7617 u64 64) u108 108),Z3825,Z3825⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3879,(R Z7656 u24 24),(R u65 Z25 65)⟩,⟨Z1197,(R (R Z4823 u60 60) u72 72),Z1197,Z1197⟩,⟨(R u109 Z2128 109),(R Z5669 u60 60),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2946,Z6668,Z2946,Z2946⟩⟩,⟨⟨(R u65 Z227 65),Z4370,(R Z7775 u64 64),(R u65 Z227 65)⟩,⟨(R (R (R Z1437 u12 12) u20 20) u60 60),(R (R Z4900 u72 72) u127 127),(R (R (R Z1437 u12 12) u20 20) u60 60),(R (R (R Z1437 u12 12) u20 20) u60 60)⟩,⟨(R u45 Z2332 45),Z5768,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3105,(R Z7044 u74 74),Z3105,Z3105⟩⟩,⟨⟨(R u80 (R u78 Z713 78) 80),(R Z4511 u127 127),(R u80 (R u78 Z713 78) 80),(R u80 (R u78 Z713 78) 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5499 u112 112),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2587 49),(R Z5984 u24 24),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3430,(R Z7249 u74 74),Z3430,Z3430⟩⟩,⟨⟨(R u84 Z1035 84),Z4651,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1856,(R Z5583 u127 127),Z1856,Z1856⟩,⟨Z2775,(R Z6404 u24 24),Z2775,Z2775⟩,⟨Z3677,Z7533,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4007 u72 72) u96 96),(R (R Z7687 u24 24) u64 64),(R u1 Z45 1)⟩,⟨(R u93 Z1293 93),(R (R Z4840 u72 72) u102 102),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R (R Z2188 u74 74) u108 108),(R (R Z5699 u60 60) u112 112),(R (R Z2188 u74 74) u108 108),(R (R Z2188 u74 74) u108 108)⟩,⟨Z2986,Z6797,Z2986,Z2986⟩⟩,⟨⟨(R u15 Z305 15),Z4406,Z7813,(R u15 Z305 15)⟩,⟨(R u29 Z1474 29),Z5431,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u49 Z2494 49),(R Z5800 u102 102),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3202,Z7098,Z3202,Z3202⟩⟩,⟨⟨Z883,(R Z4538 u96 96),Z883,Z883⟩,⟨Z1754,Z5519,Z1754,Z1754⟩,⟨Z2628,Z6084,Z2628,Z2628⟩,⟨Z3505,(R (R (R Z7277 u64 64) u74 74) u108 108),Z3505,Z3505⟩⟩,⟨⟨(R u93 Z1083 93),Z4687,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1937,(R Z5601 u96 96),Z1937,Z1937⟩,⟨Z2817,(R (R Z6468 u24 24) u108 108),Z2817,Z2817⟩,⟨Z3737,(R Z7565 u64 64),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4033 u72 72),(R Z7712 u108 108),(R u1 Z102 1)⟩,⟨(R Z1354 u74 74),(R (R (R Z4858 u72 72) u96 96) u127 127),(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨Z2235,(R (R Z5719 u96 96) u102 102),Z2235,Z2235⟩,⟨Z3016,Z6845,Z3016,Z3016⟩⟩,⟨⟨(R u1 Z420 1),(R Z4450 u112 112),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u29 Z1505 29),Z5450,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2517 113),(R (R Z5816 u102 102) u127 127),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3318,Z7120,Z3318,Z3318⟩⟩,⟨⟨Z936,(R Z4571 u112 112),Z936,Z936⟩,⟨(R u103 Z1808 103),(R (R Z5537 u96 96) u112 112),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u84 Z2669 84),(R Z6212 u74 74),(R u84 Z2669 84),(R u84 Z2669 84)⟩,⟨Z3581,Z7353,Z3581,Z3581⟩⟩,⟨⟨Z1133,(R (R Z4708 u112 112) u127 127),Z1133,Z1133⟩,⟨(R u103 Z2016 103),(R (R Z5620 u102 102) u112 112),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2868,(R Z6532 u64 64),Z2868,Z2868⟩,⟨Z3774,Z7599,Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R Z4326 u96 96),Z7743,(R (R Z162 u12 12) u20 20)⟩,⟨Z1394,(R (R Z4884 u72 72) u112 112),Z1394,Z1394⟩,⟨(R u45 Z2306 45),(R (R Z5742 u96 96) u127 127),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3079,(R Z6867 u108 108),Z3079,Z3079⟩⟩,⟨⟨(R u15 Z531 15),(R Z4479 u102 102),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u29 Z1566 29),(R Z5475 u102 102),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2550 113),(R Z5859 u127 127),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3355,(R Z7171 u64 64),Z3355,Z3355⟩⟩,⟨⟨(R u84 Z1019 84),(R Z4600 u102 102),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1831,(R Z5567 u112 112),Z1831,Z1831⟩,⟨Z2742,Z6284,Z2742,Z2742⟩,⟨Z3635,Z7492,Z3635,Z3635⟩⟩,⟨⟨(R Z1172 u24 24),(R Z4806 u72 72),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z2045,(R Z5650 u60 60),Z2045,Z2045⟩,⟨Z2885,Z6596,Z2885,Z2885⟩,⟨Z3843,(R Z7634 u24 24),Z3843,Z3843⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3855,(R Z7640 u24 24),(R u1 Z9 1)⟩,⟨Z1180,(R Z4811 u72 72),Z1180,Z1180⟩,⟨Z2050,(R Z5656 u96 96),Z2050,Z2050⟩,⟨Z2891,Z6620,Z2891,Z2891⟩⟩,⟨⟨(R u84 (R u76 Z175 76) 84),(R Z4350 u112 112),(R Z7751 u108 108),(R u84 (R u76 Z175 76) 84)⟩,⟨Z1403,(R (R Z4889 u72 72) u112 112),Z1403,Z1403⟩,⟨(R u109 Z2316 109),(R (R Z5747 u60 60) u96 96),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3087,(R (R Z6981 u24 24) u64 64),Z3087,Z3087⟩⟩,⟨⟨(R u76 Z547 76),(R Z4495 u112 112),(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R (R (R Z1604 u79 79) u96 96) u127 127),(R (R Z5480 u102 102) u127 127),(R (R (R Z1604 u79 79) u96 96) u127 127),(R (R (R Z1604 u79 79) u96 96) u127 127)⟩,⟨(R u113 Z2555 113),(R (R Z5865 u112 112) u127 127),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3385,(R Z7218 u74 74),Z3385,Z3385⟩⟩,⟨⟨(R u84 Z1024 84),(R Z4606 u102 102),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1836,(R Z5572 u112 112),Z1836,Z1836⟩,⟨Z2749,Z6360,Z2749,Z2749⟩,⟨Z3644,(R (R Z7505 u24 24) u108 108),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3885,(R Z7663 u24 24),(R u65 Z30 65)⟩,⟨Z1231,(R Z4828 u72 72),Z1231,Z1231⟩,⟨Z2151,(R Z5676 u102 102),Z2151,Z2151⟩,⟨(R Z2968 u60 60),(R Z6688 u64 64),(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨Z250,(R Z4380 u96 96),(R (R Z7781 u64 64) u108 108),Z250⟩,⟨Z1443,Z5419,Z1443,Z1443⟩,⟨(R u109 (R u78 Z2362 78) 109),(R (R Z5780 u60 60) u112 112),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7057,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R (R (R u15 (R Z748 u13 13) 15) u16 16) u47 47),(R (R Z4519 u96 96) u102 102),(R (R (R u15 (R Z748 u13 13) 15) u16 16) u47 47),(R (R (R u15 (R Z748 u13 13) 15) u16 16) u47 47)⟩,⟨Z1712,(R Z5505 u127 127),Z1712,Z1712⟩,⟨(R u113 Z2602 113),(R Z6003 u108 108),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3465,(R Z7259 u74 74),Z3465,Z3465⟩⟩,⟨⟨(R u84 Z1040 84),(R Z4662 u60 60),(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨(R Z1868 u108 108),Z5588,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R Z2784 u102 102),(R Z6424 u108 108),(R Z2784 u102 102),(R Z2784 u102 102)⟩,⟨Z3712,Z7540,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4014 u72 72) u102 102),Z7697,(R u65 Z68 65)⟩,⟨Z1317,(R (R Z4846 u60 60) u72 72),Z1317,Z1317⟩,⟨Z2203,(R Z5704 u127 127),Z2203,Z2203⟩,⟨Z2991,(R Z6818 u24 24),Z2991,Z2991⟩⟩,⟨⟨(R u103 Z342 103),(R Z4418 u127 127),(R (R Z7831 u64 64) u108 108),(R u103 Z342 103)⟩,⟨(R u93 Z1488 93),(R Z5438 u112 112),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2506 113),(R Z5805 u102 102),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R (R Z3234 u47 47) u64 64),(R Z7107 u24 24),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨(R Z906 u20 20),(R Z4545 u96 96),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R Z1763 u102 102),Z5525,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R (R Z2653 u20 20) u60 60),Z6148,(R (R Z2653 u20 20) u60 60),(R (R Z2653 u20 20) u60 60)⟩,⟨Z3525,(R Z7320 u24 24),Z3525,Z3525⟩⟩,⟨⟨(R Z1116 u24 24),(R Z4695 u112 112),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1948,(R Z5606 u96 96),Z1948,Z1948⟩,⟨(R u103 Z2832 103),(R Z6488 u24 24),(R u103 Z2832 103),(R u103 Z2832 103)⟩,⟨Z3758,(R Z7576 u24 24),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4039 u60 60) u72 72),(R Z7731 u64 64),(R u65 Z117 65)⟩,⟨(R Z1359 u74 74),(R Z4864 u72 72),(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨(R Z2240 u108 108),(R (R (R Z5724 u96 96) u102 102) u127 127),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3029,Z6850,Z3029,Z3029⟩⟩,⟨⟨Z479,(R Z4459 u60 60),Z479,Z479⟩,⟨(R u93 Z1533 93),(R (R Z5455 u96 96) u102 102),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2523 49),Z5848,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3325,Z7137,Z3325,Z3325⟩⟩,⟨⟨(R u84 Z968 84),(R Z4580 u60 60),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1820,(R Z5542 u102 102),Z1820,Z1820⟩,⟨(R u84 Z2674 84),(R (R Z6232 u64 64) u74 74),(R u84 Z2674 84),(R u84 Z2674 84)⟩,⟨Z3591,Z7364,Z3591,Z3591⟩⟩,⟨⟨Z1140,(R (R Z4726 u60 60) u127 127),Z1140,Z1140⟩,⟨(R u103 Z2024 103),(R Z5633 u112 112),(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨Z2874,Z6552,Z2874,Z2874⟩,⟨Z3800,Z7606,Z3800,Z3800⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3866,(R Z7644 u24 24),(R u1 Z18 1)⟩,⟨Z1184,(R (R Z4815 u72 72) u96 96),Z1184,Z1184⟩,⟨Z2083,(R (R Z5660 u60 60) u96 96),Z2083,Z2083⟩,⟨(R u49 Z2908 49),(R Z6640 u108 108),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R u76 Z182 76),(R Z4358 u60 60),Z7761,(R u76 Z182 76)⟩,⟨Z1408,(R (R Z4893 u72 72) u127 127),Z1408,Z1408⟩,⟨(R u109 Z2322 109),(R (R (R Z5751 u60 60) u96 96) u127 127),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3096,(R Z7002 u108 108),Z3096,Z3096⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z4500,(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5492,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨Z2574,(R Z5869 u60 60),Z2574,Z2574⟩,⟨Z3399,(R (R Z7230 u24 24) u74 74),Z3399,Z3399⟩⟩,⟨⟨(R u84 Z1028 84),(R (R Z4611 u60 60) u102 102),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1840,(R Z5576 u127 127),Z1840,Z1840⟩,⟨Z2754,(R Z6376 u108 108),Z2754,Z2754⟩,⟨Z3656,(R Z7521 u64 64),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z3990 u72 72),(R (R Z7667 u24 24) u108 108),(R u1 Z37 1)⟩,⟨Z1254,(R (R Z4833 u72 72) u112 112),Z1254,Z1254⟩,⟨Z2158,(R Z5690 u60 60),Z2158,Z2158⟩,⟨Z2976,Z6704,Z2976,Z2976⟩⟩,⟨⟨Z266,(R Z4387 u102 102),Z7789,Z266⟩,⟨(R u84 (R u76 Z1453 76) 84),Z5424,(R u84 (R u76 Z1453 76) 84),(R u84 (R u76 Z1453 76) 84)⟩,⟨(R (R Z2456 u47 47) u64 64),Z5784,(R (R Z2456 u47 47) u64 64),(R (R Z2456 u47 47) u64 64)⟩,⟨(R Z3180 u64 64),Z7064,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4529 u96 96),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1731,(R Z5510 u96 96),Z1731,Z1731⟩,⟨(R u113 Z2612 113),Z6016,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3493,(R (R Z7264 u64 64) u74 74),Z3493,Z3493⟩⟩,⟨⟨(R u29 Z1050 29),(R Z4672 u127 127),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R u45 Z1879 45),(R Z5593 u112 112),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2789,Z6440,Z2789,Z2789⟩,⟨Z3725,Z7544,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4024 u72 72),Z7703,(R u1 Z89 1)⟩,⟨Z1326,(R (R (R Z4850 u72 72) u96 96) u102 102),Z1326,Z1326⟩,⟨(R Z2211 u47 47),(R (R Z5708 u96 96) u102 102),(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨Z2995,Z6829,Z2995,Z2995⟩⟩,⟨⟨Z360,(R Z4428 u96 96),Z7846,Z360⟩,⟨(R u93 Z1493 93),(R Z5442 u127 127),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2510 113),(R (R Z5809 u102 102) u112 112),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R (R Z3311 u112 112) u127 127),(R (R Z7111 u24 24) u108 108),(R (R Z3311 u112 112) u127 127),(R (R Z3311 u112 112) u127 127)⟩⟩,⟨⟨(R u84 Z921 84),(R (R Z4550 u96 96) u127 127),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1789,(R Z5529 u60 60),Z1789,Z1789⟩,⟨(R u84 Z2661 84),(R Z6184 u74 74),(R u84 Z2661 84),(R u84 Z2661 84)⟩,⟨Z3533,(R Z7334 u24 24),Z3533,Z3533⟩⟩,⟨⟨Z1120,(R (R Z4699 u60 60) u112 112),Z1120,Z1120⟩,⟨(R u103 Z2007 103),Z5611,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨Z2843,Z6504,Z2843,Z2843⟩,⟨Z3763,(R Z7587 u64 64),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4043 u72 72),Z7736,(R u65 Z127 65)⟩,⟨Z1368,(R (R Z4869 u72 72) u102 102),Z1368,Z1368⟩,⟨Z2247,(R (R Z5735 u60 60) u96 96),Z2247,Z2247⟩,⟨Z3041,(R Z6855 u64 64),Z3041,Z3041⟩⟩,⟨⟨(R Z483 u12 12),(R Z4468 u127 127),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1553,(R Z5460 u96 96),Z1553,Z1553⟩,⟨(R u49 Z2527 49),(R Z5852 u127 127),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3331,Z7141,Z3331,Z3331⟩⟩,⟨⟨(R u84 Z972 84),(R Z4593 u102 102),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1824,(R Z5552 u102 102),Z1824,Z1824⟩,⟨(R u49 Z2693 49),Z6252,(R u49 Z2693 49),(R u49 Z2693 49)⟩,⟨Z3614,Z7371,Z3614,Z3614⟩⟩,⟨⟨Z1145,(R Z4732 u127 127),Z1145,Z1145⟩,⟨(R u103 Z2028 103),(R Z5642 u127 127),(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨Z2878,(R Z6568 u64 64),Z2878,Z2878⟩,⟨Z3821,Z7610,Z3821,Z3821⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3875,(R Z7652 u24 24),(R u65 Z22 65)⟩,⟨Z1193,(R Z4820 u72 72),Z1193,Z1193⟩,⟨(R u109 Z2116 109),Z5666,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u113 Z2933 113),Z6656,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u1 Z207 1),(R Z4366 u127 127),Z7770,(R u1 Z207 1)⟩,⟨Z1412,(R (R (R Z4897 u72 72) u112 112) u127 127),Z1412,Z1412⟩,⟨Z2329,(R (R Z5758 u60 60) u102 102),Z2329,Z2329⟩,⟨(R Z3102 u108 108),(R Z7040 u74 74),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨(R (R u76 (R Z615 u74 74) 76) u108 108),Z4505,(R (R u76 (R Z615 u74 74) 76) u108 108),(R (R u76 (R Z615 u74 74) 76) u108 108)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5496 u60 60),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2578 49),Z5968,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3418,(R (R Z7241 u74 74) u108 108),Z3418,Z3418⟩⟩,⟨⟨(R u84 Z1032 84),(R (R Z4618 u102 102) u127 127),(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨Z1850,(R (R Z5580 u112 112) u127 127),Z1850,Z1850⟩,⟨Z2769,Z6392,Z2769,Z2769⟩,⟨Z3671,(R Z7530 u64 64),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4002 u72 72),(R (R Z7681 u24 24) u64 64),(R u1 Z41 1)⟩,⟨(R u93 Z1286 93),(R (R Z4837 u72 72) u127 127),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2183 u108 108),Z5696,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2983,Z6770,Z2983,Z2983⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),(R Z4402 u112 112),Z7803,(R (R Z296 u72 72) u102 102)⟩,⟨(R u29 Z1468 29),(R Z5428 u60 60),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R Z5797 u102 102) u112 112),(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R (R Z2460 u16 16) u47 47) u64 64)⟩,⟨Z3195,Z7087,Z3195,Z3195⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4534 u96 96) u112 112),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1736,(R Z5516 u112 112),Z1736,Z1736⟩,⟨(R u113 Z2616 113),(R Z6036 u74 74),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3500,(R Z7269 u74 74),Z3500,Z3500⟩⟩,⟨⟨(R u93 Z1076 93),(R Z4676 u112 112),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z5597 u127 127),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2809,(R Z6456 u24 24),Z2809,Z2809⟩,⟨Z3732,(R Z7549 u108 108),Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4030 u72 72) u112 112),Z7708,(R u1 Z99 1)⟩,⟨Z1342,(R (R Z4855 u72 72) u96 96),Z1342,Z1342⟩,⟨Z2231,(R Z5715 u96 96),Z2231,Z2231⟩,⟨Z2999,Z6840,Z2999,Z2999⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R Z4435 u102 102),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R u29 Z1501 29),Z5447,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2514 113),(R (R Z5813 u102 102) u127 127),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R (R (R Z3315 u96 96) u112 112) u127 127),(R (R Z7117 u24 24) u64 64),(R (R (R Z3315 u96 96) u112 112) u127 127),(R (R (R Z3315 u96 96) u112 112) u127 127)⟩⟩,⟨⟨Z926,(R Z4556 u102 102),Z926,Z926⟩,⟨(R u103 Z1798 103),(R (R Z5533 u96 96) u102 102),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨Z2665,(R Z6200 u74 74),Z2665,Z2665⟩,⟨Z3564,(R (R Z7342 u24 24) u64 64),Z3564,Z3564⟩⟩,⟨⟨Z1125,(R Z4704 u112 112),Z1125,Z1125⟩,⟨(R u103 Z2011 103),(R Z5616 u127 127),(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R (R Z2864 u24 24) u64 64),Z6520,(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩,⟨Z3769,(R Z7596 u64 64),Z3769,Z3769⟩⟩⟩,⟨⟨⟨Z139,Z4314,(R Z7740 u64 64),Z139⟩,⟨Z1380,(R (R (R Z4873 u60 60) u72 72) u102 102),Z1380,Z1380⟩,⟨(R (R Z2267 u12 12) u60 60),(R Z5739 u96 96),(R (R Z2267 u12 12) u60 60),(R (R Z2267 u12 12) u60 60)⟩,⟨Z3049,(R Z6863 u108 108),Z3049,Z3049⟩⟩,⟨⟨(R u15 Z525 15),Z4474,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u29 Z1557 29),(R Z5470 u60 60),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2531 49),(R (R Z5856 u112 112) u127 127),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3341,Z7148,Z3341,Z3341⟩⟩,⟨⟨(R u84 Z1016 84),(R Z4597 u102 102),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1828,(R (R Z5556 u60 60) u102 102),Z1828,Z1828⟩,⟨(R u113 Z2720 113),Z6272,(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3619,(R (R Z7382 u64 64) u108 108),Z3619,Z3619⟩⟩,⟨⟨Z1164,(R (R Z4802 u72 72) u96 96),Z1164,Z1164⟩,⟨Z2042,(R (R Z5646 u112 112) u127 127),Z2042,Z2042⟩,⟨Z2882,Z6584,Z2882,Z2882⟩,⟨Z3826,Z7625,Z3826,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3880,(R Z7657 u24 24),(R u65 Z26 65)⟩,⟨Z1198,(R Z4824 u72 72),Z1198,Z1198⟩,⟨Z2133,Z5670,Z2133,Z2133⟩,⟨Z2952,(R Z6672 u64 64),Z2952,Z2952⟩⟩,⟨⟨(R u65 Z232 65),Z4374,(R Z7776 u108 108),(R u65 Z232 65)⟩,⟨(R (R (R Z1438 u12 12) u20 20) u60 60),(R (R Z4901 u60 60) u72 72),(R (R (R Z1438 u12 12) u20 20) u60 60),(R (R (R Z1438 u12 12) u20 20) u60 60)⟩,⟨(R u45 Z2334 45),(R Z5769 u112 112),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7045 u74 74),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u78 (R (R Z722 u74 74) u77 77) 78),(R Z4512 u127 127),(R u78 (R (R Z722 u74 74) u77 77) 78),(R u78 (R (R Z722 u74 74) u77 77) 78)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5500 u60 60) u112 112),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2588 49),Z5988,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3460,(R (R Z7250 u74 74) u108 108),Z3460,Z3460⟩⟩,⟨⟨(R u84 Z1036 84),Z4652,(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨Z1857,(R Z5584 u60 60),Z1857,Z1857⟩,⟨Z2778,Z6408,Z2778,Z2778⟩,⟨Z3679,Z7535,Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4008 u72 72) u96 96),Z7688,(R u65 Z62 65)⟩,⟨(R u93 Z1299 93),(R Z4842 u72 72),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2189,(R Z5700 u112 112),Z2189,Z2189⟩,⟨Z2987,Z6798,Z2987,Z2987⟩⟩,⟨⟨(R u15 Z308 15),(R Z4409 u60 60),(R Z7816 u64 64),(R u15 Z308 15)⟩,⟨(R u29 (R Z1483 u13 13) 29),(R Z5432 u96 96),(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u49 Z2496 49),(R (R Z5801 u102 102) u127 127),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3206,Z7099,Z3206,Z3206⟩⟩,⟨⟨Z900,(R Z4540 u96 96),Z900,Z900⟩,⟨(R Z1759 u102 102),(R Z5520 u127 127),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R Z2649 u60 60),(R Z6104 u74 74),(R Z2649 u60 60),(R Z2649 u60 60)⟩,⟨Z3506,(R Z7285 u74 74),Z3506,Z3506⟩⟩,⟨⟨Z1091,Z4688,Z1091,Z1091⟩,⟨Z1943,(R Z5602 u96 96),Z1943,Z1943⟩,⟨(R u103 Z2819 103),(R Z6472 u24 24),(R u103 Z2819 103),(R u103 Z2819 103)⟩,⟨Z3738,(R Z7567 u24 24),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4034 u72 72),(R (R Z7717 u64 64) u108 108),(R u1 Z103 1)⟩,⟨Z1355,(R (R Z4859 u72 72) u102 102),Z1355,Z1355⟩,⟨(R Z2236 u108 108),(R (R (R Z5720 u96 96) u102 102) u112 112),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3017,Z6846,Z3017,Z3017⟩⟩,⟨⟨(R u65 Z446 65),(R Z4451 u112 112),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 Z1507 29),(R Z5451 u60 60),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2518 113),(R Z5843 u112 112),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3319,(R Z7127 u64 64),Z3319,Z3319⟩⟩,⟨⟨(R Z957 u20 20),(R Z4572 u112 112),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u103 Z1809 103),(R Z5538 u96 96),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u84 Z2670 84),(R Z6216 u74 74),(R u84 Z2670 84),(R u84 Z2670 84)⟩,⟨Z3582,(R Z7355 u108 108),Z3582,Z3582⟩⟩,⟨⟨Z1134,(R Z4718 u127 127),Z1134,Z1134⟩,⟨(R u103 Z2019 103),(R Z5621 u102 102),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2869,Z6536,Z2869,Z2869⟩,⟨Z3793,Z7601,Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4332,Z7745,(R Z164 u20 20)⟩,⟨Z1395,(R Z4885 u72 72),Z1395,Z1395⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u47 47),(R (R Z5743 u96 96) u112 112),(R (R u45 (R Z2312 u13 13) 45) u47 47),(R (R u45 (R Z2312 u13 13) 45) u47 47)⟩,⟨Z3080,(R (R Z6868 u64 64) u108 108),Z3080,Z3080⟩⟩,⟨⟨(R Z536 u12 12),Z4488,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u29 (R u15 Z1567 15) 29),(R (R Z5476 u102 102) u112 112),(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,⟨(R u113 Z2551 113),(R (R Z5861 u60 60) u127 127),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3357,(R Z7180 u74 74),Z3357,Z3357⟩⟩,⟨⟨(R u84 Z1020 84),(R (R Z4602 u102 102) u112 112),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1832,Z5568,Z1832,Z1832⟩,⟨Z2743,Z6288,Z2743,Z2743⟩,⟨Z3637,Z7493,Z3637,Z3637⟩⟩,⟨⟨(R Z1173 u24 24),(R Z4807 u72 72),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z2046,(R (R Z5651 u60 60) u127 127),Z2046,Z2046⟩,⟨Z2886,(R Z6600 u64 64),Z2886,Z2886⟩,⟨Z3845,(R Z7635 u24 24),Z3845,Z3845⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34871 ok34871)
